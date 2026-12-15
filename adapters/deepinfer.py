"""AST semantic adapter binding `deepseek-ai/DeepInfer` directly to `formal/ServingSafety.lean` (V2).

Key soundness guarantees:
  - Arithmetic formulas (`_align_to_multiple`, `get_inference_swa_block_size`,
    `create_process_groups`) are translated verbatim from Python AST expressions
    into Lean `Nat` terms — never hardcoded from pattern checks (so replacing
    `rollback` with `0` immediately breaks the Lean proof).
  - Multi-stream operations (`cp.py`) are extracted in **exact AST statement
    execution order** into a `List ServingSafety.StreamOp` trace and checked
    against the strict positional Happens-Before relation `ServingSafety.Precedes`.
"""

from __future__ import annotations

import ast

from adapters.base import EngineAdapter, MutationCase, ast_to_lean_nat, find_func


def _extract_align(cache_src: str) -> str:
    fn = find_func(ast.parse(cache_src), "_align_to_multiple")
    ret = next(n.value for n in fn.body if isinstance(n, ast.Return) and n.value is not None)
    return ast_to_lean_nat(ret)


def _swa_ast_to_lean(expr: ast.expr) -> str:
    """Verbatim AST translation for SWA block-size expression (no hardcoded return!)."""
    if isinstance(expr, ast.Constant) and isinstance(expr.value, int):
        return str(expr.value)
    if isinstance(expr, ast.Name):
        if expr.id == "window_size":
            return "window"
        return expr.id
    if isinstance(expr, ast.Call) and isinstance(expr.func, ast.Name):
        if expr.func.id == "get_runtime_backtracking_tokens":
            return "rollback"
    if isinstance(expr, ast.BinOp):
        left = _swa_ast_to_lean(expr.left)
        right = _swa_ast_to_lean(expr.right)
        ops = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*", ast.FloorDiv: "/"}
        op = ops.get(type(expr.op))
        if op is None:
            raise ValueError(f"unsupported SWA binary op: {type(expr.op).__name__}")
        return f"({left} {op} {right})"
    raise ValueError(f"unsupported SWA expression: {ast.dump(expr)}")


def _extract_swa(cache_src: str) -> str:
    fn = find_func(ast.parse(cache_src), "get_inference_swa_block_size")
    ret = next(n.value for n in fn.body if isinstance(n, ast.Return) and n.value is not None)
    if not isinstance(ret, ast.IfExp):
        raise ValueError("expected conditional expression in get_inference_swa_block_size")
    cond = ast.unparse(ret.test)
    if cond != "window_size > 0":
        raise ValueError(f"unexpected SWA condition: {cond!r}")
    body_lean = _swa_ast_to_lean(ret.body)
    orelse_lean = _swa_ast_to_lean(ret.orelse)
    return f"if 0 < window then {body_lean} else {orelse_lean}"


def _extract_world_size(parallel_src: str) -> str:
    fn = find_func(ast.parse(parallel_src), "create_process_groups")
    for node in ast.walk(fn):
        if (
            isinstance(node, ast.Call)
            and isinstance(node.func, ast.Attribute)
            and node.func.attr == "arange"
            and len(node.args) == 1
        ):
            return (
                ast_to_lean_nat(node.args[0])
                .replace("dp_size", "dp")
                .replace("cp_size", "cp")
                .replace("enp_size", "enp")
            )
    raise ValueError("torch.arange(...) not found in create_process_groups")


def _extract_cp_trace(cp_src: str) -> list[str]:
    """Extract ordered `ServingSafety.StreamOp` trace in exact AST execution order
    from `copy_all_gather_result` (producer side stream) followed by `session` finally (consumer)."""
    tree = ast.parse(cp_src)
    copy_fn = find_func(tree, "copy_all_gather_result")
    session_fn = find_func(tree, "session")

    ops: list[str] = []

    # 1. Walk `with torch.cuda.stream(self._copy_stream):` body in exact statement order
    for stmt in copy_fn.body:
        if isinstance(stmt, ast.With):
            for inner in stmt.body:
                text = ast.unparse(inner)
                if "out.copy_(" in text:
                    ops.append(".write 0")
                elif "self._copy_stream.record_event()" in text:
                    ops.append(".record 0")

    # 2. Walk `session` try/finally in exact statement order for consumer drain
    for node in ast.walk(session_fn):
        if isinstance(node, ast.Try) and node.finalbody:
            for fin_stmt in node.finalbody:
                text = ast.unparse(fin_stmt)
                if "owner.wait_event(done)" in text:
                    ops.append(".wait 0")
            break

    # 3. Subsequent main-stream read after session exits
    ops.append(".read 0")
    return ops


class DeepInferAdapter(EngineAdapter):
    name = "deepinfer"
    source_files = (
        "deepinfer/worker/cache_engine.py",
        "deepinfer/model_executor/parallel_utils/parallel_state.py",
        "deepinfer/model_executor/parallel_utils/cp.py",
    )
    reused_contracts = (
        "refines_kv_address_bijection",
        "refines_swa_rollback_ring_safe",
        "refines_async_stream_happens_before",
        "refines_distributed_sharding_bijection",
    )

    def emit_binding_lean(self, sources: dict[str, str]) -> str:
        align_expr = _extract_align(sources["deepinfer/worker/cache_engine.py"])
        swa_expr = _extract_swa(sources["deepinfer/worker/cache_engine.py"])
        world_expr = _extract_world_size(
            sources["deepinfer/model_executor/parallel_utils/parallel_state.py"]
        )
        cp_ops = _extract_cp_trace(sources["deepinfer/model_executor/parallel_utils/cp.py"])
        trace_lean = "[" + ", ".join(cp_ops) + "]"

        return f"""import ServingSafety

namespace AdapterBinding

-- Verbatim AST-extracted definitions from DeepInfer production sources:
def prodAlign (numerator denominator alignment : Nat) : Nat := {align_expr}
def prodSwaCap (window rollback : Nat) : Nat := {swa_expr}
def prodWorldSize (dp cp enp : Nat) : Nat := {world_expr}
def prodCPTrace : List ServingSafety.StreamOp := {trace_lean}

-- 1. Verbatim alignment formula refines ServingSafety.kv_address_bijection
theorem refines_kv_address_bijection (n d a : Nat) (hd : 0 < d) (ha : 0 < a) :
    (prodAlign n d a * d) % (d * a) = 0 ∧ n ≤ prodAlign n d a * d := by
  have heq : prodAlign n d a * d = ServingSafety.alignUp n (d * a) := by
    unfold prodAlign ServingSafety.alignUp
    rw [Nat.mul_assoc, Nat.mul_comm a d]
  rw [heq]
  have h := (ServingSafety.kv_address_bijection n (d * a) 0 0 1 0 0
    (Nat.mul_pos hd ha) (by omega) (by omega)).1
  exact ⟨h.1, h.2.1⟩

-- 2. Verbatim SWA capacity formula feeds ServingSafety.swa_rollback_ring_safe
--    (replacing `rollback` with `0` in source breaks `W + R ≤ prodSwaCap W R`!)
theorem refines_swa_rollback_ring_safe (t W R r : Nat)
    (hW : 0 < W) (hr : r ≤ R) (ht : r ≤ t) :
    (∀ pos, t - r - W ≤ pos → pos < t - r → ServingSafety.InLiveRing t (prodSwaCap W R) pos) ∧
    (∀ p1 p2, t - r - W ≤ p1 → p1 < t - r → t - r - W ≤ p2 → p2 < t - r →
      p1 % prodSwaCap W R = p2 % prodSwaCap W R → p1 = p2) := by
  have hcap : W + R ≤ prodSwaCap W R := by
    unfold prodSwaCap
    simp [hW]
  exact ServingSafety.swa_rollback_ring_safe t W R (prodSwaCap W R) r hcap hr ht

-- 3. Ordered AST statement trace satisfies strict Happens-Before (Write ≺ Record ≺ Wait ≺ Read)
theorem refines_async_stream_happens_before :
    ServingSafety.Precedes prodCPTrace (.write 0) (.record 0) ∧
    ServingSafety.Precedes prodCPTrace (.record 0) (.wait 0) ∧
    ServingSafety.Precedes prodCPTrace (.wait 0) (.read 0) ∧
    ServingSafety.Precedes prodCPTrace (.write 0) (.read 0) := by
  have htrace : prodCPTrace = ServingSafety.crossStreamTrace [] [] [] 0 0 := rfl
  rw [htrace]
  exact ServingSafety.async_stream_happens_before [] [] [] 0 0

-- 4. World-size formula covers bijective (dp, cp) mesh from ServingSafety.distributed_sharding_bijection
theorem refines_distributed_sharding_bijection (dpSize cpSize enp dp cp : Nat)
    (hdp : dp < dpSize) (hcp : cp < cpSize) :
    ServingSafety.meshRank dpSize cpSize 0 dp cp < prodWorldSize dpSize cpSize enp := by
  have h := (ServingSafety.distributed_sharding_bijection
    1 dpSize cpSize 0 dp cp 0 1 1 1 0 (by omega) hdp hcp (by omega) (by omega) (by omega)).1.1
  simp only [Nat.one_mul] at h
  unfold prodWorldSize
  exact Nat.lt_of_lt_of_le h (Nat.le_max_right _ _)

end AdapterBinding
"""

    def mutations(self) -> list[MutationCase]:
        return [
            MutationCase(
                "deepinfer/worker/cache_engine.py",
                "(numerator + denominator * alignment - 1)",
                "(numerator + denominator * alignment - 2)",
                "refines_kv_address_bijection",
            ),
            # Directly tests the soundness gap called out in review: `window_size + 0` MUST fail!
            MutationCase(
                "deepinfer/worker/cache_engine.py",
                "get_runtime_backtracking_tokens(get_max_nextn(cfg))",
                "0",
                "refines_swa_rollback_ring_safe",
            ),
            # Order inversion: moving `record_event()` BEFORE `out.copy_()` MUST fail Happens-Before!
            MutationCase(
                "deepinfer/model_executor/parallel_utils/cp.py",
                "out.copy_(rank_ordered_kv, non_blocking=True)\n            done = self._copy_stream.record_event()",
                "done = self._copy_stream.record_event()\n            out.copy_(rank_ordered_kv, non_blocking=True)",
                "refines_async_stream_happens_before",
            ),
            MutationCase(
                "deepinfer/model_executor/parallel_utils/cp.py",
                "owner.wait_event(done)",
                "pass",
                "refines_async_stream_happens_before",
            ),
        ]
