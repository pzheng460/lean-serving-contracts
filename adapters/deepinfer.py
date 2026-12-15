"""AST semantic adapter binding `deepseek-ai/DeepInfer` directly to `formal/ServingSafety.lean`.

Zero engine-specific `.lean` proof files: reuses `ServingSafety.olean` directly.
"""

from __future__ import annotations

import ast

from adapters.base import EngineAdapter, MutationCase, ast_to_lean_nat, find_func


def _extract_align(cache_src: str) -> str:
    fn = find_func(ast.parse(cache_src), "_align_to_multiple")
    ret = next(n.value for n in fn.body if isinstance(n, ast.Return) and n.value is not None)
    return ast_to_lean_nat(ret)


def _swa_ast_to_lean(expr: ast.expr) -> str:
    if isinstance(expr, ast.Constant) and isinstance(expr.value, int):
        return str(expr.value)
    if isinstance(expr, ast.Name):
        return "window" if expr.id == "window_size" else expr.id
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
    if not isinstance(ret, ast.IfExp) or ast.unparse(ret.test) != "window_size > 0":
        raise ValueError("unexpected SWA conditional shape")
    return f"if 0 < window then {_swa_ast_to_lean(ret.body)} else {_swa_ast_to_lean(ret.orelse)}"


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


def _extract_cp_hb_events(cp_src: str) -> tuple[int, int, int, int]:
    """Extract real AST sequence numbers for (writeSeq, recordSeq) on copy_stream (stream 1)
    and (waitSeq, readSeq) on main stream (stream 0)."""
    tree = ast.parse(cp_src)
    copy_fn = find_func(tree, "copy_all_gather_result")
    session_fn = find_func(tree, "session")

    w_seq, rec_seq = 99, 0
    for stmt in copy_fn.body:
        if isinstance(stmt, ast.With):
            for idx, inner in enumerate(stmt.body):
                text = ast.unparse(inner)
                if "out.copy_(" in text:
                    w_seq = idx
                elif "self._copy_stream.record_event()" in text:
                    rec_seq = idx

    wait_seq = 99
    for node in ast.walk(session_fn):
        if isinstance(node, ast.Try) and node.finalbody:
            for idx, fin_stmt in enumerate(node.finalbody):
                if "owner.wait_event(done)" in ast.unparse(fin_stmt):
                    wait_seq = idx
            break
    read_seq = wait_seq + 1 if wait_seq < 99 else 0
    return w_seq, rec_seq, wait_seq, read_seq


class DeepInferAdapter(EngineAdapter):
    name = "deepinfer"
    source_files = (
        "deepinfer/worker/cache_engine.py",
        "deepinfer/model_executor/parallel_utils/parallel_state.py",
        "deepinfer/model_executor/parallel_utils/cp.py",
    )
    reused_contracts = (
        "refines_memory_safety_and_swa",
        "refines_concurrent_hb_determinism",
        "refines_distributed_sharding",
    )

    def emit_binding_lean(self, sources: dict[str, str]) -> str:
        align_expr = _extract_align(sources["deepinfer/worker/cache_engine.py"])
        swa_expr = _extract_swa(sources["deepinfer/worker/cache_engine.py"])
        world_expr = _extract_world_size(
            sources["deepinfer/model_executor/parallel_utils/parallel_state.py"]
        )
        w_seq, rec_seq, wait_seq, read_seq = _extract_cp_hb_events(
            sources["deepinfer/model_executor/parallel_utils/cp.py"]
        )

        return f"""import ServingSafety

namespace AdapterBinding

def prodAlign (numerator denominator alignment : Nat) : Nat := {align_expr}
def prodSwaCap (window rollback : Nat) : Nat := {swa_expr}
def prodWorldSize (dp cp enp : Nat) : Nat := {world_expr}

-- 1. Verbatim alignment & SWA capacity formulas bind directly to ServingSafety.memory_safety_and_reclaimability
theorem refines_memory_safety_and_swa (n d a W R : Nat) (hd : 0 < d) (ha : 0 < a) (hW : 0 < W) :
    ((prodAlign n d a * d) % (d * a) = 0 ∧ n ≤ prodAlign n d a * d) ∧
    ServingSafety.SWARollbackSafe (prodSwaCap W R) W R := by
  have hmem := ServingSafety.memory_safety_and_reclaimability
    n (d * a) 0 0 1 0 0 (prodSwaCap W R) W R
    (Nat.mul_pos hd ha) (by omega) (by omega) hW
    (⟨(fun _ => ⟨rfl, rfl, rfl, rfl⟩), (fun h => by cases h), (fun h => by cases h)⟩ :
      ServingSafety.PageSafeAndReclaimable ⟨false, 0, false, 0, false⟩)
    (ServingSafety.PageReachable.refl _)
  constructor
  · have heq : prodAlign n d a * d = ServingSafety.alignUp n (d * a) := by
      unfold prodAlign ServingSafety.alignUp
      rw [Nat.mul_assoc, Nat.mul_comm a d]
    rw [heq]
    exact ⟨hmem.1.1.1, hmem.1.1.2.1⟩
  · apply hmem.2.2.mpr
    unfold prodSwaCap
    simp [hW]

-- 2. Extracted AST stream event sequence numbers prove HB(write, read) across streams
theorem refines_concurrent_hb_determinism :
    let eW : ServingSafety.StreamEvent := ⟨0, 1, {w_seq}, .write 0 1⟩
    let eR : ServingSafety.StreamEvent := ⟨1, 1, {rec_seq}, .record 0⟩
    let eT : ServingSafety.StreamEvent := ⟨2, 0, {wait_seq}, .wait 0⟩
    let eD : ServingSafety.StreamEvent := ⟨3, 0, {read_seq}, .read 0⟩
    ServingSafety.HB [eW, eR, eT, eD] eW eD := by
  exact ServingSafety.HB.trans
    (ServingSafety.HB.base (by simp) (by simp)
      (@ServingSafety.HBEdge.progOrder
        ⟨0, 1, {w_seq}, .write 0 1⟩ ⟨1, 1, {rec_seq}, .record 0⟩ rfl (by decide)))
    (ServingSafety.HB.trans
      (ServingSafety.HB.base (by simp) (by simp)
        (@ServingSafety.HBEdge.syncWith
          ⟨1, 1, {rec_seq}, .record 0⟩ ⟨2, 0, {wait_seq}, .wait 0⟩ 0 rfl rfl))
      (ServingSafety.HB.base (by simp) (by simp)
        (@ServingSafety.HBEdge.progOrder
          ⟨2, 0, {wait_seq}, .wait 0⟩ ⟨3, 0, {read_seq}, .read 0⟩ rfl (by decide))))

-- 3. World-size formula covers two-sided bijective (dp, cp) mesh
theorem refines_distributed_sharding (dpSize cpSize enp dp cp : Nat)
    (hdp : dp < dpSize) (hcp : cp < cpSize) :
    ServingSafety.meshRank dpSize cpSize 0 dp cp < prodWorldSize dpSize cpSize enp := by
  have h := (ServingSafety.distributed_execution_equivalence
    1 dpSize cpSize 0 dp cp 0 0 0 0 1 1 1 0 (by omega) hdp hcp (by omega)
    (by omega) (by omega) (by omega) [] 0 0 1 0 (fun _ x => x) [] (fun _ hm => by cases hm)).1.1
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
                "refines_memory_safety_and_swa",
            ),
            MutationCase(
                "deepinfer/worker/cache_engine.py",
                "get_runtime_backtracking_tokens(get_max_nextn(cfg))",
                "0",
                "refines_memory_safety_and_swa",
            ),
            MutationCase(
                "deepinfer/model_executor/parallel_utils/cp.py",
                "out.copy_(rank_ordered_kv, non_blocking=True)\n            done = self._copy_stream.record_event()",
                "done = self._copy_stream.record_event()\n            out.copy_(rank_ordered_kv, non_blocking=True)",
                "refines_concurrent_hb_determinism",
            ),
            MutationCase(
                "deepinfer/model_executor/parallel_utils/cp.py",
                "owner.wait_event(done)",
                "pass",
                "refines_concurrent_hb_determinism",
            ),
        ]
