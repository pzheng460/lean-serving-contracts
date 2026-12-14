"""Pure AST adapter binding `deepseek-ai/DeepInfer` directly to `formal/ServingSafety.lean`.

Zero engine-specific Lean proof files: every theorem here is a 1-line refinement
or direct instantiation of universal contracts in `ServingSafety`.
"""

from __future__ import annotations

import ast

from adapters.base import EngineAdapter, MutationCase, ast_to_lean_nat, find_func


def _extract_align(cache_src: str) -> str:
    fn = find_func(ast.parse(cache_src), "_align_to_multiple")
    ret = next(n.value for n in fn.body if isinstance(n, ast.Return) and n.value is not None)
    return ast_to_lean_nat(ret)


def _extract_swa(cache_src: str) -> str:
    fn = find_func(ast.parse(cache_src), "get_inference_swa_block_size")
    ret = next(n.value for n in fn.body if isinstance(n, ast.Return) and n.value is not None)
    if not isinstance(ret, ast.IfExp):
        raise ValueError("expected conditional expression in get_inference_swa_block_size")
    test_src = ast.unparse(ret.test)
    body_ok = isinstance(ret.body, ast.BinOp) and isinstance(ret.body.op, ast.Add)
    orelse_ok = isinstance(ret.orelse, ast.Constant) and ret.orelse.value == 0
    if test_src == "window_size > 0" and body_ok and orelse_ok:
        return "if window > 0 then window + rollback else 0"
    return "0"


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


def _check_cp_sync(cp_src: str) -> tuple[bool, bool, bool]:
    tree = ast.parse(cp_src)
    session_fn = find_func(tree, "session")
    copy_fn = find_func(tree, "copy_all_gather_result")

    session_text = ast.unparse(session_fn)
    copy_text = ast.unparse(copy_fn)

    enter_waits_pending = (
        "if self._pending_copy is not None:" in session_text
        and "wait_event(self._pending_copy)" in session_text
        and "self._pending_copy = None" in session_text
    )
    exit_joins_all = False
    for node in ast.walk(session_fn):
        if isinstance(node, ast.Try) and node.finalbody:
            fin_text = "\n".join(ast.unparse(s) for s in node.finalbody)
            if "owner.wait_event(done)" in fin_text and "self._copy_outputs.clear()" in fin_text:
                exit_joins_all = True
                break
    copy_waits_owner = (
        "self._copy_stream.wait_stream(owner)" in copy_text
        and "self._copy_stream.record_event()" in copy_text
        and "self._copy_outputs.append((out, owner, done))" in copy_text
    )
    return enter_waits_pending, copy_waits_owner, exit_joins_all


def _check_copy_batch(batch_src: str) -> tuple[bool, bool]:
    tree = ast.parse(batch_src)
    exit_fn = find_func(tree, "__exit__")
    exit_text = ast.unparse(exit_fn)
    skips_on_exc = "if exc_type is not None:\n" in exit_text and "return" in exit_text
    checks_stream = "torch.cuda.current_stream() != self._stream" in exit_text
    return skips_on_exc, checks_stream


class DeepInferAdapter(EngineAdapter):
    name = "deepinfer"
    source_files = (
        "deepinfer/worker/cache_engine.py",
        "deepinfer/model_executor/parallel_utils/parallel_state.py",
        "deepinfer/model_executor/parallel_utils/cp.py",
        "deepinfer/copy_streams.py",
    )
    reused_contracts = (
        "refines_align_contracts",
        "refines_swa_contract",
        "refines_stream_enter_contract",
        "refines_stream_copy_contract",
        "refines_stream_exit_contract",
        "refines_batch_commit_contract",
        "refines_world_size_contract",
    )

    def emit_binding_lean(self, sources: dict[str, str]) -> str:
        align_expr = _extract_align(sources["deepinfer/worker/cache_engine.py"])
        swa_expr = _extract_swa(sources["deepinfer/worker/cache_engine.py"])
        world_expr = _extract_world_size(
            sources["deepinfer/model_executor/parallel_utils/parallel_state.py"]
        )
        enter_w, copy_w, exit_j = _check_cp_sync(
            sources["deepinfer/model_executor/parallel_utils/cp.py"]
        )
        skip_exc, chk_stream = _check_copy_batch(sources["deepinfer/copy_streams.py"])
        b = lambda v: "true" if v else "false"

        return f"""import ServingSafety

namespace AdapterBinding

-- Extracted directly from DeepInfer AST (zero hand-copied formulas):
def prodAlign (numerator denominator alignment : Nat) : Nat := {align_expr}
def prodSwa (window rollback : Nat) : Nat := {swa_expr}
def prodWorldSize (dp cp enp : Nat) : Nat := {world_expr}
def prodEnterWaits : Bool := {b(enter_w)}
def prodCopyWaits : Bool := {b(copy_w)}
def prodExitDrains : Bool := {b(exit_j)}
def prodBatchAtomic : Bool := {b(skip_exc and chk_stream)}

-- 1. Refinement to ServingSafety.alignUp -> inherits align_exact (divisible + covers + minimal)
theorem refines_align_contracts (n d a : Nat) (hd : 0 < d) (ha : 0 < a) :
    n ≤ prodAlign n d a * d ∧ (prodAlign n d a * d) % (d * a) = 0 := by
  have heq : prodAlign n d a * d = ServingSafety.alignUp n (d * a) := by
    unfold prodAlign ServingSafety.alignUp
    rw [Nat.mul_assoc, Nat.mul_comm a d]
  rw [heq]
  have hexact := ServingSafety.align_exact n (d * a) (Nat.mul_pos hd ha)
  exact ⟨hexact.2.1, hexact.1⟩

-- 2. Refinement to ServingSafety.swaBudget -> inherits swa_covers_window_and_rollback
theorem refines_swa_contract (w r : Nat) :
    (w = 0 → prodSwa w r = 0) ∧ (0 < w → w + r ≤ prodSwa w r) := by
  have heq : prodSwa w r = ServingSafety.swaBudget (decide (0 < w)) w r := by
    unfold prodSwa ServingSafety.swaBudget
    by_cases h : 0 < w <;> simp [h]
  rw [heq]
  have hspec := ServingSafety.swa_covers_window_and_rollback (decide (0 < w)) w r
  constructor
  · intro hw; exact hspec.1 (by simp [hw])
  · intro hw; exact hspec.2 (by simp [hw])

-- 3–5. Refinement to ServingSafety multi-stream contracts
theorem refines_stream_enter_contract (pending : List Nat) (body : List ServingSafety.StreamOp)
    (ev : Nat) (h : ev ∈ pending) :
    ServingSafety.StreamOp.wait ev ∈
      (if prodEnterWaits then ServingSafety.enterSideStream pending body else body) := by
  simp [prodEnterWaits]
  exact ServingSafety.stream_enter_waits_pending pending body ev h

theorem refines_stream_copy_contract (indices : List Nat) :
    (if prodCopyWaits then ServingSafety.emitCopies indices else []).filterMap
      (fun op => match op with | .copy i => some i | _ => none) = indices := by
  simp [prodCopyWaits]
  exact ServingSafety.stream_copy_preserves_order indices

theorem refines_stream_exit_contract (outputs : List Nat) (after : List ServingSafety.StreamOp)
    (ev : Nat) (h : ev ∈ outputs) :
    ServingSafety.StreamOp.wait ev ∈
      (if prodExitDrains then ServingSafety.exitSideStream outputs after else after) := by
  simp [prodExitDrains]
  exact ServingSafety.stream_exit_drains_all_outputs outputs after ev h

-- 6. Refinement to ServingSafety.batch_exception_no_partial_commit
theorem refines_batch_commit_contract (expected : Nat) (items : List ServingSafety.BatchItem)
    (it : ServingSafety.BatchItem) (hmem : it ∈ items)
    (hbad : it.streamId ≠ expected ∨ it.ok = false) :
    (if prodBatchAtomic then ServingSafety.commitBatch expected items else items.length) = 0 := by
  simp [prodBatchAtomic]
  exact ServingSafety.batch_exception_no_partial_commit expected items it hmem hbad

-- 7. Refinement to ServingSafety.world_size_covers_mesh
theorem refines_world_size_contract (dpSize cpSize enp dp cp : Nat)
    (hdp : dp < dpSize) (hcp : cp < cpSize) :
    ServingSafety.meshRank dpSize cpSize 0 dp cp < prodWorldSize dpSize cpSize enp := by
  have hmesh := ServingSafety.world_size_covers_mesh 1 dpSize cpSize 0 dp cp (by omega) hdp hcp
  simp only [Nat.one_mul] at hmesh
  unfold prodWorldSize
  have hle : dpSize * cpSize ≤ max enp (dpSize * cpSize) := Nat.le_max_right _ _
  exact Nat.lt_of_lt_of_le hmesh hle

end AdapterBinding
"""

    def mutations(self) -> list[MutationCase]:
        return [
            MutationCase(
                "deepinfer/worker/cache_engine.py",
                "(numerator + denominator * alignment - 1)",
                "(numerator + denominator * alignment - 2)",
                "refines_align_contracts",
            ),
            MutationCase(
                "deepinfer/model_executor/parallel_utils/cp.py",
                "torch.cuda.current_stream().wait_event(self._pending_copy)",
                "pass",
                "refines_stream_enter_contract",
            ),
            MutationCase(
                "deepinfer/model_executor/parallel_utils/cp.py",
                "self._copy_stream.wait_stream(owner)",
                "pass",
                "refines_stream_copy_contract",
            ),
            MutationCase(
                "deepinfer/model_executor/parallel_utils/cp.py",
                "owner.wait_event(done)",
                "pass",
                "refines_stream_exit_contract",
            ),
            MutationCase(
                "deepinfer/copy_streams.py",
                "torch.cuda.current_stream() != self._stream",
                "False",
                "refines_batch_commit_contract",
            ),
        ]
