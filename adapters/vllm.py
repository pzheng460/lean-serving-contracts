"""Pure AST adapter binding `vllm-project/vllm` (v1 core) directly to `formal/ServingSafety.lean`.

Zero engine-specific Lean proof files: every theorem here is a 1-line refinement
or direct instantiation of universal contracts in `ServingSafety`.
"""

from __future__ import annotations

import ast

from adapters.base import EngineAdapter, MutationCase, ast_to_lean_nat, find_func


def _extract_round_up(math_src: str) -> str:
    fn = find_func(ast.parse(math_src), "round_up")
    ret = next(n.value for n in fn.body if isinstance(n, ast.Return) and n.value is not None)
    return ast_to_lean_nat(ret)


def _extract_swa_skipped_guard(mgr_src: str) -> bool:
    fn = find_func(ast.parse(mgr_src), "get_num_skipped_tokens", class_name="SlidingWindowManager")
    ret = next(n.value for n in fn.body if isinstance(n, ast.Return) and n.value is not None)
    if (
        isinstance(ret, ast.Call)
        and isinstance(ret.func, ast.Name)
        and ret.func.id == "max"
        and len(ret.args) == 2
        and isinstance(ret.args[0], ast.Constant)
        and ret.args[0].value == 0
    ):
        return ast.unparse(ret.args[1]) == "num_computed_tokens - self.sliding_window + 1"
    return False


def _check_block_pool_guards(pool_src: str) -> tuple[bool, bool, bool]:
    tree = ast.parse(pool_src)
    get_new = ast.unparse(find_func(tree, "get_new_blocks", class_name="BlockPool"))
    touch = ast.unparse(find_func(tree, "touch", class_name="BlockPool"))
    free = ast.unparse(find_func(tree, "free_blocks", class_name="BlockPool"))

    alloc_safe = (
        "if num_blocks > self.get_num_free_blocks():" in get_new
        and "raise ValueError(" in get_new
        and "assert block.ref_cnt == 0" in get_new
        and "block.ref_cnt += 1" in get_new
    )
    touch_safe = (
        "if block.ref_cnt == 0 and (not block.is_null):" in touch
        and "self.free_block_queue.remove(block)" in touch
        and "block.ref_cnt += 1" in touch
    )
    free_safe = (
        "block.ref_cnt -= 1" in free
        and "if block.ref_cnt == 0 and (not block.is_null)" in free
        and "self.free_block_queue.append_n(" in free
    )
    return alloc_safe, touch_safe, free_safe


class VLLMAdapter(EngineAdapter):
    name = "vllm"
    source_files = (
        "vllm/utils/math_utils.py",
        "vllm/v1/core/single_type_kv_cache_manager.py",
        "vllm/v1/core/block_pool.py",
    )
    reused_contracts = (
        "refines_align_contracts",
        "refines_swa_contract",
        "refines_kv_release_contract",
        "refines_kv_touch_contract",
        "refines_kv_alloc_contract",
    )

    def emit_binding_lean(self, sources: dict[str, str]) -> str:
        round_up_expr = _extract_round_up(sources["vllm/utils/math_utils.py"])
        swa_ok = _extract_swa_skipped_guard(
            sources["vllm/v1/core/single_type_kv_cache_manager.py"]
        )
        alloc_safe, touch_safe, free_safe = _check_block_pool_guards(
            sources["vllm/v1/core/block_pool.py"]
        )
        b = lambda v: "true" if v else "false"

        return f"""import ServingSafety

namespace AdapterBinding

-- Extracted directly from vLLM v1 AST (zero hand-copied formulas):
def prodRoundUp (x y : Nat) : Nat := {round_up_expr}
def prodSwaExact : Bool := {b(swa_ok)}
def prodAllocSafe : Bool := {b(alloc_safe)}
def prodTouchSafe : Bool := {b(touch_safe)}
def prodFreeSafe : Bool := {b(free_safe)}

-- 1. Exact definitional equality with ServingSafety.alignUp -> inherits align_exact
theorem refines_align_contracts (x y m : Nat) (hy : 0 < y) (hcov : x ≤ m) (hdiv : m % y = 0) :
    prodRoundUp x y % y = 0 ∧ x ≤ prodRoundUp x y ∧ prodRoundUp x y ≤ m := by
  have heq : prodRoundUp x y = ServingSafety.alignUp x y := rfl
  rw [heq]
  have hexact := ServingSafety.align_exact x y hy
  exact ⟨hexact.1, hexact.2.1, hexact.2.2 m hcov hdiv⟩

-- 2. Refinement to ServingSafety.swa_covers_window_and_rollback
theorem refines_swa_contract (window rollback : Nat) :
    window + rollback ≤ (if prodSwaExact then ServingSafety.swaBudget true window rollback else 0) := by
  simp [prodSwaExact]
  exact (ServingSafety.swa_covers_window_and_rollback true window rollback).2 rfl

-- 3–5. Refinement to ServingSafety.kv_lifecycle_safe (free / touch / alloc)
theorem refines_kv_release_contract (refCount : Nat) (isNull : Bool) :
    (if prodFreeSafe then ServingSafety.canReleasePage refCount isNull true else true) = true →
      refCount = 0 ∧ isNull = false := by
  simp [prodFreeSafe]
  intro h
  have hsafe := (ServingSafety.kv_lifecycle_safe refCount isNull true 0 []).1 h
  exact ⟨hsafe.1, hsafe.2.1⟩

theorem refines_kv_touch_contract (refCount : Nat) (isNull : Bool) :
    (if prodTouchSafe then ServingSafety.canReleasePage (refCount + 1) isNull true else true) = false := by
  simp [prodTouchSafe]
  cases h : ServingSafety.canReleasePage (refCount + 1) isNull true with
  | false => rfl
  | true =>
    have hzero := ((ServingSafety.kv_lifecycle_safe (refCount + 1) isNull true 0 []).1 h).1
    omega

theorem refines_kv_alloc_contract (acquired : Nat) (plan : List Bool) (hfail : false ∈ plan) :
    (if prodAllocSafe then ServingSafety.allocPages acquired plan else acquired + 1) = 0 := by
  simp [prodAllocSafe]
  exact (ServingSafety.kv_lifecycle_safe 0 false true acquired plan).2 hfail

end AdapterBinding
"""

    def mutations(self) -> list[MutationCase]:
        return [
            MutationCase(
                "vllm/utils/math_utils.py",
                "return ((x + y - 1) // y) * y",
                "return ((x + y - 2) // y) * y",
                "refines_align_contracts",
            ),
            MutationCase(
                "vllm/v1/core/single_type_kv_cache_manager.py",
                "return max(0, num_computed_tokens - self.sliding_window + 1)",
                "return max(0, num_computed_tokens - self.sliding_window)",
                "refines_swa_contract",
            ),
            MutationCase(
                "vllm/v1/core/block_pool.py",
                "if num_blocks > self.get_num_free_blocks():",
                "if False:",
                "refines_kv_alloc_contract",
            ),
            MutationCase(
                "vllm/v1/core/block_pool.py",
                "self.free_block_queue.remove(block)",
                "pass",
                "refines_kv_touch_contract",
            ),
            MutationCase(
                "vllm/v1/core/block_pool.py",
                "[block for block in blocks_list if block.ref_cnt == 0 and not block.is_null]",
                "[block for block in blocks_list]",
                "refines_kv_release_contract",
            ),
        ]
