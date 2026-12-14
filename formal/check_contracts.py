#!/usr/bin/env python3
"""Verify all 17 high-signal universal LLM-serving safety theorems and run in-memory mutation checks."""

from __future__ import annotations

import argparse
import re
import shutil
import subprocess
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
FORMAL = ROOT / "formal"
CONTRACT_FILE = FORMAL / "ServingSafety.lean"
TOOLCHAIN_FILE = FORMAL / "lean-toolchain"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

EXPECTED_THEOREMS = [
    "align_exact",
    "paged_slot_roundtrip",
    "swa_covers_window_and_rollback",
    "prefix_cache_contiguous_full",
    "kv_lifecycle_safe",
    "chunked_prefill_progress_safe",
    "stream_enter_waits_pending",
    "stream_copy_preserves_order",
    "stream_exit_drains_all_outputs",
    "batch_exception_no_partial_commit",
    "stale_receipt_never_changes_state",
    "missing_rank_holds_source",
    "world_size_covers_mesh",
    "cp_rank_bijective",
    "pp_partition_exact",
    "moe_ep_token_conservation",
    "spec_lossless_sampling",
]

# Deliberate in-memory counterexamples (never written to the checkout),
# including named reproductions of real historical vLLM production bugs.
MUTATIONS = [
    (
        "vllm_28951_partial_block_align",
        "def alignUp (n a : Nat) : Nat :=\n  ((n + a - 1) / a) * a",
        "def alignUp (n a : Nat) : Nat :=\n  (n / a) * a",
        "align_exact",
    ),
    (
        "broken_paged_slot",
        "def pagedSlot (blockId blockSize offset : Nat) : Nat :=\n  blockId * blockSize + offset",
        "def pagedSlot (blockId blockSize offset : Nat) : Nat :=\n  blockId * blockSize",
        "paged_slot_roundtrip",
    ),
    (
        "vllm_30887_swa_window_boundary",
        "if enabled then window + rollback else 0",
        "if enabled then window else 0",
        "swa_covers_window_and_rollback",
    ),
    (
        "prefix_cache_reuse_partial_tail_block",
        "if b.matched && decide (b.numTokens = blockSize) then",
        "if b.matched then",
        "prefix_cache_contiguous_full",
    ),
    (
        "vllm_32255_premature_kv_free_without_receipt",
        "decide (refCount = 0) && !pinned && retirementReceipt",
        "decide (refCount = 0) && !pinned",
        "kv_lifecycle_safe",
    ),
    (
        "chunked_prefill_reschedule_finished_req",
        "if r.finished then 0 else min budget (r.totalTokens - r.computedTokens)",
        "min budget (r.totalTokens - r.computedTokens)",
        "chunked_prefill_progress_safe",
    ),
    (
        "vllm_34866_28430_missing_stream_event_sync",
        "pendingEvents.map StreamOp.wait ++ body",
        "body",
        "stream_enter_waits_pending",
    ),
    (
        "partial_batch_commit_on_error",
        "if items.all (fun it => decide (it.streamId = expectedStream) && it.ok) then\n    items.length\n  else\n    0",
        "items.length",
        "batch_exception_no_partial_commit",
    ),
    (
        "vllm_33377_stale_abort_receipt_double_free",
        "if receiptGen = s.generation then { s with ready := true } else s",
        "{ s with ready := true }",
        "stale_receipt_never_changes_state",
    ),
    (
        "release_source_with_missing_rank",
        "if rankDone.all id then .release else .hold",
        ".release",
        "missing_rank_holds_source",
    ),
    (
        "broken_pp_stage_boundary",
        "stageStart numLayers ppSize rank + base + (if rank < extra then 1 else 0)",
        "stageStart numLayers ppSize rank + base",
        "pp_partition_exact",
    ),
    (
        "moe_ep_silent_token_drop_overflow",
        "expertCounts.map (fun c => min c capacity)",
        "expertCounts",
        "moe_ep_token_conservation",
    ),
    (
        "vllm_23829_29845_spec_residual_drift",
        "def residualMass (p q : Nat) : Nat := p - q",
        "def residualMass (p q : Nat) : Nat := q - p",
        "spec_lossless_sampling",
    ),
]


def _resolve_lean(explicit: str | None) -> str:
    if explicit:
        return explicit
    for cand in (shutil.which("lean"), str(Path.home() / ".elan" / "bin" / "lean")):
        if cand and Path(cand).exists():
            return cand
    return "lean"


def run_lean(lean: str, path: Path) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [lean, "-DwarningAsError=true", str(path)],
        capture_output=True,
        text=True,
        encoding="utf-8",
    )


def verify_clean(lean: str) -> float:
    t0 = time.monotonic()
    res = run_lean(lean, CONTRACT_FILE)
    elapsed = time.monotonic() - t0
    if res.returncode != 0:
        raise SystemExit(f"Lean verification failed:\n{res.stdout}\n{res.stderr}")

    found: dict[str, set[str]] = {}
    for line in res.stdout.splitlines():
        m_none = re.fullmatch(
            r"'ServingSafety\.(\w+)' does not depend on any axioms", line.strip()
        )
        if m_none:
            found[m_none.group(1)] = set()
            continue
        m_some = re.fullmatch(
            r"'ServingSafety\.(\w+)' depends on axioms: \[([^\]]*)\]", line.strip()
        )
        if m_some:
            axioms = {a.strip() for a in m_some.group(2).split(",") if a.strip()}
            found[m_some.group(1)] = axioms

    missing = [t for t in EXPECTED_THEOREMS if t not in found]
    if missing:
        raise SystemExit(f"Missing axiom audit for theorems: {missing}")

    for name, axioms in found.items():
        illegal = axioms - ALLOWED_AXIOMS
        if illegal:
            raise SystemExit(
                f"Theorem ServingSafety.{name} depends on forbidden axioms: {illegal}"
            )
    return elapsed


def verify_mutations(lean: str) -> float:
    t0 = time.monotonic()
    original = CONTRACT_FILE.read_text(encoding="utf-8")
    with tempfile.TemporaryDirectory() as td:
        tmp_lean = Path(td) / "ServingSafety.lean"
        for label, old, new, target_theorem in MUTATIONS:
            if original.count(old) != 1:
                raise SystemExit(
                    f"Stale mutation '{label}': expected 1 occurrence of snippet"
                )
            tmp_lean.write_text(original.replace(old, new, 1), encoding="utf-8")
            res = run_lean(lean, tmp_lean)
            if res.returncode == 0:
                raise SystemExit(
                    f"Mutation '{label}' was NOT caught by ServingSafety.{target_theorem}!"
                )
            combined = res.stdout + "\n" + res.stderr
            if target_theorem not in combined and "sorryAx" not in combined:
                raise SystemExit(
                    f"Mutation '{label}' failed unexpectedly (did not reference {target_theorem}):\n{combined}"
                )
    return time.monotonic() - t0


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default=None, help="Path to Lean 4 compiler")
    parser.add_argument(
        "--mutation-check",
        action="store_true",
        help="Run in-memory negative-control mutation tests",
    )
    args = parser.parse_args()
    lean = _resolve_lean(args.lean)

    expected_ver = (
        TOOLCHAIN_FILE.read_text(encoding="utf-8")
        .strip()
        .removeprefix("leanprover/lean4:v")
    )
    ver_out = subprocess.check_output([lean, "--version"], text=True).strip()
    if f"version {expected_ver}," not in ver_out:
        print(f"Warning: expected Lean {expected_ver}, running {ver_out}")

    dt_clean = verify_clean(lean)
    print(
        f"PASS: {len(EXPECTED_THEOREMS)}/{len(EXPECTED_THEOREMS)} universal theorems verified "
        f"(zero sorryAx, standard axioms only) in {dt_clean:.2f}s"
    )
    if args.mutation_check:
        dt_mut = verify_mutations(lean)
        print(
            f"PASS: {len(MUTATIONS)}/{len(MUTATIONS)} negative-control mutations caught "
            f"in {dt_mut:.2f}s"
        )


if __name__ == "__main__":
    main()
