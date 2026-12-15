#!/usr/bin/env python3
"""Verify all 10 V2 flagship LLM-serving safety theorems and run in-memory mutation checks."""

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
    "kv_address_bijection",
    "kv_lifecycle_invariant",
    "prefix_cache_equivalence",
    "swa_rollback_ring_safe",
    "scheduler_progress_invariant",
    "async_stream_happens_before",
    "pd_handoff_state_machine",
    "distributed_sharding_bijection",
    "moe_dispatch_combine_identity",
    "speculative_decoding_equivalence",
]

# Deliberate in-memory counterexamples (never written to the checkout),
# covering every flagship theorem including order-inversion and token-swap bugs.
MUTATIONS = [
    (
        "vllm_28951_partial_block_align",
        "def alignUp (n a : Nat) : Nat :=\n  ((n + a - 1) / a) * a",
        "def alignUp (n a : Nat) : Nat :=\n  (n / a) * a",
        "kv_address_bijection",
    ),
    (
        "vllm_32255_premature_kv_free_during_dma",
        "(decide (s.refCount - 1 = 0) && !s.pinned && decide (s.inFlightTransfers = 0))",
        "(decide (s.refCount - 1 = 0) && !s.pinned)",
        "kv_lifecycle_invariant",
    ),
    (
        "prefix_cache_corrupted_concat",
        "cachedKV ++ evalPrefix stepFn cachedPref suffix",
        "evalPrefix stepFn cachedPref suffix",
        "prefix_cache_equivalence",
    ),
    (
        "vllm_30887_swa_ring_too_small",
        "t - cap ≤ pos ∧ pos < t",
        "t - (cap - 1) ≤ pos ∧ pos < t",
        "swa_rollback_ring_safe",
    ),
    (
        "scheduler_reschedule_finished_req",
        "if r.finished then 0 else min budget (r.total - r.computed)",
        "min budget (r.total - r.computed)",
        "scheduler_progress_invariant",
    ),
    (
        "vllm_34866_28430_wait_after_read_order_inversion",
        "pre ++ [.write buf, .record ev] ++ mid ++ [.wait ev, .read buf] ++ post",
        "pre ++ [.write buf, .record ev] ++ mid ++ [.read buf, .wait ev] ++ post",
        "async_stream_happens_before",
    ),
    (
        "vllm_33377_aborted_req_resurrected_by_receipt",
        "s.aborted = false → receiptGen = s.generation →",
        "receiptGen = s.generation →",
        "pd_handoff_state_machine",
    ),
    (
        "broken_pp_stage_boundary",
        "stageStart numLayers ppSize rank + (numLayers / ppSize) +\n    (if rank < numLayers % ppSize then 1 else 0)",
        "stageStart numLayers ppSize rank + (numLayers / ppSize)",
        "distributed_sharding_bijection",
    ),
    (
        "moe_dispatch_drops_expert_zero",
        "(List.range numExperts).map (fun e => xs.filter (fun t => decide (t.expert = e)))",
        "(List.range numExperts).map (fun e => xs.filter (fun t => decide (t.expert = e + 1)))",
        "moe_dispatch_combine_identity",
    ),
    (
        "vllm_23829_29845_spec_residual_drift",
        "min p_i q_i + if Z = 0 then 0 else (Z * (p_i - q_i)) / Z",
        "min p_i q_i + if Z = 0 then 0 else (Z * (q_i - p_i)) / Z",
        "speculative_decoding_equivalence",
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
        f"PASS: {len(EXPECTED_THEOREMS)}/{len(EXPECTED_THEOREMS)} V2 flagship theorems verified "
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
