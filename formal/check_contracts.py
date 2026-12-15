#!/usr/bin/env python3
"""Verify V3 Proof-Carrying Optimization theorems, formal counterexamples, and mutations."""

from __future__ import annotations

import argparse
import os
import re
import shutil
import subprocess
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
FORMAL = ROOT / "formal"
CONTRACT_FILE = FORMAL / "ServingSafety.lean"
COUNTEREXAMPLE_FILE = FORMAL / "Counterexamples.lean"
TOOLCHAIN_FILE = FORMAL / "lean-toolchain"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

EXPECTED_THEOREMS = [
    "verified_transformation_sound",
    "memory_safety_and_reclaimability",
    "cache_reuse_equivalence",
    "concurrent_execution_equivalence",
    "distributed_execution_equivalence",
    "speculative_decoding_equivalence",
    "composed_serving_pipeline_sound",
]

EXPECTED_COUNTEREXAMPLES = [
    "counterexample_kv_leak_without_transfer_recycle",
    "counterexample_swa_insufficient_ring",
    "counterexample_scheduler_reschedule_finished",
    "counterexample_stream_race_non_deterministic",
    "counterexample_moe_missing_expert",
]

MUTATIONS = [
    (
        "vllm_28951_partial_block_align",
        "def alignUp (n a : Nat) : Nat := ((n + a - 1) / a) * a",
        "def alignUp (n a : Nat) : Nat := (n / a) * a",
        "memory_safety_and_reclaimability",
    ),
    (
        "kv_leak_transfer_complete_no_recycle",
        "inFreeQueue := s.inFreeQueue || canRecyclePage s.refCount s.pinned (s.inFlightTransfers - 1)",
        "inFreeQueue := s.inFreeQueue",
        "memory_safety_and_reclaimability",
    ),
    (
        "scheduler_reschedule_finished_req",
        "if r.finished then 0 else min budget (r.total - r.computed)",
        "min budget (r.total - r.computed)",
        "cache_reuse_equivalence",
    ),
    (
        "pd_aborted_resurrected",
        "s.aborted = false → s.kvValid = true → receiptGen = s.generation →",
        "s.kvValid = true → receiptGen = s.generation →",
        "concurrent_execution_equivalence",
    ),
    (
        "moe_ep_drop_expert_zero",
        "routes.filter (fun ew => decide (ew.1 = e))",
        "routes.filter (fun ew => decide (ew.1 = e + 1))",
        "distributed_execution_equivalence",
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


def _audit_axioms(stdout: str, namespace: str, expected: list[str]) -> None:
    found: dict[str, set[str]] = {}
    for line in stdout.splitlines():
        m_none = re.fullmatch(
            rf"'{re.escape(namespace)}\.(\w+)' does not depend on any axioms", line.strip()
        )
        if m_none:
            found[m_none.group(1)] = set()
            continue
        m_some = re.fullmatch(
            rf"'{re.escape(namespace)}\.(\w+)' depends on axioms: \[([^\]]*)\]", line.strip()
        )
        if m_some:
            axioms = {a.strip() for a in m_some.group(2).split(",") if a.strip()}
            found[m_some.group(1)] = axioms

    missing = [t for t in expected if t not in found]
    if missing:
        raise SystemExit(f"Missing axiom audit in {namespace} for: {missing}")

    for name, axioms in found.items():
        illegal = axioms - ALLOWED_AXIOMS
        if illegal:
            raise SystemExit(
                f"Theorem {namespace}.{name} depends on forbidden axioms: {illegal}"
            )


def verify_clean_and_counterexamples(lean: str) -> tuple[float, float]:
    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td)
        (tmp / "ServingSafety.lean").write_text(
            CONTRACT_FILE.read_text(encoding="utf-8"), encoding="utf-8"
        )
        (tmp / "Counterexamples.lean").write_text(
            COUNTEREXAMPLE_FILE.read_text(encoding="utf-8"), encoding="utf-8"
        )

        t0 = time.monotonic()
        res_core = subprocess.run(
            [lean, "-DwarningAsError=true", "-o", str(tmp / "ServingSafety.olean"), "ServingSafety.lean"],
            cwd=tmp,
            capture_output=True,
            text=True,
            encoding="utf-8",
        )
        dt_core = time.monotonic() - t0
        if res_core.returncode != 0:
            raise SystemExit(f"ServingSafety.lean failed:\n{res_core.stdout}\n{res_core.stderr}")
        _audit_axioms(res_core.stdout, "ServingSafety", EXPECTED_THEOREMS)

        t1 = time.monotonic()
        res_ce = subprocess.run(
            [lean, "-DwarningAsError=true", "Counterexamples.lean"],
            cwd=tmp,
            env={**os.environ, "LEAN_PATH": str(tmp)},
            capture_output=True,
            text=True,
            encoding="utf-8",
        )
        dt_ce = time.monotonic() - t1
        if res_ce.returncode != 0:
            raise SystemExit(f"Counterexamples.lean failed:\n{res_ce.stdout}\n{res_ce.stderr}")
        _audit_axioms(res_ce.stdout, "Counterexamples", EXPECTED_COUNTEREXAMPLES)

    return dt_core, dt_ce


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
            res = subprocess.run(
                [lean, "-DwarningAsError=true", str(tmp_lean)],
                capture_output=True,
                text=True,
                encoding="utf-8",
            )
            if res.returncode == 0:
                raise SystemExit(
                    f"Mutation '{label}' was NOT caught by ServingSafety.{target_theorem}!"
                )
    return time.monotonic() - t0


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default=None, help="Path to Lean 4 compiler")
    parser.add_argument(
        "--mutation-check",
        action="store_true",
        help="Also run in-memory negative-control mutation tests",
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

    dt_core, dt_ce = verify_clean_and_counterexamples(lean)
    print(
        f"PASS: {len(EXPECTED_THEOREMS)}/{len(EXPECTED_THEOREMS)} V4 flagship theorems verified "
        f"(zero sorryAx, standard axioms only) in {dt_core:.2f}s"
    )
    print(
        f"PASS: {len(EXPECTED_COUNTEREXAMPLES)}/{len(EXPECTED_COUNTEREXAMPLES)} formal counterexamples "
        f"Prove(¬Contract(F_mutated)) verified in {dt_ce:.2f}s"
    )
    if args.mutation_check:
        dt_mut = verify_mutations(lean)
        print(
            f"PASS: {len(MUTATIONS)}/{len(MUTATIONS)} negative-control mutations caught "
            f"in {dt_mut:.2f}s"
        )


if __name__ == "__main__":
    main()
