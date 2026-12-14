#!/usr/bin/env python3
"""Unified CLI to verify serving engines directly against `formal/ServingSafety.lean`.

Usage:
  python3 adapters/cli.py --list
  python3 adapters/cli.py --engine deepinfer --repo ../DeepInfer --mutate
  python3 adapters/cli.py --engine vllm      --repo ../vllm      --mutate
"""

from __future__ import annotations

import argparse
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from adapters.base import EngineAdapter, find_lean_binary
from adapters.deepinfer import DeepInferAdapter
from adapters.vllm import VLLMAdapter

REGISTRY: dict[str, type[EngineAdapter]] = {
    "deepinfer": DeepInferAdapter,
    "vllm": VLLMAdapter,
}


def main() -> int:
    ap = argparse.ArgumentParser(
        description="Verify an LLM serving engine against formal/ServingSafety.lean."
    )
    ap.add_argument(
        "--list",
        action="store_true",
        help="List available engine adapters and exit.",
    )
    ap.add_argument(
        "--engine",
        choices=sorted(REGISTRY.keys()),
        help="Target serving engine adapter.",
    )
    ap.add_argument(
        "--repo",
        type=Path,
        help="Path to the target engine repository root.",
    )
    ap.add_argument(
        "--mutate",
        action="store_true",
        help="Also run negative-control in-memory mutations.",
    )
    ap.add_argument(
        "--lean",
        default=None,
        help="Path to the Lean 4 binary (auto-detected if omitted).",
    )
    args = ap.parse_args()

    if args.list:
        for name, cls in sorted(REGISTRY.items()):
            print(
                f"{name:12s}  bindings={len(cls.reused_contracts):2d}  "
                f"files={len(cls.source_files)}  (reuses formal/ServingSafety.lean)"
            )
        return 0

    if not args.engine or not args.repo:
        ap.error("--engine and --repo are required unless --list is given.")

    lean_bin = find_lean_binary(args.lean)
    adapter = REGISTRY[args.engine]()
    repo_root = args.repo.resolve()

    dt, mut = adapter.verify(lean_bin, repo_root, mutate=args.mutate)
    print(
        f"[{adapter.name}] PASS: {len(adapter.reused_contracts)}/{len(adapter.reused_contracts)} "
        f"ServingSafety bindings verified on {repo_root} ({dt:.2f}s, zero sorryAx / custom axioms)"
    )
    if mut is not None:
        n_mut, dt_mut = mut
        print(
            f"[{adapter.name}] PASS: {n_mut}/{n_mut} negative-control mutations "
            f"caught ({dt_mut:.2f}s)"
        )
    return 0


if __name__ == "__main__":
    sys.exit(main())
