# lean-serving-contracts

**20 cross-framework Lean 4 safety contracts for autonomous LLM serving optimization — zero Mathlib, ~0.55s verification, ~5.1s mutation testing.**

[![Verify Lean 4 Serving Contracts](https://github.com/pzheng460/lean-serving-contracts/actions/workflows/verify.yml/badge.svg)](https://github.com/pzheng460/lean-serving-contracts/actions/workflows/verify.yml)

Modern LLM serving engines (vLLM, SGLang, DeepInfer, and production NPU/GPU runtimes) are increasingly optimized by autonomous coding agents (Recursive Self-Improvement, RSI). While agents can iterate on kernels, graphs, and schedulers rapidly, subtle bugs in KV paging, multi-stream synchronization, disaggregated Prefill/Decode (P/D) handoffs, parallel sharding, or speculative decoding cause silent corruption, memory leaks, or device hangs that unit tests routinely miss.

Full-engine formal verification is too slow and brittle for fast RSI loops. Instead, this repository codifies a **restrained (~20 theorem) universal safety boundary** in pure, zero-dependency Lean 4 (`v4.36.0`) that compiles in **~0.55 seconds** and is validated by **in-memory negative-control mutation testing** (~5.1 seconds for 10 mutations).

> **Accompanying Short Paper:**
> - English (Markdown): [paper/paper.md](paper/paper.md)
> - 中文版 (Markdown): [paper/paper.zh.md](paper/paper.zh.md)
> - LaTeX (arXiv / workshop ready): [paper/paper.tex](paper/paper.tex)

---

## Quick Start

Requires [elan / Lean 4](https://github.com/leanprover/elan) (toolchain pinned in [`formal/lean-toolchain`](formal/lean-toolchain): `leanprover/lean4:v4.36.0`) and Python 3.10+.

```bash
# 1. Verify all 20 universal theorems + axiom audit (forbids sorryAx / custom axioms)
python3 formal/check_contracts.py

# 2. Also run all 10 in-memory negative-control mutation checks
python3 formal/check_contracts.py --mutation-check
```

Observed local output (Apple Silicon, Lean 4.36.0):

```text
PASS: 20/20 universal theorems verified (zero sorryAx, standard axioms only) in 0.55s
PASS: 10/10 negative-control mutations caught in 5.14s
```

---

## The 20 Universal Safety Contracts

All 20 theorems live in [`formal/ServingSafety.lean`](formal/ServingSafety.lean) with zero external dependencies.

| Category | # | Theorem | Safety Invariant |
| :--- | :---: | :--- | :--- |
| **I. KV Paging, Alignment & Lifecycle** | 1 | `align_divisible` | Aligned KV size is divisible by block/alignment size `a` |
| | 2 | `align_covers` | Aligned allocation always covers requested `n` elements |
| | 3 | `align_minimal` | Aligned allocation is the smallest valid multiple (no waste) |
| | 4 | `paged_slot_roundtrip` | `(blockId, offset) ↔ slotId` paged addressing is bijective |
| | 5 | `swa_covers_window_and_rollback` | SWA/rollback budget is `0` when off, covers `window + rollback` when on |
| | 6 | `kv_lifecycle_safe` | Release requires `refCount = 0 ∧ ¬pinned ∧ receipt`; failed alloc rolls back atomically |
| **II. Multi-Stream Sync & P/D Handoff** | 7 | `cp_enter_waits_pending` | Entering a side stream waits on every pending producer event |
| | 8 | `cp_copy_preserves_order` | Side-stream async copy emission preserves FIFO submission order |
| | 9 | `cp_exit_drains_all_outputs` | Exiting a side stream drains all recorded output events (prevents hangs) |
| | 10 | `batch_exception_no_partial_commit` | Any error or stream mismatch in an async copy batch commits `0` items |
| | 11 | `stale_receipt_never_changes_state` | Late or mismatched-generation P/D receipts leave active state unchanged |
| | 12 | `missing_rank_holds_source` | Producer holds source KV pages if any consumer rank is unfinished |
| **III. Distributed Parallelism** | 13 | `world_size_covers_mesh` | Every `(pp, dp, tp)` tuple maps strictly inside `worldSize = pp·dp·tp` |
| | 14 | `cp_rank_bijective` | Interleaved CP/DCP `(owner, localOffset) ↔ globalPos` is bijective |
| | 15 | `pp_stage_contiguous` | Adjacent pipeline stages satisfy `stageEnd r = stageStart (r + 1)` |
| | 16 | `pp_stage_covers_all` | PP stages start at layer `0` and cover all `numLayers` with zero gaps |
| **IV. Speculative, TTFT & Isolation** | 17 | `spec_acceptance_bounded` | Speculative accepted mass never exceeds draft mass or target mass |
| | 18 | `spec_residual_conservation` | Lossless rejection sampling: `min(p, q) + max(0, p - q) = p` |
| | 19 | `pd_ttft_bound_and_first_clock_once` | P/D TTFT obeys critical-path bound; first-token clock latches once |
| | 20 | `contracts_import_unidirectional` | Layered import discipline prevents lower-tier contracts from depending on upper-tier engines |

---

## Cross-Framework Production Evidence

| Engine | Hardware / Stack | Scope Verified | Feedback Time | Negative-Control Mutations |
| :--- | :--- | :--- | :---: | :---: |
| **Standalone Suite** (this repo) | Pure Lean 4.36.0 | **20** universal contracts | **0.55s** (5.14s w/ mutations) | **10 / 10** caught |
| **Production NPU Engine** | Ascend NPU (Rust + Python + Lean C) | Pruned `235 → 115 → 29` universal contracts | ~6–15s | **14/14** source + **3/3** compiled + **15/15** plugin |
| **DeepInfer** | GPU (Python + CUDA/C++) | **12** source-linked contracts (KV, SWA, CPManager, Batch, parallel_state) | **~6s** | **5 / 5** caught |

### Real Historical Production Bugs Mapped (vLLM)

Rather than relying only on synthetic mutations, `formal/check_contracts.py --mutation-check` includes named reproductions of real high-severity bugs that escaped CI unit tests in `vllm-project/vllm`:

| vLLM PR | Production Failure Root Cause | Contract Violated |
| :--- | :--- | :--- |
| **#32255** (`8e32690869`) | Aborted async KV load freed blocks before transfer completion (KV corruption) | `kv_lifecycle_safe` |
| **#33377** (`fbb3cf6981`) | Async scheduling + abort + KV transfer double-free on late completion | `stale_receipt_never_changes_state` |
| **#34866** (`59965affbd`) & **#28430** (`e605e8e323`) | Missing stream/event sync overwriting shared buffers or racing overlap | `cp_enter_waits_pending` / `cp_exit_drains_all_outputs` |
| **#28951** (`c0c2dd1e0b`) | Partial CPU block alignment bug during KV offload load | `align_covers` / `align_divisible` |
| **#30887** (`b5545d9d5c`) | Sliding-window attention reading V blocks outside window boundary | `swa_covers_window_and_rollback` |
| **#23829** / **#29845** | Speculative `sample_recovered_tokens` race & padded acceptance error | `spec_residual_conservation` / `spec_acceptance_bounded` |

---

## Does Lean Actually Accelerate RSI?

**Yes — if and only if the suite is restrained (~20–25 universal invariants, <10s feedback).**

For an RSI Trial with hardware Verifier cycle $T_{\text{hw}} \approx 30\text{ min}$ ($1800\text{ s}$), local Lean check $T_{\text{lean}} \le 6\text{ s}$, safety-bug rate $p_{\text{bug}}$, and proof-maintenance overhead $c_{\text{proof}}$:

$$\Delta T_{\text{saved}} = p_{\text{bug}} \cdot T_{\text{hw}} - (T_{\text{lean}} + c_{\text{proof}})$$

- **Break-even point ($c_{\text{proof}} \approx 0$):** $p_{\text{bug}} > 6 / 1800 \approx \mathbf{0.33\%}$ — catching **just 1 catastrophic bug per 300 Trials** already pays for itself.
- **Why unrestrained Lean slows RSI down:** 200+ brittle framework-private theorems inflate $c_{\text{proof}}$ on benign refactors (which is why we pruned our production NPU engine suite from `235 → 115 → 29`).
- **Honest scope:** We have not run a randomized 400-Trial Lean-ON vs. Lean-OFF cluster A/B; the claim rests on the break-even model, measured 0.55–6s verification latency, and mutation catch rates. See Section 5 of [paper/paper.md](paper/paper.md) for details.

---

## Repository Layout

```text
.
├── formal/
│   ├── lean-toolchain        # Pinned Lean 4.36.0
│   ├── ServingSafety.lean    # All 20 zero-dependency universal proofs + axiom audit
│   └── check_contracts.py    # Verification & 10 in-memory mutation checks
├── paper/
│   ├── paper.md              # Accompanying short paper (English)
│   ├── paper.zh.md           # 配套小论文（中文版）
│   └── paper.tex             # Accompanying short paper (LaTeX)
├── .github/workflows/
│   └── verify.yml            # CI: Lean 4.36.0 + mutation-check on every push/PR
├── LICENSE                   # MIT
└── README.md
```

## Citation

If you use these contracts or the restrained formal-boundary methodology in your work, please cite:

```bibtex
@misc{zheng2026leanservingcontracts,
  title  = {Restrained Formal Safety Boundaries for Autonomous LLM Serving Optimization: 20 Cross-Framework Lean 4 Contracts},
  author = {Peter Zheng},
  year   = {2026},
  howpublished = {\url{https://github.com/pzheng460/lean-serving-contracts}}
}
```
