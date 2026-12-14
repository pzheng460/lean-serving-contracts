# lean-serving-contracts

**17 high-signal cross-framework Lean 4 safety contracts for autonomous LLM serving optimization — zero Mathlib, ~2.4s verification, 13/13 mutation checks, plus pluggable DeepInfer & vLLM adapters.**

[![Verify Lean 4 Serving Contracts](https://github.com/pzheng460/lean-serving-contracts/actions/workflows/verify.yml/badge.svg)](https://github.com/pzheng460/lean-serving-contracts/actions/workflows/verify.yml)

Modern LLM serving engines (vLLM, SGLang, DeepInfer, and production NPU/GPU runtimes) are increasingly optimized by autonomous coding agents (Recursive Self-Improvement, RSI). While agents can iterate on kernels, graphs, and schedulers rapidly, subtle bugs in KV paging, multi-stream synchronization, disaggregated Prefill/Decode (P/D) handoffs, parallel sharding, or speculative decoding cause silent corruption, memory leaks, or device hangs that unit tests routinely miss.

Full-engine formal verification is too slow and brittle for fast RSI loops. Instead, this repository codifies a **restrained (17-theorem) high-signal universal safety boundary** in pure, zero-dependency Lean 4 (`v4.36.0`) that compiles in **~2.4 seconds** and is validated by **in-memory negative-control mutation testing** (13/13 caught). Non-theorem static checks (import linting) and pure telemetry formulas are deliberately left to standard linters so every Lean theorem guards a concrete correctness or memory-safety failure mode.

> **Accompanying Short Paper & Slides:**
> - English (Markdown): [paper/paper.md](paper/paper.md)
> - 中文版 (Markdown): [paper/paper.zh.md](paper/paper.zh.md)
> - LaTeX (arXiv / workshop ready): [paper/paper.tex](paper/paper.tex)
> - Interactive HTML Slides: [slides/rsi-infra-ppt.html](slides/rsi-infra-ppt.html)

---

## Quick Start

Requires [elan / Lean 4](https://github.com/leanprover/elan) (toolchain pinned in [`formal/lean-toolchain`](formal/lean-toolchain): `leanprover/lean4:v4.36.0`) and Python 3.10+.

```bash
# 1. Verify all 17 universal theorems + axiom audit (forbids sorryAx / custom axioms)
python3 formal/check_contracts.py

# 2. Also run all 13 in-memory negative-control mutation checks
python3 formal/check_contracts.py --mutation-check
```

Observed local output (Apple Silicon, Lean 4.36.0):

```text
PASS: 17/17 universal theorems verified (zero sorryAx, standard axioms only) in 2.37s
PASS: 13/13 negative-control mutations caught in 9.64s
```

---

## The 17 High-Signal Universal Safety Contracts

All 17 theorems live in [`formal/ServingSafety.lean`](formal/ServingSafety.lean) with zero external dependencies.

| Category | # | Theorem | Safety Invariant |
| :--- | :---: | :--- | :--- |
| **I. KV Paging, Prefix Cache & Lifecycle** | 1 | `align_exact` | `alignUp n a` is divisible by `a`, covers `n`, and is minimal (zero wasted pages) |
| | 2 | `paged_slot_roundtrip` | `(blockId, offset) ↔ slotId` paged addressing is strictly bijective |
| | 3 | `swa_covers_window_and_rollback` | SWA/rollback budget is `0` when off, covers `window + rollback` when on |
| | 4 | `prefix_cache_contiguous_full` | Prefix cache hits only contiguous, fully populated blocks from block `0` (no gap or partial tail reuse) |
| | 5 | `kv_lifecycle_safe` | Release requires `refCount = 0 ∧ ¬pinned ∧ receipt`; failed alloc rolls back atomically |
| **II. Scheduling, Multi-Stream & P/D** | 6 | `chunked_prefill_progress_safe` | `computed + scheduled ≤ totalTokens`, finished requests schedule `0`, batch stays within `maxBatchedTokens` |
| | 7 | `stream_enter_waits_pending` | Entering a side stream waits on every pending producer event |
| | 8 | `stream_copy_preserves_order` | Side-stream async copy emission preserves FIFO submission order |
| | 9 | `stream_exit_drains_all_outputs` | Exiting a side stream drains all recorded output events (prevents hangs) |
| | 10 | `batch_exception_no_partial_commit` | Any error or stream mismatch in an async copy batch commits `0` items |
| | 11 | `stale_receipt_never_changes_state` | Late or mismatched-generation P/D receipts leave active state unchanged |
| | 12 | `missing_rank_holds_source` | Producer holds source KV pages if any consumer rank is unfinished |
| **III. Parallelism & MoE EP** | 13 | `world_size_covers_mesh` | Every `(pp, dp, tp)` tuple maps strictly inside `worldSize = pp·dp·tp` |
| | 14 | `cp_rank_bijective` | Interleaved CP/DCP `(owner, localOffset) ↔ globalPos` is bijective |
| | 15 | `pp_partition_exact` | PP stages are contiguous, start at layer `0`, and cover all `numLayers` with zero gaps |
| | 16 | `moe_ep_token_conservation` | MoE EP All-to-All dispatch respects per-expert `capacity` and conserves `dispatched + dropped = total` |
| **IV. Speculative Sampling** | 17 | `spec_lossless_sampling` | Lossless rejection sampling: `accepted ≤ min(p, q)` and `accepted + residual = p` |

---

## Empirical Validation & Historical Bug Replay (vLLM)

Rather than relying only on synthetic mutations, `formal/check_contracts.py --mutation-check` verifies all **17 universal contracts** and catches **13/13** in-memory negative-control mutations, including named reproductions of real high-severity bugs that escaped CI unit tests in `vllm-project/vllm`:

| vLLM PR | Production Failure Root Cause | Contract Violated |
| :--- | :--- | :--- |
| **#32255** (`8e32690869`) | Aborted async KV load freed blocks before transfer completion (KV corruption) | `kv_lifecycle_safe` |
| **#33377** (`fbb3cf6981`) | Async scheduling + abort + KV transfer double-free on late completion | `stale_receipt_never_changes_state` |
| **#34866** (`59965affbd`) & **#28430** (`e605e8e323`) | Missing stream/event sync overwriting shared buffers or racing overlap | `stream_enter_waits_pending` / `stream_exit_drains_all_outputs` |
| **#28951** (`c0c2dd1e0b`) | Partial CPU block alignment bug during KV offload load | `align_exact` |
| **#30887** (`b5545d9d5c`) | Sliding-window attention reading V blocks outside window boundary | `swa_covers_window_and_rollback` |
| **#23829** / **#29845** | Speculative `sample_recovered_tokens` race & padded acceptance error | `spec_lossless_sampling` |

---

## Does Lean Actually Accelerate RSI?

**Yes — if and only if the suite is restrained (~20–25 universal invariants, <10s feedback).**

For an RSI Trial with hardware Verifier cycle $T_{\text{hw}} \approx 30\text{ min}$ ($1800\text{ s}$), local Lean check $T_{\text{lean}} \le 6\text{ s}$, safety-bug rate $p_{\text{bug}}$, and proof-maintenance overhead $c_{\text{proof}}$:

$$\Delta T_{\text{saved}} = p_{\text{bug}} \cdot T_{\text{hw}} - (T_{\text{lean}} + c_{\text{proof}})$$

- **Break-even point ($c_{\text{proof}} \approx 0$):** $p_{\text{bug}} > 6 / 1800 \approx \mathbf{0.33\%}$ — catching **just 1 catastrophic bug per 300 Trials** already pays for itself.
- **Why unrestrained Lean slows RSI down:** 200+ brittle framework-private theorems inflate $c_{\text{proof}}$ on benign refactors, whereas capping the suite at 20 universal boundaries keeps proof maintenance near zero.
- **Honest scope:** We have not run a randomized 400-Trial Lean-ON vs. Lean-OFF cluster A/B; the claim rests on the break-even model, measured 0.55–5s verification latency, and historical vLLM bug replay. See Section 5 of [paper/paper.md](paper/paper.md) for details.

---

## Engine Adapters (DeepInfer / vLLM)

`formal/ServingSafety.lean` is the **single `.lean` proof library** in the entire repository. Each engine adapter under `adapters/` is a single Python AST extractor that emits a thin refinement binding directly importing and reusing `ServingSafety` theorems — **zero engine-specific `.lean` proof files**:

```bash
# List available engine adapters
python3 adapters/cli.py --list

# Verify DeepInfer production sources against ServingSafety.lean + 5 mutations
python3 adapters/cli.py --engine deepinfer --repo /path/to/DeepInfer --mutate

# Verify vLLM v1 production sources against ServingSafety.lean + 5 mutations
python3 adapters/cli.py --engine vllm --repo /path/to/vllm --mutate
```

| Engine | Target Production Files | `ServingSafety` Bindings | Negative-Control Mutations |
| :--- | :--- | :---: | :---: |
| **`deepinfer`** | `cache_engine.py`, `parallel_state.py`, `cp.py`, `copy_streams.py` | 7 (`0.27s`) | 5/5 caught (`1.39s`) |
| **`vllm`** | `math_utils.py`, `single_type_kv_cache_manager.py`, `block_pool.py` | 5 (`0.25s`) | 5/5 caught (`1.33s`) |

---

## Repository Layout

```text
.
├── formal/
│   ├── lean-toolchain        # Pinned Lean 4.36.0
│   ├── ServingSafety.lean    # The ONLY .lean proof library (17 high-signal universal contracts)
│   └── check_contracts.py    # Verification & 13 in-memory mutation checks
├── adapters/
│   ├── base.py               # Shared EngineAdapter base, AST→Lean helpers & runner
│   ├── cli.py                # Unified CLI: --engine deepinfer|vllm --repo <path> [--mutate]
│   ├── deepinfer.py          # Pure AST adapter binding DeepInfer -> ServingSafety.lean
│   └── vllm.py               # Pure AST adapter binding vLLM v1 -> ServingSafety.lean
├── paper/
│   ├── paper.md              # Accompanying short paper (English)
│   ├── paper.zh.md           # 配套小论文（中文版）
│   └── paper.tex             # Accompanying short paper (LaTeX)
├── slides/
│   └── rsi-infra-ppt.html    # Interactive 19-slide HTML presentation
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
