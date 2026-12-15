# lean-serving-contracts (V2)

**10 flagship cross-framework Lean 4 safety & equivalence contracts for autonomous LLM serving optimization — zero Mathlib, ~2.5s verification, 10/10 mutation checks, plus zero-duplication DeepInfer & vLLM AST adapters.**

[![Verify Lean 4 Serving Contracts](https://github.com/pzheng460/lean-serving-contracts/actions/workflows/verify.yml/badge.svg)](https://github.com/pzheng460/lean-serving-contracts/actions/workflows/verify.yml)

Modern LLM serving engines (vLLM, SGLang, DeepInfer, and production NPU/GPU runtimes) are increasingly optimized by autonomous coding agents (Recursive Self-Improvement, RSI). Rather than proving an entire engine—or accumulating dozens of tautological helper lemmas—this repository distills **10 deep, cross-framework theorems** in a single pure Lean 4 (`v4.36.0`, zero Mathlib) proof library: multi-step state-machine invariants, causal Happens-Before partial orders, prefix-cache & speculative-decoding equivalence, ring-buffer non-aliasing, and MoE token-identity preservation.

> **Accompanying Short Paper & Slides:**
> - English (Markdown): [paper/paper.md](paper/paper.md)
> - 中文版 (Markdown): [paper/paper.zh.md](paper/paper.zh.md)
> - LaTeX (arXiv / workshop ready): [paper/paper.tex](paper/paper.tex)
> - Interactive HTML Slides: [slides/rsi-infra-ppt.html](slides/rsi-infra-ppt.html)

---

## Quick Start

Requires [elan / Lean 4](https://github.com/leanprover/elan) (toolchain pinned in [`formal/lean-toolchain`](formal/lean-toolchain): `leanprover/lean4:v4.36.0`) and Python 3.10+.

```bash
# 1. Verify all 10 flagship theorems + axiom audit (forbids sorryAx / custom axioms)
python3 formal/check_contracts.py

# 2. Also run all 10 in-memory negative-control mutation checks
python3 formal/check_contracts.py --mutation-check
```

Observed local output (Apple Silicon, Lean 4.36.0):

```text
PASS: 10/10 V2 flagship theorems verified (zero sorryAx, standard axioms only) in 2.49s
PASS: 10/10 negative-control mutations caught in 11.18s
```

---

## The 10 Flagship Universal Contracts

All 10 theorems live in the **single `.lean` file** [`formal/ServingSafety.lean`](formal/ServingSafety.lean) with zero external dependencies.

| # | Theorem | Mathematical Property Proved |
| :-: | :--- | :--- |
| 1 | `kv_address_bijection` | `alignUp` divisibility + coverage + minimality, plus `pagedSlot` bijection & strict injectivity (no cross-block aliasing) |
| 2 | `kv_lifecycle_invariant` | Inductive multi-step state machine (`PageReachable s0 sn`) over `alloc/touch/pin/transfer/release/evict` — no UAF, double-free, or premature free during DMA |
| 3 | `prefix_cache_equivalence` | Semantic equivalence: reusing valid `cachedKV` and computing only `suffix` yields the **exact same KV sequence** as full recomputation |
| 4 | `swa_rollback_ring_safe` | For any rollback `r ∈ [0, R]` and ring capacity `cap ≥ W + R`, every post-rollback window position stays in `LiveKV(t)` and maps injectively (`p1 % cap ≠ p2 % cap`) |
| 5 | `scheduler_progress_invariant` | Multi-step chunked-prefill scheduler preserves `computed ≤ total`, respects `budget`, never advances finished requests, and conserves `remaining + scheduled` |
| 6 | `async_stream_happens_before` | Strict positional index order `Precedes` proving `Write(buf) ≺ Record(ev) ≺ Wait(ev) ≺ Read(buf)` (order inversions like `read` before `wait` are rejected) |
| 7 | `pd_handoff_state_machine` | Inductive multi-step P/D handoff (`PDReachable`): aborted requests never resurrect, stale receipts are ignored, and source KV releases only after **all** consumer ranks `0..N-1` finish |
| 8 | `distributed_sharding_bijection` | 3D `(pp, dp, tp) ↔ globalRank` bounded bijection + interleaved CP/DCP bijection + balanced PP contiguous full coverage |
| 9 | `moe_dispatch_combine_identity` | Token-identity preservation `moeCombine (moeDispatch X) = X` (catches dropped tokens, duplicated tokens, and identity swaps—not just count equality) |
| 10 | `speculative_decoding_equivalence` | Full discrete rejection-sampling distribution `P_out(x) = p(x)` (with normalization constant `Z`, `Z = 0`, `q_i = 0`) + rollback state equivalence `S_spec^commit = S_autoregressive` |

---

## Engine Adapters (DeepInfer / vLLM)

`formal/ServingSafety.lean` is the **only `.lean` proof library** in the repository. Adapters under `adapters/` reuse precompiled `ServingSafety.olean` with **zero engine-specific `.lean` proof files**:

```bash
python3 adapters/cli.py --list
python3 adapters/cli.py --engine deepinfer --repo /path/to/DeepInfer --mutate
python3 adapters/cli.py --engine vllm      --repo /path/to/vllm      --mutate
```

| Engine | Verbatim AST / Ordered Statement Extraction | Bindings | Negative-Control Mutations |
| :--- | :--- | :---: | :---: |
| **`deepinfer`** | Verbatim AST (`_align_to_multiple`, `get_inference_swa_block_size`, `create_process_groups`) + ordered `StreamOp` trace (`cp.py`) | 4 (`0.25s`) | 4/4 caught (`1.07s`, incl. `window_size + 0` & `record/copy` order inversion) |
| **`vllm`** | Verbatim AST (`round_up`) + ordered AST statement sequence (`BlockPool.touch` & `free_blocks` → `PageStep`) | 2 (`0.25s`) | 3/3 caught (`0.74s`, incl. `ref_cnt += 1` before `remove` order inversion) |

> **Honest Scope of Adapters:** Arithmetic expressions (`align`, `SWA`, `round_up`, `world_size`) are translated verbatim from Python AST into Lean `Nat` terms with no hardcoded outputs. Control-flow paths (`cp.py`, `block_pool.py`) extract ordered statement sequences within target methods rather than performing whole-program Python semantics verification; full zero-gap equivalence on discrete scheduling paths is achieved by compiling Lean directly to freestanding C (`dispatch.inc`, `token_pages.c`).

---

## Repository Layout

```text
.
├── formal/
│   ├── lean-toolchain        # Pinned Lean 4.36.0
│   ├── ServingSafety.lean    # The ONLY .lean proof library (10 V2 flagship theorems)
│   └── check_contracts.py    # Verification & 10 in-memory mutation checks
├── adapters/
│   ├── base.py               # Shared EngineAdapter base, AST→Lean helpers & runner
│   ├── cli.py                # Unified CLI: --engine deepinfer|vllm --repo <path> [--mutate]
│   ├── deepinfer.py          # DeepInfer verbatim AST & ordered-trace adapter
│   └── vllm.py               # vLLM v1 verbatim AST & ordered-transition adapter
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
