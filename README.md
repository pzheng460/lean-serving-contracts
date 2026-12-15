# lean-serving-contracts (V4)

**Proof-Carrying Optimization Framework for LLM Serving — composable `VerifiedTransform` pipeline + 5 flagship equivalence & safety theorems (general multi-writer HB determinism, `AllReduce ≡ AllGather ∘ ReduceScatter`, unified stateful speculative rollback) + 5 formal counterexample proofs, zero Mathlib, ~1.67s verification.**

[![Verify Lean 4 Serving Contracts](https://github.com/pzheng460/lean-serving-contracts/actions/workflows/verify.yml/badge.svg)](https://github.com/pzheng460/lean-serving-contracts/actions/workflows/verify.yml)

Modern LLM serving engines (vLLM, SGLang, DeepInfer, and production NPU/GPU runtimes) are increasingly optimized by autonomous coding agents (Recursive Self-Improvement, RSI). V3 evolves this repository from a static safety-predicate checklist into a **Proof-Carrying Optimization foundation** in pure, zero-dependency Lean 4 (`v4.36.0`, zero Mathlib):

- **Composable Verified Transformations**: `Legal(T) ⇒ ∀ x ∈ D, ⟦T(P)⟧(x) = ⟦P⟧(x)`, closed under sequential optimization passes.
- **5 Flagship Deep Theorems** in [`formal/ServingSafety.lean`](formal/ServingSafety.lean) covering Memory Safety & Reclaimability, Cache Reuse & Scheduler Termination, Multi-Stream HB Determinism & Generation-Scoped P/D Ownership, Two-Sided Distributed Sharding & Top-K Weighted MoE Equivalence, and Normalized Speculative Decoding & Causal KV Rollback Equivalence.
- **Formal Counterexample Proofs** in [`formal/Counterexamples.lean`](formal/Counterexamples.lean): instead of only checking whether a proof script breaks on mutation, Lean 4 formally proves `¬Contract(F_mutated)` for concrete broken variants.

> **Accompanying Short Paper & Slides:**
> - English (Markdown): [paper/paper.md](paper/paper.md)
> - 中文版 (Markdown): [paper/paper.zh.md](paper/paper.zh.md)
> - LaTeX (arXiv / workshop ready): [paper/paper.tex](paper/paper.tex)
> - Interactive HTML Slides: [slides/rsi-infra-ppt.html](slides/rsi-infra-ppt.html)

---

## Quick Start

Requires [elan / Lean 4](https://github.com/leanprover/elan) (toolchain pinned in [`formal/lean-toolchain`](formal/lean-toolchain): `leanprover/lean4:v4.36.0`) and Python 3.10+.

```bash
# 1. Verify all 6 V3 theorems + 5 formal counterexample proofs (zero sorryAx / custom axioms)
python3 formal/check_contracts.py

# 2. Also run all 6 in-memory negative-control mutation checks
python3 formal/check_contracts.py --mutation-check
```

Observed local output (Apple Silicon, Lean 4.36.0):

```text
PASS: 7/7 V4 flagship theorems verified (zero sorryAx, standard axioms only) in 1.67s
PASS: 5/5 formal counterexamples Prove(¬Contract(F_mutated)) verified in 0.26s
PASS: 6/6 negative-control mutations caught in 9.26s
```

---

## The V4 Proof-Carrying Optimization Core (`formal/ServingSafety.lean`)

| # | Theorem | Mathematical Property Proved |
| :-: | :--- | :--- |
| 0 | `verified_transformation_sound` | Any finite pipeline of verified optimization passes `T₁, …, Tₙ` preserves exact semantics `⟦(Tₙ ∘ … ∘ T₁)(P)⟧(x) = ⟦P⟧(x)` |
| 1 | `memory_safety_and_reclaimability` | Address bijection/injectivity + multi-step KV lifecycle **Safety AND Reclaimability (no idle-page leak)** + **necessary & sufficient** SWA ring bound `SWARollbackSafe cap W R ↔ W + R ≤ cap` |
| 2 | `cache_reuse_equivalence` | Protocol-derived `ValidCacheHit` (from `insert`/`invalidateModel` store invariant, no assumed `hvalid`) ⇒ `cached ≡ recompute` + multi-step scheduler **strict progress & termination** (`∃ k, activeRemaining = 0`) |
| 3 | `concurrent_execution_equivalence` | **General multi-writer** HB DAG (`(PO ∪ SW)+` scoped to `events`): under `Conflict(e1,e2) ⇒ HB e1 e2 ∨ HB e2 e1`, ANY two valid duplicate-free interleavings produce identical final memory across all buffers + generation-scoped P/D ownership |
| 4 | `distributed_execution_equivalence` | Full **two-sided** 3D mesh & CP/DCP bijections (`g∘f = id ∧ f∘g = id`) + PP exact partition + **Collective rewrite** `allGather (reduceScatter X) = allReduce X` + Top-K weighted MoE EP `distMoE = refMoE` |
| 5 | `speculative_decoding_equivalence` | Normalized rejection sampling (`natSum p = natSum q`, `Z = ∑(p-q)+ = ∑(q-p)+`, `P_out = p`) + **Unified Stateful Rollback** `rollbackCheckpoint s (advanceWithCheckpoints M s D) m = advanceState M s (D.take m)` (covering Attention KV, SWA Ring, GDN/Mamba & Compressor states) |
| 6 | `composed_serving_pipeline_sound` | Concrete `ServingIR` pipeline instantiating `collectiveRewritePass` and `moeEPRewritePass` as `VerifiedTransform`s and composing them via `verified_transformation_sound` |

### Formal Counterexample Proofs (`formal/Counterexamples.lean`)

| # | Counterexample Theorem | Formally Proved Falsity `¬Contract(F_mutated)` |
| :-: | :--- | :--- |
| 1 | `counterexample_kv_leak_without_transfer_recycle` | `alloc → startTransfer → release → brokenTransferComplete` reaches a leaked idle page (`¬ PageSafeAndReclaimable`) |
| 2 | `counterexample_swa_insufficient_ring` | `W = 4, R = 2, cap = 5 < W + R` violates `SWARollbackSafe 5 4 2` |
| 3 | `counterexample_scheduler_reschedule_finished` | Dropping `if r.finished` grants `> 0` tokens to a finished request |
| 4 | `counterexample_stream_race_non_deterministic` | Missing `Record ≺ Wait` yields two provably `ValidInterleaving` traces reading `42 ≠ 0` |
| 5 | `counterexample_moe_missing_expert` | Shifting expert buckets drops Expert 0 (`brokenDistMoE ≠ refMoE`) |

---

## Engine Adapters (DeepInfer / vLLM)

Adapters under `adapters/` reuse precompiled `ServingSafety.olean` with **zero engine-specific `.lean` proof files**:

```bash
python3 adapters/cli.py --list
python3 adapters/cli.py --engine deepinfer --repo /path/to/DeepInfer --mutate
python3 adapters/cli.py --engine vllm      --repo /path/to/vllm      --mutate
```

| Engine | Verbatim AST / Ordered Statement Extraction | Bindings | Negative-Control Mutations |
| :--- | :--- | :---: | :---: |
| **`deepinfer`** | Verbatim AST (`_align_to_multiple`, `get_inference_swa_block_size`, `create_process_groups`) + AST sequence numbers → `ServingSafety.HB` (`cp.py`) | 3 (`0.27s`) | 4/4 caught (`1.06s`, incl. `window_size + 0` & `record/copy` order inversion) |
| **`vllm`** | Verbatim AST (`round_up`) + ordered AST statement sequence (`BlockPool.touch` & `free_blocks` → `PageStep`) | 1 (`0.25s`) | 3/3 caught (`0.73s`, incl. `ref_cnt += 1` before `remove` order inversion) |

> **Honest Scope:** Arithmetic formulas are translated verbatim from Python AST into Lean `Nat` terms. Control-flow adapters extract ordered intra-method AST sequences rather than whole-program Python operational semantics; zero-gap equivalence on discrete scheduling paths is achieved by lowering Lean directly to freestanding C (`dispatch.inc`, `token_pages.c`).

---

## Repository Layout

```text
.
├── formal/
│   ├── lean-toolchain        # Pinned Lean 4.36.0
│   ├── ServingSafety.lean    # V3 Proof-Carrying Optimization core (1 unified + 5 flagship theorems)
│   ├── Counterexamples.lean  # 5 formal Lean proofs of ¬Contract(F_mutated)
│   └── check_contracts.py    # Core verification + counterexamples + 6 mutation checks
├── adapters/
│   ├── base.py               # Shared EngineAdapter base, AST→Lean helpers & runner
│   ├── cli.py                # Unified CLI: --engine deepinfer|vllm --repo <path> [--mutate]
│   ├── deepinfer.py          # DeepInfer verbatim AST & HB sequence adapter
│   └── vllm.py               # vLLM v1 verbatim AST & PageStep transition adapter
├── paper/
│   ├── paper.md              # Accompanying short paper (English)
│   ├── paper.zh.md           # 配套小论文（中文版）
│   └── paper.tex             # Accompanying short paper (LaTeX)
├── slides/
│   └── rsi-infra-ppt.html    # Interactive 19-slide HTML presentation
├── .github/workflows/
│   └── verify.yml            # CI: Lean 4.36.0 + counterexamples + mutation-check
├── LICENSE                   # MIT
└── README.md
```
