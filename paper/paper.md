# Restrained Formal Safety Boundaries for Autonomous LLM Serving Optimization: 20 Cross-Framework Lean 4 Contracts

**Peter Zheng**  
*December 2026*

---

## Abstract

Autonomous coding agents are increasingly used to perform Recursive Self-Improvement (RSI) on Large Language Model (LLM) serving engines—iteratively optimizing operators, graph capture, scheduling, and disaggregated Prefill/Decode (P/D) pipelines. While agents accelerate code generation, subtle regressions in KV-cache paging, multi-stream synchronization, asynchronous P/D handoffs, distributed parallelism sharding, or speculative decoding cause silent accuracy corruption, memory leaks, or device hangs that conventional unit tests frequently miss. Conversely, full-engine formal verification is too slow and tightly coupled to framework-private internals, bottlenecking RSI iteration velocity.

We advocate a **restrained formal-boundary methodology**: rather than proving an entire serving engine, we isolate **~20 cross-framework universal safety contracts** in pure, zero-dependency Lean 4 (`v4.36.0`) and couple them to production code via two complementary bridges—(1) compiling pure state machines to freestanding C for hot-path execution, and (2) AST source extraction with **in-memory negative-control mutation testing** for hardware and multi-stream paths. Across our standalone 20-theorem reference suite (verifying in **0.55 s** and catching **10/10** deliberate mutations in **5.14 s**) and two distinct production serving engines (**APIE** on Ascend NPU, pruned from 235 to 29 universal contracts, and **DeepInfer**, where 12 source-linked contracts catch 5/5 mutations in ~6 s), we demonstrate that formal verification can serve as a sub-10-second accelerator—not a drag—for autonomous systems optimization.

---

## 1. Motivation: Why Full Verification Hurts RSI, While ~20 Contracts Accelerate It

In an RSI loop (`Goal → Agent Trial → Independent Verifier → Hill Sampling`), every minute spent debugging a deadlocked NPU/GPU rank or a silent KV-cache page leak destroys throughput far more than the compute cost of the coding agent itself. Yet applying heavyweight formal methods naively to an actively evolving inference engine fails for three practical reasons:

1. **Verification latency kills iteration speed.** Heavy mathematical libraries (e.g., Mathlib) or hundreds of brittle framework-private theorems push CI turnaround from seconds to minutes, slowing down agent exploration.
2. **Spec-implementation drift ("two-skin syndrome").** Hand-copied formal models diverge from production Python/C++/Rust code within days of autonomous edits, producing "green" proofs over stale formulas.
3. **Agent reward hacking.** Left unchecked, coding agents can bypass failing proofs by inserting `sorry` (`sorryAx`) or declaring custom `axiom`s, or by weakening theorem statements.

Our key design principle is therefore **restraint**:
> *The goal of Lean 4 in RSI infrastructure is to **accelerate** safe optimization. Cap the contract suite at ~20–25 cross-framework invariants that guard catastrophic failures (hangs, memory corruption, leaks, silent sampling drift), keep verification under a few seconds, and leave volatile heuristics outside the proof boundary.*

---

## 2. Two-Legged Bridging Between Lean 4 and Production Engines

Production LLM serving engines contain two fundamentally different kinds of logic:

1. **Pure discrete state machines and arithmetic** (scheduler admission, KV page accounting, routing tie-breaking). Here we eliminate spec-implementation drift completely by writing the decision kernel in Lean 4 and compiling it to **zero-allocation freestanding C** (e.g., `dispatch.inc`, `token_pages.c`) linked directly into the Rust/Python runtime via pure C ABI. The production server never installs Lean; CI regenerates the C artifact byte-for-byte and checks SHA-256 digests at startup.
2. **Hardware, multi-stream, and framework-coupled paths** (Paged KV indexing, CUDA/ACL stream events, parallel rank sharding, rejection sampling). Rewriting these in Lean is impractical. Instead, CI **extracts definitions directly from production Python/C++/Rust ASTs**, audits every theorem with `#print axioms` (strictly forbidding `sorryAx` and custom axioms), and runs **in-memory negative-control mutation testing**: CI deliberately corrupts a production formula in memory (e.g., `<` → `<=`, dropping an alignment term or `wait_event`) and asserts that the corresponding Lean theorem **must fail**.

Finally, for concurrency and cross-process boundaries that static proofs cannot capture alone, CI replays real multi-request runtime traces (e.g., 32 concurrent requests across a live Rust frontend and P/D router) through the Lean kernel for end-to-end conformance.

---

## 3. The 20 Cross-Framework Universal Safety Contracts

By auditing and pruning a 235-theorem production suite (APIE) and independently porting the core contracts to a second, unrelated inference engine (DeepInfer), we identified **four universal failure classes** comprising **20 framework-agnostic theorems** (implemented in `formal/ServingSafety.lean` with zero external dependencies):

### 3.1 Part I: KV Paging, Alignment & Lifecycle (6 Theorems)
- **`align_divisible`, `align_covers`, `align_minimal`**: Upward alignment `((n + a - 1) / a) * a` produces a multiple of `a` that covers `n` with zero wasted blocks.
- **`paged_slot_roundtrip`**: Paged KV physical addressing `blockId * blockSize + offset` is strictly invertible for `offset < blockSize`, preventing cross-block memory corruption.
- **`swa_covers_window_and_rollback`**: Sliding-window attention (SWA) and speculative rollback budgets evaluate to `0` when disabled and always cover `window + rollback` when enabled.
- **`kv_lifecycle_safe`**: Physical KV page recycling requires `refCount = 0 ∧ ¬pinned ∧ retirementReceipt = true`; multi-page allocation failing at step `k` atomically rolls back all `k` acquired pages, guaranteeing zero orphan pages.

### 3.2 Part II: Multi-Stream Event Sync & Async P/D Handoff (6 Theorems)
- **`cp_enter_waits_pending`, `cp_copy_preserves_order`, `cp_exit_drains_all_outputs`**: Side-stream execution (e.g., Context-Parallel KV overlap or async offload) must wait on every pending producer event before reading, preserve FIFO copy order, and drain every recorded output event before the main stream resumes—preventing both stale reads and device hangs.
- **`batch_exception_no_partial_commit`**: If any item in an asynchronous copy batch fails or mismatches the expected stream, zero partial writes are committed.
- **`stale_receipt_never_changes_state`**: Late or mismatched-generation P/D completion receipts leave active request state untouched.
- **`missing_rank_holds_source`**: In distributed P/D KV transfer, if any consumer rank has not completed reading, the producer holds source KV pages.

### 3.3 Part III: Distributed Parallelism Partitioning (4 Theorems)
- **`world_size_covers_mesh`**: Every valid `(pp, dp, tp)` coordinate maps strictly inside `[0, pp·dp·tp)`.
- **`cp_rank_bijective`**: Interleaved Context-Parallel / Decode-Context-Parallel sharding `(owner, localOffset) ↔ globalPos` is a strict bijection.
- **`pp_stage_contiguous`, `pp_stage_covers_all`**: Balanced pipeline-parallel layer partitioning starts at layer `0`, satisfies `stageEnd r = stageStart (r + 1)`, and covers all `numLayers` with zero gaps or overlaps.

### 3.4 Part IV: Speculative Decoding, TTFT Bound & Architecture Isolation (4 Theorems)
- **`spec_acceptance_bounded`, `spec_residual_conservation`**: Accepted mass `min(p, q)` never exceeds draft or target mass, and `min(p, q) + max(0, p - q) = p` guarantees lossless equivalence to the target distribution under rejection sampling.
- **`pd_ttft_bound_and_first_clock_once`**: Disaggregated P/D TTFT obeys the critical-path upper bound `max(T_D_admit, T_P_wait + W·Δ + T_KV_transfer) + T_D_claim + T_decode + T_return` (exposing when D-side admission dominates P-side optimization), and the first-token clock latches at most once.
- **`contracts_import_unidirectional`**: If every direct module import respects architectural tier ordering, no lower-tier contract module can transitively depend on an upper-tier engine or worker module.

---

## 4. Empirical Evaluation

### 4.1 Standalone 20-Theorem Suite & Mutation Testing
Using Lean `v4.36.0` on a standard laptop (Apple Silicon) with zero external packages:
- **Clean verification + axiom audit (20/20 theorems):** **0.55 seconds** (zero `sorryAx`, only standard Lean kernel axioms `propext`, `Classical.choice`, `Quot.sound`).
- **In-memory negative-control mutation suite (10/10 deliberate bugs):** **5.14 seconds**, catching 100% of injected bugs across all four categories (dropped alignment rounding, truncated paged slot offset, omitted SWA rollback budget, releasing pages without retirement receipt, omitted side-stream `wait_event`, partial batch commit on error, stale P/D receipt mutating state, premature source release with missing rank, off-by-one PP stage boundary, inverted speculative residual).

### 4.2 Case Study A: Pruning APIE (Ascend NPU Serving Engine)
APIE originally accumulated **235** Lean 4 theorems, many proving framework-private helper properties or redundant restatements. In two structured pruning passes:
1. **Pass 1 (`235 → 115`, PR #251):** Removed 120 redundant and framework-private theorems while preserving all runtime C-codegen (`dispatch.inc`, `token_pages.c`) and digest checks.
2. **Pass 2 (`115 → 29`):** Retained only the **29** cross-framework universal safety theorems (15 in `ServingContracts.lean`, 4 in `FirstToken.lean`, 3 in `PrefillDispatch.lean`, 3 in `SchedulerKV.lean`, 2 in `CacheLease.lean`, 1 in `ExecutionPlan.lean`, 1 in `TokenPages.lean`), while keeping all runtime codegen definitions intact.
- **Result:** All 29 universal theorems pass Lean `v4.36.0` with zero `sorryAx`; in-memory mutation testing rejects **14/14** production source mutations, **3/3** compiled policy mutations, and **15/15** plugin boundary mutations; `pytest tests/test_formal_coverage.py` passes **24/24** tests in `< 1 s`.

### 4.3 Case Study B: Independent Integration into DeepInfer
To validate cross-framework portability, we integrated a minimal **12-theorem** subset (`DeepInferContracts.lean`) directly into DeepSeek's **DeepInfer** codebase via AST extraction (`check_deepinfer_formal.py`), binding real source formulas for KV alignment, SWA rollback, `CPManager` multi-stream Event sync, `copy_streams.Batch` atomicity, and `parallel_state` rank sharding.
- **Result:** **12/12** source-linked theorems verified and **5/5** negative-control source mutations caught in **~6 seconds** total, with zero modifications to DeepInfer's runtime dependencies.

---

## 5. Discussion: Knowledge Lean-ification

In autonomous RSI platforms (such as PIE-RSI's plain-text `Recipe KB`), empirical failure signatures and graph-capture safety rules are initially recorded as Markdown documents read by coding agents. However, natural-language rules consume precious model attention and can still be overlooked under long context.

A natural evolution of this work is **knowledge Lean-ification**: whenever a hard constraint in `knowledge/` (e.g., a graph-capture boundary, alignment requirement, or recurring multi-stream race) is repeatedly validated across optimization runs, promote it from Markdown prose into a machine-checked Lean 4 contract—subject to the **20–25 theorem restraint budget**. What a sub-second compiler can enforce deterministically should never rely on an agent's voluntary compliance with documentation.

---

## 6. Conclusion

Formal verification does not need to cover an entire LLM inference engine to transform autonomous optimization. A disciplined, zero-dependency suite of **~20 cross-framework Lean 4 safety contracts**, paired with AST extraction, strict axiom auditing, and in-memory mutation testing, delivers **sub-second proof checks** and **~5–6 second mutation gates** that transfer cleanly across distinct serving engines (APIE and DeepInfer) while keeping coding agents fast and safe.
