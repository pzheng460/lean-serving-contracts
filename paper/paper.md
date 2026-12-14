# Restrained Formal Safety Boundaries for Autonomous LLM Serving Optimization: 17 Cross-Framework Lean 4 Contracts

**Peter Zheng**  
*December 2026*

---

## Abstract

Autonomous coding agents are increasingly used to perform Recursive Self-Improvement (RSI) on Large Language Model (LLM) serving engines—iteratively optimizing operators, graph capture, scheduling, and disaggregated Prefill/Decode (P/D) pipelines. While agents accelerate code generation, subtle regressions in KV-cache paging, multi-stream synchronization, asynchronous P/D handoffs, distributed parallelism sharding, or speculative decoding cause silent accuracy corruption, memory leaks, or device hangs that conventional unit tests frequently miss. Conversely, full-engine formal verification is too slow and tightly coupled to framework-private internals, bottlenecking RSI iteration velocity.

We advocate a **restrained formal-boundary methodology**: rather than proving an entire serving engine, we isolate **17 high-signal cross-framework universal safety contracts** in pure, zero-dependency Lean 4 (`v4.36.0`) and couple them to production code via two complementary bridges—(1) compiling pure state machines to freestanding C for hot-path execution, and (2) pluggable AST source-extraction adapters (`adapters/deepinfer.py`, `adapters/vllm.py`) that emit thin refinement bindings reusing the single shared `ServingSafety.lean` proof library (zero engine-specific `.lean` files), validated by **in-memory negative-control mutation testing**. Our 17-theorem reference suite verifies in **2.37 s**, catches **13/13** deliberate mutations, verifies real `DeepInfer` (`0.28 s`, 5/5 mutations) and `vLLM v1` (`0.26 s`, 5/5 mutations) production codebases, and directly covers **8 real historical production bugs** that escaped CI unit tests in `vllm-project/vllm`. Combined with a quantitative wall-clock break-even analysis, we demonstrate that restrained formal verification serves as a sub-10-second accelerator—not a drag—for autonomous systems optimization.

---

## 1. Motivation: Why Full Verification Hurts RSI, While ~17 Contracts Accelerate It

In an RSI loop (`Goal → Agent Trial → Independent Verifier → Hill Sampling`), every minute spent debugging a deadlocked NPU/GPU rank or a silent KV-cache page leak destroys throughput far more than the compute cost of the coding agent itself. Yet applying heavyweight formal methods naively to an actively evolving inference engine fails for three practical reasons:

1. **Verification latency kills iteration speed.** Heavy mathematical libraries (e.g., Mathlib) or hundreds of brittle framework-private theorems push CI turnaround from seconds to minutes, slowing down agent exploration.
2. **Spec-implementation drift ("two-skin syndrome").** Hand-copied formal models diverge from production Python/C++/Rust code within days of autonomous edits, producing "green" proofs over stale formulas.
3. **Agent reward hacking.** Left unchecked, coding agents can bypass failing proofs by inserting `sorry` (`sorryAx`) or declaring custom `axiom`s, or by weakening theorem statements.

Our key design principle is therefore **restraint**:
> *The goal of Lean 4 in RSI infrastructure is to **accelerate** safe optimization. Cap the contract suite at ~15–20 cross-framework invariants that guard concrete correctness and memory-safety failures (hangs, memory corruption, leaks, OOB routing, silent sampling drift), leave pure static linting and volatile performance heuristics outside the proof boundary, and keep verification under a few seconds.*

### 1.1 Why Lean 4? (Comparison with Unit Tests, Fuzzing, and TLA+/SMT)

A natural question is why Lean 4 is chosen over conventional testing, model checkers, or SMT solvers. In an autonomous RSI loop, Lean 4 uniquely combines four properties:

| Mechanism | Universal Coverage ($\forall$) | Direct Production Codegen | Sub-second Deterministic Gate | Anti-Cheating & LLM Fluency |
| :--- | :---: | :---: | :---: | :---: |
| **Unit Tests / Fuzzing** | Sampled only (misses corner shapes/ranks) | N/A | Fast, but noisy on concurrency | Agent can overfit tests |
| **TLA+ / Z3 (SMT)** | Bounded / SMT-decidable | No (manual rewrite → spec drift) | Solver timeouts / flakiness | High spec drift risk |
| **Lean 4 (zero Mathlib)** | **Full $\forall$ mathematical proof** | **Yes (freestanding pure C ABI)** | **~2.4 s full / ~0.27 s adapter** | **`#print axioms` + metaprogramming + high LLM fluency** |

Specifically, Lean 4 prevents five high-cost failure modes that unit tests routinely miss until 20–45 minute multi-rank hardware runs fail:
1. **Multi-stream deadlocks and stale reads** (missing `wait_event` or undrained output events causing watchdog hangs on 16+ ranks).
2. **KV-cache out-of-bounds, partial prefix-cache reuse, and slow orphan-page leaks** (off-by-one alignment, reusing partial tail blocks or skipping missing parent blocks, missing rollback on partial allocation failure, or premature page reuse without a retirement receipt).
3. **Chunked-prefill progress overruns and batch budget violations** (rescheduling finished requests or exceeding `max_num_batched_tokens`).
4. **Distributed parallelism & MoE EP sharding bugs** (pipeline layer gaps/overlaps, non-bijective CP/DCP rank mappings, or MoE All-to-All dispatch/combine token loss and expert capacity OOB).
5. **Silent speculative-decoding distribution drift and proof reward-hacking** (inverted rejection residuals that quietly degrade accuracy, or agents sneaking `sorry` / custom `axiom`s past CI—caught immediately by `#print axioms`).

---

## 2. Two-Legged Bridging Between Lean 4 and Production Engines

Production LLM serving engines contain two fundamentally different kinds of logic:

1. **Pure discrete state machines and arithmetic** (scheduler admission, KV page accounting, routing tie-breaking). Here we eliminate spec-implementation drift completely by writing the decision kernel in Lean 4 and compiling it to **zero-allocation freestanding C** (e.g., `dispatch.inc`, `token_pages.c`) linked directly into the Rust/Python runtime via pure C ABI. The production server never installs Lean; CI regenerates the C artifact byte-for-byte and checks SHA-256 digests at startup.
2. **Hardware, multi-stream, and framework-coupled paths** (Paged KV indexing, CUDA/ACL stream events, parallel rank sharding, rejection sampling). Rewriting these in Lean is impractical. Instead, CI **extracts definitions directly from production Python/C++/Rust ASTs**, audits every theorem with `#print axioms` (strictly forbidding `sorryAx` and custom axioms), and runs **in-memory negative-control mutation testing**: CI deliberately corrupts a production formula in memory (e.g., `<` → `<=`, dropping an alignment term or `wait_event`) and asserts that the corresponding Lean theorem **must fail**.

Finally, for concurrency and cross-process boundaries that static proofs cannot capture alone, CI replays real multi-request runtime traces (e.g., 32 concurrent requests across a live Rust frontend and P/D router) through the Lean kernel for end-to-end conformance.

---

## 3. The 17 High-Signal Universal Safety Contracts

Across modern LLM inference engines (vLLM, SGLang, DeepInfer, and production NPU/GPU runtimes), recurring catastrophic failures cluster into **four universal safety classes** comprising **17 framework-agnostic theorems** (implemented in the single shared proof library `formal/ServingSafety.lean` with zero external dependencies):

### 3.1 Part I: KV Paging, Prefix Cache & Lifecycle (5 Theorems)
- **`align_exact`**: Upward alignment `((n + a - 1) / a) * a` is simultaneously divisible by `a`, covers `n`, and is minimal (zero wasted blocks).
- **`paged_slot_roundtrip`**: Paged KV physical addressing `blockId * blockSize + offset` is strictly invertible for `offset < blockSize`, preventing cross-block memory corruption.
- **`swa_covers_window_and_rollback`**: Sliding-window attention (SWA) and speculative rollback budgets evaluate to `0` when disabled and always cover `window + rollback` when enabled.
- **`prefix_cache_contiguous_full`**: Prefix-cache reuse hits only contiguous, fully populated (`numTokens = blockSize`) blocks starting from block `0`—preventing gap skipping and partial tail-block corruption.
- **`kv_lifecycle_safe`**: Physical KV page recycling requires `refCount = 0 ∧ ¬pinned ∧ retirementReceipt = true`; multi-page allocation failing at step `k` atomically rolls back all `k` acquired pages, guaranteeing zero orphan pages.

### 3.2 Part II: Scheduling Progress, Multi-Stream Sync & Async P/D Handoff (7 Theorems)
- **`chunked_prefill_progress_safe`**: Per-request chunked-prefill scheduling satisfies `computed + scheduled ≤ totalTokens`, finished requests always schedule `0` tokens, and total batch scheduled tokens never exceed `maxBatchedTokens`.
- **`stream_enter_waits_pending`, `stream_copy_preserves_order`, `stream_exit_drains_all_outputs`**: Side-stream execution (e.g., Context-Parallel KV overlap or async offload) must wait on every pending producer event before reading, preserve FIFO copy order, and drain every recorded output event before the main stream resumes—preventing both stale reads and device hangs.
- **`batch_exception_no_partial_commit`**: If any item in an asynchronous copy batch fails or mismatches the expected stream, zero partial writes are committed.
- **`stale_receipt_never_changes_state`**: Late or mismatched-generation P/D completion receipts leave active request state untouched.
- **`missing_rank_holds_source`**: In distributed P/D KV transfer, if any consumer rank has not completed reading, the producer holds source KV pages.

### 3.3 Part III: Distributed Parallelism & MoE EP Conservation (4 Theorems)
- **`world_size_covers_mesh`**: Every valid `(pp, dp, tp)` coordinate maps strictly inside `[0, pp·dp·tp)`.
- **`cp_rank_bijective`**: Interleaved Context-Parallel / Decode-Context-Parallel sharding `(owner, localOffset) ↔ globalPos` is a strict bijection.
- **`pp_partition_exact`**: Balanced pipeline-parallel layer partitioning is contiguous (`stageEnd r = stageStart (r + 1)`), starts at layer `0`, and covers all `numLayers` with zero gaps or overlaps.
- **`moe_ep_token_conservation`**: MoE Expert-Parallel All-to-All dispatch bounds every expert by `capacity` and strictly conserves `dispatched + dropped = total routed tokens` (zero silent token loss or buffer OOB).

### 3.4 Part IV: Speculative Decoding Lossless Sampling (1 Theorem)
- **`spec_lossless_sampling`**: Accepted mass `min(p, q)` never exceeds draft or target mass, and `min(p, q) + max(0, p - q) = p` guarantees lossless equivalence to the target distribution under rejection sampling.

---

## 4. Empirical Evaluation

### 4.1 Standalone 17-Theorem Suite, Pure Engine Adapters & Mutation Testing
Using Lean `v4.36.0` on a standard laptop (Apple Silicon) with zero external packages:
- **Core suite + axiom audit (17/17 theorems):** **2.37 seconds** (zero `sorryAx`, only standard Lean kernel axioms `propext`, `Classical.choice`, `Quot.sound`).
- **Core in-memory negative-control mutations (13/13 deliberate bugs):** **9.64 seconds**, catching 100% of injected bugs across all four categories (dropped alignment rounding, truncated paged slot offset, omitted SWA rollback budget, partial tail-block prefix-cache reuse, releasing pages without retirement receipt, rescheduling finished requests in chunked prefill, omitted side-stream `wait_event`, partial batch commit on error, stale P/D receipt mutating state, premature source release with missing rank, off-by-one PP stage boundary, MoE EP capacity overflow, inverted speculative residual).
- **Zero-duplication engine adapters (reusing compiled `ServingSafety.olean`):**
  - `adapters/deepinfer.py` against `deepseek-ai/DeepInfer`: **7/7** refinement bindings verified in **0.28 s**, **5/5** production AST mutations caught in **1.50 s**.
  - `adapters/vllm.py` against `vllm-project/vllm` (v1 core): **5/5** refinement bindings verified in **0.26 s**, **5/5** production AST mutations caught in **1.35 s**.

### 4.2 Historical Production Bug Replay: 8 Real vLLM Incidents
To test whether our 17 universal contracts correspond to **real bugs that escaped conventional CI unit tests**—rather than synthetic toy mutations—we audited recent production bugfix commits in **vLLM** (`vllm-project/vllm`) and mapped eight high-severity incidents directly to our contracts:

| # | Real vLLM PR (Commit) | Production Failure Root Cause | Contract Violated |
| :-: | :--- | :--- | :--- |
| 1 | **#32255** (`8e32690869`) | Aborted async KV load freed blocks *before* transfer completion, corrupting KV data | `kv_lifecycle_safe` |
| 2 | **#33377** (`fbb3cf6981`) | Async scheduling + request abort + async KV transfer caused double-free on late completion | `stale_receipt_never_changes_state`, `kv_lifecycle_safe` |
| 3 | **#34866** (`59965affbd`) | `_dummy_run` omitted `prepare_inputs_event` sync, overwriting pinned CPU buffers mid-DMA | `stream_enter_waits_pending`, `stream_exit_drains_all_outputs` |
| 4 | **#28430** (`e605e8e323`) | Incorrect side-stream synchronization during Shared Expert overlap | `stream_enter_waits_pending`, `stream_exit_drains_all_outputs` |
| 5 | **#28951** (`c0c2dd1e0b`) | Partial CPU block boundary bug during KV offloading load | `align_exact` |
| 6 | **#30887** (`b5545d9d5c`) | Triton attention kernel read V blocks outside the sliding window boundary | `swa_covers_window_and_rollback` |
| 7 | **#23829** / **#29845** | Data race in speculative `sample_recovered_tokens` & padded acceptance rate bug | `spec_lossless_sampling` |
| 8 | **#33701** (`02080179a3`) | Pipeline-parallel broadcast deadlock under async scheduling | `pp_partition_exact` + async handoff contracts |

Six of these exact failure patterns are encoded as named reproducible counterexamples in `formal/check_contracts.py --mutation-check` and rejected by Lean 4 in seconds.

---

## 5. Does Lean Actually Accelerate RSI?

A natural reviewer question is whether adding formal verification speeds up or slows down an autonomous RSI loop. Our answer is **yes—if and only if the contract suite is restrained (~20–25 universal invariants, sub-10-second turnaround)**.

### 5.1 Wall-Clock Break-Even Model
Consider one RSI iteration (`Agent Trial → Gate → Hardware Verifier`). Let:
- $T_{\text{lean}}$ be the local Lean verification latency ($0.55\text{–}6\text{ s}$);
- $T_{\text{hw}}$ be the full hardware Verifier cycle (deployment, warmup, multi-wave NPU/GPU benchmark, and crash/hang triage; typically $20\text{–}45\text{ min}$, i.e., $1200\text{–}2700\text{ s}$);
- $p_{\text{bug}}$ be the probability that an autonomous edit violates a safety boundary (e.g., KV alignment off-by-one, missing side-stream `wait_event`, stale P/D receipt, or sharding mismatch);
- $c_{\text{proof}}$ be the amortized proof-maintenance overhead per benign Trial.

The expected wall-clock time saved per Trial is:

$$\Delta T_{\text{saved}} = p_{\text{bug}} \cdot T_{\text{hw}} - (T_{\text{lean}} + c_{\text{proof}})$$

With a restrained suite of ~20 universal contracts, benign kernel, graph, or heuristic optimizations rarely touch the safety invariants ($c_{\text{proof}} \approx 0$) and $T_{\text{lean}} \le 6\text{ s}$. Taking a conservative $T_{\text{hw}} = 1800\text{ s}$ (30 min):
- **Break-even threshold:** $p_{\text{bug}} > 6 / 1800 \approx \mathbf{0.33\%}$. Catching **just one** catastrophic safety bug every **300 Trials** already yields net wall-clock acceleration.
- **Practical regime:** At $p_{\text{bug}} = 5\%$ (1 in 20 Trials), expected savings are $\sim 84\text{ s/Trial}$—roughly **9–10 hours of cluster time** over a 400-Trial optimization campaign, before even counting multi-round human debugging of silent KV leaks or multi-rank hangs.

### 5.2 Secondary Gain: Diagnostic Precision for Coding Agents
When a multi-stream or KV-paging bug reaches NPU/GPU hardware, the agent receives opaque symptoms (e.g., watchdog timeouts, multi-rank `AICPU` faults, or silent accuracy drift), often triggering 2–5 wasted diagnostic turns. A Lean failure pinpoints the exact violated invariant in seconds on CPU, conserving both cluster time and the model's attention budget.

### 5.3 When Lean *Slows* RSI Down (and Honest Scope of Evidence)
When a formal suite grows unrestrained to 200+ framework-private theorems, $c_{\text{proof}}$ spikes because harmless refactors repeatedly break brittle internal lemmas—turning Lean into a net drag. Capping the suite at **20 universal safety contracts** directly avoids this failure mode.

We note transparently that we have **not** run a controlled 400-Trial randomized A/B campaign with Lean ON versus OFF (which would consume hundreds of accelerator-hours). Rather, our acceleration claim rests on (1) the analytical break-even bound ($p_{\text{bug}} > 0.33\%$), (2) measured sub-second/5-second verification latency, and (3) empirical replay of real historical production bugs from vLLM.

---

## 6. Discussion: Knowledge Stratification & Selective Lean-ification

In autonomous RSI platforms that maintain a plain-text `Recipe KB`, empirical lessons fall into two fundamentally different strata:
- **Soft performance heuristics** (e.g., optimal tile sizes, graph-capture thresholds, hardware-specific batching sweet spots) are statistical and hardware-dependent; encoding them in Lean as hard axioms would freeze stale assumptions and choke RSI exploration. They belong in the soft `Recipe KB`.
- **Hard correctness and safety invariants** (e.g., KV alignment, prefix-cache continuity, multi-stream event drainage, MoE EP token conservation) are hardware-independent logical laws.

A disciplined evolution is therefore **selective knowledge Lean-ification**: promote only repeatedly validated *correctness red lines* from Markdown prose into machine-checked Lean 4 contracts—subject to a strict **~15–20 theorem restraint budget**. What a sub-second compiler can enforce deterministically should never rely on an agent's voluntary compliance with documentation.

---

## 7. Conclusion

Formal verification does not need to cover an entire LLM inference engine—nor duplicate proofs per framework—to transform autonomous optimization. A single, zero-dependency library of **17 high-signal cross-framework Lean 4 safety contracts**, paired with thin AST refinement adapters (`~0.27 s` per engine), strict axiom auditing, and in-memory mutation testing, transfers cleanly across distinct serving engines (`DeepInfer`, `vLLM`) while keeping coding agents fast and safe.
