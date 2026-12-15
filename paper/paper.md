# Proof-Carrying Optimization for Autonomous LLM Serving: 5 Flagship Cross-Framework Lean 4 Equivalence Theorems

**Peter Zheng**  
*December 2026*

---

## Abstract

Autonomous coding agents are increasingly used to perform Recursive Self-Improvement (RSI) on Large Language Model (LLM) serving engines—iteratively optimizing operators, graph capture, scheduling, and disaggregated Prefill/Decode (P/D) pipelines. While agents accelerate code generation, subtle regressions in KV-cache paging, multi-stream synchronization, asynchronous P/D handoffs, distributed parallelism sharding, or speculative decoding cause silent accuracy corruption, memory leaks, or device hangs that conventional unit tests frequently miss. Conversely, full-engine formal verification is too slow and tightly coupled to framework-private internals, bottlenecking RSI iteration velocity.

We advocate a **Proof-Carrying Optimization** methodology for autonomous LLM serving optimization: rather than proving an entire serving engine—or accumulating shallow safety predicates—we establish a composable transformation soundness principle (`verified_transformation_sound`: `Legal(T) ⇒ ⟦T(P)⟧ = ⟦P⟧`) together with **5 flagship cross-framework theorems** in pure, zero-dependency Lean 4 (`v4.36.0`, zero Mathlib): (1) Memory Safety, Reclaimability (no idle-page leak), and the necessary-and-sufficient SWA ring bound `SWARollbackSafe cap W R ↔ W + R ≤ cap`; (2) Protocol-derived Prefix-Cache Equivalence and multi-step Scheduler Termination; (3) Multi-stream Happens-Before DAG Interleaving Determinism and generation-scoped P/D Ownership; (4) Two-sided Distributed Sharding Bijection and Top-K Weighted MoE EP Computation Equivalence; and (5) Normalized Speculative Decoding Distribution and Causal KV Rollback Equivalence. Instead of relying solely on proof-script breakage for mutation testing, we pair our library with `formal/Counterexamples.lean`, which formally proves `¬Contract(F_mutated)` for 5 concrete broken variants. Our core suite verifies in **1.67 s** (7/7 theorems), proves **5/5** formal counterexamples in **0.26 s**, catches **6/6** core mutations, and binds directly to real `DeepInfer` (`0.27 s`, 4/4 mutations) and `vLLM v1` (`0.25 s`, 3/3 mutations) codebases with zero engine-specific `.lean` files.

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

## 3. The Proof-Carrying Optimization Core (Composable Transforms + 5 Flagship Theorems)

All proofs live in `formal/ServingSafety.lean` (zero Mathlib) paired with formal counterexample disproofs in `formal/Counterexamples.lean`:

0. **`verified_transformation_sound`**: Composable optimization pipeline soundness—any finite sequence of verified transforms `T₁, …, Tₙ` preserves observable semantics `⟦(Tₙ ∘ … ∘ T₁)(P)⟧(x) = ⟦P⟧(x)`.
1. **`memory_safety_and_reclaimability`**: `alignUp` exactness + `pagedSlot` bijection/injectivity; multi-step KV lifecycle preserving both **Safety** (no UAF/double-free/DMA-race) and **Reclaimability** (unpin/transferComplete/release all recycle idle pages, eliminating the transfer-then-release leak); plus the **necessary and sufficient** SWA ring bound `SWARollbackSafe cap W R ↔ W + R ≤ cap`.
2. **`cache_reuse_equivalence`**: Protocol-derived `ValidCacheHit` (inductively maintained across `insert` and `invalidateModel` with `(modelVer, loraId, quantFmt)` metadata—no assumed `hvalid`) implying `cached ≡ recompute`; plus multi-step chunked-prefill scheduler **strict progress and termination** (`∃ k, activeRemaining = 0`).
3. **`concurrent_execution_equivalence`**: **General multi-writer** Happens-Before DAG (`HB events = (ProgramOrder ∪ SyncWith)+` scoped to `events`) proving that under `Conflict(e1, e2) ⇒ HB e1 e2 ∨ HB e2 e1` (no unique-writer assumption!), ANY two valid duplicate-free interleavings produce identical final memory across all buffers; plus generation-scoped P/D ownership (`ready ⇒ ¬aborted ∧ kvValid`, `sourceReleased ⇒ AllConsumersDoneGen`).
4. **`distributed_execution_equivalence`**: Full **two-sided** 3D `(pp, dp, tp) ↔ globalRank` and interleaved CP/DCP bijections (`g(f(x)) = x ∧ f(g(r)) = r`), PP contiguous partition, **collective communication rewrite** `allGather (reduceScatter X) = allReduce X`, and Top-K weighted MoE EP computation equivalence `distMoE = refMoE`.
5. **`speculative_decoding_equivalence`**: Normalized rejection sampling (substantively using `natSum p = natSum q` to prove `Z = ∑(p - q)+ = ∑(q - p)+` and `P_out(i) = p_i`) plus **Unified Stateful Rollback** `rollbackCheckpoint s (advanceWithCheckpoints M s D) m = advanceState M s (D.take m)` covering Attention KV, SWA Ring, and non-truncatable GDN/Mamba/Compressor recurrent states.
6. **`composed_serving_pipeline_sound`**: Concrete `ServingIR` instantiating `collectiveRewritePass` and `moeEPRewritePass` as `VerifiedTransform`s and composing them end-to-end via `verified_transformation_sound`.

---

## 4. Empirical Evaluation

### 4.1 Core Theorem Verification, Formal Counterexample Disproofs & AST Adapters
Using Lean `v4.36.0` (Apple Silicon, zero Mathlib):
- **Core theorems + axiom audit (7/7):** **1.67 seconds** (zero `sorryAx`, standard kernel axioms only).
- **Formal counterexample proofs (`formal/Counterexamples.lean`, 5/5):** **0.26 seconds**—formally proving `¬Contract(F_mutated)` in Lean (including explicit `ValidInterleaving` proofs for both racing traces in the concurrency counterexample).
- **Core in-memory mutations (6/6):** **9.26 seconds**.
- **Zero-duplication AST adapters (reusing precompiled `ServingSafety.olean`):**
  - `adapters/deepinfer.py` against `deepseek-ai/DeepInfer`: **3/3** bindings in **0.27 s**, **4/4** mutations caught in **1.08 s**.
  - `adapters/vllm.py` against `vllm-project/vllm` (v1 core): **1/1** combined binding in **0.25 s**, **3/3** mutations caught in **0.80 s**.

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
