/-!
# ServingSafety: 20 Cross-Framework Universal Safety Contracts for LLM Serving

Zero-dependency Lean 4 formalization of the ~20 framework-agnostic safety
boundaries shared across modern LLM inference engines (vLLM, SGLang, DeepInfer,
and production NPU/GPU serving runtimes):

  I.   KV Paging, Alignment & Lifecycle (6 theorems)
  II.  Multi-Stream Event Sync & Async P/D Handoff (6 theorems)
  III. Distributed Parallelism Partitioning (4 theorems)
  IV.  Speculative Decoding, TTFT Bound & Architecture Isolation (4 theorems)

All proofs use pure Lean 4 (no Mathlib) so CI feedback stays under a few seconds,
enabling fast, safe Recursive Self-Improvement (RSI) by coding agents.
-/

namespace ServingSafety

/-! ## Part I · KV Paging, Alignment & Lifecycle (6 theorems) -/

/-- Round `n` up to the nearest multiple of `a` (for `a > 0`). -/
def alignUp (n a : Nat) : Nat :=
  ((n + a - 1) / a) * a

/-- 1. Aligned KV allocation size is always divisible by block/alignment size `a`. -/
theorem align_divisible (n a : Nat) (_ha : 0 < a) :
    alignUp n a % a = 0 := by
  unfold alignUp
  exact Nat.mul_mod_left ((n + a - 1) / a) a

/-- 2. Aligned KV allocation always covers the requested `n` elements/bytes. -/
theorem align_covers (n a : Nat) (ha : 0 < a) :
    n ≤ alignUp n a := by
  unfold alignUp
  have hmod := Nat.div_add_mod (n + a - 1) a
  have hlt := Nat.mod_lt (n + a - 1) ha
  have hmul : a * ((n + a - 1) / a) = ((n + a - 1) / a) * a := Nat.mul_comm _ _
  omega

/-- 3. `alignUp` is the minimal multiple of `a` covering `n` (zero wasted pages). -/
theorem align_minimal (n a m : Nat) (ha : 0 < a) (hcov : n ≤ m) (hdiv : m % a = 0) :
    alignUp n a ≤ m := by
  unfold alignUp
  have hm : m = a * (m / a) := by
    have := Nat.div_add_mod m a
    omega
  have hle : n + a - 1 < a * (m / a + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hdivle : (n + a - 1) / a ≤ m / a := by
    have := Nat.div_lt_of_lt_mul hle
    omega
  have hmul : ((n + a - 1) / a) * a ≤ (m / a) * a := Nat.mul_le_mul_right a hdivle
  rw [Nat.mul_comm] at hm
  omega

/-- Bijective paged KV physical slot addressing. -/
def pagedSlot (blockId blockSize offset : Nat) : Nat :=
  blockId * blockSize + offset

/-- 4. Paged KV `(blockId, offset) ↔ slotId` mapping is strictly invertible. -/
theorem paged_slot_roundtrip (blockId blockSize offset : Nat) (hoff : offset < blockSize) :
    pagedSlot blockId blockSize offset / blockSize = blockId ∧
    pagedSlot blockId blockSize offset % blockSize = offset := by
  unfold pagedSlot
  have hb : 0 < blockSize := Nat.lt_of_le_of_lt (Nat.zero_le _) hoff
  have hdiv : (blockId * blockSize + offset) / blockSize = blockId + offset / blockSize := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hb, Nat.add_comm]
  have hmod : (blockId * blockSize + offset) % blockSize = offset % blockSize := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left]
  rw [hdiv, hmod, Nat.div_eq_of_lt hoff, Nat.mod_eq_of_lt hoff, Nat.add_zero]
  exact ⟨rfl, rfl⟩

/-- Sliding-window / speculative rollback KV page budget. -/
def swaBudget (enabled : Bool) (window rollback : Nat) : Nat :=
  if enabled then window + rollback else 0

/-- 5. SWA/rollback budget is zero when disabled and covers `window + rollback` when enabled. -/
theorem swa_covers_window_and_rollback (enabled : Bool) (window rollback : Nat) :
    (enabled = false → swaBudget enabled window rollback = 0) ∧
    (enabled = true → window + rollback ≤ swaBudget enabled window rollback) := by
  cases enabled <;> simp [swaBudget]

/-- Physical KV page recycle predicate: requires zero refs, unpinned, and retirement receipt. -/
def canReleasePage (refCount : Nat) (pinned retirementReceipt : Bool) : Bool :=
  decide (refCount = 0) && !pinned && retirementReceipt

/-- Atomic multi-page allocation: if step `k` fails, roll back all `k` acquired pages. -/
def allocPages (acquired : Nat) : List Bool → Nat
  | [] => acquired
  | true :: rest => allocPages (acquired + 1) rest
  | false :: _ => 0

/-- 6. Page release requires zero refs + unpinned + receipt; failed alloc leaves zero orphan pages. -/
theorem kv_lifecycle_safe (refCount : Nat) (pinned receipt : Bool)
    (acquired : Nat) (plan : List Bool) :
    (canReleasePage refCount pinned receipt = true →
      refCount = 0 ∧ pinned = false ∧ receipt = true) ∧
    (false ∈ plan → allocPages acquired plan = 0) := by
  constructor
  · intro h
    unfold canReleasePage at h
    cases pinned <;> cases receipt <;> simp at h ⊢
    exact h
  · intro hmem
    induction plan generalizing acquired with
    | nil => cases hmem
    | cons ok rest ih =>
      cases ok with
      | false => rfl
      | true =>
        simp only [List.mem_cons] at hmem
        cases hmem with
        | inl h => cases h
        | inr h => exact ih (acquired + 1) h

/-! ## Part II · Multi-Stream Event Sync & Async P/D Handoff (6 theorems) -/

inductive StreamOp where
  | record (ev : Nat)
  | wait (ev : Nat)
  | copy (idx : Nat)
  deriving DecidableEq, Repr

/-- Entering a side stream must wait on every pending producer event before launching ops. -/
def enterSideStream (pendingEvents : List Nat) (body : List StreamOp) : List StreamOp :=
  pendingEvents.map StreamOp.wait ++ body

/-- 7. Every pending producer event is waited on before side-stream execution begins. -/
theorem stream_enter_waits_pending (pending : List Nat) (body : List StreamOp) (ev : Nat)
    (h : ev ∈ pending) :
    StreamOp.wait ev ∈ enterSideStream pending body := by
  unfold enterSideStream
  exact List.mem_append_left body (List.mem_map_of_mem h)

/-- Async copy sequence emitted in FIFO submission order. -/
def emitCopies (indices : List Nat) : List StreamOp :=
  indices.map StreamOp.copy

/-- 8. Side-stream async copy emission preserves exact FIFO submission order. -/
theorem stream_copy_preserves_order (indices : List Nat) :
    (emitCopies indices).filterMap (fun op => match op with | .copy i => some i | _ => none) =
      indices := by
  induction indices with
  | nil => rfl
  | cons x xs ih =>
    simp [emitCopies] at ih ⊢
    exact ih

/-- Exiting a side stream must drain (wait on) every output event produced by the side stream. -/
def exitSideStream (outputEvents : List Nat) (after : List StreamOp) : List StreamOp :=
  outputEvents.map StreamOp.wait ++ after

/-- 9. Exiting side stream drains every recorded output event before main stream resumes. -/
theorem stream_exit_drains_all_outputs (outputs : List Nat) (after : List StreamOp) (ev : Nat)
    (h : ev ∈ outputs) :
    StreamOp.wait ev ∈ exitSideStream outputs after := by
  unfold exitSideStream
  exact List.mem_append_left after (List.mem_map_of_mem h)

/-- Async copy batch commit: commits all staged items iff every item matches stream and succeeds. -/
structure BatchItem where
  streamId : Nat
  ok : Bool

def commitBatch (expectedStream : Nat) (items : List BatchItem) : Nat :=
  if items.all (fun it => decide (it.streamId = expectedStream) && it.ok) then
    items.length
  else
    0

/-- 10. Any error or stream mismatch in an async batch aborts with zero partial commits. -/
theorem batch_exception_no_partial_commit (expectedStream : Nat) (items : List BatchItem)
    (it : BatchItem) (hmem : it ∈ items) (hbad : it.streamId ≠ expectedStream ∨ it.ok = false) :
    commitBatch expectedStream items = 0 := by
  unfold commitBatch
  have hfalse : items.all (fun x => decide (x.streamId = expectedStream) && x.ok) = false := by
    rw [List.all_eq_false]
    refine ⟨it, hmem, ?_⟩
    cases hbad with
    | inl hneq => simp [hneq]
    | inr hok => simp [hok]
  simp [hfalse]

/-- Disaggregated P/D request handoff state keyed by monotonic generation ID. -/
structure HandoffState where
  generation : Nat
  ready : Bool
  deriving DecidableEq

def applyReceipt (s : HandoffState) (receiptGen : Nat) : HandoffState :=
  if receiptGen = s.generation then { s with ready := true } else s

/-- 11. A stale or mismatched-generation P/D receipt never mutates active request state. -/
theorem stale_receipt_never_changes_state (s : HandoffState) (receiptGen : Nat)
    (hstale : receiptGen ≠ s.generation) :
    applyReceipt s receiptGen = s := by
  unfold applyReceipt
  simp [hstale]

/-- Distributed P/D source release policy across consumer ranks. -/
inductive SourceAction where
  | hold
  | release
  deriving DecidableEq

def sourceReleaseAction (rankDone : List Bool) : SourceAction :=
  if rankDone.all id then .release else .hold

/-- 12. If any consumer rank has not finished reading KV, the producer must hold source pages. -/
theorem missing_rank_holds_source (rankDone : List Bool) (hmissing : false ∈ rankDone) :
    sourceReleaseAction rankDone = .hold := by
  unfold sourceReleaseAction
  have hfalse : rankDone.all id = false := by
    rw [List.all_eq_false]
    exact ⟨false, hmissing, by decide⟩
  simp [hfalse]

/-! ## Part III · Distributed Parallelism Partitioning (4 theorems) -/

/-- Linear global rank index from `(pp, dp, tp)` coordinates. -/
def meshRank (dpSize tpSize pp dp tp : Nat) : Nat :=
  (pp * dpSize + dp) * tpSize + tp

/-- 13. Every valid `(pp, dp, tp)` coordinate maps strictly inside `worldSize = pp * dp * tp`. -/
theorem world_size_covers_mesh (ppSize dpSize tpSize pp dp tp : Nat)
    (hpp : pp < ppSize) (hdp : dp < dpSize) (htp : tp < tpSize) :
    meshRank dpSize tpSize pp dp tp < ppSize * dpSize * tpSize := by
  unfold meshRank
  have h1 : pp * dpSize + dp < ppSize * dpSize := by
    have hle : pp + 1 ≤ ppSize := hpp
    have hmul : (pp + 1) * dpSize ≤ ppSize * dpSize := Nat.mul_le_mul_right dpSize hle
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  have h2 : (pp * dpSize + dp) * tpSize + tp < (ppSize * dpSize) * tpSize := by
    have hle : pp * dpSize + dp + 1 ≤ ppSize * dpSize := h1
    have hmul : (pp * dpSize + dp + 1) * tpSize ≤ (ppSize * dpSize) * tpSize :=
      Nat.mul_le_mul_right tpSize hle
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  exact h2

/-- Interleaved Context-Parallel (CP / DCP) rank owner and local offset. -/
def cpOwner (pos interleave cpSize : Nat) : Nat :=
  (pos / interleave) % cpSize

def cpLocalOffset (pos interleave cpSize : Nat) : Nat :=
  ((pos / interleave) / cpSize) * interleave + pos % interleave

def cpGlobalPos (owner localOff interleave cpSize : Nat) : Nat :=
  ((localOff / interleave) * cpSize + owner) * interleave + localOff % interleave

/-- 14. Interleaved CP/DCP sharding `(owner, localOffset) ↔ globalPos` is an exact bijection. -/
theorem cp_rank_bijective (pos interleave cpSize : Nat) (hi : 0 < interleave) (hc : 0 < cpSize) :
    cpOwner pos interleave cpSize < cpSize ∧
    cpGlobalPos (cpOwner pos interleave cpSize) (cpLocalOffset pos interleave cpSize)
      interleave cpSize = pos := by
  constructor
  · exact Nat.mod_lt _ hc
  · unfold cpOwner cpLocalOffset cpGlobalPos
    have hmod_lt : pos % interleave < interleave := Nat.mod_lt pos hi
    have hdiv_local :
        (((pos / interleave) / cpSize) * interleave + pos % interleave) / interleave =
          (pos / interleave) / cpSize := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hi,
          Nat.div_eq_of_lt hmod_lt, Nat.zero_add]
    have hmod_local :
        (((pos / interleave) / cpSize) * interleave + pos % interleave) % interleave =
          pos % interleave := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hmod_lt]
    rw [hdiv_local, hmod_local]
    have hcp : ((pos / interleave) / cpSize) * cpSize + (pos / interleave) % cpSize =
        pos / interleave := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod (pos / interleave) cpSize
    rw [hcp, Nat.mul_comm]
    exact Nat.div_add_mod pos interleave

/-- Balanced pipeline-parallel layer partition across `ppSize` stages. -/
def stageStart (numLayers ppSize rank : Nat) : Nat :=
  let base := numLayers / ppSize
  let extra := numLayers % ppSize
  rank * base + min rank extra

def stageEnd (numLayers ppSize rank : Nat) : Nat :=
  let base := numLayers / ppSize
  let extra := numLayers % ppSize
  stageStart numLayers ppSize rank + base + (if rank < extra then 1 else 0)

/-- 15. Adjacent PP stages are strictly contiguous (`stageEnd r = stageStart (r + 1)`). -/
theorem pp_stage_contiguous (numLayers ppSize rank : Nat) :
    stageEnd numLayers ppSize rank = stageStart numLayers ppSize (rank + 1) := by
  dsimp only [stageEnd, stageStart]
  rw [Nat.add_mul, Nat.one_mul]
  split <;> omega

/-- 16. PP stages start at layer `0` and cover all `numLayers` with zero gaps or overlaps. -/
theorem pp_stage_covers_all (numLayers ppSize : Nat) (hp : 0 < ppSize) :
    stageStart numLayers ppSize 0 = 0 ∧
    stageEnd numLayers ppSize (ppSize - 1) = numLayers := by
  constructor
  · simp [stageStart]
  · rw [pp_stage_contiguous]
    have hsub : ppSize - 1 + 1 = ppSize := Nat.sub_add_cancel hp
    rw [hsub]
    dsimp only [stageStart]
    have hmod_lt : numLayers % ppSize < ppSize := Nat.mod_lt numLayers hp
    have hmin : min ppSize (numLayers % ppSize) = numLayers % ppSize := by omega
    rw [hmin]
    exact Nat.div_add_mod numLayers ppSize

/-! ## Part IV · Speculative Decoding, TTFT Bound & Architecture Isolation (4 theorems) -/

/-- Scaled-integer acceptance probability `min(q, p)` for draft mass `q` and target mass `p`. -/
def acceptedMass (p q : Nat) : Nat := min p q

/-- Unnormalized residual mass `max(0, p - q)` on rejection. -/
def residualMass (p q : Nat) : Nat := p - q

/-- 17. Speculative acceptance mass never exceeds draft mass `q` or target mass `p`. -/
theorem spec_acceptance_bounded (p q : Nat) :
    acceptedMass p q ≤ q ∧ acceptedMass p q ≤ p := by
  unfold acceptedMass
  exact ⟨Nat.min_le_right p q, Nat.min_le_left p q⟩

/-- 18. Lossless speculative rejection conservation: `acceptedMass + residualMass = targetMass`. -/
theorem spec_residual_conservation (p q : Nat) :
    acceptedMass p q + residualMass p q = p := by
  unfold acceptedMass residualMass
  omega

/-- Disaggregated P/D TTFT upper bound model and single-claim first-token clock. -/
def pdTtft (tDAdmit tPWait workSteps stepDelta tKvTransfer tDClaim tDecode tReturn : Nat) : Nat :=
  max tDAdmit (tPWait + workSteps * stepDelta + tKvTransfer) + tDClaim + tDecode + tReturn

def recordFirstToken (existing : Option Nat) (now : Nat) : Option Nat :=
  match existing with
  | some t => some t
  | none => some now

/-- 19. P/D TTFT obeys the critical-path bound and first-token clock is latched at most once. -/
theorem pd_ttft_bound_and_first_clock_once
    (tDAdmit tPWait workSteps stepDelta tKvTransfer tDClaim tDecode tReturn : Nat)
    (t0 t1 : Nat) :
    (tDAdmit + tDClaim + tDecode + tReturn ≤
      pdTtft tDAdmit tPWait workSteps stepDelta tKvTransfer tDClaim tDecode tReturn) ∧
    (tPWait + workSteps * stepDelta + tKvTransfer + tDClaim + tDecode + tReturn ≤
      pdTtft tDAdmit tPWait workSteps stepDelta tKvTransfer tDClaim tDecode tReturn) ∧
    recordFirstToken (recordFirstToken none t0) t1 = some t0 := by
  unfold pdTtft recordFirstToken
  exact ⟨by omega, by omega, rfl⟩

/-- Unidirectional layered architecture: lower-tier contracts cannot import upper-tier engines. -/
def respectsLayers (tier : Nat → Nat) (edges : List (Nat × Nat)) : Prop :=
  ∀ e ∈ edges, tier e.2 ≤ tier e.1

inductive Reachable (edges : List (Nat × Nat)) : Nat → Nat → Prop where
  | edge {a b} : (a, b) ∈ edges → Reachable edges a b
  | trans {a b c} : Reachable edges a b → Reachable edges b c → Reachable edges a c

/-- 20. If every direct import respects layer tiers, no contract module can transitively depend on an upper tier. -/
theorem contracts_import_unidirectional (tier : Nat → Nat) (edges : List (Nat × Nat))
    (h : respectsLayers tier edges) {a b : Nat} (hreach : Reachable edges a b) :
    tier b ≤ tier a := by
  induction hreach with
  | edge hmem => exact h _ hmem
  | trans _ _ ih1 ih2 => exact Nat.le_trans ih2 ih1

/-! ## Axiom Audit (forbids `sorryAx` and custom axioms) -/

#print axioms align_divisible
#print axioms align_covers
#print axioms align_minimal
#print axioms paged_slot_roundtrip
#print axioms swa_covers_window_and_rollback
#print axioms kv_lifecycle_safe
#print axioms stream_enter_waits_pending
#print axioms stream_copy_preserves_order
#print axioms stream_exit_drains_all_outputs
#print axioms batch_exception_no_partial_commit
#print axioms stale_receipt_never_changes_state
#print axioms missing_rank_holds_source
#print axioms world_size_covers_mesh
#print axioms cp_rank_bijective
#print axioms pp_stage_contiguous
#print axioms pp_stage_covers_all
#print axioms spec_acceptance_bounded
#print axioms spec_residual_conservation
#print axioms pd_ttft_bound_and_first_clock_once
#print axioms contracts_import_unidirectional

end ServingSafety
