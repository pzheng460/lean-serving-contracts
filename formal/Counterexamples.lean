import ServingSafety

/-!
# Formal Counterexample Proofs: `Prove(¬Contract(F_mutated))`

Rather than merely checking whether an existing proof script fails to compile
after mutating a definition (which only proves script fragility, not logical
falsity), this module formally proves in Lean 4 that concrete broken variants
**violate** the safety/equivalence contracts (`¬Contract(F_mutated)`).

Each counterexample is audited with `#print axioms` (zero `sorryAx`, zero
custom axioms).
-/

namespace Counterexamples

open ServingSafety

/-! ## 1. KV Lifecycle Leak Without `transferComplete` Recycle Check -/

/-- Broken `transferComplete` that decrements `inFlightTransfers` without checking
    whether the page has become idle (`refCount = 0 ∧ ¬pinned ∧ inFlight = 0`). -/
def brokenTransferComplete (s : PageState) : PageState :=
  { s with inFlightTransfers := s.inFlightTransfers - 1 }

/-- 1. Formal counterexample: `alloc → startTransfer → release → brokenTransferComplete`
    yields an allocated, unreferenced, unpinned, DMA-free page that is NEVER returned
    to `inFreeQueue` (`¬ PageSafeAndReclaimable`). -/
theorem counterexample_kv_leak_without_transfer_recycle :
    let s0 : PageState := ⟨false, 0, false, 0, false⟩
    let s3 : PageState := ⟨true, 0, false, 1, false⟩     -- after alloc → startTransfer → release
    let s4 : PageState := brokenTransferComplete s3       -- transferComplete (forgets recycle!)
    PageSafeAndReclaimable s0 ∧ PageReachable s0 s3 ∧ ¬ PageSafeAndReclaimable s4 := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨(fun _ => ⟨rfl, rfl, rfl, rfl⟩), (fun h => by cases h), (fun h => by cases h)⟩
  · exact PageReachable.step (PageStep.alloc _ rfl)
      (PageReachable.step (PageStep.startTransfer _ rfl rfl)
        (PageReachable.step (PageStep.release _ rfl (by decide))
          (PageReachable.refl _)))
  · intro hsafe
    have hq := hsafe.2.2 rfl rfl rfl rfl
    cases hq

/-! ## 2. SWA Ring Buffer Too Small (`cap < W + R`) -/

/-- 2. Formal counterexample: with `W = 4, R = 2, cap = 5 < W + R`, rolling back
    `r = 2` from cursor `t = 6` leaves token `0` outside `LiveKV(6) = [1, 6)`. -/
theorem counterexample_swa_insufficient_ring :
    ¬ SWARollbackSafe 5 4 2 := by
  intro hsafe
  have hlive := (hsafe 6 2 (by omega) (by omega)).1 0 (by omega) (by omega)
  unfold InLiveRing at hlive
  omega

/-! ## 3. Scheduler Reschedules Finished Request When `if r.finished` Is Dropped -/

def brokenGrantTokens (r : ReqState) (budget : Nat) : Nat :=
  min budget (r.total - r.computed)

/-- 3. Formal counterexample: dropping `if r.finished` grants `> 0` tokens to an
    already-finished request (`total = 100, computed = 50, finished = true`). -/
theorem counterexample_scheduler_reschedule_finished :
    ∃ r : ReqState, r.finished = true ∧ brokenGrantTokens r 16 ≠ 0 := by
  refine ⟨{ total := 100, computed := 50, finished := true }, rfl, ?_⟩
  decide

/-! ## 4. Async Multi-Stream Data Race Breaks Interleaving Determinism -/

/-- 4. Formal counterexample: without a `Record ≺ Wait` synchronization edge between
    Stream 0 (`write buf 42`) and Stream 1 (`read buf`), two valid interleavings
    `[w, r]` and `[r, w]` observe different values (`42 ≠ 0`). -/
theorem counterexample_stream_race_non_deterministic :
    let initMem : Nat → Nat := fun _ => 0
    let w : StreamEvent := ⟨0, 0, 0, .write 0 42⟩
    let r : StreamEvent := ⟨1, 1, 0, .read 0⟩
    let tr1 : List StreamEvent := [w, r]   -- write before read
    let tr2 : List StreamEvent := [r, w]   -- read before write (legal without HB!)
    readValueAt initMem tr1 1 0 ≠ readValueAt initMem tr2 0 0 := by
  decide

/-! ## 5. Broken MoE EP Dispatch Dropping Expert 0 Breaks Computation Equivalence -/

def brokenDistMoE (numExperts : Nat) (expertFn : Nat → Nat → Nat) (x : Nat)
    (routes : List (Nat × Nat)) : Nat :=
  natSum ((List.range numExperts).map (fun e =>
    natSum ((routes.filter (fun ew => decide (ew.1 = e + 1))).map (fun ew => ew.2 * expertFn (e + 1) x))))

/-- 5. Formal counterexample: shifting expert buckets drops Expert 0's contribution,
    violating `brokenDistMoE = refMoE` on a concrete Top-2 routed token. -/
theorem counterexample_moe_missing_expert :
    let expertFn : Nat → Nat → Nat := fun e x => (e + 1) * x
    let routes : List (Nat × Nat) := [(0, 2), (1, 3)]
    brokenDistMoE 2 expertFn 10 routes ≠ refMoE expertFn 10 routes := by
  decide

end Counterexamples

#print axioms Counterexamples.counterexample_kv_leak_without_transfer_recycle
#print axioms Counterexamples.counterexample_swa_insufficient_ring
#print axioms Counterexamples.counterexample_scheduler_reschedule_finished
#print axioms Counterexamples.counterexample_stream_race_non_deterministic
#print axioms Counterexamples.counterexample_moe_missing_expert
