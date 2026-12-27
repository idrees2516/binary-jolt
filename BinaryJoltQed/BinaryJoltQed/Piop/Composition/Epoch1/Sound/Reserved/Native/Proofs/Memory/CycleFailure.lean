import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.BadCycle

/-!
# A failed cycle pointer through the checked cycle batch of any cycle source

The unreserved wire rejects a failed raw cycle indicator in its cycle batch. The proof there
uses only the cycle source of its plan. This module states the same rejection for any cycle
source. The reserved wire uses it with its integer source.

A failing indicator of an occupied family fixes one nonzero polynomial before the link draw. The
cycle batch restricts it to the link draws and the cycle point. The suffix after the batch must
then test the late equations of the memory return.

## Main results

* `checked_cycle_failure`: after a failed indicator, the checked cycle batch accepts with a
  return whose late equations hold only after a bad challenge, each with its round error.
* `bad_cycle_run`: the same bound for the cycle batch followed by the crossing weights.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedNative.CycleFailure

open Interactive Interaction OracleComp PFunctor FreeM Verifier Verifier.Transcript
open MvPolynomial
open Integer.Bridge Router.Cycles Ledger Ledger.Epoch1
open Router.Slots (Checked)
open Reduce.Cycles (TableView)
open Reduce.Ports (CheckedPointer occupiedFamilies StraddleFamily)
open Reduce.Ports.Epoch1 (placedRows selector)
open Memory.Bytecode.HostComposition (errors)
open CrossingRegistration (cycleWeightError)
open BadCycle (LateFor)
open private MatchingLoss.crossing_loss from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.MatchingLoss
open private CycleSource.link_fields from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.PendingMembers
open private CycleSlice.run_checked from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.CycleSlice
open private BadCycle.carry from BinaryJoltQed.Piop.Composition.Proofs.Reduction.BadCycle

variable {a : Admitted} {o : ConfiguredOracles a} {v : TableView a o.bundle} {p : Placement v}
    {host : JoinHost a o} (s : CycleSource host p) {shape : ReplayShape}

include s in
/-- **The occupied family's dimension appears in the link loss.** For every occupied family,
the record dimension plus one is at most the link loss `phaseLoss shape.linkGroups`. This is
`Native.key_degree_le_loss` for any cycle source. -/
theorem key_degree_le_loss (dims : CycleDimensions host shape) (family : StraddleFamily)
    (mem : family ∈ occupiedFamilies (portGeometry p.frame)) :
    (portGeometry p.frame).recordBits family + 1 ≤ phaseLoss shape.linkGroups := by
  let g := portGeometry p.frame
  change g.recordBits family + 1 ≤ phaseLoss shape.linkGroups
  have present : g.occupied family = true := (List.mem_filter.mp mem).2
  cases family with
  | load =>
    have dim : shape.load = (crossingLinks g).load :=
      dims.load.symm.trans (congrArg Join.Families.load s.families)
    apply MatchingLoss.crossing_loss (tag := .load)
    rw [ReplayShape.crossings, dim]
    apply List.mem_append_left
    simp [crossingLinks, present]
  | store =>
    have dim : shape.store = (crossingLinks g).store :=
      dims.store.symm.trans (congrArg Join.Families.store s.families)
    apply MatchingLoss.crossing_loss (tag := .store)
    rw [ReplayShape.crossings, dim]
    apply List.mem_append_right
    simp [crossingLinks, present]

/-- **A failed indicator fixes one residual before the link draw.** This is
`Native.cycle_residual_of_failure` for any cycle source. The residual vanishes at the link
draws and the cycle point of every return whose late equations hold. -/
theorem residual_of_failure (dims : CycleDimensions host shape) (data : o.bundle.Data)
    (bad : ¬ BadCycle.Valid p data) :
    ∃ q : ConfiguredResidual host.phase a.logT, q ≠ 0 ∧
      (∀ i, q.degreeOf (.inr i) ≤ 2) ∧
      (∑ j, q.degreeOf (.inl j)) ≤ phaseLoss shape.linkGroups ∧
      ∀ (y : CycleResult host s.links p)
        (claims : MemoryClaims (geometry := portGeometry p.frame) s.native v
          ((Crossings.fromRouter y.after).sources s.records)),
        CycleSlice.AllLate (y.ports s.records claims) (placedRows p.frame (p.bit data)) →
        let out := (keyBatch host s.links).joinOutput y.result
        eval (Sum.elim out.linked.links.draws out.point) q = 0 := by
  obtain ⟨family, h⟩ := not_forall.mp bad
  obtain ⟨occ, fail⟩ := not_imp.mp h
  have fit := matchesGeometry_of_families host (geometry := .ofPlaced p.frame) s.families
  obtain ⟨q, ne, deg, total, van⟩ := cycle_residual (G := .ofPlaced p.frame)
    (placedRows p.frame (p.bit data)) family occ fit.phase p.trace fail
  refine ⟨q, ne, deg, total.trans ((Nat.le_succ _).trans
    (key_degree_le_loss s dims family occ)), ?_⟩
  intro y claims allLate out
  have slice := late_cycle_slice _ _ family occ allLate
  obtain ⟨_, point, _⟩ := CycleSource.link_fields s y claims family (List.mem_filter.mp occ).2
  have cycle : (y.ports s.records claims).shared.link = out.point ∘ Fin.cast p.trace := by
    change host.cyclePoint y.after.output ∘ Fin.cast p.trace = _
    rw [y.same]
    exact congrArg (fun x => x ∘ Fin.cast p.trace) (s.output_points out).2.1
  apply van
  rw [point, cycle] at slice
  exact slice

/-- **The checked cycle batch rejects a failed indicator.** The initial assertion is false.
The batch accepts and returns a result whose late equations all hold only after a bad
challenge. Given the transcript before it, each challenge is bad with probability at most its
round error at its node. An overall bound needs the sum along the path and a union bound.
This is `Native.checked_cycle_failure` for any cycle source.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles` -/
theorem checked_cycle_failure (dims : CycleDimensions host shape) (x : host.Statement)
    (data : o.bundle.Data) (bad : ¬ BadCycle.Valid p data) :
    Checked (host.runWith s.checkedBatch x) data False
      (fun result _ => ∃ (y : CycleResult host s.links p), y.result = result ∧
        ∃ claims : MemoryClaims (geometry := portGeometry p.frame) s.native v
          ((Crossings.fromRouter y.after).sources s.records),
          CycleSlice.AllLate (y.ports s.records claims) (placedRows p.frame (p.bit data)))
      (host.runRoundError (nodeError (phaseLoss shape.linkGroups)) s.checkedBatch) := by
  obtain ⟨q, ne, deg, budget, van⟩ := residual_of_failure s dims data bad
  refine (CycleSlice.run_checked s q deg _ budget x data).weaken ne ?_
  rintro result _ ⟨y, rfl, claims, allLate⟩
  exact van y claims allLate

/-- **The cycle batch and the crossing weights reject a failed indicator.** The initial
assertion is false, so the run accepts with late equations that hold (`LateFor`) only after a
bad challenge. Each challenge of the run is bad with probability at most its round error; this
is a bound at each node, not on the overall acceptance. This is `Native.bad_cycle_run` for any
cycle source.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles` -/
theorem bad_cycle_run (dims : CycleDimensions host shape) (stmt : host.Statement)
    (d : o.bundle.Data) (bad : ¬ BadCycle.Valid p d) :
    Checked (s.run stmt) d False (LateFor s)
      (cycleWeightError s (nodeError (phaseLoss shape.linkGroups))) := by
  have batch := checked_cycle_failure s dims stmt d bad
  unfold CycleSource.run
  refine Router.Slots.Checked.bind_evaluated
    (q := FreeM.append host.afterBatchSpec fun _ => OracleProtocolSpec.done)
    (cost := errors (q := OracleProtocolSpec.done) (CrossingWeight.after_error host)
      (fun _ => 0)) batch ?_
  intro tr _
  let result := ((host.runWith s.checkedBatch stmt).eval d tr).2
  let out := (keyBatch host s.links).toBatch.result result.1
  have kept : result.2 = d := (s.runWith_shape stmt d tr).1
  let pending := ∃ y : CycleResult host s.links p, y.result = result.1 ∧ LateFor s y d
  refine Router.Slots.Checked.bind_evaluated (q := OracleProtocolSpec.done)
    (cost := fun _ => 0)
    (BadCycle.carry (host.afterBatch out) result.2 pending (CrossingWeight.after_error host)) ?_
  intro u passed
  let post := ((host.afterBatch out).eval result.2 u).2
  have datum : post.2 = d := (CrossingWeight.after_facts out result.2 u passed).2.1.trans kept
  have witness (y : CycleResult host s.links p) (late : LateFor s y post.2)
      (same : y.result = result.1) : pending :=
    ⟨y, same, (congrArg (LateFor s y) datum).mp late⟩
  exact ⟨.done fun failed accepted => failed (witness _ accepted.2 rfl)⟩

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedNative.CycleFailure
