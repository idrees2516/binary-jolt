import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Crossing.Proofs.Memory
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Native.Proofs.Memory.CycleFailure
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Native.Proofs.Memory.Suffix

/-!
# A memory polynomial through the reserved cycle continuation

The callback of the slot exchange starts with the cycle batch. If a cycle pointer is invalid,
the cycle batch and the late equations reject. Otherwise the batch restricts a slot polynomial to
the cycle point. If a base point fails, the memory batches reject. Otherwise the read claims hold
at the two router points. A polynomial that vanishes at every such pair of points then vanishes
at the restriction.

## Main results

* `cycle_step`: the cycle batch carries a slot polynomial to its continuation, or rejects an
  invalid cycle pointer.
* `memory_callback`: the slot callback tests the restriction of a memory polynomial.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedNative.MemoryCallback

open Interactive Interaction PFunctor Hosted Verifier Verifier.Transcript Router.Cycles
open MvPolynomial
open Integer.Bridge CrossingRegistration CrossingRegistration.IntegerHost ReservedExtraction
open Ledger Ledger.Epoch1
open Commitment (reader)
open Router.Slots (Checked restrictSlots bitSlot)
open Reduce.Ports (occupiedFamilies)
open PathBudget (atNode)
open Composition.Configured.BaseResiduals (AtPoint)
open private CrossingRegistration.cycle_data from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.CheckedOuter
open private CrossingRegistration.read_input from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.OccupiedWeights
open private CrossingObligations.MemoryProof.same_writes
  CrossingObligations.MemoryProof.record_writes from
  BinaryJoltQed.Piop.Composition.Epoch1.Sound.Crossing.Proofs.Memory

local notation "replay" => CrossingRegistration.AdmittedShape.replay

variable {s' : Spec.Epoch1.Shape} {B : OracleBundle} {v : BridgeView B}
    {p : Placement (committedTable v)} {front : IntegerLayout p}

/-- **The cycle batch restricts a slot polynomial or rejects.** On an invalid pointer, the
batch rejects or returns failing late equations. The continuation tests the late equations and
rejects. On valid pointers, the batch restricts the polynomial from the slot point to the cycle
point. The continuation then tests the restriction.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles` -/
theorem cycle_step (m : MJoin v) (source : IntegerSource m p)
    (c : PointerCertificateView v) (access : FrontAccess front)
    (stmt : m.toJoinHost.Statement) (d : B.Data) (r : ReplayShape)
    (dims : CycleDimensions m.toJoinHost r)
    (poly : MvPolynomial (Fin 17 ⊕ Fin v.admitted.logT) F128) (deg : ∀ j, poly.degreeOf j ≤ 2)
    {wire q : OracleProtocolSpec} [u : Choreo.HasUniformChallenges wire]
    [uq : Choreo.HasUniformChallenges q]
    (run : (IntegerSource.script m source c front access stmt).Follows wire)
    (runs : ∀ y, (withInteger m source c front access y).Follows q)
    (ns : List Ledger.Epoch1.Node)
    (late : ∀ y, Checked ((withInteger m source c front access y).run q (runs y)) d
      (BadCycle.LateFor source.checked y d) (fun _ _ => True) (atNode uq.uniform ns))
    (last : BadCycle.Valid p d → ∀ y,
      Checked ((withInteger m source c front access y).run q (runs y)) d
        (eval (Sum.elim (source.checked.slotPoint y) (m.toJoinHost.cyclePoint y.after.output))
          poly = 0) (fun _ _ => True) (atNode uq.uniform ns)) :
    Checked ((IntegerSource.script m source c front access stmt).run wire run) d
      (restrictSlots poly (m.toJoinHost.native.view stmt).slotPoint = 0) (fun _ _ => True)
      (atNode u.uniform ((checkedCycleEvents r).flatMap Event.nodes ++ ns)) := by
  rw [← cycleRows_nodes]
  have prices := fun w => PathBudget.atNode_prepend_binary uq.uniform w
    (source.checked.run_prices dims) ns
  by_cases valid : BadCycle.Valid p d
  · have first := NativeObligations.cycle_batch_restricts source.checked stmt d
      (phaseLoss r.linkGroups) poly deg
    rw [source.checked.cycle_weight_error_eq dims] at first
    refine checked_split_at_batch (b := q) (source.checked.run stmt)
      source.checked.checkedPhases (withInteger m source c front access) runs run d _ ns prices
      first ?_
    intro tr _ _
    rw [CrossingRegistration.cycle_data source.checked stmt d tr]
    exact (last valid _).weaken (fun h => h) (fun _ _ h => h)
  · have first := CycleFailure.bad_cycle_run source.checked dims stmt d valid
    rw [source.checked.cycle_weight_error_eq dims] at first
    refine checked_split_at_batch (b := q) (source.checked.run stmt)
      source.checked.checkedPhases (withInteger m source c front access) runs run d _ ns prices
      (first.weaken False.elim (fun _ _ h => h)) ?_
    intro tr _ _
    rw [CrossingRegistration.cycle_data source.checked stmt d tr]
    exact late _

/-- **The memory batches test a memory polynomial at the router points.** Assume valid cycle
pointers. The memory suffix tests that the polynomial vanishes at the slot point and the cycle
point of the return. If it does not vanish, the verifier accepts with at most the round errors
of the listed rounds.

`value` is the vanishing premise. If every base point holds (carry, mirror and padding tests),
the polynomial vanishes at each pair of points satisfying `AtPoint`. `AtPoint` requires the
public halt check, a zero entry residual and vanishing protection and output residuals.
`separated` requires the reads to miss the store increments whenever some family is occupied.
`valid` requires every cycle pointer to be valid. -/
theorem suffix_vanishes (i : Spec.Epoch1.Instance s') (a : AdmittedShape.Auxiliary)
    (fit : BridgeShape p) (frame : p.frame = i.frame) (admitted : v.admitted = (reader i).admitted)
    (m : MJoin v) (src : IntegerSource m p) (c : PointerCertificateView v)
    (access : FrontAccess front) (d : B.Data)
    (poly : MvPolynomial (Fin 17 ⊕ Fin v.admitted.logT) F128)
    (value : (∀ x, BasePoint p.frame (p.bit d) x) → ∀ x z,
      AtPoint v.bytecode (readHooks (geometry := portGeometry p.frame) v.bytecode
        ⟨src.checked.records, fun _ => (0, 0)⟩) (v.trace d) d (x ∘ bitSlot) z →
      eval (Sum.elim x z) poly = 0)
    (separated : ∀ y, occupiedFamilies (portGeometry p.frame) ≠ [] →
      MemoryRead.Separated src y d)
    (valid : BadCycle.Valid p d) (y : CycleResult m.toJoinHost src.checked.links p)
    {wire : OracleProtocolSpec} [u : Choreo.HasUniformChallenges wire]
    (h : (withInteger m src c front access y).Follows wire) :
    let r := replay i a
    let view := ReductionRows.view i
    let host := BytecodeRows.front (BytecodeRows.width i) ::
      (BytecodeRows.lateRows (BytecodeRows.geo i) ++ BytecodeRows.hostRows (BytecodeRows.native i)
        (recordShape v c :: Reduce.Ports.Epoch1.crossingShapes (BytecodeRows.geo i)))
    let rest := RowBlocks.nativeRow :: RowBlocks.batchRow ::
      (PublicRows.roundNodes .reduction r.logT r.reduceDegree ++
        (OpeningRows.window view view.grows).map Prod.snd)
    Checked ((withInteger m src c front access y).run wire h) d
      (eval (Sum.elim (src.checked.slotPoint y) (m.toJoinHost.cyclePoint y.after.output))
        poly = 0) (fun _ _ => True)
      (atNode u.uniform (⟨.draw .pointerCertificate 0, .binary (v.logRecords + 3)⟩ ::
        ((PublicRows.rows r.readEvents).map Prod.snd ++
          ((PublicRows.rows r.valueEvents).map Prod.snd ++ (host.map Prod.snd ++ rest))))) := by
  intro r view host rest
  let goal := eval (Sum.elim (src.checked.slotPoint y) (m.toJoinHost.cyclePoint y.after.output))
    poly = 0
  by_cases bases : ∀ x, BasePoint p.frame (p.bit d) x
  case neg =>
    refine MemorySuffix.suffix_at_reader m src y d i a fit frame admitted goal ?_ c access h
    exact fun next runs h' rs vs ns rd rp vd vp later =>
      (MemorySuffix.bases_test m src y d next runs h' rs vs ns rd rp vd vp later).weaken
        (fun all => (bases all).elim) (fun _ _ ok => ok)
  have recover : ∀ cl, CheckedPorts.BeforeCoefficients src.checked y cl d →
      MemoryRead.ReadTruth src y d → goal := by
    intro cl before truth
    let g := portGeometry p.frame
    let ports := (Epoch1.readPlan g).toPortPlan
    let sources := (Crossings.fromRouter y.after).sources src.checked.records
    let actual := readHooks (geometry := g) v.bytecode sources
    let reads := (y.reads v.bytecode).toInput
    let target := slotTarget g y.fields
    have input := CrossingRegistration.read_input (readConfig v.bytecode) B src.checked.trace
      reads target ports actual d truth
    have carried := ((Memory.Read.configuredInputHolds_iff_carried (readConfig v.bytecode) B
      src.checked.trace ports actual reads (fun _ => target.getD 0) d).mp input).2
    have bc := Composition.Configured.BaseResiduals.bytecode (n := v.bytecode)
      (o := bytecodeOccupancy p.frame) (x := src.checked.bytecode y cl)
      (b := src.checked.trace d) before.1
    have same := src.same_trace d
    rw [same] at bc carried
    exact value bases _ _ ⟨bc.1, bc.2, CrossingObligations.MemoryProof.same_writes
      (readConfig v.bytecode) actual _ (v.trace d) d reads.p reads.r₃
      (CrossingObligations.MemoryProof.record_writes v.bytecode g sources) carried⟩
  exact MemorySuffix.suffix_at_reader m src y d i a fit frame admitted goal
    (MemorySuffix.read_test m src y d valid bases (separated y) goal recover) c access h

/-- **The slot callback tests a memory polynomial.** Fix the slot coordinates of the polynomial
to the slot point of the callback input. The callback tests that the resulting polynomial in the
cycle coordinates is zero. If it is not, the verifier accepts with at most the round errors of
`slot_callback_checked`.

The polynomial has degree at most two in each variable (`deg`), as the cycle batch requires.
`value` is the vanishing premise, for every joined host and integer source. If every base point
holds (carry, mirror and padding tests), the polynomial vanishes at each pair of points
satisfying `AtPoint`. `AtPoint` requires the public halt check, a zero entry residual and
vanishing protection and output residuals. `separated` requires the reads to miss the store
increments whenever some family is occupied. An invalid cycle pointer needs no premise: the
cycle batch and the late equations reject it. -/
theorem memory_callback (i : Spec.Epoch1.Instance s') (a : AdmittedShape.Auxiliary)
    (fit : BridgeShape p) (frame : p.frame = i.frame) (admitted : v.admitted = (reader i).admitted)
    (pointer : ℕ → ℕ) (route : Straddle.Family → ℕ → ℕ)
    (cov : Coverage v) (c : PointerCertificateView v) (access : FrontAccess front)
    (seed d : B.Data) (xs : Selections p.frame)
    (out : CoveredCycles.Result front pointer route cov xs)
    (occupied : (replay i a).reserved = some (AdmittedShape.bridgeOf
      (registeredWindows v (Integer.Bridge.readPlan v) front.front.endpoints)))
    (poly : MvPolynomial (Fin 17 ⊕ Fin v.admitted.logT) F128) (deg : ∀ j, poly.degreeOf j ≤ 2)
    (value : ∀ (m : MJoin v) (src : IntegerSource m p), (∀ x, BasePoint p.frame (p.bit d) x) →
      ∀ x z, AtPoint v.bytecode (readHooks (geometry := portGeometry p.frame) v.bytecode
        ⟨src.checked.records, fun _ => (0, 0)⟩) (v.trace d) d (x ∘ bitSlot) z →
      eval (Sum.elim x z) poly = 0)
    (separated : ∀ (m : MJoin v) (src : IntegerSource m p) y,
      occupiedFamilies (portGeometry p.frame) ≠ [] → MemoryRead.Separated src y d) :
    let r := replay i a
    let pre := (r.frontEvents ++ r.outerEvents).flatMap Event.nodes ++
      (PublicRows.rows r.slotEvents).map Prod.snd
    letI : Choreo.HasUniformChallenges (CoveredCycles.localTail front).spec :=
      ⟨(CoveredCycles.localTail front).uniform⟩
    Checked (CoveredCycles.run front fit pointer route cov c access seed xs out) d
      (restrictSlots poly (inputOf v.admitted p.frame
        (CoveredCycles.gathers front pointer route cov xs) out).slotPoint = 0) (fun _ _ => True)
      (atNode (CoveredCycles.localTail front).uniform ((reservedNodes s').drop pre.length)) := by
  intro r pre
  let m := CoveredCycles.joined front fit pointer route cov xs
  let src := CoveredCycles.integer front fit pointer route cov xs
  let q := CoveredCycles.remaining front
  let _ : Choreo.HasUniformChallenges q.spec := ⟨q.uniform⟩
  let _ : Choreo.HasUniformChallenges (CoveredCycles.localTail front).spec :=
    ⟨(CoveredCycles.localTail front).uniform⟩
  have dims : CycleDimensions m.toJoinHost r :=
    AdmittedShape.cycle_dimensions (oracles := cycleOracles v) i a p frame (fromM front pointer cov)
      (Placed.fixed p v.bytecode route) xs (IntegerHost.parts front pointer route cov xs)
      rfl
  have cut := JoinRows.reserved_rows_after_slots i a v c front.front.endpoints occupied
  dsimp only at cut
  rw [List.append_assoc _ ((checkedCycleEvents r).flatMap Event.nodes)] at cut
  rw [cut, List.drop_left]
  have runs := CoveredCycles.remaining_follows front fit pointer route cov c access seed xs
  refine cycle_step m src c access out d r dims poly deg
    (wire := (CoveredCycles.localTail front).spec) (q := q.spec)
    (CoveredCycles.follows front fit pointer route cov c access seed xs out) runs _
    (fun y => MemorySuffix.suffix_at_reader m src y d i a fit frame admitted _
      (MemorySuffix.late_test m src y d) c access (runs y))
    (fun valid y => suffix_vanishes i a fit frame admitted m src c access d poly (value m src)
      (separated m src) valid y (runs y))

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedNative.MemoryCallback
