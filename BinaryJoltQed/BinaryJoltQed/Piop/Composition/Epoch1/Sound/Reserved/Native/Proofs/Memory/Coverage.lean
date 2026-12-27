import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Native.Proofs.Memory.Callback
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.BatchPoly

/-!
# A memory polynomial through reserved coverage

The reserved wire fixes one memory polynomial of the datum before coverage. The coverage draws
keep the datum. The polynomial is therefore the same for every coverage output. The slot exchange
restricts it to the slot point, and the slot callback tests the restriction.

## Main results

* `memory_through_coverage`: coverage and the rest of the wire test that the polynomial is zero.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedNative.MemoryCallback

open Interactive Interaction PFunctor Verifier.Transcript Hosted Integer Integer.Bridge
open MvPolynomial
open CrossingRegistration CrossingRegistration.IntegerHost ReservedExtraction
open CrossingRegistration.AdmittedShape (Auxiliary)
open Ledger Ledger.Epoch1
open Router.Slots (Checked bitSlot)
open Commitment (reader)
open PathBudget (atNode coverageUniform)
open Reduce.Ports (occupiedFamilies)
open Composition.Configured.BaseResiduals (AtPoint)

local notation "replay" => CrossingRegistration.AdmittedShape.replay

variable {s : Spec.Epoch1.Shape} (i : Spec.Epoch1.Instance s) (a : Auxiliary)
    {B : OracleBundle} {v : BridgeView B} {p : Placement (committedTable v)}
    (front : IntegerLayout p) (fit : BridgeShape p)
    (frame : p.frame = i.frame) (admitted : v.admitted = (reader i).admitted)
    (pointer : ℕ → ℕ) (route : Straddle.Family → ℕ → ℕ)
    (c : PointerCertificateView v) (access : FrontAccess front) (seed d : B.Data)
    (occupied : (replay i a).reserved = some (AdmittedShape.bridgeOf
      (registeredWindows v (Integer.Bridge.readPlan v) front.front.endpoints)))
    (poly : MvPolynomial (Fin 17 ⊕ Fin v.admitted.logT) F128) (deg : ∀ j, poly.degreeOf j ≤ 2)
    (value : ∀ (m : MJoin v) (src : IntegerSource m p), (∀ x, BasePoint p.frame (p.bit d) x) →
      ∀ x z, AtPoint v.bytecode (readHooks (geometry := portGeometry p.frame) v.bytecode
        ⟨src.checked.records, fun _ => (0, 0)⟩) (v.trace d) d (x ∘ bitSlot) z →
      eval (Sum.elim x z) poly = 0)
    (separated : ∀ (m : MJoin v) (src : IntegerSource m p) y,
      occupiedFamilies (portGeometry p.frame) ≠ [] → MemoryRead.Separated src y d)

include frame admitted occupied deg value separated in
/-- **The slot exchange after coverage tests a memory polynomial.** The tested assertion is
a polynomial identity: the polynomial is zero. It is not a value at one point. If it is nonzero, the
verifier accepts with at most the round errors of the fixed pointer tests.

Every coverage output runs the grouped exchange, and the memory callback tests the restriction
at its slot point. The section premises are those of `memory_callback`. The polynomial has
degree at most two in each variable. It vanishes wherever the base tests and the read
identities hold (the vanishing implication). The reads miss the store increments (read
separation).
`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream` -/
theorem memory_after_coverage (cov : Coverage v) :
    let r := replay i a
    let pre := (r.frontEvents ++ r.outerEvents).flatMap Event.nodes ++
      (PublicRows.rows r.slotEvents).map Prod.snd
    letI : Choreo.HasUniformChallenges (CoveredCycles.moves front).spec :=
      ⟨(CoveredCycles.moves front).uniform⟩
    Checked (CoveredCycles.afterCoverage front fit pointer route cov c access seed) d
      (poly = 0) (fun _ _ => True)
      (atNode (CoveredCycles.moves front).uniform ((PublicRows.slotRows s).map Prod.snd ++
        (reservedNodes s).drop pre.length)) := by
  intro r pre
  let tail := CoveredCycles.localTail front
  let _ : Choreo.HasUniformChallenges tail.spec := ⟨tail.uniform⟩
  let ns := (reservedNodes s).drop pre.length
  erw [slot_wire_price i a frame tail.uniform (CoveredCycles.moves front).uniform ns]
  exact BatchPoly.poly_through_exchange v.bytecode d (atNode tail.uniform ns)
    (Batches.discard B ()) a i frame (congrArg Option.isSome front.selected)
    (CoveredCycles.closing front pointer route cov)
    (AdmittedShape.coverage_active front pointer cov)
    (GroupedSlots.coverage_prefix front pointer cov)
    poly (fun j => deg (.inl j)) (CoveredCycles.run front fit pointer route cov c access seed)
    (fun xs out => memory_callback i a fit frame admitted pointer route cov c access seed d xs
      out occupied poly deg value separated)

include frame admitted occupied deg value separated in
/-- **Coverage and the rest of the wire test a memory polynomial.** The tested assertion is
that the polynomial is the zero polynomial. If it is nonzero, the verifier accepts with at most
the round errors of `coverage_preserves_fixed_tests`.

The coverage draws keep the datum. The polynomial is therefore the same for every coverage
output. The premises are those of `memory_after_coverage`: degree at most two in each variable,
the vanishing implication and read separation.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::register_integer` -/
theorem memory_through_coverage
    [u : Choreo.HasUniformChallenges (ReboundCoverage.actualSpec front)] :
    let r := replay i a
    let before := (r.frontEvents ++ r.outerEvents).flatMap Event.nodes
    Checked (ReboundCoverage.bindCoverage front fit pointer route c access seed) d
      (poly = 0) (fun _ _ => True) (atNode u.uniform ((reservedNodes s).drop before.length)) := by
  intro r before
  let tail := CoveredCycles.moves front
  let ub : Choreo.HasUniformChallenges tail.spec := ⟨tail.uniform⟩
  let ua : Choreo.HasUniformChallenges
      (coverageProtocolSpec v.logRecords v.registration.endpointCount) :=
    ⟨coverageUniform v.logRecords v.registration.endpointCount⟩
  let w := @Choreo.HasUniformChallenges.append
    (coverageProtocolSpec v.logRecords v.registration.endpointCount) (fun _ => tail.spec)
    ua (fun _ => ub)
  let script := ReboundCoverage.bindCoverage front fit pointer route c access seed
  refine checked_of_wire_eq rfl u w script script d d _ (fun _ => rfl) ?_
  rw [coverage_nodes_cut i a front c occupied,
    coverage_price_split v.logRecords v.registration.endpointCount tail.uniform
      w.uniform]
  refine SlotCarry.fixed_through_bind d _ _ (coverageProtocol v v.registration.endpointValues)
    (fun cov => CoveredCycles.afterCoverage front fit pointer route cov c access seed) _ ?_ ?_
  · intro tr
    rw [ReboundCoverage.draws]
  · exact fun cov => memory_after_coverage i a front fit frame admitted pointer route c access
      seed d occupied poly deg value separated cov

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedNative.MemoryCallback
