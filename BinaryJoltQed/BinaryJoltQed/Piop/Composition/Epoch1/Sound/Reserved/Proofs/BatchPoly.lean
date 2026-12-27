import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.BatchPoly.Cycle
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.BatchPoly.Slots
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.ReaderJoin
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Reading

/-!
# The chunk and bytecode facts on the reserved wire

The reserved reader tests one fixed polynomial of the trace sheet. The polynomial has degree at
most two in each slot variable. If it is zero, the chunks are one-hot, the first cycle starts at
the entry PC and the final row halts. Conversely, the sampled mirror, halt and entry conditions
make its sampled evaluation zero. The coverage draws keep the datum. The slot and cycle rounds
connect the fixed polynomial to its evaluation at the slot and cycle points. The memory suffix
tests the router facts there.

## Main results

* `poly_through_coverage`: coverage and the rest of the wire test that the polynomial is zero.
* `batch_facts_of_reading`: the facts on a datum with the original cells of the sheets give
  `ChunksHold` and `BytecodeHolds`.
* `batch_facts_checked`: the reserved reader tests `ChunksHold` and `BytecodeHolds`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.BatchPoly

open Interactive Interaction PFunctor Verifier.Transcript Hosted Integer Integer.Bridge
open MvPolynomial
open Integer.Records (SparseOutput)
open CrossingRegistration CrossingRegistration.IntegerHost
open CrossingRegistration.AdmittedShape (Auxiliary)
open Ledger Ledger.Epoch1
open Router.Slots (Checked restrictSlots)
open Commitment (reader)
open PathBudget (atNode coverageUniform)
open Memory.Bytecode (configuredHaltCheck entryResidualAt)
open Obligations (ChunksHold BytecodeHolds)

local notation "replay" => CrossingRegistration.AdmittedShape.replay
local notation "rows" => PublicRows.rows

/-- **The chunk and bytecode facts on the trace of a bridge datum.** The chunks of the trace
are one-hot. The first cycle starts at the entry PC, and the final public row halts.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::check_public_halt` -/
abbrev BatchFacts {O : OracleBundle} (b : BridgeView O) (d : O.Data) : Prop :=
  Protocol.ChunksOneHot b.admitted.widths (fieldTable (b.trace d)) ∧
    Protocol.EntryPc b.admitted.widths (fieldTable (b.trace d)) b.bytecode.pub ∧
    Constraints.Run.FinalRowHalts b.bytecode.configuration b.admitted.widths b.bytecode.pub
      b.admitted.statement.panic

section Coverage

variable {s : Spec.Epoch1.Shape} (i : Spec.Epoch1.Instance s) (a : Auxiliary)
    {B : OracleBundle} {v : BridgeView B} {p : Placement (committedTable v)}
    (front : IntegerLayout p) (fit : BridgeShape p)
    (frame : p.frame = i.frame) (admitted : v.admitted = (reader i).admitted)
    (pointer : ℕ → ℕ) (route : Straddle.Family → ℕ → ℕ)
    (c : PointerCertificateView v) (access : FrontAccess front) (seed d : B.Data)
    (occupied : (replay i a).reserved = some (AdmittedShape.bridgeOf
      (registeredWindows v (Integer.Bridge.readPlan v) front.front.endpoints)))
    (poly : MvPolynomial (Fin 17 ⊕ Fin v.admitted.logT) F128) (deg : ∀ j, poly.degreeOf j ≤ 2)
    (vanish : ∀ x t, Configured.RouterMirrors (v.trace d) x t →
      configuredHaltCheck v.admitted v.bytecode = true →
      entryResidualAt v.admitted (v.trace d) (x ∘ Router.Slots.bitSlot) = 0 →
      eval (Sum.elim x t) poly = 0)

include frame admitted occupied deg vanish in
/-- **The slot exchange after coverage tests the polynomial.** Every coverage output runs the
grouped exchange. The exchange restricts the polynomial at the slot point of the callback input.
The callback makes that restriction vanish. The price is that of the fixed pointer tests.
`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream` -/
theorem poly_after_coverage (cov : Coverage v) :
    let r := replay i a
    let pre := (r.frontEvents ++ r.outerEvents).flatMap Event.nodes ++
      (rows r.slotEvents).map Prod.snd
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
  exact poly_through_exchange v.bytecode d (atNode tail.uniform ns) (Batches.discard B ()) a i
    frame (congrArg Option.isSome front.selected) (CoveredCycles.closing front pointer route cov)
    (AdmittedShape.coverage_active front pointer cov)
    (GroupedSlots.coverage_prefix front pointer cov)
    poly (fun j => deg (.inl j)) (CoveredCycles.run front fit pointer route cov c access seed)
    (fun xs out => slot_callback_restricts i a front fit frame admitted pointer route cov c access
      seed d xs out occupied poly deg vanish)

include frame admitted occupied deg vanish in
/-- **Coverage and the rest of the wire test the polynomial.** The coverage draws keep the
datum. The polynomial is therefore the same for every coverage output. The price is that of
`coverage_preserves_fixed_tests`.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::register_integer` -/
theorem poly_through_coverage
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
    coverage_price_split v.logRecords v.registration.endpointCount tail.uniform w.uniform]
  refine SlotCarry.fixed_through_bind d _ _ (coverageProtocol v v.registration.endpointValues)
    (fun cov => CoveredCycles.afterCoverage front fit pointer route cov c access seed) _ ?_ ?_
  · intro tr
    rw [ReboundCoverage.draws]
  · exact fun cov => poly_after_coverage i a front fit frame admitted pointer route c access
      seed d occupied poly deg vanish cov

end Coverage

section Report

variable {s : Spec.Epoch1.Shape} {i : Spec.Epoch1.Instance s} {cursor : Integer.LaneCursor}
    {π : ℕ → ℕ}
    (k : PackedInput.Input i) (a : Auxiliary) (route : UnreservedVerifier.Route)

local notation "reader" => SparseReport.selected k.u k.v k.a
local notation "setup" => FrontPacking.Host.setup k.host
local notation "stage" => CommittedFront.stage (FrontPacking.front k.u k.v k.a)
local notation "conf" => FrontPacking.Host.bytecode_configuration k.host

/-- **The continuation after the sparse report tests the batch facts.** Rebinding changes the
endpoint values but not the trace sheet. By `chunk_entry_polynomial`, a zero polynomial on that
sheet gives the facts. The sampled conditions give a zero evaluation of the polynomial. -/
theorem report_batch_facts (d : (reader).bundle.Data) (split : (stage).Split)
    (x : SparseOutput (stage).Stage ((stage).sparseShape split).drawCount)
    (output : HostOutput (outerShape (setup).bridge.logT)
      (Prologue.ofSparse (reader).queries split x).batch.shapes) :
    let r := replay i a
    let before := (r.frontEvents ++ r.outerEvents).flatMap Event.nodes
    let tail := ReboundCoverage.moves setup
    @Checked (reader).bundle .empty Unit tail.spec ⟨tail.uniform⟩
      (ReboundCoverage.afterReport setup conf π route k.seed split x output) d
      (BatchFacts k.host.bridge d) (fun _ _ => True)
      (atNode tail.uniform ((reservedNodes s).drop before.length)) := by
  intro r before tail
  let reb := (setup).rebind split x output
  let view := reb.order.registeredView
  let fit := CoverageJoin.reboundShape setup conf split x output
  let actual := ReboundCoverage.actualSpec reb.layout
  let u : Choreo.HasUniformChallenges actual :=
    ⟨(coverageUniform view.logRecords view.registration.endpointCount).append
      fun _ => (CoveredCycles.moves reb.layout).uniform⟩
  have present := (AdmittedShape.registered_coverage i a reb.layout d k.selected.frame
    k.plan k.layout π ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩).1
  obtain ⟨poly, deg, recover, vanish⟩ :=
    NativeObligations.chunk_entry_polynomial view.bytecode (view.trace d)
  let script := ReboundCoverage.bindCoverage reb.layout fit π route reb.certificate reb.access
    k.seed
  have cert := poly_through_coverage (u := u) i a reb.layout fit k.selected.frame
    k.selected.admitted π route reb.certificate reb.access k.seed d present poly deg vanish
  have same := ReboundCoverage.schedule reb.layout k.seed
  exact checked_of_wire_eq same.symm ⟨tail.uniform⟩ u (CoverageJoin.align same script) script
    d d ((reservedNodes s).drop before.length)
    (fun tr => congrArg Prod.fst (CoverageJoin.align_eval same script d tr))
    (cert.weaken recover (fun _ _ h => h))

end Report

section Reading

variable {s : Spec.Epoch1.Shape}

/-- **The batch facts on the reader's datum give the chunk and bytecode conclusions.** Take a
datum whose original cells are the sheets. A reading of the sheets has the same pointer cells.
Its trace is sheet zero, with the dimensions, rows and configuration of the instance. -/
theorem batch_facts_of_reading (on : s.placement.integer ≠ none) (cursor : Integer.LaneCursor)
    (π : ℕ → ℕ) (i : Spec.Epoch1.Instance s) (w : s.Sheets) :
    let k := PublicVerifier.input on i cursor
    ∀ e, (SparseReport.selected k.u k.v k.a).queries.original.f e = k.read w →
      BatchFacts k.host.bridge e → ChunksHold i w ∧ BytecodeHolds i w := by
  intro k e original facts
  obtain ⟨r⟩ := exists_reader_reading on cursor π i w
  let b := k.host.bridge
  have trace : b.trace e = _ := reader_trace on cursor π i w r e original
  unfold BatchFacts at facts
  rw [trace] at facts
  obtain ⟨hot, entry, halt⟩ := NativeObligations.reindex_batch_facts b.bytecode r.1.logT.symm
    r.1.widths.symm r.1.rows (w ⟨0, Nat.two_pow_pos _⟩) facts
  have configuration : b.bytecode.configuration = _ := r.1.configuration
  rw [configuration, k.selected.admitted, (Commitment.reader i).panic] at halt
  obtain ⟨_, j, final, valid⟩ := halt
  refine ⟨hot, entry, ?_⟩
  intro k' hk
  obtain rfl := Option.some.inj (hk.symm.trans final)
  exact valid

end Reading

/-- **The reserved reader tests the chunk and bytecode conclusions.** The reserved wire tests
the batch facts on every datum after the sparse report. A datum with the original cells of the
sheets gives `ChunksHold` and `BytecodeHolds`.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::check_public_halt` -/
theorem batch_facts_checked {s : Spec.Epoch1.Shape} (on : s.placement.integer ≠ none)
    (cursor : Integer.LaneCursor) (π : ℕ → ℕ) (ρ : UnreservedVerifier.Route)
    (i : Spec.Epoch1.Instance s) (d : (Commitment.Bundle s).Data) :
    Checked (PublicVerifier.reservedRemaining on cursor π ρ i) d
      (ChunksHold i d.2 ∧ BytecodeHolds i d.2) (fun _ _ => True) (reservedRate on) := by
  refine public_reserved_checked on cursor π ρ i d _ ?_
  let k := PublicVerifier.input on i cursor
  exact selected_carries k ⟨⟨0, 0⟩, 0, []⟩ ρ d.2 _ (BatchFacts k.host.bridge)
    (report_batch_facts k _ ρ) (batch_facts_of_reading on cursor π i d.2)

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.BatchPoly
