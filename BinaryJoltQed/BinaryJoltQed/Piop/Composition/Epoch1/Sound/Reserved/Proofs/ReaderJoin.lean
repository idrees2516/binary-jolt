import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Coverage
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.FrontCount
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.OuterCount
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.PostReport
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Prefix

/-!
# The public reserved reader through the cycle join

The front determines the auxiliary oracle and the sparse report determines the
endpoint values. The one-hot and parity tests depend only on the original sheet
cells. Hence both assertions hold for every agreeing reading, as they do for that report.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction

open Interactive Interaction PFunctor Verifier.Transcript Hosted Integer Integer.Bridge
open Integer.Records (SparseOutput)
open CrossingRegistration CrossingRegistration.IntegerHost
open CrossingRegistration.AdmittedShape (Auxiliary frontOf)
open Ledger Ledger.Epoch1
open Router.Slots (Checked)
open Spec.Epoch1 (Shape Instance)
open PathBudget (atNode)
open private membership_iff from BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Join

variable {s : Shape} {i : Instance s} {cursor : Integer.LaneCursor} {π : ℕ → ℕ}
    (k : PackedInput.Input i)
    (a : Auxiliary) (route : UnreservedVerifier.Route)

local notation "reader" => SparseReport.selected k.u k.v k.a
local notation "setup" => FrontPacking.Host.setup k.host
local notation "stage" => CommittedFront.stage (FrontPacking.front k.u k.v k.a)
local notation "conf" => FrontPacking.Host.bytecode_configuration k.host

/-- **The ledger after the sparse report.** The first position after the outer terminal
message is the membership point. At zero dimension it is the vector of gather
coefficients. -/
theorem report_nodes_cut :
    let r := CrossingRegistration.AdmittedShape.replay i a
    let plan := k.u.sparse k.a.levels
    let sparse := if plan.shape.drawCount = 0 then 0 else 1
    let joint := 2 + hostRounds (outerShape (setup).bridge.logT) (sparseWindows plan.shape)
    (((reservedNodes s).drop (r.frontEvents.flatMap Event.nodes).length).drop sparse).drop joint =
      (reservedNodes s).drop ((r.frontEvents ++ r.outerEvents).flatMap Event.nodes).length := by
  intro r plan sparse joint
  have front : r.front = some (frontOf s a k.a.plan) := by
    erw [ReplayShape.front, FrontCount.selected_bridge_table k a]
  erw [List.drop_drop, List.drop_drop, List.flatMap_append, List.length_append,
    OuterCount.outer_charged_length k a front]

/-- **The arithmetic front has a fixed ledger cut.** Every arithmetic branch uses the same
number of charged positions. -/
theorem front_nodes_cut (q : OracleProtocolSpec) :
    PathBudget.ChallengeSplit (reader).moves.spec q
      ((CrossingRegistration.AdmittedShape.replay i a).frontEvents.flatMap Event.nodes).length := by
  obtain ⟨_, names⟩ := FrontCount.selected_identifiers k
  rw [FrontCount.front_charged_length k a]
  exact Prefix.cut_at_spelled_phase names q

/-- Registration uses the layout of the public plan even when every reported
endpoint is false. Binding these values changes neither of the two tests. -/
private theorem reported (d : (reader).bundle.Data) (split : (stage).Split)
    (x : SparseOutput (stage).Stage ((stage).sparseShape split).drawCount)
    (output : HostOutput (outerShape (setup).bridge.logT)
      (Prologue.ofSparse (reader).queries split x).batch.shapes) :
    let r := CrossingRegistration.AdmittedShape.replay i a
    let before := (r.frontEvents ++ r.outerEvents).flatMap Event.nodes
    let tail := ReboundCoverage.moves setup
    let b := k.host.bridge
    @Checked (reader).bundle .empty Unit tail.spec ⟨tail.uniform⟩
      (ReboundCoverage.afterReport setup conf π route k.seed split x output) d
      (b.pointer.OneHot b.live d ∧ ParityCoverage b d) (fun _ _ => True)
      (atNode tail.uniform ((reservedNodes s).drop before.length)) := by
  intro r before tail b
  let reb := (setup).rebind split x output
  let view := reb.order.registeredView
  let fit := CoverageJoin.reboundShape setup conf split x output
  let actual := ReboundCoverage.actualSpec reb.layout
  let u : Choreo.HasUniformChallenges actual :=
    ⟨(PathBudget.coverageUniform view.logRecords view.registration.endpointCount).append
      fun _ => (CoveredCycles.moves reb.layout).uniform⟩
  have present := (AdmittedShape.registered_coverage i a reb.layout d k.selected.frame
    k.plan k.layout π ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩).1
  let script := ReboundCoverage.bindCoverage reb.layout fit π route reb.certificate reb.access k.seed
  have cert := coverage_preserves_fixed_tests (u := u) i a reb.layout fit k.selected.frame k.selected.admitted
    π route reb.certificate reb.access k.seed d present
  have same := ReboundCoverage.schedule reb.layout k.seed
  exact checked_of_wire_eq same.symm ⟨tail.uniform⟩ u (CoverageJoin.align same script) script d d
    ((reservedNodes s).drop before.length)
    (fun tr => congrArg Prod.fst (CoverageJoin.align_eval same script d tr))
    (cert.weaken (fun h => h.1) (fun _ _ ok => ok))

/-- **A test after the sparse report passes through the selected prefix.** Let every
continuation after the report test a property of its datum. Let the property on a datum with the
original cells of the sheets give the state. Then the selected run tests the state. The
evaluated arithmetic output, not the seed, fixes the datum of the continuation. -/
theorem selected_carries (w : s.Sheets) (state : Prop) (fact : (reader).bundle.Data → Prop)
    (after : ∀ (d : (reader).bundle.Data) (split : (stage).Split)
      (x : SparseOutput (stage).Stage ((stage).sparseShape split).drawCount)
      (output : HostOutput (outerShape (setup).bridge.logT)
        (Prologue.ofSparse (reader).queries split x).batch.shapes),
      let r := CrossingRegistration.AdmittedShape.replay i a
      let before := (r.frontEvents ++ r.outerEvents).flatMap Event.nodes
      let tail := ReboundCoverage.moves setup
      @Checked (reader).bundle .empty Unit tail.spec ⟨tail.uniform⟩
        (ReboundCoverage.afterReport setup conf π route k.seed split x output) d
        (fact d) (fun _ _ => True) (atNode tail.uniform ((reservedNodes s).drop before.length)))
    (read : ∀ d, (reader).queries.original.f d = k.read w → fact d → state) :
    let m := SparseReport.moves k.host
    @Checked (stage).bundle .empty Unit m.spec ⟨m.uniform⟩
      (SparseReport.run k.host π route k.seed) (k.read w) state (fun _ _ => True)
      (atNode m.uniform (reservedNodes s)) := by
  intro m
  let plan := k.u.sparse k.a.levels
  let rest := SparseReport.splitMoves setup plan
  let pinned := k.u.pinned k.v k.a
  refine Prefix.carry_evaluated (reader).moves rest (reader).first
    (SparseReport.afterSplit setup conf π route k.seed pinned) (k.read w) state (reservedNodes s)
    (front_nodes_cut k a rest.spec) ?_
  intro tr result
  have original : (reader).queries.original.f result.2.2 = k.read w :=
    SparseReport.first_original (input := k.u) (valid := k.v) (arithmetic := k.a) (k.read w) tr
  refine Prefix.report_preserves_data setup conf π route k.seed pinned result.2.2 state _ result.2.1 ?_
  intro x output tail sparse joint
  erw [report_nodes_cut k a]
  let _ : Choreo.HasUniformChallenges (ReboundCoverage.moves setup).spec := ⟨tail.uniform⟩
  exact (after result.2.2 result.2.1.2 x output).weaken (read _ original) (fun _ _ h => h)

/-- Registering the endpoints keeps the record placement. Class membership is therefore
unchanged. -/
private theorem membership_of_registered {B : OracleBundle} {view : BridgeView B}
    {plan : CyclePlan view} {claims : MEndpoints} (order : EndpointOrder plan claims)
    (d : B.Data) (member : MembershipHolds order.registeredView d) : MembershipHolds view d := by
  rw [membership_iff] at member ⊢
  simp only [EndpointOrder.registeredView, EndpointOrder.registration, BridgeView.recordBit,
    BridgeView.pointerIndicator, BridgeView.nativeSource, Registration.recordCode] at member ⊢
  exact member

/-- Transport class membership through the selected prefix. The suffix after the report
proves it on the reported data, together with the pointer and parity tests. -/
private theorem membership_selected (w : s.Sheets) (_chunks : Obligations.ChunksHold i w)
    (state : Prop)
    (read : ∀ d, (reader).queries.original.f d = k.read w →
      k.host.bridge.pointer.OneHot k.host.bridge.live d → ParityCoverage k.host.bridge d →
      MembershipHolds k.host.bridge d → state) :
    let m := SparseReport.moves k.host
    @Checked (stage).bundle .empty Unit m.spec ⟨m.uniform⟩
      (SparseReport.run k.host π route k.seed) (k.read w) state (fun _ _ => True)
      (atNode m.uniform (reservedNodes s)) := by
  intro m
  let aux : Auxiliary := ⟨⟨0, 0⟩, 0, []⟩
  let plan := k.u.sparse k.a.levels
  let rest := SparseReport.splitMoves setup plan
  let pinned := k.u.pinned k.v k.a
  refine Prefix.carry_evaluated (reader).moves rest (reader).first
    (SparseReport.afterSplit setup conf π route k.seed pinned) (k.read w) state (reservedNodes s)
    (front_nodes_cut k aux rest.spec) ?_
  intro tr result
  have original : (reader).queries.original.f result.2.2 = k.read w :=
    SparseReport.first_original (input := k.u) (valid := k.v) (arithmetic := k.a) (k.read w) tr
  refine Prefix.report_preserves_data setup conf π route k.seed pinned result.2.2 state _ result.2.1 ?_
  intro x output tail sparse joint
  erw [report_nodes_cut k aux]
  let _ : Choreo.HasUniformChallenges (ReboundCoverage.moves setup).spec := ⟨tail.uniform⟩
  have facts := PostReport.afterReport_checked k aux π route conf result.2.2 result.2.1.2 x
    output
  refine (checked_and (reported k aux route result.2.2 result.2.1.2 x output)
    fun _ => facts).weaken (fun held => read _ original held.1.1 held.1.2
      (membership_of_registered _ result.2.2 held.2.2.1.2)) (fun _ _ h => h)

/-- The common certificate on the public defaults. Every reading uses exactly
the original cells retained by the arithmetic reader. -/
theorem pointer_parity_checked (on : s.placement.integer ≠ none) (cursor : Integer.LaneCursor)
    (π : ℕ → ℕ) (ρ : UnreservedVerifier.Route) (i : Instance s) (d : (Commitment.Bundle s).Data) :
    Checked (PublicVerifier.reservedRemaining on cursor π ρ i) d
      (∀ r : ReaderReading on cursor π i d.2, r.1.Pointers ∧ r.1.Parity) (fun _ _ => True)
      (reservedRate on) := by
  refine public_reserved_checked on cursor π ρ i d _ ?_
  let k := PublicVerifier.input on i cursor
  let b := k.host.bridge
  refine selected_carries k ⟨⟨0, 0⟩, 0, []⟩ ρ d.2 _
    (fun e => b.pointer.OneHot b.live e ∧ ParityCoverage b e) (reported k _ ρ) ?_
  intro e original pair r
  have tests := reading_inherits_tests r e original pair.1 pair.2
  exact ⟨tests.1, tests.2.1⟩

/-- Class membership for every reading. The pointer `π` and the crossing route `ρ` are
arbitrary. Only the block wrapper chooses the public defaults. The tested assertion is that,
with one-hot chunks, every reading of the reserved reader satisfies class membership. Each
reading takes membership from the reported data, which the suffix after the report tests.
`Checked` is a round-by-round tree. If the assertion fails, the verifier accepts only after a bad
challenge. Given the transcript before it, each challenge is bad with probability at most
`reservedRate on` at its node. An overall bound needs the sum along the path and a union bound. -/
theorem membership_checked (on : s.placement.integer ≠ none) (cursor : Integer.LaneCursor)
    (π : ℕ → ℕ) (ρ : UnreservedVerifier.Route) (i : Instance s) (d : (Commitment.Bundle s).Data) :
    Checked (PublicVerifier.reservedRemaining on cursor π ρ i) d
      (Obligations.ChunksHold i d.2 → ∀ r : ReaderReading on cursor π i d.2, r.1.Membership)
      (fun _ _ => True) (reservedRate on) := by
  by_cases chunks : Obligations.ChunksHold i d.2
  · refine public_reserved_checked on cursor π ρ i d _ ?_
    refine membership_selected (PublicVerifier.input on i cursor) ρ d.2 chunks _ ?_
    intro e original hot parity member _ r
    exact (reading_inherits_tests r e original hot parity).2.2 member
  · exact (pointer_parity_checked on cursor π ρ i d).weaken (fun _ held => (chunks held).elim)
      (fun _ _ ok => ok)

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction
