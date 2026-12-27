import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Native.Proofs.Outer.Host
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Native.Proofs.Outer.Price
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Native.Proofs.Outer.Reports
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Join
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.PostReport
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.ReaderJoin

/-!
# The reserved outer block

The reserved reader runs the joint outer batch after the sparse draw. Its equality draw tests
the lane residuals of the joint witness. The rest of the batch hosts the sparse members. The
continuation after the outer report tests the slot input, coverage, the advice tensors and the
last opening. These facts fix every output of the batch. On a datum with the original cells of
the sheets, the joint witness is the indexed outer witness of the sheets.

## Main results

* `aligned_joint_bind_checked`: a checked joint batch and continuation give a checked run.
* `joint_report`: the run after the exponent split tests the lane residuals.
* `outer_checked`: the reserved reader tests `LaneResidualZero`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedNative.OuterBlock

open Interactive Interaction PFunctor Verifier Verifier.Transcript Hosted Integer
  Integer.Bridge
open Integer.Records (SparseOutput SparsePlan SparseShape sparseDraw sparseDrawProtocolSpec)
open CrossingRegistration CrossingRegistration.IntegerHost ReservedExtraction
open CrossingRegistration.AdmittedShape (Auxiliary)
open Ledger Ledger.Epoch1
open Router.Slots (Checked Errors)
open PathBudget (atNode)
open Spec.Epoch1 (Instance Shape)
open Obligations (ChunksHold LaneResidualZero)
open OuterPrice (jointRows)

local notation "replay" => CrossingRegistration.AdmittedShape.replay

section Carry

variable {B : OracleBundle}

/-- **A checked joint batch and a checked continuation give a checked run.** The joint outer
batch runs on member shapes that equal the public windows. A checked continuation follows it.
The whole run is then checked at the ledger prices of the batch and the continuation. Read the
Lean as follows. `same` aligns the member shapes `shapes` with the public windows `shapes'`.
`prices` says that the nodes `ns` carry the prices of the joint rows. `start` asks for a batch
certificate at the equality draw price and the host price. `rest` asks for a continuation
certificate at the nodes `later`, starting from the batch assertion `mid`. -/
theorem aligned_joint_bind_checked {X : Type} {t : ℕ} {shapes shapes' : List MemberShape}
    (same : shapes = shapes') (first : Script B B X (CoverageJoin.outerMoves t shapes).spec)
    (b : Moves) (next : X → Script B .empty Unit b.spec) (d : B.Data) (state : Prop)
    (mid : X → B.Data → Prop) (ns later : List Node)
    (prices : ns.map (·.price.error) = (jointRows t shapes').map (·.2.price.error))
    (start : ∀ err : Errors (CoverageJoin.outerMoves t shapes).spec,
      err ⟨.inl ⟨⟩, rfl⟩ = nodeError (6 + t) →
      (∀ tau, errChild oracleRoles err tau = hostRbrError (outerShape t) shapes) →
      @Checked B B X (OracleProtocolSpec.challenge (Fin (6 + t) → F128)
        (hostProtocolSpec (outerShape t) shapes)) inferInstance first d state mid err)
    (rest : ∀ tr, let r := first.eval d tr
      @Checked B .empty Unit b.spec ⟨b.uniform⟩ (next r.2.1) r.2.2 (mid r.2.1 r.2.2)
        (fun _ _ => True) (atNode b.uniform later)) :
    let a := CoverageJoin.outerMoves t shapes'
    @Checked B .empty Unit (a.followedBy b).spec ⟨(a.followedBy b).uniform⟩
      ((CoverageJoin.align (congrArg (fun sh => (CoverageJoin.outerMoves t sh).spec) same)
        first).bind next) d state (fun _ _ => True) (atNode (a.followedBy b).uniform (ns ++ later))
    := by
  intro a
  subst same
  let ua : Choreo.HasUniformChallenges a.spec := ⟨a.uniform⟩
  let ub : Choreo.HasUniformChallenges b.spec := ⟨b.uniform⟩
  have size : ns.length = 2 + hostRounds (outerShape t) shapes := by
    have lengths := congrArg List.length prices
    simp only [List.length_map, jointRows, BytecodeRows.hostRows, BytecodeRows.roundNodes,
      List.length_cons, List.length_zipIdx, List.length_ofFn] at lengths
    omega
  obtain ⟨root, child⟩ := OuterPrice.joint_rate t shapes a.uniform ns later prices
  have begin : Checked first d state mid (atNode a.uniform (ns ++ later)) :=
    CrossingRegistration.rbrTree_change_sampler (start _ root child)
  have cert := Checked.bind_evaluated (s := first) (k := next) (post := fun _ _ => True)
    (cost := atNode b.uniform ((ns ++ later).drop (2 + hostRounds (outerShape t) shapes))) begin
    (fun tr _ => by
      rw [List.drop_left' size]
      exact rest tr)
  erw [ReservedExtraction.Prefix.atNode_append_eq (ReservedExtraction.Prefix.cut_of_count
    (ReservedExtraction.Prefix.count_outerMoves t shapes) b.spec) a.uniform b.uniform
    (a.followedBy b).uniform (ns ++ later)]
  exact CrossingRegistration.rbrTree_change_sampler (p := a.spec.append fun _ => b.spec)
    (u := @Choreo.HasUniformChallenges.append a.spec (fun _ => b.spec) ua (fun _ => ub))
    (v := ⟨(a.followedBy b).uniform⟩) cert

end Carry

section Report

variable {s : Shape} {i : Instance s} {cursor : Integer.LaneCursor} {π : ℕ → ℕ}
    (k : PackedInput.Input i) (a : Auxiliary)
    (route : UnreservedVerifier.Route)

local notation "reader" => SparseReport.selected k.u k.v k.a
local notation "setup" => FrontPacking.Host.setup k.host
local notation "stage" => CommittedFront.stage (FrontPacking.front k.u k.v k.a)
local notation "conf" => FrontPacking.Host.bytecode_configuration k.host

/-- **The run after the exponent split tests the lane residuals.** Take a datum with the
original cells of one-hot sheets. The sparse draw keeps the datum. The joint batch then tests
the lane residuals of its witness, and the continuation fixes every output of the batch.
`crates/binary-jolt-verifier/src/verifier/outer.rs::verify_outer_stream` -/
theorem joint_report (w : s.Sheets) (_chunks : ChunksHold i w) (e : (reader).bundle.Data)
    (_original : (reader).queries.original.f e = k.read w)
    (result : (stage).Stage × (stage).Split) :
    let plan := k.u.sparse k.a.levels
    let steps := SparseReport.splitMoves setup plan
    let r := replay i a
    @Checked (reader).bundle .empty Unit steps.spec ⟨steps.uniform⟩
      (SparseReport.afterSplit setup conf π route k.seed (k.u.pinned k.v k.a) result) e
      (∀ row cycle, Protocol.Tables.laneResidual Protocol.Encoding.theta
        (jointWitness (setup).placed e) row cycle = 0) (fun _ _ => True)
      (atNode steps.uniform ((reservedNodes s).drop (r.frontEvents.flatMap Event.nodes).length))
    := by
  intro plan steps r
  let pinned := k.u.pinned k.v k.a
  let same := congrArg (fun shape : SparseShape => sparseDrawProtocolSpec shape.drawCount)
    (pinned_shape pinned result.2)
  let draw := sparseDraw (stage).Stage (reader).bundle
    ((stage).sparseShape result.2).drawCount result.1
  refine Prefix.carry_evaluated (Moves.batch (sparseDrawProtocolSpec plan.shape.drawCount))
    (SparseReport.reportMoves setup plan) (CoverageJoin.align same draw)
    (SparseReport.afterDraw setup conf π route k.seed pinned result.2) e _ _
    (ReservedExtraction.Prefix.cut_of_count (ReservedExtraction.Prefix.count_sparseDraw _) _) ?_
  intro tr y
  have kept : y.2.2 = e := by
    have eq := CoverageJoin.align_eval same draw e tr
    have kept := sparse_eval (bundle := (reader).bundle) result.1 e
      ((stage).sparseShape result.2).drawCount
      ((congrArg (fun w => OracleTranscript w) same).mpr tr)
    exact congrArg Prod.snd (congrArg Prod.snd (eq.trans kept))
  rw [kept]
  let x := y.2.1
  let sparse := Prologue.ofSparse (reader).queries result.2 x
  obtain ⟨ns, prices, ledger⟩ := OuterPrice.joint_ledger k a
  erw [ledger]
  refine aligned_joint_bind_checked (prologue_windows pinned (reader).queries result.2 x)
    (CoverageJoin.joint setup sparse) (ReboundCoverage.moves setup)
    (ReboundCoverage.afterReport setup conf π route k.seed result.2 x) e _
    (fun z f => PostReport.Facts k result.2 x z f) ns _ prices ?_ ?_
  · intro err root child
    obtain ⟨ms, agree, terms, outputs⟩ := OuterReports.member_outputs setup result.2 x e
    exact OuterHost.joint_checked setup sparse e ms agree (fun _ => terms _) _
      (fun tau z facts => ⟨OuterReports.native_values setup result.2 x tau z e facts.1,
        outputs z facts.2.1 facts.2.2.1 facts.2.2.2⟩) err root child
  intro t
  have held : (CoverageJoin.joint setup sparse).eval e t |>.2.2 = e :=
    SparseReport.joint_data setup sparse e _
  simp only []
  rw [held]
  exact PostReport.afterReport_checked k a π route conf e result.2 x _

/-- **The selected run tests the lane residuals.** Take a datum with the original cells of the
sheets. Let the lane residuals of the joint witness give the state. Then the selected run tests
the state. -/
theorem outer_carries (w : s.Sheets) (chunks : ChunksHold i w) (state : Prop)
    (lanes : ∀ e : (reader).bundle.Data, (reader).queries.original.f e = k.read w →
      (∀ row cycle, Protocol.Tables.laneResidual Protocol.Encoding.theta
        (jointWitness (setup).placed e) row cycle = 0) → state) :
    let m := SparseReport.moves k.host
    @Checked (stage).bundle .empty Unit m.spec ⟨m.uniform⟩
      (SparseReport.run k.host π route k.seed) (k.read w) state (fun _ _ => True)
      (atNode m.uniform (reservedNodes s)) := by
  intro m
  let a : Auxiliary := ⟨⟨0, 0⟩, 0, []⟩
  let plan := k.u.sparse k.a.levels
  let rest := SparseReport.splitMoves setup plan
  refine Prefix.carry_evaluated (reader).moves rest (reader).first
    (SparseReport.afterSplit setup conf π route k.seed (k.u.pinned k.v k.a)) (k.read w) state
    (reservedNodes s) (front_nodes_cut k a rest.spec) ?_
  intro tr result
  have original : (reader).queries.original.f result.2.2 = k.read w :=
    SparseReport.first_original (input := k.u) (valid := k.v) (arithmetic := k.a) (k.read w) tr
  let _ : Choreo.HasUniformChallenges rest.spec := ⟨rest.uniform⟩
  exact (joint_report k a route w chunks result.2.2 original result.2.1).weaken
    (lanes _ original) (fun _ _ h => h)

end Report

/-- Zero lane residuals stay zero after a reindexing of the cycle coordinate. -/
private theorem transfer_lanes {t u : ℕ} {x : Fin 448 → Fin t → F128}
    {y : Fin 448 → Fin u → F128} (time : t = u) (same : HEq x y)
    (valid : ∀ row cycle, Protocol.Tables.laneResidual Protocol.Encoding.theta y row cycle = 0) :
    ∀ row cycle, Protocol.Tables.laneResidual Protocol.Encoding.theta x row cycle = 0 := by
  subst u
  obtain rfl := eq_of_heq same
  exact valid

/-- On a datum with the original cells of the sheets, the joint witness is the indexed outer
witness of the sheets. Its zero lane residuals are those of the sheets. -/
private theorem lanes_of_joint {s : Shape} (on : s.placement.integer ≠ none)
    (cursor : Integer.LaneCursor) (i : Instance s) (d : (Commitment.Bundle s).Data)
    (e : (SparseReport.selected (PublicVerifier.input on i cursor).u
      (PublicVerifier.input on i cursor).v (PublicVerifier.input on i cursor).a).bundle.Data)
    (original : (SparseReport.selected (PublicVerifier.input on i cursor).u
      (PublicVerifier.input on i cursor).v
      (PublicVerifier.input on i cursor).a).queries.original.f e =
        (PublicVerifier.input on i cursor).read d.2)
    (zero : ∀ row cycle, Protocol.Tables.laneResidual Protocol.Encoding.theta
      (jointWitness (FrontPacking.Host.setup (PublicVerifier.input on i cursor).host).placed e)
        row cycle = 0) :
    LaneResidualZero i d := by
  let k := PublicVerifier.input on i cursor
  have back : FrontPacking.originalSheets (u := k.u) (v := k.v) (a := k.a) i k.frame
      (SparseReport.selected k.u k.v k.a).queries e = d.2 :=
    PublicVerifier.sheets_cast_eq
      (k.u.sheets.trans (congrArg (fun f : Spec.Epoch1.PlacedHeader => f.placement.logSheets)
        k.frame))
      (k.u.time.trans (congrArg Spec.Epoch1.PlacedHeader.logT k.frame))
      ((SparseReport.selected k.u k.v k.a).queries.original.f e) d.2
      ((heq_of_eq original).trans (k.original d.2))
  obtain ⟨_, _, _, witness⟩ := (congrArg (PublicVerifier.JointAt k e) back).mp (k.selected.joint e)
  have identical := witness.trans (heq_of_eq (IndexedOuter.witness_eq i d).symm)
  have time := congrArg (fun a : Admitted => 2 ^ a.logT) k.selected.admitted
  exact transfer_lanes time.symm identical.symm zero

/-- **The reserved reader tests the zero lane residuals.** Take sheets with one-hot chunk
columns. At the public defaults, the reserved reader rejects sheets whose indexed outer witness
has a nonzero lane residual. A bad challenge is the only exception. Each conditional error is
at most its row of `reservedRate on`.
`crates/binary-jolt-verifier/src/verifier/outer.rs::verify_outer_stream` -/
theorem outer_checked {s : Shape} (on : s.placement.integer ≠ none) (cursor : Integer.LaneCursor)
    (π : ℕ → ℕ) (ρ : UnreservedVerifier.Route) (i : Instance s) (d : (Commitment.Bundle s).Data)
    (chunks : ChunksHold i d.2) :
    Checked (PublicVerifier.reservedRemaining on cursor π ρ i) d (LaneResidualZero i d)
      (fun _ _ => True) (reservedRate on) := by
  refine public_reserved_checked on cursor π ρ i d _ ?_
  let k := PublicVerifier.input on i cursor
  exact outer_carries k ρ d.2 chunks _
    (fun e original zero => lanes_of_joint on cursor i d e original zero)

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedNative.OuterBlock
