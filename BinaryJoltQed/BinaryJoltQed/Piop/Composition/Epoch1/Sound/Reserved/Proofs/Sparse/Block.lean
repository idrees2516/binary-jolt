import BinaryJoltQed.Piop.Composition.Configured.Proofs.Integer.SparseSound
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Native.Proofs.Outer.Block
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Reading
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.ReaderJoin
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Sparse.Draw
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Sparse.Endpoints
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Sparse.Host
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Sparse.Price

/-!
# The reserved sparse block

The reserved reader draws the sparse coefficients after the exponent split. The draw tests the
sparse relations of the packed records. If they fail, the sparse claims fail except with the
prologue loss. The joint outer batch then tests the member sums. The continuation after the
outer report fixes the member outputs and the sign-extension claims. So the reader rejects
false sparse claims, unless a bad challenge occurs. Each conditional error is at most its
reserved row.

The packed record checks give the sparse relations of every reading that reads the packed
bits. One-hot chunks, one-hot pointer digits and class membership make its record bits equal
the packed bits.

## Main results

* `sparse_report`: the run after the exponent split tests the claims of the front and the
  sparse relations.
* `sparse_carries`: the selected run tests the packed record checks.
* `sparse_checked`: the reserved reader tests the sparse relations of every reading.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.SparseBlock

open scoped ENNReal
open Interactive Interaction PFunctor Verifier Verifier.Transcript Hosted Integer
  Integer.Bridge Integer.Records
open CrossingRegistration CrossingRegistration.IntegerHost
open CrossingRegistration.AdmittedShape (Auxiliary)
open Ledger Ledger.Epoch1
open Router.Slots (Checked Errors)
open PathBudget (atNode)
open Spec.Epoch1 (Instance)
open Obligations (ChunksHold)

local notation "replay" => CrossingRegistration.AdmittedShape.replay

section Generic

variable {s : Spec.Epoch1.Shape} {i : Instance s} (k : PackedInput.Input i)

local notation "reader" => SparseReport.selected k.u k.v k.a
local notation "setup" => FrontPacking.Host.setup k.host
local notation "stage" => CommittedFront.stage (FrontPacking.front k.u k.v k.a)
local notation "conf" => FrontPacking.Host.bytecode_configuration k.host

/-- **The joint batch tests the sparse claims and the remaining claims of the front.** Its host
tests the member sums. If a sign-extension claim or a front claim fails, the reports after the
batch cannot hold.
`crates/binary-jolt-verifier/src/verifier/outer.rs::verify_outer_stream` -/
private theorem joint_sums {w : s.Sheets} {e : (reader).bundle.Data}
    (bits : SparseEndpoints.RecordBitsAgree k w e)
    (original : (reader).queries.original.f e = k.read w)
    (result : (stage).Stage × (stage).Split)
    (x : SparseOutput (stage).Stage ((stage).sparseShape result.2).drawCount)
    (err : Errors (OracleProtocolSpec.challenge (Fin (6 + (setup).bridge.logT) → F128)
      (hostProtocolSpec (outerShape (setup).bridge.logT)
        (Prologue.ofSparse (reader).queries result.2 x).batch.shapes)))
    (root : err ⟨.inl ⟨⟩, rfl⟩ = nodeError (6 + (setup).bridge.logT))
    (child : ∀ tau, errChild oracleRoles err tau = hostRbrError (outerShape (setup).bridge.logT)
      (Prologue.ofSparse (reader).queries result.2 x).batch.shapes) :
    @Checked (reader).bundle (reader).bundle _
      (OracleProtocolSpec.challenge (Fin (6 + (setup).bridge.logT) → F128)
        (hostProtocolSpec (outerShape (setup).bridge.logT)
          (Prologue.ofSparse (reader).queries result.2 x).batch.shapes)) inferInstance
      (CoverageJoin.joint setup (Prologue.ofSparse (reader).queries result.2 x)) e
      ((stage).remaining result.2 result.1 ((reader).queries.extend e) ∧
        ((stage).sparseShape result.2).SparseClaimsHold ((stage).sparseInput result.2)
        ((stage).sourcesForSparse ((stage).sparseShape result.2)
          ((reader).queries.extend e))
        (drawsOf ((stage).sparseShape result.2).drawCount x))
      (fun z f => PostReport.Facts k result.2 x z f) err := by
  let sparse := Prologue.ofSparse (reader).queries result.2 x
  let projected : SparseBatch (reader).bundle := ⟨sparse.batch.shapes,
    projectMembers (bundle := (reader).bundle) (extended := (stage).extended)
      (reader).queries.extend sparse.batch.members,
    sparse.batch.claims, sparse.batch.register, sparse.batch.terminal⟩
  have rep : projected.Represents ((stage).sparseShape result.2) ((stage).sparseInput result.2)
      ((stage).sourcesForSparse ((stage).sparseShape result.2) ∘ (reader).queries.extend)
      sparse.draws :=
    ⟨sparse.represents.1, fun z => sparse.represents.2 ((reader).queries.extend z)⟩
  have terms := fun tau => (integerMember_terms_agree
    (routedPart (bundle := (reader).bundle) (jointWitness (setup).placed) tau) projected.members
    (.outer _ _ _ sparse.draws projected (configured_routing (stage) result.2).1.valid rep)).1
  by_cases extra : (stage).remaining result.2 result.1 ((reader).queries.extend e) ∧
      ∀ c ∈ ((stage).sparseShape result.2).signExtensionClaims
        ((stage).sourcesForSparse ((stage).sparseShape result.2)
          ((reader).queries.extend e)) sparse.draws, c = 0
  · refine (SparseHost.sums_checked setup sparse e terms _
      (fun tau z facts => ⟨ReservedNative.OuterReports.native_values setup result.2 x tau z
        e facts.1,
        SparseEndpoints.hosted_outputs result.2 x z bits original facts⟩) err root child).weaken
      (fun held => ⟨extra.1, Configured.SparseSound.member_claims_hold sparse.represents
        ((reader).queries.extend e) held.2, extra.2⟩) (fun _ _ h => h)
  · refine Checked.impossible fun t facts => extra ?_
    erw [SparseReport.joint_data setup sparse e t] at facts
    exact ⟨SparseEndpoints.remaining_holds result.2 x _ bits original facts result.1,
      SparseEndpoints.signs_zero result.2 x _ bits original facts⟩

/-- **The run after the exponent split tests the claims of the front and the sparse relations.**
Take one-hot sheets. Take a datum with their original cells. The record bits in use are the bits
of the packed records. The sparse draw tests the relations at the datum. The joint batch
tests the member sums. The continuation fixes the member outputs, the sign-extension claims and
the remaining claims of the front.
`crates/binary-jolt-verifier/src/bitz/sparse.rs::SparsePrologue::verify` -/
theorem sparse_report {π : ℕ → ℕ} (a : Auxiliary) (route : UnreservedVerifier.Route)
    (w : s.Sheets) (_chunks : ChunksHold i w) (e : (reader).bundle.Data)
    (bits : SparseEndpoints.RecordBitsAgree k w e)
    (original : (reader).queries.original.f e = k.read w)
    (result : (stage).Stage × (stage).Split) :
    let plan := k.u.sparse k.a.levels
    let steps := SparseReport.splitMoves setup plan
    let r := replay i a
    @Checked (reader).bundle .empty Unit steps.spec ⟨steps.uniform⟩
      (SparseReport.afterSplit setup conf π route k.seed (k.u.pinned k.v k.a) result) e
      ((result.1, (reader).queries.extend e) ∈ (stage).beforePrologue result.2)
      (fun _ _ => True)
      (atNode steps.uniform ((reservedNodes s).drop (r.frontEvents.flatMap Event.nodes).length))
    := by
  intro plan steps r
  let pinned := k.u.pinned k.v k.a
  have shape := pinned_shape pinned result.2
  let same := congrArg (fun shape : SparseShape => sparseDrawProtocolSpec shape.drawCount) shape
  let draw := sparseDraw (stage).Stage (reader).bundle
    ((stage).sparseShape result.2).drawCount result.1
  let input := (stage).sparseInput result.2
  let sources := (stage).sourcesForSparse ((stage).sparseShape result.2)
    ((reader).queries.extend e)
  let held := (stage).remaining result.2 result.1 ((reader).queries.extend e)
  refine SparseDraw.bind_checked (Moves.batch (sparseDrawProtocolSpec plan.shape.drawCount))
    (SparseReport.reportMoves setup plan) (CoverageJoin.align same draw)
    (SparseReport.afterDraw setup conf π route k.seed pinned result.2) e _
    (fun y _ => held ∧ ((stage).sparseShape result.2).SparseClaimsHold input sources
      (drawsOf ((stage).sparseShape result.2).drawCount y)) _
    (ReservedExtraction.Prefix.cut_of_count (ReservedExtraction.Prefix.count_sparseDraw _) _) ?_ ?_
  · refine SparseDraw.draw_checked (congrArg SparseShape.drawCount shape) same result.1 _
      (((DrawProof.Test.fixed held).and (DrawProof.relations _ input sources
        (configured_routing (stage) result.2).1.valid)).congr
          (prologue_input_exact (stage) result.2 result.1 _) fun _ => Iff.rfl) _ ?_
    intro c
    obtain ⟨rest, ledger⟩ := SparsePrice.sparse_ledger k a
    erw [ledger]
    calc ((((stage).sparseShape result.2).prologueLoss : ℕ) : ℝ≥0∞) / 2 ^ 128
        = (plan.shape.prologueLoss : ℝ≥0∞) / 2 ^ 128 := by rw [shape]
      _ ≤ _ := SparsePrice.sparse_price k a rest _ c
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
  obtain ⟨ns, prices, ledger⟩ := ReservedNative.OuterPrice.joint_ledger k a
  erw [ledger]
  refine ReservedNative.OuterBlock.aligned_joint_bind_checked
    (prologue_windows pinned (reader).queries result.2 x) (CoverageJoin.joint setup sparse)
    (ReboundCoverage.moves setup)
    (ReboundCoverage.afterReport setup conf π route k.seed result.2 x)
    e _ (fun z f => PostReport.Facts k result.2 x z f) ns _ prices ?_ ?_
  · intro err root child
    exact joint_sums k bits original result x err root child
  intro t
  have held : (CoverageJoin.joint setup sparse).eval e t |>.2.2 = e :=
    SparseReport.joint_data setup sparse e _
  simp only []
  rw [held]
  exact PostReport.afterReport_checked k a π route conf e result.2
    x _

/-- **The selected run tests the packed record checks.** The sparse draw tests them for the
shape of the run. Any claim that follows from these checks, for any shape with the class blocks
of the layout, is then tested too. -/
theorem sparse_carries {π : ℕ → ℕ} (route : UnreservedVerifier.Route) (w : s.Sheets)
    (chunks : ChunksHold i w)
    (bitsOf : ∀ e, (reader).queries.original.f e = k.read w → SparseEndpoints.RecordBitsAgree k w e)
    {claim : Prop} (of_checks : ∀ {shape : SparseShape},
      shape.blocks = k.u.layout.layout.classBlocks → ∀ table : ℕ → SparseField,
        shape.RecordChecksHold ((packedPlan k.u.packing).sparseSources (k.read w) shape table) →
          claim) :
    let m := SparseReport.moves k.host
    @Checked (stage).bundle .empty Unit m.spec ⟨m.uniform⟩
      (SparseReport.run k.host π route k.seed) (k.read w) claim (fun _ _ => True)
      (atNode m.uniform (reservedNodes s)) := by
  intro m
  let a : Auxiliary := ⟨⟨0, 0⟩, 0, []⟩
  let plan := k.u.sparse k.a.levels
  let rest := SparseReport.splitMoves setup plan
  refine Prefix.carry_evaluated (reader).moves rest (reader).first
    (SparseReport.afterSplit setup conf π route k.seed (k.u.pinned k.v k.a)) (k.read w) _
    (reservedNodes s) (front_nodes_cut k a rest.spec) ?_
  intro tr result
  have original : (reader).queries.original.f result.2.2 = k.read w :=
    SparseReport.first_original (input := k.u) (valid := k.v) (arithmetic := k.a)
      (k.read w) tr
  let _ : Choreo.HasUniformChallenges rest.spec := ⟨rest.uniform⟩
  refine (sparse_report k a route w chunks result.2.2 (bitsOf _ original) original
    result.2.1).weaken
    (fun relations => ?_) (fun _ _ h => h)
  refine of_checks (shape := (stage).sparseShape result.2.1.2) rfl
    (packedAuxiliary (stage).levels ((reader).queries.extend result.2.2).2) ?_
  have checks := ((prologue_input_exact (stage) _ _ _).mp relations).2.1
  rw [← original]
  exact checks

end Generic

/-- **The reserved reader tests the sparse relations.** Take one-hot chunks, and readings with
one-hot pointer digits and class membership. The reader rejects unless every reading has its
sparse relations.
`crates/binary-jolt-verifier/src/bitz/sparse.rs::SparsePrologue::draw` -/
theorem sparse_checked {s : Spec.Epoch1.Shape} (on : s.placement.integer ≠ none)
    (cursor : Integer.LaneCursor) (π : ℕ → ℕ)
    (ρ : UnreservedVerifier.Route) (i : Instance s) (d : (Commitment.Bundle s).Data) :
    Checked (PublicVerifier.reservedRemaining on cursor π ρ i) d
      (ChunksHold i d.2 → (∀ r : ReaderReading on cursor π i d.2, r.1.Pointers) →
        (∀ r : ReaderReading on cursor π i d.2, r.1.Membership) →
        ∀ r : ReaderReading on cursor π i d.2, r.1.Sparse) (fun _ _ => True) (reservedRate on) := by
  by_cases chunks : ChunksHold i d.2
  · by_cases hot : ∀ r : ReaderReading on cursor π i d.2, r.1.Pointers
    · by_cases member : ∀ r : ReaderReading on cursor π i d.2, r.1.Membership
      · refine public_reserved_checked on cursor π ρ i d _ ?_
        exact sparse_carries (PublicVerifier.input on i cursor) (π := π) ρ d.2 chunks
          (SparseEndpoints.record_bits_of chunks hot member)
          fun blocks table checks _ _ _ r =>
            sparse_of_packed on chunks r (hot r) (member r) blocks table checks
      · exact (membership_checked on cursor π ρ i d).weaken
          (fun held => (member (held chunks)).elim) (fun _ _ ok => ok)
    · exact (pointer_parity_checked on cursor π ρ i d).weaken
        (fun held => (hot fun r => (held r).1).elim) (fun _ _ ok => ok)
  · exact (pointer_parity_checked on cursor π ρ i d).weaken (fun _ held => (chunks held).elim)
      (fun _ _ ok => ok)

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.SparseBlock
