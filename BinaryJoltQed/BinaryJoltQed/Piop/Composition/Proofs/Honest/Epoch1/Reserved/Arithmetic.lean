import BinaryJoltQed.Piop.Composition.Epoch1.Complete.Reserved
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.OuterSupport
import BinaryJoltQed.Piop.Composition.Proofs.Honest.LiveOuter
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.ForwardResponses

/-!
# The honest arithmetic members in the joint outer batch

The epoch-1 joint batch hosts the epoch-5 sparse members beside the routed lane check. The
member claims are the epoch-5 ones. The host differs from the epoch-5 outer batch. The
acceptance therefore needs a new proof.

## Main results

* `arithmetic_passes`: `ArithmeticPasses`.
-/

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness

open Interactive Interaction OracleComp Hosted Integer Integer.Bridge Verifier.Transcript
open CrossingRegistration.IntegerHost
open private OuterSupport.zero_sum from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.OuterSupport
open private CrossingRegistration.draw_child from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.ForwardResponses
open private sparse_claims from BinaryJoltQed.Piop.Composition.Proofs.Honest.LiveOuter

/-- Projection to the front's bundle preserves the sparse sums and their terminal checks. -/
private theorem joint_passes {B : OracleBundle} {front : CommittedFront}
    {queries : FrontOracles B front.stage} (setup : FrontSetup front queries)
    (p : Prologue B) (data : B.Data)
    (lanes : ∀ row cycle, Protocol.Tables.laneResidual Protocol.Encoding.theta
      (jointWitness setup.placed data) row cycle = 0)
    (claims : (p.stage.sparseShape p.split).SparseClaimsHold (p.stage.sparseInput p.split)
      (p.stage.sourcesForSparse (p.stage.sparseShape p.split) (p.queries.extend data)) p.draws) :
    ∀ obs ∈ support ((CoverageJoin.joint setup p).jointRunAux () data true),
      obs.2.2 = some obs.2.1.1 ∧ obs.2.1.1.2 = data := by
  let shape := p.stage.sparseShape p.split
  let input := p.stage.sparseInput p.split
  let sources := p.stage.sourcesForSparse shape ∘ p.queries.extend
  let batch : SparseBatch B :=
    ⟨p.batch.shapes, projectMembers (bundle := B) (extended := p.stage.extended)
      p.queries.extend p.batch.members, p.batch.claims, p.batch.register, p.batch.terminal⟩
  have rep : batch.Represents shape input sources p.draws :=
    ⟨p.represents.1, fun d => p.represents.2 (p.queries.extend d)⟩
  let targets := Fin.append (![0] : Fin 1 → F128) batch.claims
  let runHost := fun tau : Fin (6 + setup.bridge.logT) → F128 =>
    hostProtocol (routedPart (bundle := B) (jointWitness setup.placed) tau) batch.members targets
  intro obs ho
  obtain ⟨tau, result, supported, rfl⟩ :=
    CrossingRegistration.draw_child runHost data true obs ho
  let native := routedPart (bundle := B) (jointWitness setup.placed) tau
  have zero (i : Fin (outerShape setup.bridge.logT).claimCount) :
      (![0] : Fin 1 → F128) i = cubeSum (native.summand i data) := by
    rw [Fin.eq_zero i]
    exact (OuterSupport.zero_sum (B := B) (jointWitness setup.placed) tau data lanes 0).symm
  have inputs := (sparseInput_of_prologue native shape input sources p.draws batch data
    ![0] rep claims zero).1
  have agree := integerMember_terms_agree native batch.members
    (.outer shape input sources p.draws batch (configured_routing p.stage p.split).1.valid rep)
  have perfect := Reduce.Cycles.perfect_of_complete (host_complete native batch.members
    ⟨OuterSupport.routed_terms_agree (B := B) (jointWitness setup.placed) tau, agree.1⟩
    (agree.2.le.trans (Nat.zero_le _)))
  have accepted := (perfect (targets, data) () inputs result supported).1
  have kept : result.2.1.1.2 = data := by
    rw [Choreo.jointRunAux_claim_eq_evalClaim (runHost tau) () data true result supported]
    exact Reduce.Cycles.host_data native batch.members targets data result.1
  exact ⟨accepted, kept⟩

/-- **The honest arithmetic members pass the joint outer batch.** For every outer draw, the
joint batch accepts the honest messages and keeps the oracle data.

The proof follows `Configured.LivePlan.outer_complete` in
`Composition/Proofs/Honest/LiveOuter.lean`.
The member claims come from the private epoch-5 lemma `sparse_claims` there. The native part
is the routed lane check of `OuterSupport.batch_support`, now with members. `host_complete`
then gives acceptance.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::outer_stream` -/
theorem arithmetic_passes : ArithmeticPasses := by
  intro B front queries setup earlier split draw data lanes valid checks
  let p := Prologue.ofSparse queries split draw
  exact joint_passes setup p data lanes
    (sparse_claims front.stage split (queries.extend data) earlier valid checks p.draws)

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness
