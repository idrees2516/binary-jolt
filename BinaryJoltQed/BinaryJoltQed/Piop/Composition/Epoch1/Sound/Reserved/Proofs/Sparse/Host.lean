import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Native.Proofs.Outer.Host

/-!
# The joint outer batch tests the sparse member sums

The joint outer batch hosts the sparse members with the native lane check. Its input claims are
zero for the native check and the claims of the sparse batch for the members. If a member claim
is not the sum of its summand, the host rejects unless some output is false. The equality draw
also tests the lane residuals, as in `OuterHost.joint_checked`. Both tests can fail on a bad
challenge. The equality draw is bad with probability at most `nodeError (6 + t)`. The host
rounds are bad with probability at most their round-by-round error `hostRbrError`.

## Main results

* `sums_checked`: the joint batch tests the lane residuals and the member sums.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.SparseHost

open Interactive Interaction Hosted Integer Integer.Bridge Verifier Verifier.Transcript
open CrossingRegistration.IntegerHost
open Router.Slots (Checked Errors)
open Ledger (nodeError)

variable {B : OracleBundle} {front : CommittedFront} {queries : FrontOracles B front.stage}
  (setup : FrontSetup front queries) (sparse : Prologue B) (d : B.Data)

local notation "t" => setup.bridge.logT
local notation "native" => routedPart (bundle := B) (jointWitness setup.placed)
local notation "jointSpec" => OracleProtocolSpec.challenge (Fin (6 + t) → F128)
  (hostProtocolSpec (outerShape t) sparse.batch.shapes)
local notation "hosted" => projectMembers (bundle := B) (extended := sparse.stage.extended)
  sparse.queries.extend sparse.batch.members

/-- **The joint outer batch tests the lane residuals and the member sums.** Let the continuation
accept an output. Its three native values and the outputs of the hosted members must then be correct
at the reported point. The price is one draw for the equality point and the host price for the rest.
`crates/binary-jolt-verifier/src/verifier/outer.rs::verify_outer_stream` -/
theorem sums_checked (terms : ∀ tau, MemberTermsAgree (native tau) hosted)
    (post : HostOutput (outerShape t) sparse.batch.shapes → B.Data → Prop)
    (finish : ∀ tau y, post y d →
      y.2.2.1 = (native tau).values d (tailPoint (6 + t) y.1) ∧
        ∀ j, y.2.2.2.1 j =
          (hosted j).outputs d (tailPoint (sparse.batch.shapes.get j).windowLength y.1))
    (err : Errors jointSpec)
    (root : err ⟨.inl ⟨⟩, rfl⟩ = nodeError (6 + t))
    (child : ∀ tau,
      errChild oracleRoles err tau = hostRbrError (outerShape t) sparse.batch.shapes) :
    @Checked B B _ jointSpec inferInstance (CoverageJoin.joint setup sparse) d
      ((∀ row cycle, Protocol.Tables.laneResidual Protocol.Encoding.theta
        (jointWitness setup.placed d) row cycle = 0) ∧
        ∀ j, sparse.batch.claims j = cubeSum ((hosted j).summand d)) post err := by
  let table := OuterLaneRecovery.laneResidualTable (jointWitness setup.placed d)
  refine Checked.draw (fun tau => Protocol.EvalContext.mleAt tau table = 0 ∧
    ∀ j, sparse.batch.claims j = cubeSum ((hosted j).summand d)) ?_ ?_
  · intro bad
    rw [root]
    by_cases sums : ∀ j, sparse.batch.claims j = cubeSum ((hosted j).summand d)
    · simp only [sums, implies_true, and_true]
      exact Memory.Read.prob_mle_zero table
        (fun h => bad ⟨OuterLaneRecovery.laneResidual_zero_of_table (jointWitness setup.placed d) h, sums⟩)
    · simp [sums]
  intro tau
  rw [child tau]
  have absent : deferredMember sparse.batch.shapes = .none := by
    simp only [deferredMember]
    simpa using fun j => (sparse.represents.1 j).1
  have sound := host_round_by_round_sound (native tau) hosted
    ⟨OuterSupport.routed_terms_agree (B := B) (jointWitness setup.placed) tau, terms tau⟩
  rw [Choreo.rbrSoundness_iff_uniformDraw] at sound
  let claims := Fin.append ![0] sparse.batch.claims
  refine Checked.of_eval (fun tr =>
    Composition.Configured.PhysicalSparse.host_eval_eq (native tau) hosted hosted
      (fun _ => rfl) claims d tr) ?_
  refine Checked.of_sound (s := hostProtocol (native tau) hosted) (a := claims) (d := d) sound
    ?_ ?_
  · intro input
    refine ⟨(OuterLaneRecovery.cubeSum_routed_eq_mle (B := B) (jointWitness setup.placed) tau d).symm.trans
      ((input.1 0).symm.trans (Fin.append_left (![0] : Fin 1 → F128) sparse.batch.claims 0)),
      fun j => ?_⟩
    exact (Fin.append_right (![0] : Fin 1 → F128) sparse.batch.claims j).symm.trans (input.2 j)
  intro tr valid
  have data := Reduce.Cycles.host_data (native tau) hosted claims d tr
  rw [data] at valid
  obtain ⟨values, outputs⟩ := finish tau _ valid
  refine ⟨?_, ?_, ?_⟩
  · rw [data]
    exact values
  · rw [data]
    exact outputs
  · rw [absent]
    exact Composition.Configured.hostProtocol_deferred_none (native tau) hosted claims d tr absent

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.SparseHost
