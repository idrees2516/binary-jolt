import BinaryJoltQed.Piop.Composition.Configured.Proofs.Zicclsm.Sparse.Eval
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.CoverageJoin
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.LaneRecovery

/-!
# The joint outer batch tests the lane residuals

The joint outer batch draws an equality point and then hosts the native lane check with the sparse
members. The native claim is zero. If some lane residual is nonzero, the draw makes the multilinear
extension of the residuals nonzero, except with the price of the draw. The host then rejects unless
some output is false, except on a bad host challenge. The host rounds are bad with probability at
most their round-by-round error `hostRbrError`. The members may be replaced by members with the same
final claims. A member output can therefore be tested against physical columns.

## Main results

* `joint_checked`: the joint batch tests the lane residuals of the joint witness. An accepted
  output that the continuation trusts has correct native values and member outputs.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedNative.OuterHost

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

/-- **The joint outer batch tests the lane residuals.** The members `ms` have the final claims
of the hosted sparse members. If the continuation trusts an output, its three native values and
its member outputs must be correct at the reported point. The price is one draw for the
equality point and the host price for the rest.
`crates/binary-jolt-verifier/src/verifier/outer.rs::verify_outer_stream` -/
theorem joint_checked (ms : HostedMembers B sparse.batch.shapes)
    (same : ∀ j, (ms j).expectedFinalClaim = (hosted j).expectedFinalClaim)
    (terms : ∀ tau, MemberTermsAgree (native tau) ms)
    (post : HostOutput (outerShape t) sparse.batch.shapes → B.Data → Prop)
    (finish : ∀ tau y, post y d →
      y.2.2.1 = (native tau).values d (tailPoint (6 + t) y.1) ∧
        ∀ j, y.2.2.2.1 j =
          (ms j).outputs d (tailPoint (sparse.batch.shapes.get j).windowLength y.1))
    (err : Errors jointSpec)
    (root : err ⟨.inl ⟨⟩, rfl⟩ = nodeError (6 + t))
    (child : ∀ tau,
      errChild oracleRoles err tau = hostRbrError (outerShape t) sparse.batch.shapes) :
    @Checked B B _ jointSpec inferInstance (CoverageJoin.joint setup sparse) d
      (∀ row cycle, Protocol.Tables.laneResidual Protocol.Encoding.theta
        (jointWitness setup.placed d) row cycle = 0) post err := by
  let table := OuterLaneRecovery.laneResidualTable (jointWitness setup.placed d)
  refine Checked.draw (fun tau => Protocol.EvalContext.mleAt tau table = 0) ?_ ?_
  · intro bad
    rw [root]
    exact Memory.Read.prob_mle_zero table
      (fun h => bad (OuterLaneRecovery.laneResidual_zero_of_table (jointWitness setup.placed d) h))
  intro tau
  rw [child tau]
  have absent : deferredMember sparse.batch.shapes = .none := by
    simp only [deferredMember]
    simpa using fun j => (sparse.represents.1 j).1
  have sound := host_round_by_round_sound (native tau) ms
    ⟨OuterSupport.routed_terms_agree (B := B) (jointWitness setup.placed) tau, terms tau⟩
  rw [Choreo.rbrSoundness_iff_uniformDraw] at sound
  let claims := Fin.append ![0] sparse.batch.claims
  refine Checked.of_eval (fun tr => Composition.Configured.PhysicalSparse.host_eval_eq
    (native tau) ms hosted same claims d tr) ?_
  refine Checked.of_sound (s := hostProtocol (native tau) ms) (a := claims) (d := d) sound ?_ ?_
  · intro input
    exact (OuterLaneRecovery.cubeSum_routed_eq_mle (B := B) (jointWitness setup.placed) tau d).symm.trans
      ((input.1 0).symm.trans (Fin.append_left (![0] : Fin 1 → F128) sparse.batch.claims 0))
  intro tr valid
  have data := Reduce.Cycles.host_data (native tau) ms claims d tr
  rw [data] at valid
  obtain ⟨values, outputs⟩ := finish tau _ valid
  refine ⟨?_, ?_, ?_⟩
  · rw [data]
    exact values
  · rw [data]
    exact outputs
  · rw [absent]
    exact Composition.Configured.hostProtocol_deferred_none (native tau) ms claims d tr absent

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedNative.OuterHost
