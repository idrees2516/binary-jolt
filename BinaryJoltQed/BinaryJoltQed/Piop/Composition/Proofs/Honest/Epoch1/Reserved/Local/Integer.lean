import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.HostFinish
import BinaryJoltQed.Piop.Composition.Proofs.Honest.LiveOuter
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.CoveredCycles
import BinaryJoltQed.Piop.Integer.Bridge.Proofs.Statements

/-!
# Integer claims at the final opening

The read coefficients of the preparation select the added column. The
record window supplies the pointer values, while a pending payload uses
the high coordinates of the earlier sparse report.
-/

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalInteger

open Interactive Hosted Verifier.Transcript Router.Cycles Integer.Bridge
open Reduce.Cycles (StageInput pointOf)
open Reduce.Ports (PortClaimsHold)
open CrossingRegistration

variable {B : OracleBundle} {b : BridgeView B} {p : Placement (committedTable b)}

/-- For a multilevel plan the pending report opens the original auxiliary table. -/
private theorem opening (front : IntegerLayout p) (access : FrontAccess front) (d : B.Data)
    (pending : ∀ u, front.front.stage.pendingOpening (nativeShape := outerShape b.logT)
      front.front.split front.front.batch front.front.output = some u →
      u.Holds (front.front.queries.extend d).2) :
    access.opening.Holds d := by
  unfold FrontAccess.opening
  split
  · exact access.agrees
  next multi =>
    let u := (front.front.stage.pendingOpening (nativeShape := outerShape b.logT)
      front.front.split front.front.batch front.front.output).get (access.present multi)
    have h := pending u (Option.some_get _).symm
    simp only [FrontOracles.extend, dite_eq_right multi] at h
    exact ⟨access.agrees, partial_answers h⟩

variable (m : MJoin b) (after : m.toJoinHost.AfterBatch) {cert : PointerCertificateView b}
    (prep : RecordPreparation b cert (Integer.Bridge.readPlan b).length) (d : B.Data)

/-- A missing read plan contributes no column. Every present claim uses the cycle point. -/
private theorem column (base : StageInput b.admitted)
    (same : pointOf base.r₃ = m.toJoinHost.cyclePoint after.output)
    (prepared : ((m.mInput after.output after.outcome, prep), d) ∈
      recordPreparationOutputLanguage b cert m.weights (m.toJoinHost.bitPoint after.output)
        (m.toJoinHost.cyclePoint after.output) (Integer.Bridge.readPlan b).get) :
    PacketClaims.Added (committedTable b) (integerColumn m after prep).toList d
      (m.toJoinHost.cyclePoint after.output) := by
  have plan : ReadPlanMatches b (Integer.Bridge.readPlan b).get := List.ofFn_get _
  have checked := bridge_column_claim_iff b base (m.toJoinHost.bitPoint after.output)
    (Integer.Bridge.readPlan b).get prep.readCoefficients
    (m.mInput after.output after.outcome).reads d plan
  rw [same] at checked
  intro claim member
  have value := bridge_columns b base d claim (checked.mpr prepared.2 claim
    (Option.mem_toList.mp member))
  rw [same] at value
  exact value

/-- The first member opens all certificate digits, including any padding read. -/
private theorem pointers {shapes : List MemberShape}
    (out : HostOutput (addressShape b.admitted) (recordShape b cert :: shapes))
    (reported : out.2.2.2.1 ⟨0, Nat.zero_lt_succ _⟩ =
      (integerRecord m after prep).member.outputs d (tailPoint b.logRecords out.1)) :
    PortClaimsHold (committedTable b) d (integerTensors m after prep (shapes := shapes) out) := by
  have values := (pointer_claims_iff b cert (m.toJoinHost.cyclePoint after.output)
    (mirrorCoefficients prep.pointerDraws) (tailPoint b.logRecords out.1)
    (out.2.2.2.1 ⟨0, Nat.zero_lt_succ _⟩) d).mpr (congrFun reported)
  intro claim member
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp member
  exact values j

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalInteger
