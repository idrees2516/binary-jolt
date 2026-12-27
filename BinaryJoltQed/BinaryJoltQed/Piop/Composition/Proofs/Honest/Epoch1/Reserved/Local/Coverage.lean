import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Coverage

/-!
# Registered native endpoints on a reserved front

The registration uses the original trace and the live tiles of the arithmetic
stage. Each nonzero endpoint weight therefore reads the corresponding field
of the stage's decoded record.
-/

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalCoverage

open Interactive Integer Integer.Records Integer.Bridge Hosted Verifier.Transcript
open private MachineProofs.nativeRecord MachineProofs.native_record MachineProofs.native_record_eq
  from BinaryJoltQed.Piop.Integer.Bridge.Proofs.CommittedFront

variable {B : OracleBundle} (stage : IntegerStage) (w : stage.plan.Witness)
    {view : BridgeView B} (data : B.Data)

/-- A one-hot pointer selects the operands of the decoded record at the same rank. -/
private theorem live_record (split : stage.Split)
    (placed : stage.plan.placedBridge w view data)
    (trace : HEq (view.trace data) (stage.plan.native w))
    (bridge : stage.plan.BridgeHolds w view data)
    (hot : view.pointer.OneHot view.live data)
    (positions : Protocol.PositionSelected (fieldTable (view.trace data)))
    (selected : BytecodeSelected view data)
    (rank : Fin (2 ^ view.logRecords)) (active : rank.val < view.live)
    (op : MOpcode) (i : ℕ) (found : stage.plan.rankRecord rank.val = some (op, i))
    (source : SourceId) (allowed : MachineProofs.native source) (bit : Fin 64) :
    view.recordBit source data rank bit =
      MachineProofs.sourceBit (stage.plan.recordsOf w op i) source bit := by
  let plan := stage.plan
  let witness : ArithmeticWitness view :=
    ⟨plan.layout, plan.admitted, placed.2.2.2.2.2.1.symm, stage.sparseShape split, rfl,
      fun _ code index => (plan.recordsOf w code index).advice, fun _ _ => 0⟩
  have lookup : view.registration.placement.recordAt rank = some (op, i) := by
    rw [Bridge.RecordPlacement.recordAt, placed.2.2.2.2.2.2.1]
    exact found
  obtain ⟨code, index, record, atRank, _, decoded, _, bound, points⟩ := bridge.pointers rank active
  obtain ⟨sameOp, sameIndex⟩ := Prod.mk.inj (Option.some.inj (atRank.symm.trans found))
  subst code index
  let cycle : Fin (2 ^ plan.logT) := ⟨record.cycle, bound⟩
  let time := Fin.cast (congrArg (2 ^ ·) bridge.traceLength.symm) cycle
  have target : PointsTo view data rank time := by
    intro j
    rw [points]
    simp only [Fin.ext_iff, time, cycle, Fin.val_cast]
  have reads := MachineProofs.native_record witness lookup active target positions selected
    bridge.membership
  have same := MachineProofs.native_record_eq placed.1 placed.2.1 trace placed.2.2.2.1
    time cycle rfl (witness.advice data op i)
  have recordEq : witness.live data op i = plan.recordsOf w op i := by
    refine reads.trans (same.trans ?_)
    change MachineProofs.nativeRecord _ _ _ _ (plan.recordsOf w op i).advice =
      plan.recordsOf w op i
    change (plan.decoded w op)[i]? = some record at decoded
    change record.cycle < 2 ^ plan.logT at bound
    simp only [ConfiguredLayout.recordsOf, decoded, dite_eq_left bound]
    rfl
  rw [MachineProofs.recordBit_eq_sourceBit witness hot positions lookup source allowed bit,
    recordEq]

/-- The actual reported values are accepted by the rebound coverage registration. -/
private theorem coverage_input (split : stage.Split)
    (sparse : SparseShape) (draws : Fin sparse.drawCount → F128)
    (batch : SparseBatch stage.extended) {nativeShape : NativeShape}
    (output : HostOutput nativeShape batch.shapes) (plan : CyclePlan view) :
    let claims := stage.endpoints (nativeShape := nativeShape) split sparse draws batch output
    ∀ order : EndpointOrder plan claims,
      stage.plan.placedBridge w order.registeredView data →
      HEq (view.trace data) (stage.plan.native w) →
      stage.plan.BridgeHolds w order.registeredView data →
      view.pointer.OneHot view.live data →
      Protocol.PositionSelected (fieldTable (view.trace data)) →
      BytecodeSelected view data →
      claims.Holds stage.plan (stage.plan.recordsOf w) →
      (order.registeredView.registration.endpointValues, data) ∈
        coverageInputLanguage order.registeredView := by
  intro claims order placed trace bridge hot positions selected reported
  refine (coverage_input_of_endpoints view plan stage.plan claims order data
    (stage.plan.recordsOf w) placed.2.2.2.2.2.2.1 bridge.live ?_).mpr
    ⟨bridge.membership, fun claim mem => reported _ (List.mem_append_left _ mem)⟩
  intro endpoint rank active claim i found bit used
  obtain ⟨allowed, same⟩ := endpoint_source stage split sparse draws batch
    (nativeShape := nativeShape) output claim (claims.native.get_mem endpoint)
    (plan.source (order.index endpoint)) (order.source endpoint)
    (stage.plan.recordsOf w claim.opcode i) i bit used
  exact (live_record stage w (view := order.registeredView) data split placed trace bridge hot
    positions selected rank active claim.opcode i found _ allowed bit).trans same

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalCoverage
