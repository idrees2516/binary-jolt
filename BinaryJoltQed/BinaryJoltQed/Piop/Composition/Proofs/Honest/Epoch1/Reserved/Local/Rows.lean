import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Machine
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Slots

/-!
# Machine rows at the selected cycle host

Registering the endpoint order leaves the native program, the trace and both
lists of live rows unchanged. The old words in the crossing obligations come
from the same reconstructed history as the lane equations.
-/

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalRows

open Interactive Verifier Verifier.Transcript Protocol
open Integer.Bridge CrossingRegistration
open CrossingRegistration.IntegerHost
open Spec.Epoch1 (Shape Instance)
open Commitment (Bundle Committed reader)
open Constraints.Run.Epoch1 (CrossingRow RowsStraddle DeltasMatch StraddleRecordsHold records)
open private LocalMachine.equations from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Machine
open private placed_trace from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Slots

variable {s : Shape} (i : Instance s) (d : (Bundle s).Data)

/-- The table and selected program of the checked cycle batch satisfy the
replay equations at the same zero challenge as the original message. -/
private theorem transported (committed : Committed i d)
    {a : Admitted} (n : Memory.Bytecode.NativeConfiguration a)
    (sheet : BitTable a) (history : List CrossingRow)
    (admitted : a = (reader i).admitted) (program : HEq n (reader i).program)
    (trace : HEq sheet (MachineRows.nativeTrace i d))
    (rowsEq : history = MachineRows.history i d) :
    let bits := fieldTable sheet
    let low := a.lowestAddress.toBitVec
    let rt := Router.Slots.canonicalRoutes n.configuration a.widths low
      ((portGeometry i.frame).occupied .load)
    RowsStraddle history ∧ (∀ row ∈ history, row.2.cycle < 2 ^ a.logT) ∧
    DeltasMatch sheet a.widths n.pub history ∧
    Constraints.Run.ConstraintEquations n.configuration a.widths bits
      (records sheet a.widths n.pub history) n.pub low rt a.statement.panic 0
      (Run.columnRow bits 0) := by
  subst a history
  rw [eq_of_heq program, eq_of_heq trace]
  exact LocalMachine.equations i d committed

variable (k : PackedInput.Input i)
    (x : (SparseReport.selected k.u k.v k.a).bundle.Data)

/-- The selected trace and the history of the rebound host are exactly those
of the original first message. -/
private theorem projected (joint : PublicVerifier.JointAt k x d.2) :
    HEq (Placed.trace k.host.placed x) (MachineRows.nativeTrace i d) ∧
    Placed.rows k.host.placed x = MachineRows.history i d := by
  let r := reader i
  have trace : MachineRows.nativeTrace i d = (Original.oracles i.frame r.admitted r.time).trace d.2 :=
    (r.physical d.2).2.2.2.1
  have scan : MachineRows.history i d =
      (i.frame.decodeTable d.2 .load).live ++ (i.frame.decodeTable d.2 .store).live :=
    (r.physical d.2).2.2.2.2.2.1
  rw [placed_trace k.host.placed x]
  exact ⟨joint.2.1.trans (heq_of_eq trace.symm), joint.2.2.1.trans scan.symm⟩

/-- The selected row at each live pointer supplies the key kind and relative address. -/
private theorem keys (committed : Committed i d) (joint : PublicVerifier.JointAt k x d.2) :
    let b := k.host.bridge
    let p := k.host.placed
    BytecodeRowSelected b.admitted.widths (fieldTable (Placed.trace p x)) ∧
      StraddleRecordsHold b.bytecode.configuration b.admitted.widths
        (fieldTable (Placed.trace p x)) (Placed.rows p x) b.bytecode.pub := by
  intro b p
  let sheet := Placed.trace p x
  let history := Placed.rows p x
  obtain ⟨trace, scan⟩ := projected i d k x joint
  obtain ⟨valid, bound, updates, eqs⟩ := transported i d committed b.bytecode sheet history
    k.selected.admitted k.selected.bytecode trace scan
  refine ⟨eqs.bytecodeRow, ?_⟩
  obtain ⟨_, C, e, checked⟩ := eqs.straddleRecords
  have embed : ∀ j c, fieldTable sheet j c = Tables.ofBool (sheet j c) := fun _ _ => rfl
  cases Constraints.Run.embedded_unique embed e
  refine ⟨valid, bound, sheet, embed, updates, ?_⟩
  rw [Constraints.Run.Epoch1.tableState_eq_of_deltasMatch sheet b.admitted.widths
    b.bytecode.pub history valid updates sheet,
    Constraints.Run.Epoch1.laneBase_eq_of_deltasMatch sheet b.admitted.widths
      b.bytecode.pub history valid updates sheet]
  exact checked

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalRows
