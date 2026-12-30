import BinaryJoltQed.Piop.Stages.M.Tail.TailCert
import BinaryJoltQed.Piop.Stages.M.Bridge.Coverage.RecordPointer

/-!
# The tensor claims of `reduce.cycles` under RV64IM

Under RV64IM the tensor claims of `reduce.cycles` are the pointer claims of the M record
reduction followed by the other tensor claims of the tail input
(`crates/binary-jolt-verifier/src/verifier/reduce.rs:91-104`: the integer claims first, then the
arithmetic advice claims). Pointer claim `k` is the linear functional on the committed cells that
`RecordReduction::verifier_claims` builds from read `k` at the record point `ρ`
(`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs:368-375`, which calls
`crates/binary-jolt-verifier/src/bitz/bridge/certificate.rs:182-206`): its cell weight is
`M.pointerReadWeight` and its value is the sent read plus the read's public constant.

The record reduction states its reads on the Boolean cells of the bridge's pointer layout, and
`reduce.cycles` reads the cells of the committed table view. The two are the same commitment
(`PointerCellsAgree`), and then a pointer claim holds exactly when its read is the true
certificate read at `ρ` (`M.mRecordPointerClaims_iff_tensor`). So this family satisfies both
premises of the tail certificate about the pointer claims, `PointerTensorsHold` and
`PointerTensorsDetermine`, and the certificate at this family needs neither.

## Main definitions

* `PointerCellsAgree`: the committed table view and the bridge's pointer layout read the same
  cells.
* `M.bridgeTable`: the bridge's committed table, built from the pointer layout.
* `M.pointerTensorClaim`, `M.pointerFamily`: the pointer claim of one read, and the tensor
  claims of `reduce.cycles`.

## Main statements

* `PointerCellsAgree.tableAgrees`: the view's sheet 0 is the bridge's trace.
* `M.bridgeTable_pointerCellsAgree`: the bridge's committed table reads the pointer layout's
  cells.
* `M.pointerTensorClaim_holds_iff`: a pointer claim holds exactly when its read is true.
* `M.pointerFamily_holds`, `M.pointerFamily_determine`: the two premises of the tail certificate
  about the pointer claims hold for this family.
* `M.rv64imTailOStage_cert_pointerFamily`, `M.rv64imTailOStage_cert_bridge`: the certificate of
  the RV64IM tail at this family, and on the bridge's committed table and trace.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive
open BinaryJoltQed.Verifier.Transcript (F128)
open Integer (multilinearAt)
open Integer.Bridge

variable {O : OracleBundle} (bview : BridgeView O) (certificate : PointerCertificateView bview)
  (view : TableView bview.admitted O)

/-- **The committed table view and the bridge's pointer layout read the same cells**: the view
has the pointer layout's committed sheets, and each of its cells is the pointer layout's Boolean
cell at the same cycle and committed column, as 0 or 1. Both read the committed Boolean table
(`crates/binary-jolt-verifier/src/stages/reduce/cycles/family.rs:735-749`). It holds by
definition for the bridge's committed table (`M.bridgeTable_pointerCellsAgree`). -/
structure PointerCellsAgree : Prop where
  /-- The view has the pointer layout's committed sheets. -/
  sheets : view.logCommittedSheets = bview.pointer.committedSheetsLog
  /-- Each committed cell of the view is the pointer layout's cell at the same column index. -/
  cells : ∀ d (cycle : Fin (2 ^ bview.logT)) (column : Fin (256 * 2 ^ view.logCommittedSheets))
    (column' : Fin (256 * 2 ^ bview.pointer.committedSheetsLog)), (column : ℕ) = column' →
      view.cells d cycle column = M.pointerCell bview d cycle column'

variable {bview view}

/-- Each committed cell of the view is the pointer layout's cell at the same column index. -/
theorem PointerCellsAgree.cells_eq (agree : PointerCellsAgree bview view) (d : O.Data)
    (cycle : Fin (2 ^ bview.logT)) (column : Fin (256 * 2 ^ view.logCommittedSheets)) :
    view.cells d cycle column = M.pointerCell bview d cycle ⟨column, agree.sheets ▸ column.isLt⟩ :=
  agree.cells d cycle column _ rfl

/-- Summing a weight on the pointer layout's columns against the view's cells is summing it
against the pointer layout's cells. -/
theorem PointerCellsAgree.sum_mul_cells (agree : PointerCellsAgree bview view) (d : O.Data)
    (w : Fin (2 ^ bview.logT) → Fin (256 * 2 ^ bview.pointer.committedSheetsLog) → F128) :
    (∑ cycle, ∑ column : Fin (256 * 2 ^ view.logCommittedSheets),
      w cycle ⟨column, agree.sheets ▸ column.isLt⟩ * view.cells d cycle column) =
      ∑ cycle, ∑ column, w cycle column * M.pointerCell bview d cycle column := by
  refine Finset.sum_congr rfl fun cycle _ => ?_
  simp only [agree.cells_eq d cycle]
  exact Fintype.sum_equiv (finCongr (congrArg (256 * 2 ^ ·) agree.sheets)) _ _ fun _ => rfl

/-- **The view's sheet 0 is the bridge's trace**: when the view and the pointer layout read the
same cells, the table `Bits₀` that `reduce.cycles` reads is the bridge's sheet 0
(`BridgeView.trace`), so `TableAgrees` holds for it. -/
theorem PointerCellsAgree.tableAgrees (agree : PointerCellsAgree bview view) :
    TableAgrees view bview.trace := by
  intro d
  funext j y
  have hy : (y : ℕ) < view.traceColumns :=
    lt_of_lt_of_le y.isLt (Nat.le_mul_of_pos_right 256 (Nat.two_pow_pos _))
  simp only [tableBits, sheetZero, hy, ↓reduceDIte, SizedTable.traceRow, agree.cells_eq, fieldTable,
    BridgeView.trace, M.pointerCell, Protocol.Tables.ofBool]
  rfl

variable (bview) in
/-- **The bridge's committed table**: the table view with the pointer layout's committed sheets
and its Boolean cells, as 0 or 1, with the trace in sheet 0.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family.rs:735-749` -/
def M.bridgeTable : TableView bview.admitted O where
  logTraceSheets := 0
  logCommittedSheets := bview.pointer.committedSheetsLog
  trace_le := Nat.zero_le _
  cells := M.pointerCell bview

variable (bview) in
/-- **The bridge's committed table reads the pointer layout's cells**, by definition. -/
theorem M.bridgeTable_pointerCellsAgree : PointerCellsAgree bview (M.bridgeTable bview) :=
  ⟨rfl, fun _ _ _ _ same => congrArg _ (Fin.ext same)⟩

namespace M

variable (bview view)

/-- **The pointer claim of read `k`** on the output `r` of the record reduction: the cell weight
`M.pointerReadWeight` at the record point `ρ`, read on the view's columns at the same column
index, and the value `v_k + a_k`, the sent read plus its public constant.
`crates/binary-jolt-verifier/src/bitz/bridge/certificate.rs:182-206` -/
def pointerTensorClaim (sheets : view.logCommittedSheets = bview.pointer.committedSheetsLog)
    (r : MRecordOutput bview certificate) (k : Fin certificate.readCount) : TensorClaim view where
  weight cycle column := pointerReadWeight bview certificate r.input.cyclePoint
    (mirrorCoefficients r.input.draws) r.point k cycle ⟨column, sheets ▸ column.isLt⟩
  value := r.reads k +
    certificate.readConstant r.input.cyclePoint (mirrorCoefficients r.input.draws) k

/-- **The tensor claims of `reduce.cycles` under RV64IM**: the pointer claims of the record
reduction's output `r`, then the other tensor claims. Claim `i` of the batch is claim `i` of that
list, which has as many claims as the batch (`size`).
`crates/binary-jolt-verifier/src/verifier/reduce.rs:91-104` -/
def pointerFamily {otherCount : ℕ} {shape : CycleBatchShape bview.admitted}
    (sheets : view.logCommittedSheets = bview.pointer.committedSheetsLog)
    (size : familySize shape = certificate.readCount + otherCount)
    (others : Fin otherCount → TensorClaim view) (r : MRecordOutput bview certificate)
    (i : Fin (familySize shape)) : TensorClaim view :=
  Fin.append (pointerTensorClaim bview certificate view sheets r) others
    ⟨i, by rw [← size]; exact i.isLt⟩

variable {bview certificate view}

/-- **A pointer claim holds exactly when its read is the true certificate read** at `ρ`. -/
theorem pointerTensorClaim_holds_iff (agree : PointerCellsAgree bview view)
    (r : MRecordOutput bview certificate) (d : O.Data) (k : Fin certificate.readCount) :
    TensorClaimHolds view (pointerTensorClaim bview certificate view agree.sheets r k) d ↔
      r.reads k = mRecordTrueReads bview certificate r.input d r.point k := by
  unfold TensorClaimHolds
  rw [show (pointerTensorClaim bview certificate view agree.sheets r k).value = _ from rfl,
    show (∑ j, ∑ z, (pointerTensorClaim bview certificate view agree.sheets r k).weight j z *
        view.cells d j z) = _ from agree.sum_mul_cells d _, sum_pointerReadWeight_mul_cell]
  exact add_left_inj _

variable {otherCount : ℕ} {shape : CycleBatchShape bview.admitted}

/-- Every claim of the appended family holds when the pointer claims and the other claims do. -/
private theorem append_holds {P : TensorClaim view → Prop} {n : ℕ}
    {pointers : Fin n → TensorClaim view} {others : Fin otherCount → TensorClaim view}
    (hp : ∀ k, P (pointers k)) (ho : ∀ j, P (others j)) (i : Fin (n + otherCount)) :
    P (Fin.append pointers others i) := by
  refine Fin.addCases (fun k => ?_) (fun j => ?_) i
  · rw [Fin.append_left]; exact hp k
  · rw [Fin.append_right]; exact ho j

/-- **True reads make the pointer family true**: `PointerTensorsHold` holds for this family. -/
theorem pointerFamily_holds (agree : PointerCellsAgree bview view)
    (size : familySize shape = certificate.readCount + otherCount) :
    PointerTensorsHold
      (pointerFamily bview certificate view agree.sheets size) (TensorClaimHolds view) :=
  fun _ r d others reads _ => append_holds (P := (TensorClaimHolds view · d))
    (fun k => (pointerTensorClaim_holds_iff agree r d k).mpr (reads k)) others _

/-- **A true pointer family makes the reads true**: `PointerTensorsDetermine` holds for this
family. -/
theorem pointerFamily_determine (agree : PointerCellsAgree bview view)
    (size : familySize shape = certificate.readCount + otherCount) :
    PointerTensorsDetermine
      (pointerFamily bview certificate view agree.sheets size) (TensorClaimHolds view) := by
  intro others r d holds
  have all : ∀ i, TensorClaimHolds view (Fin.append
      (pointerTensorClaim bview certificate view agree.sheets r) others i) d := fun i => by
    exact holds ⟨i, by rw [size]; exact i.isLt⟩
  refine ⟨fun j => ?_, fun k => (pointerTensorClaim_holds_iff agree r d k).mp ?_⟩
  · simpa only [Fin.append_right] using all (Fin.natAdd _ j)
  · simpa only [Fin.append_left] using all (Fin.castAdd _ k)

variable (bview certificate view shape)
variable {logBits : ℕ} (levels : Integer.ExponentSchedule logBits) (otherCount)
  (bitsOf : O.Data → BitTable bview.admitted) (oracle : TraceOracle view)
  (aux : AuxClaimOracle levels O)

/-- **The certificate of the RV64IM tail at the RV64IM tensor claims**: with the pointer claims
of the record reduction and the other tensor claims as the tensor claims of `reduce.cycles`
(`M.pointerFamily`), the tail certificate needs no premise about the pointer claims. Its
premises: the trace view and the bit table read the same committed data (`TableAgrees`); and
the table view and the pointer layout read the same cells (`PointerCellsAgree`). -/
theorem rv64imTailOStage_cert_pointerFamily (agrees : TableAgrees view bitsOf)
    (cells : PointerCellsAgree bview view)
    (size : familySize shape = certificate.readCount + otherCount) :
    (rv64imTailOStage bview certificate view shape levels otherCount
      (pointerFamily bview certificate view cells.sheets size) bitsOf oracle aux).Cert :=
  rv64imTailOStage_cert bitsOf _ aux oracle agrees (pointerFamily_holds cells size)
    (pointerFamily_determine cells size)

/-- **The certificate of the RV64IM tail on the bridge's committed table**: with the table view
built from the bridge's pointer layout (`M.bridgeTable`), the bridge's trace (`BridgeView.trace`)
as the bit table of the memory stages, and the pointer claims of the record reduction among the
tensor claims of `reduce.cycles` (`M.pointerFamily`), the tail is certified. Given the two
oracle interfaces it is stated over, the only remaining condition is the size of the batch:

* `oracle`, a `TraceOracle` for the bridge's committed table, whose two query interfaces return
  the table's evaluations (constructing `M.bridgeTable` does not construct it);
* `aux`, the auxiliary claim oracle that the auxiliary opening queries;
* `size`, that the batch has one tensor claim per read and per other claim. -/
theorem rv64imTailOStage_cert_bridge (oracle : TraceOracle (bridgeTable bview))
    (size : familySize shape = certificate.readCount + otherCount) :
    (rv64imTailOStage bview certificate (bridgeTable bview) shape levels otherCount
      (pointerFamily bview certificate (bridgeTable bview) rfl size) bview.trace
      oracle aux).Cert :=
  rv64imTailOStage_cert_pointerFamily (bview := bview) (certificate := certificate)
    (view := bridgeTable bview) (shape := shape) (levels := levels)
    (otherCount := otherCount) (bitsOf := bview.trace) (oracle := oracle)
    (aux := aux) (bridgeTable_pointerCellsAgree bview).tableAgrees
    (bridgeTable_pointerCellsAgree bview) size

end M

end BinaryJoltQed.Piop.Stages
