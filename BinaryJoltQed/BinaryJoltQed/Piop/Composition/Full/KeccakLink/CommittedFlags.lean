import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Link.CommittedLink
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Keccak.GroupFlags
import BinaryJoltQed.Piop.Composition.Full.Defs.PortedTables

/-!
# The flag columns of the Keccak early link are the flags of the committed corner table

The port exit reads the Keccak flags of a corner from its committed table,
`cornerPortTable (committedCorners …) c`. The early link reads the same flags from the committed
cells through its flag lift. This file places the link's flag cells where the corner's records
keep their flags. It then proves that the two readings agree.

## What Rust does

`KeccakPortShape::cell` gives the committed cell of each record's flags, and none for a record
past the capacity (`crates/binary-jolt-verifier/src/stages/link/keccak_port/shape.rs:519`). The
Lean placement reads the same cells (`Full.Epoch1.KeccakPartitionCells.cell`). Its cells are
stacked sheet cells: column `c` of row `r` is cycle `r mod 2^{log T}` of sheet `r / 2^{log T}`.
The committed table puts that cell at committed column `256 · sheet + c`, as
`Composition.Epoch1.Original.cell` does.

## What stays a premise

The cycle reduction's table view is a free field of the host (`HostParts.table`). So the
statement needs `ViewReadsFlagCells`: at each flag cell of the corner, the view reads the
committed bit of the sheets. The host table discharges it.

## Main definitions

* `stackedCellPlace`: a stacked sheet cell as a cell of the committed table.
* `cornerFlagCell`: the committed cell of each flag of a Keccak corner's records.
* `ViewReadsFlagCells`: the view reads the corner's flag cells from the sheets.

## Main statements

* `keccakFlagBit_cornerPortTable`: a corner table's flag column, rank by rank.
* `KeccakLinkInputs.flagColumn_eq_keccakFlagBit`: the early partition's flag column is the
  flag bit of the committed corner table.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier Verifier.Transcript
open Spec.Full.Epoch1 (Shape)
open Composition.Full (keccakCells committedCorners committedKeccakRecords committedSheets
  committedBundle sheetKeccakRecords)
open BinaryJoltQed.Piop.Keccak.Link (CornerRecords cornerCapacity cornerPartition LocalLogsOf)
open Ledger.Full (KeccakShape)
open BinaryJoltQed.Piop.Ports (KeccakPortRecord)

/-- **A stacked sheet cell as a cell of the committed table.** Column `column` of stacked row
`row` is cycle `row mod 2^{log T}` and committed column `256 · (row / 2^{log T}) + column`. A cell
outside the sheets, or a missing cell, has no place.

`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/terminal/evaluate.rs:864`
(`add_columns`) -/
def stackedCellPlace (logT logSheets : ℕ) :
    Option (ℕ × ℕ) → Option (Fin (2 ^ logT) × Fin (256 * 2 ^ logSheets))
  | none => none
  | some (column, row) =>
    if inside : row / 2 ^ logT < 2 ^ logSheets ∧ column < 256 then
      some (⟨row % 2 ^ logT, Nat.mod_lt _ (Nat.two_pow_pos logT)⟩,
        ⟨256 * (row / 2 ^ logT) + column, by
          obtain ⟨sheet, inColumn⟩ := inside
          generalize row / 2 ^ logT = q at sheet
          generalize 2 ^ logSheets = t at sheet
          omega⟩)
    else none

/-- **The committed cell of flag `f` of corner `c`'s record of rank `rank`.** A rank at or past
the corner's capacity has none, and so has a corner without cells.

How to read it. `keccakCells` gives the cells of the corner's partition. The flag cell is
stacked, so `stackedCellPlace` places it in the committed table.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/shape.rs:519` (`KeccakPortShape::cell`),
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/pieces.rs:35` (`RecordPieces::new`) -/
def cornerFlagCell (s : Shape) (keccak : KeccakShape) (c : Fin keccak.partitions.length)
    (logT logSheets rank : ℕ) (f : Fin 2) : Option (Fin (2 ^ logT) × Fin (256 * 2 ^ logSheets)) :=
  if rank < cornerCapacity keccak s.records c then
    match keccakCells s (cornerPartition keccak c == .sponge) with
    | some cells => stackedCellPlace logT logSheets (cells.cell rank .flags f.val)
    | none => none
  else none

variable {logT : ℕ}

/-- **The view reads each flag cell of corner `c` as its committed bit.**

Why it is a named premise. The host takes its table view as a field and states nothing about
how it reads the sheets. A host whose table reads each cell as `if bit then 1 else 0`, with the
stacked layout of `stackedCellPlace`, meets it. -/
def ViewReadsFlagCells {s : Shape} (keccak : KeccakShape) (c : Fin keccak.partitions.length)
    (view : Cycles.SizedTable logT (committedBundle s)) (data : (committedBundle s).Data) :
    Prop :=
  ∀ cells, keccakCells s (cornerPartition keccak c == .sponge) = some cells →
    ∀ rank < cornerCapacity keccak s.records c, ∀ f : Fin 2,
      cellValue (view.cells data)
          (stackedCellPlace logT view.logCommittedSheets (cells.cell rank .flags f.val)) =
        if _root_.BinaryJoltQed.Full.Epoch1.readCell (committedSheets data)
            (cells.cell rank .flags f.val) then 1 else 0

/-- **A corner table's flag column, rank by rank**: the record's flag below the capacity, and
zero past it. -/
theorem keccakFlagBit_cornerPortTable {keccak : KeccakShape}
    {entries : _root_.BinaryJoltQed.Full.Epoch1.RecordEntries} (g : CornerRecords keccak entries)
    (c : Fin keccak.partitions.length) (f : Fin 2) (rank : ℕ) :
    keccakFlagBit (cornerPortTable g c) f rank =
      if rank < cornerCapacity keccak entries c then
        (if (g.records c rank).flags[f] then 1 else 0) else 0 := by
  unfold keccakFlagBit keccakRow cornerPortTable
  by_cases below : rank < cornerCapacity keccak entries c
  · simp [below, List.getD_eq_getElem?_getD]
  · have : (List.ofFn fun n : Fin (cornerCapacity keccak entries c) => g.records c n).length ≤
        rank := by simpa using Nat.le_of_not_lt below
    rw [List.getD_eq_default _ _ this]
    fin_cases f <;> simp [below, KeccakPortRecord.dead]

/-- **The early partition's flag column is the flag bit of the committed corner table.**

How to read it. At the record vertex `x`, the record column of flag `f` equals flag `f` of the
record of rank `vertexIndex x` in corner `c`'s committed table.

Why each premise is there. `placed`: the link's flag cells are corner `c`'s. `readsFlags`: the
view reads those cells from the committed sheets. `admittedShape` and `hlogs` build the
committed corners, as the port exit does.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/link/claims.rs:39` (in `link_claims`),
`crates/binary-jolt-verifier/src/stages/link/keccak_port/shape.rs:519` (`KeccakPortShape::cell`) -/
theorem KeccakLinkInputs.flagColumn_eq_keccakFlagBit {s : Shape} (admittedShape : s.IndexCompatible)
    {keccak : KeccakShape} (hlogs : LocalLogsOf keccak s.records)
    {view : Cycles.SizedTable logT (committedBundle s)} {shape : KeccakEarlyShape}
    (inputs : KeccakLinkInputs view shape) (c : Fin keccak.partitions.length)
    (placed : inputs.flagCell = cornerFlagCell s keccak c logT view.logCommittedSheets)
    (draws : KeccakEarlyDraws shape) (data : (committedBundle s).Data)
    (readsFlags : ViewReadsFlagCells keccak c view data) (f : Fin 2)
    (x : Vertex inputs.recordBits) :
    (keccakEarlyPartition shape draws inputs.link).column data (shape.flagPosition f) x =
      keccakFlagBit (cornerPortTable (committedCorners admittedShape hlogs
        (committedKeccakRecords (keccak := keccak)) data) c) f (vertexIndex x) := by
  rw [inputs.flagColumn_eq, placed, keccakFlagBit_cornerPortTable]
  unfold cornerFlagCell
  by_cases below : vertexIndex x < cornerCapacity keccak s.records c
  · simp only [below, ite_true]
    change _ = if (sheetKeccakRecords keccak (committedSheets data) c (vertexIndex x)).flags[f]
      then 1 else 0
    unfold sheetKeccakRecords
    cases cells : keccakCells s (cornerPartition keccak c == .sponge) with
    | none => fin_cases f <;> simp [cellValue, KeccakPortRecord.dead]
    | some cells' =>
      simp only
      rw [readsFlags cells' cells _ below f]
      simp [_root_.BinaryJoltQed.Full.Epoch1.KeccakPartitionCells.readRecord]
      rfl
  · simp [below, cellValue]

end BinaryJoltQed.Piop.Reduce.Ports.Ported
