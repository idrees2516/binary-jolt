import BinaryJoltQed.Piop.Composition.Full.KeccakLink.CommittedFlags
import BinaryJoltQed.Piop.Binary.Proofs.CommittedCells

/-!
# The committed table reads the stacked sheet cells

`ViewReadsFlagCells` asks that the cycle reduction's view read each flag cell of a Keccak corner
as its committed bit. This file proves it for a view whose cells are the committed cells of the
binary component, `Binary.committedCell`.

## What Rust does

The committed table puts column `c` of sheet `q` at flat column `256 · q + c`: the family
terminal reads sheet `q`'s columns from flat column `q · SHEET_COLUMNS`
(`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/terminal/evaluate.rs:864`,
`add_columns`). A stacked row `r` is cycle `r mod 2^{log T}` of sheet `r / 2^{log T}`.
`stackedCellPlace` follows both rules, and `Binary.committedBit` reads flat column `z` as
column `z mod 256` of sheet `z / 256`.

## What stays a premise

The host's table view is a free field. The premise `hCells` says that it reads the committed
cells. The host table discharges it.

## Main statements

* `cellValue_committedCell_stackedCellPlace`: at a stacked cell, the committed table holds the
  cell's bit of the sheets.
* `viewReadsFlagCells_of_committedCell`: a view that reads the committed cells meets
  `ViewReadsFlagCells`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier Verifier.Transcript
open Spec.Full.Epoch1 (Shape)
open Composition.Full (committedBundle committedSheets)
open Ledger.Full (KeccakShape)

variable (s : Shape)

/-- **At a stacked cell, the committed table holds the cell's bit of the sheets**, read as 0 or
1. A cell outside the sheets reads as zero on both sides.

`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/terminal/evaluate.rs:864`
(`add_columns`) -/
theorem cellValue_committedCell_stackedCellPlace (data : (committedBundle s).Data)
    (cell : Option (ℕ × ℕ)) :
    cellValue (Binary.committedCell s data)
        (stackedCellPlace s.core.logT s.core.placement.logSheets cell) =
      if _root_.BinaryJoltQed.Full.Epoch1.readCell (committedSheets data) cell then 1 else 0 := by
  rcases cell with _ | ⟨column, row⟩
  · simp [stackedCellPlace, cellValue, _root_.BinaryJoltQed.Full.Epoch1.readCell]
  · by_cases inside : row / 2 ^ s.core.logT < 2 ^ s.core.placement.logSheets ∧ column < 256
    · have below : row % 2 ^ s.core.logT < 2 ^ s.core.logT := Nat.mod_lt _ (Nat.two_pow_pos _)
      simp only [stackedCellPlace, dite_eq_left inside, cellValue,
        _root_.BinaryJoltQed.Full.Epoch1.readCell,
        dite_eq_left (show _ ∧ _ ∧ _ from ⟨inside.1, below, inside.2⟩), Binary.committedCell_eq_ite]
      unfold Binary.committedBit committedSheets
      have sheet : (256 * (row / 2 ^ s.core.logT) + column) / 256 = row / 2 ^ s.core.logT := by
        omega
      have offset : (256 * (row / 2 ^ s.core.logT) + column) % 256 = column := by omega
      simp only [sheet, offset]
    · simp only [stackedCellPlace, dite_eq_right inside, cellValue,
        _root_.BinaryJoltQed.Full.Epoch1.readCell,
        dite_eq_right (fun h : _ ∧ _ ∧ _ => inside ⟨h.1, h.2.2⟩)]
      simp

/-- **Equal tables with equal sheet counts read the same stacked cells.** -/
theorem cellValue_stackedCellPlace_cast {logT logSheets logSheets' : ℕ}
    (hSheets : logSheets = logSheets')
    (cells : Fin (2 ^ logT) → Fin (256 * 2 ^ logSheets) → F128)
    (cells' : Fin (2 ^ logT) → Fin (256 * 2 ^ logSheets') → F128)
    (same : ∀ j z, cells j z = cells' j (Fin.cast (by rw [hSheets]) z))
    (cell : Option (ℕ × ℕ)) :
    cellValue cells (stackedCellPlace logT logSheets cell) =
      cellValue cells' (stackedCellPlace logT logSheets' cell) := by
  subst hSheets
  have : cells = cells' := funext fun j => funext fun z => by simpa using same j z
  rw [this]

/-- **A table that reads the committed cells reads each flag cell as its committed bit.** The
table is over the committed bundle at the shape's trace exponent, as the full host's table is.

Why each premise is there. `hSheets` matches the table's committed sheets to the shape's.
`hCells` says that the table reads the committed cells. These are the premises of
`Cycles.SizedTable.cellsBoolean_of_committedCell`. -/
theorem viewReadsFlagCells_of_committedCell (keccak : KeccakShape)
    (c : Fin keccak.partitions.length) (view : Cycles.SizedTable s.core.logT (committedBundle s))
    (hSheets : view.logCommittedSheets = s.core.placement.logSheets)
    (hCells : ∀ data j z, view.cells data j z =
      Binary.committedCell s data j (Fin.cast (by rw [hSheets]) z))
    (data : (committedBundle s).Data) : ViewReadsFlagCells keccak c view data := by
  intro cells _ rank _ f
  rw [cellValue_stackedCellPlace_cast hSheets _ _ (hCells data),
    cellValue_committedCell_stackedCellPlace]

end BinaryJoltQed.Piop.Reduce.Ports.Ported
