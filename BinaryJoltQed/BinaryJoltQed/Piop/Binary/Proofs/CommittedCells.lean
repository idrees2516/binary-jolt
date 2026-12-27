import BinaryJoltQed.Piop.Binary.Defs.CoreTable
import BinaryJoltQed.Piop.Composition.Full.Defs.WitnessOracle

/-!
# The cells of the full shape's committed table are bits

The full host reads its committed table from the witness message of `committedBundle s`. The
message's trace sheets are Boolean by type: Rust commits bit columns. So a table that reads
each cell from the sheets as 0 or 1 holds bits, with no extraction fact. This file defines that
reading by cycle and flat committed column, and proves each cell is a bit.

The cells are indexed by a cycle of `2 ^ s.core.logT` and a flat column of
`256 * 2 ^ s.core.placement.logSheets`, the shape a table sized by the trace exponent takes.

## Main definitions

* `committedBit`, `committedCell`: the bit and the field element at a cycle and a flat column.

## Main statements

* `committedCell_eq_ite`: the cell is `if b then 1 else 0` for the committed bit `b`.
* `committedCell_isBit`: every cell is a bit.
* `SizedTable.cellsBoolean_of_committedCell`: a table whose cells are these holds bits.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Verifier.Transcript (F128)
open Composition.Full (committedBundle)
open Spec.Full.Epoch1 (Shape)
open Reduce.Cycles (SizedTable)

variable (s : Shape)

/-- **The committed bit at a cycle and a flat column.** Flat column `z` is column `z % 256` of
sheet `z / 256`.

How to read it: `data.2.1` is the trace sheets of the witness message; `data.1` is the program
oracle, which holds no trace cell.
`crates/binary-jolt-verifier/src/verifier/commitments.rs::bind_trace` -/
def committedBit (data : (committedBundle s).Data) (cycle : Fin (2 ^ s.core.logT))
    (column : Fin (256 * 2 ^ s.core.placement.logSheets)) : Bool :=
  data.2.1 ⟨column / 256, by have := column.isLt; omega⟩ cycle
    ⟨column % 256, Nat.mod_lt _ (by norm_num)⟩

/-- **The committed cell at a cycle and a flat column**: the committed bit as 0 or 1.

Why this form: Rust commits the trace as bit columns, and the field reads a bit as 0 or 1. The
epoch-1 tables read their cells the same way (`Composition.Epoch1.Original.table`).
`crates/binary-jolt-verifier/src/verifier/commitments.rs::commitment_geometry` -/
def committedCell (data : (committedBundle s).Data) (cycle : Fin (2 ^ s.core.logT))
    (column : Fin (256 * 2 ^ s.core.placement.logSheets)) : F128 :=
  Protocol.Tables.ofBool (committedBit s data cycle column)

/-- **The committed cell is written from its bit**: `if b then 1 else 0`. This is the form the
host's table law asks for (`hostTableBoolean_iff`). -/
theorem committedCell_eq_ite (data : (committedBundle s).Data) (cycle : Fin (2 ^ s.core.logT))
    (column : Fin (256 * 2 ^ s.core.placement.logSheets)) :
    committedCell s data cycle column = if committedBit s data cycle column then 1 else 0 := by
  unfold committedCell
  cases committedBit s data cycle column <;> rfl

/-- **Every committed cell is a bit.** -/
theorem committedCell_isBit (data : (committedBundle s).Data) (cycle : Fin (2 ^ s.core.logT))
    (column : Fin (256 * 2 ^ s.core.placement.logSheets)) :
    Protocol.Tables.IsBit (committedCell s data cycle column) := by
  rw [committedCell_eq_ite]
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- **A table whose cells are the committed cells holds bits.** The table is over the committed
bundle at the shape's trace exponent, as the full host's table is.

Why each premise is there: `hSheets` matches the table's committed sheets to the shape's.
`hCells` says the table reads the committed cells. -/
theorem _root_.BinaryJoltQed.Piop.Reduce.Cycles.SizedTable.cellsBoolean_of_committedCell
    (view : SizedTable s.core.logT (committedBundle s))
    (hSheets : view.logCommittedSheets = s.core.placement.logSheets)
    (hCells : ∀ data j z, view.cells data j z =
      committedCell s data j (Fin.cast (by rw [hSheets]) z))
    (data : (committedBundle s).Data) : view.CellsBoolean data := fun j z => by
  rw [hCells]
  exact committedCell_isBit s data _ _

end BinaryJoltQed.Piop.Binary
