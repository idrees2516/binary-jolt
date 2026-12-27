import BinaryJoltQed.Piop.Binary.Proofs.CoreTable
import BinaryJoltQed.Piop.Composition.Defs.Selection
import BinaryJoltQed.Piop.Composition.Full.Interface.Host
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.Original

/-!
# The committed tables that the binary products read hold bits

A binary product reads the core's committed table through `SizedTable.cellTable`, and its trace
sources through sheet zero. Both readings need every committed cell to be a bit
(`SizedTable.CellsBoolean`). This file proves it for the two epoch-1 tables, which define each
cell as `if b then 1 else 0`. The full composition's host takes its table as a field
(`HostObjects.table`) with no such law. `HostTableBoolean` names that law here, and
`hostTableBoolean_of_bool` proves it for a host whose table is written the same way.

## Main statements

* `Composition.traceView_cellsBoolean`: the table of the selected placement holds bits.
* `Composition.Epoch1.Original.table_cellsBoolean`: the original commitment's table holds bits.
* `HostTableBoolean`: the law that the full host's committed table holds bits.
* `hostTableBoolean_of_bool`: that law for a host table written from Boolean cells.
* `hostTableBoolean_iff`: the law holds exactly when the host's table is written so.
-/

noncomputable section

namespace BinaryJoltQed.Piop

open Interactive Verifier Verifier.Transcript
open Reduce.Cycles (SizedTable)

/-- **The table of the selected placement holds bits.** Every committed cell of
`Composition.traceView` is 0 or 1, on any witness sheets.

Why no premise: the view writes each cell as `if cell then 1 else 0` from the Boolean sheets.
`crates/binary-jolt-verifier/src/verifier/commitments.rs::commitment_geometry` -/
theorem Composition.traceView_cellsBoolean (shape : Spec.Shape) (admitted : Verifier.Admitted)
    (data : (Composition.original shape).Data) :
    (Composition.traceView shape admitted).CellsBoolean data :=
  SizedTable.cellsBoolean_of_bool _ (fun j z => Composition.cell (shape := shape) data j z)
    (fun _ _ => rfl)

/-- **The original commitment's table holds bits.** Every committed cell of
`Epoch1.Original.table` is 0 or 1, on any witness sheets.

Why no premise: the table writes each cell as `if cell then 1 else 0` from the Boolean sheets.
`crates/binary-jolt-verifier/src/verifier/commitments.rs::commitment_geometry` -/
theorem Composition.Epoch1.Original.table_cellsBoolean (frame : Spec.Epoch1.PlacedHeader)
    (admitted : Admitted) (data : (Original.bundle frame).Data) :
    (Original.table frame admitted).CellsBoolean data :=
  SizedTable.cellsBoolean_of_bool _ (fun j z => Original.cell frame data j z) (fun _ _ => rfl)

namespace Binary

/-- **The full host's committed table holds bits.** For every shape and committed data, each
cell of `HostObjects.table` is 0 or 1. It is `SizedTable.CellsBoolean`, stated on the sized table
that the host carries.

Why it is a named law: `HostObjects` takes the table as a field and states nothing about its
cells. The commitment phase supplies the table. In Rust the committed polynomial is a packed
Boolean witness, so each cell is a bit by construction. A host built from the epoch-1 tables
meets the law by `hostTableBoolean_of_bool`. No extraction fact is needed: the law is about how
the table reads the data, not about the prover.
`crates/binary-jolt-verifier/src/verifier/commitments.rs::commitment_geometry` -/
def HostTableBoolean (H : Composition.Full.HostObjects) : Prop :=
  ∀ s (data : (H.Bundle s).Data) j z, Protocol.Tables.IsBit ((H.table s).cells data j z)

/-- **A host table written from Boolean cells holds bits.** Suppose each cell of the host's
table is `if b then 1 else 0` for some Boolean reading `b` of the data. Then the host meets
`HostTableBoolean`.

Why the premise: `hCells` is how the epoch-1 tables define their cells. A concrete host whose
table is `Composition.traceView` or `Epoch1.Original.table` meets it by `rfl`. -/
theorem hostTableBoolean_of_bool (H : Composition.Full.HostObjects)
    (hCells : ∀ s, ∃ b : (H.Bundle s).Data → Fin (2 ^ s.core.logT) →
      Fin (256 * 2 ^ (H.table s).logCommittedSheets) → Bool,
      ∀ data j z, (H.table s).cells data j z = if b data j z then 1 else 0) :
    HostTableBoolean H := by
  intro s data j z
  obtain ⟨b, hb⟩ := hCells s
  rw [hb]
  cases b data j z
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **What the full host's table must be.** The host meets `HostTableBoolean` exactly when each
cell of its table is `if b then 1 else 0` for some Boolean reading `b` of the committed data.

How to read it: the right side is the premise of `hostTableBoolean_of_bool`. So a concrete host
meets the law by writing its table from Boolean cells, and only so. -/
theorem hostTableBoolean_iff (H : Composition.Full.HostObjects) :
    HostTableBoolean H ↔ ∀ s, ∃ b : (H.Bundle s).Data → Fin (2 ^ s.core.logT) →
      Fin (256 * 2 ^ (H.table s).logCommittedSheets) → Bool,
      ∀ data j z, (H.table s).cells data j z = if b data j z then 1 else 0 := by
  refine ⟨fun h s => ⟨fun data j z => decide ((H.table s).cells data j z = 1),
    fun data j z => ?_⟩, hostTableBoolean_of_bool H⟩
  rcases h s data j z with hz | hz <;> simp [hz]

end Binary

end BinaryJoltQed.Piop
