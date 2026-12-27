import BinaryJoltQed.Piop.Composition.Full.Defs.WitnessOracle
import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.CrossingPlacement
import BinaryJoltQed.Spec.Full.Defs.Placement.RecordCells

/-!
# The crossing records of a run, read from the full placement

A full placement puts the Xgf128, Keccak and Zbc rectangles first. Rust slices the crossing
rectangles after them (`statement/straddle.rs::FamilyDescriptor::straddle_rectangles`). The shape's
crossing view `Shape.crossingView` reads the crossing rows there, at the shape's crossing offset,
with the shape's own geometry.

This file decodes those rows into the committed records that the port exit reads.

* `traceBits` lays the committed sheets side by side, 256 columns per sheet.
* `decodeCrossingRow` reads both pointers from their indicators, as Rust's packed pointer
  layout places them, and a store's increment.
* `crossingRecords` decodes each live rank of a family's table.

Nothing here needs a premise. On an admitted header the shape's crossing offset is Rust's, and
its blocks fill the crossing rectangles (`Shape.crossingBlocks_fill_of_header`).

## Main definitions

* `traceBits`, `rankVertex`, `decodeCrossingRow`, `crossingRecords`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Spec.Full.Epoch1 (Shape)
open BinaryJoltQed.Piop.Ports.Epoch1 (CommittedRecord)
open BinaryJoltQed.Piop.Reduce.Ports (Vertex pointerWidth StraddleFamily)
open BinaryJoltQed.Piop.Reduce.Ports.Epoch1 (Geometry Row SheetBits)

/-- **The committed sheets side by side.** Column `256 * sheet + c` at cycle `j` is column `c`
of sheet `sheet` at cycle `j`. This is the layout that the crossing view reads. -/
def traceBits {s : Shape} (sheets : TraceSheets s) : SheetBits s.logT s.placement.logSheets :=
  fun cycle column =>
    sheets ⟨column.val / 256, (Nat.div_lt_iff_lt_mul (by norm_num)).mpr
        (by have := column.isLt; simp only [Shape.core, Spec.Full.Epoch1.basePlacement] at *
            omega)⟩
      cycle ⟨column.val % 256, Nat.mod_lt _ (by norm_num)⟩

/-- **The Boolean point of rank `rank`** with `n` coordinates: bit `c` of the rank, least
significant first. A rank of `2 ^ n` or more wraps around. -/
def rankVertex (n rank : ℕ) : Vertex n :=
  fun coordinate => ⟨rank / 2 ^ coordinate.val % 2, Nat.mod_lt _ (by norm_num)⟩

/-- **A pointer read from a row's indicator bits.** The indicator columns follow Rust's packed
pointer layout of `bits` address bits, so this is `Full.Epoch1.readAffine` on them. A column
past the pointer's width reads as zero.
`crates/binary-jolt-arith/src/family/pointer/packed.rs::Pointer::packed_cell` -/
def readIndicators (bits : ℕ) (indicators : Fin (pointerWidth bits) → Bool) : ℕ :=
  _root_.BinaryJoltQed.Full.Epoch1.readAffine (Spec.straddleWidths bits) fun i =>
    if h : i < pointerWidth bits then indicators ⟨i, h⟩ else false

/-- **The projected record of a crossing row**: its cycle and first word, read from their
indicators, and for a store its increment. A load has no increment.

How to read it: `geometry.shape family` fixes both pointer layouts.
`crates/binary-jolt-prover/src/stages/link/ports/straddle.rs::write_straddle_records` -/
def decodeCrossingRow {geometry : Geometry} {family : StraddleFamily}
    (row : Row geometry family) : Straddle.Projected where
  cycle := readIndicators geometry.ports.logCycles row.cycleAux
  baseWord := readIndicators (geometry.shape family).logRamWords row.baseAux
  delta := if family = .store then some row.delta else none

/-- **The committed records of a crossing family**, read from the full placement. The shape's
crossing view reads the family's rows at the shape's crossing offset. Each live rank's row
becomes one committed record, with the public class of its tile.

Nothing is a premise: the shape fixes the geometry, the placement and the offset.
`crates/binary-jolt-verifier/src/statement/straddle.rs::FamilyDescriptor::straddle_rectangles`,
`crates/binary-jolt-prover/src/stages/link/ports/straddle.rs::write_straddle_records` -/
def crossingRecords (s : Shape) (family : StraddleFamily) (data : (committedBundle s).Data) :
    List CommittedRecord :=
  Reduce.Ports.Epoch1.liveRecords s.crossingGeometry family fun rank =>
    decodeCrossingRow
      (s.crossingView (fun data => traceBits (s := s) data.2.1) data family
        (rankVertex _ rank))

end BinaryJoltQed.Piop.Composition.Full
