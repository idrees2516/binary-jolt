import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.LedgerBase
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Epoch1.FullCrossings
import BinaryJoltQed.Spec.Full.Epoch1.Admission

/-!
# The crossing geometry of a full shape fills the full placement

A full shape fixes the crossing geometry `Shape.crossingGeometry`: the trace and RAM exponents,
the reserved ranks of each crossing family, and its class census. The crossing tables are read
from the full placement, after the Xgf128, Keccak and Zbc rectangles
(`Ports.Epoch1.fullCrossingView`). This file ties the two together.

`Ports.Epoch1.crossingBlocks_fill` asks two facts of a geometry: it has the placement's
exponents, and each family has the ranks that the record entries reserve. Both hold for the
shape's geometry by definition. So on an admitted placement, crossing block `k` of the shape has
the size of rectangle `start + k`, where `start` is the shape's crossing offset.

## Main definitions

* `Shape.crossingOffset`: the index of the first crossing rectangle in the shape's placement.
* `Shape.crossingView`: the crossing tables read from the shape's placement at that offset.

## Main statements

* `Shape.crossingGeometry_logCycles`, `Shape.crossingGeometry_logRamWords`,
  `Shape.crossingGeometry_capacity`: the premises of `crossingBlocks_fill`.
* `Shape.crossingBlocks_fill`: on an admitted placement the shape's blocks fill the crossing
  rectangles, from the offset on.
* `Shape.crossingView_unused`: the shape's view leaves every rank past the capacity unused.
-/

noncomputable section

namespace BinaryJoltQed.Spec.Full.Epoch1

open Piop.Reduce.Ports.Epoch1 (Tables PastCapacityUnused SheetBits crossingStart crossingBlocks
  fullCrossingView fullCrossingView_unused)

variable (s : Shape)

/-- **The crossing geometry has the shape's trace exponent.**

`crates/binary-jolt-verifier/src/statement/straddle.rs::FamilyDescriptor::straddle_table` -/
@[simp] theorem Shape.crossingGeometry_logCycles : s.crossingGeometry.ports.logCycles = s.logT :=
  rfl

/-- **The crossing geometry has the shape's RAM exponent.**

`crates/binary-jolt-verifier/src/statement/straddle.rs::FamilyDescriptor::straddle_table` -/
@[simp] theorem Shape.crossingGeometry_logRamWords :
    s.crossingGeometry.ports.logRamWords = s.logKRam.toNat :=
  rfl

/-- **Each crossing family has the ranks that the record entries reserve.** They are the sum of
the capacities of the family's record types.

`crates/binary-jolt-verifier/src/statement/straddle.rs::FamilyDescriptor::straddle_table` -/
theorem Shape.crossingGeometry_capacity (family : Piop.Straddle.Family) :
    s.crossingGeometry.ports.recordCapacity family =
      Full.Epoch1.familyCapacity s.records (Spec.Epoch1.familyKind family) :=
  rfl

/-- **The index of the first crossing rectangle in the shape's placement.** It is
`Ports.Epoch1.crossingStart`, the Xgf128, Keccak and Zbc rectangle counts added up. It reads as
zero when a Keccak partition has no shape, which an admitted placement excludes.

`crates/binary-jolt-verifier/src/statement/straddle.rs::FamilyDescriptor::straddle_rectangles` -/
def Shape.crossingOffset : ℕ :=
  (crossingStart s.placement s.logT s.logKRam.toNat s.logKBytecode s.records).getD 0

/-- **On an admitted placement the shape's crossing blocks fill the crossing rectangles.** The
crossing offset is Rust's, and block `k` has exactly the cells of rectangle `offset + k`.

Why the premise is there:
* `admitted`: the placement is a valid epoch-1 placement of the shape's capacities. Its clause
  `rects` gives each retained rectangle the size of its segment.

`crates/binary-jolt-verifier/src/statement/straddle.rs::FamilyDescriptor::straddle_rectangles` -/
theorem Shape.crossingBlocks_fill {mirrors : Full.Epoch1.Mirrors}
    (admitted : Full.Epoch1.PlacementAdmitted mirrors s.logT s.logKRam.toNat s.logKBytecode
      s.records s.placement) :
    crossingStart s.placement s.logT s.logKRam.toNat s.logKBytecode s.records =
        some s.crossingOffset ∧
      (crossingBlocks s.crossingGeometry).map List.length =
        (s.placement.rects.drop s.crossingOffset).map fun rect => 2 ^ rect.logCells := by
  obtain ⟨start, found, fill⟩ := Piop.Reduce.Ports.Epoch1.crossingBlocks_fill
    s.crossingGeometry (s.crossingGeometry_logCycles) (s.crossingGeometry_logRamWords)
    s.crossingGeometry_capacity admitted.rects
  have offset : s.crossingOffset = start := by simp [Shape.crossingOffset, found]
  exact ⟨offset ▸ found, offset ▸ fill⟩

/-- **The same fill, from the shape's header admission.**

Why the premise is there:
* `admitted`: the shape passes header admission, whose clause `placementValid` is the placement
  law.

`crates/binary-jolt-verifier/src/statement/straddle.rs::FamilyDescriptor::straddle_rectangles` -/
theorem Shape.crossingBlocks_fill_of_header {mirrors : Full.Epoch1.Mirrors}
    (admitted : s.HeaderAdmitted mirrors) :
    crossingStart s.placement s.logT s.logKRam.toNat s.logKBytecode s.records =
        some s.crossingOffset ∧
      (crossingBlocks s.crossingGeometry).map List.length =
        (s.placement.rects.drop s.crossingOffset).map fun rect => 2 ^ rect.logCells :=
  s.crossingBlocks_fill admitted.placementValid

/-- **The crossing tables read from the shape's placement.** At each oracle datum the tables are
read from the crossing rectangles, from the shape's crossing offset on.

Read `bits data` as the committed Boolean table of the datum `data`.

`crates/binary-jolt-verifier/src/statement/straddle.rs::FamilyDescriptor::straddle_rectangles` -/
def Shape.crossingView {Data : Type} (bits : Data → SheetBits s.logT s.placement.logSheets) :
    Data → Tables s.crossingGeometry :=
  fullCrossingView s.crossingGeometry s.placement s.crossingOffset bits

/-- **The shape's crossing view leaves every rank past the capacity unused, at every datum.**

`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/pieces.rs::RecordPieces::new` -/
theorem Shape.crossingView_unused {Data : Type}
    (bits : Data → SheetBits s.logT s.placement.logSheets) :
    ∀ data family, PastCapacityUnused s.crossingGeometry family (s.crossingView bits data family) :=
  fullCrossingView_unused s.crossingGeometry s.placement s.crossingOffset bits

end BinaryJoltQed.Spec.Full.Epoch1
