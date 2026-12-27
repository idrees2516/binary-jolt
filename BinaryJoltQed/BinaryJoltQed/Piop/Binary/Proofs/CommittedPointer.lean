import BinaryJoltQed.Piop.Binary.Defs.Certificate
import BinaryJoltQed.Piop.Binary.Defs.CommittedPointer
import BinaryJoltQed.Piop.Integer.Proofs.Multilinear
import BinaryJoltQed.Spec.Full.Proofs.Placement
import BinaryJoltQed.Spec.Full.Proofs.Placement.Epoch1

/-!
# The committed pointer: its cells and the public suffix

A pointer read from the Boolean commitment stores only bits. This holds at every rank, live,
padding or past the record table, and needs no premise.

Below the capacity, every stored indicator is the bit of a cell of the auxiliary group's
rectangles. From the capacity to the end of the logical cube, the indicators are those of cycle
zero. A linear read over the logical cube is therefore the read of the committed cells plus
Rust's public suffix correction $S \cdot W$.

## Main statements

* `CommittedPointer.stored_eq_zero_or_one`: every stored indicator is zero or one.
* `Full.Epoch1.BinaryFamily.exists_cell_inside`: on rectangles of the segment sizes, the
  lookup of a cell succeeds, and the cell lies inside its rectangle.
* `CommittedPointer.exists_cell_inside_of_lt_capacity`: a rank below the capacity reads a cell
  inside an auxiliary rectangle of the placement.
* `CommittedPointer.stored_of_lt_capacity`, `CommittedPointer.stored_of_inSuffix`: the two
  branches of the stored indicator.
* `CommittedPointer.logicalRead_eq_committedRead_add`: the logical read is the committed read
  plus the suffix correction.
* `CommittedPointer.suffixMass_eq_one_add`: the suffix mass in Rust's form.
-/

namespace BinaryJoltQed.Full.Epoch1

/-- **A cell lookup succeeds, and the cell lies inside its rectangle**, on rectangles of the
segment sizes.

How to read it: `cell_isSome` says the lookup returns a cell. This lemma also names the
rectangle, among those of group `group` and later, and bounds the local index `x` by the
rectangle's cell count. Lookup success alone does not give the bound.

Why the premises: `shape` gives each rectangle the size of its segment. `hgroup` and `hcolumn`
put the column inside its group. `hrank` puts the rank below the capacity.
`crates/binary-jolt-arith/src/family/segments.rs::Rect::cell` -/
theorem BinaryFamily.exists_cell_inside (family : BinaryFamily) {k : ℕ} {rects : List Rect}
    (shape : rects.map Rect.logCells = family.segments (2 ^ k)) {group column rank width : ℕ}
    (hgroup : (family.groupWidths (2 ^ k))[group]? = some width) (hcolumn : column < width)
    (hrank : rank < family.capacity) :
    ∃ rect ∈ rects.drop (group * (capacityRanges family.capacity).length),
      ∃ x < 2 ^ rect.logCells, family.cell (2 ^ k) rects group column rank = some (rect.cell x) := by
  obtain ⟨cell, hcell⟩ :=
    Option.isSome_iff_exists.mp (family.cell_isSome shape hgroup hcolumn hrank)
  obtain ⟨_, _, _, rect, _, _, hrect, _, _, hbound, hcell'⟩ := locateCell family shape hcell
  exact ⟨rect, List.mem_of_getElem? (by rw [List.getElem?_drop]; exact hrect), _, hbound,
    hcell.trans (congrArg some hcell'.symm)⟩

end BinaryJoltQed.Full.Epoch1

namespace BinaryJoltQed.Piop.Binary.CommittedPointer

open Interactive Verifier.Transcript
open Integer (cubeWeight)

variable {O : OracleBundle} {logT : ℕ} (pointer : CommittedPointer O logT)

/-- **Every stored indicator is a bit**, at every rank.

How to read it: a cell inside the rectangles is a committed bit. A rank of the public suffix
stores the indicator of value zero. Any other rank outside them reads zero. No rank is excluded. -/
theorem stored_eq_zero_or_one (data : O.Data) (record : ℕ)
    (digit : Fin pointer.layout.digitCount) (entry : Fin (2 ^ pointer.layout.width digit)) :
    pointer.stored data record digit entry = 0 ∨ pointer.stored data record digit entry = 1 := by
  unfold stored cellBit
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl
  · split
    · exact Or.inl rfl
    · split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl

/-! ## Ranks below the capacity read committed cells -/

/-- **A rank below the capacity reads a cell inside an auxiliary rectangle.**

How to read it: the placement has one rectangle per capacity span and group, word group first.
`rects.drop k`, with `k` the number of spans, starts at the auxiliary rectangles. The lookup of
column `column` at rank `record` succeeds. It returns local index `x` of one of them, and `x` is
below the rectangle's cell count. So the cell lies inside that rectangle.

Why the premises: `hAux` and `hShape` say the rectangles have the sizes of the family's
segments, as admission requires. `hcolumn` bounds the column by the auxiliary width, as every
digit column is. Group 1 is the auxiliary group for both kinds, so no premise names it.
`binary/descriptor.rs::BinaryRecordShape::segment_exponents` -/
theorem exists_cell_inside_of_lt_capacity {k column record : ℕ} (hAux : pointer.aux = 2 ^ k)
    (hShape : pointer.rects.map Full.Rect.logCells = pointer.family.segments pointer.aux)
    (hcolumn : column < pointer.aux) (hrecord : record < pointer.family.capacity) :
    ∃ rect ∈ pointer.rects.drop (Full.capacityRanges pointer.family.capacity).length,
      ∃ x < 2 ^ rect.logCells,
        pointer.family.cell pointer.aux pointer.rects 1 column record = some (rect.cell x) := by
  rw [hAux] at hShape hcolumn ⊢
  simpa only [one_mul] using
    pointer.family.exists_cell_inside hShape (group := 1) rfl hcolumn hrecord

/-- **Below the capacity, a stored indicator is its committed bit.** -/
theorem stored_of_lt_capacity (data : O.Data) {record : ℕ}
    (hrecord : record < pointer.family.capacity) (digit : Fin pointer.layout.digitCount)
    (entry : Fin (2 ^ pointer.layout.width digit)) :
    pointer.stored data record digit entry =
      pointer.cellBit data (pointer.column digit entry) record := by
  unfold stored
  rw [ite_eq_right fun h => absurd h.1 (Nat.not_le.mpr hrecord)]

/-- **In the public suffix, a record stores cycle zero**: one at value zero, zero elsewhere. -/
theorem stored_of_inSuffix (data : O.Data) {record : ℕ} (hrecord : pointer.InSuffix record)
    (digit : Fin pointer.layout.digitCount) (entry : Fin (2 ^ pointer.layout.width digit)) :
    pointer.stored data record digit entry = if entry.val = 0 then 1 else 0 := by
  unfold stored
  rw [ite_eq_left hrecord]

/-! ## The suffix correction -/

/-- **Below the capacity, a record's read is the read of its committed cells.** -/
theorem recordRead_of_lt_capacity (data : O.Data) (weight : ℕ → F128) {record : ℕ}
    (hrecord : record < pointer.family.capacity) :
    pointer.recordRead data weight record = pointer.committedRecordRead data weight record := by
  unfold recordRead committedRecordRead
  simp only [pointer.stored_of_lt_capacity data hrecord]

/-- **In the public suffix, a record's read is the dead weight**, the read of cycle zero. -/
theorem recordRead_of_inSuffix (data : O.Data) (weight : ℕ → F128) {record : ℕ}
    (hrecord : pointer.InSuffix record) :
    pointer.recordRead data weight record = pointer.deadWeight weight := by
  unfold recordRead deadWeight
  refine Finset.sum_congr rfl fun digit _ => ?_
  rw [Finset.sum_eq_single ⟨0, Nat.two_pow_pos _⟩]
  · rw [pointer.stored_of_inSuffix data hrecord, ite_eq_left rfl, mul_one]
  · intro entry _ hne
    rw [pointer.stored_of_inSuffix data hrecord, ite_eq_right fun h0 => hne (Fin.ext h0), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The logical read is the committed read plus Rust's suffix correction** $S \cdot W$.

How to read it: the record check claims the logical read over all $2^n$ ranks. Rust adds
$S \cdot W$ to that claim and hands the sum to the cycle reduction as a read of committed cells
only. In characteristic two, adding is subtracting, so the two sides agree.
`crates/binary-jolt-verifier/src/stages/link/binary.rs::BinaryRecordShape::read_claims` -/
theorem logicalRead_eq_committedRead_add (data : O.Data) (weight : ℕ → F128) {n : ℕ}
    (point : Fin n → F128) :
    pointer.logicalRead data weight point =
      pointer.committedRead data weight point +
        pointer.suffixMass point * pointer.deadWeight weight := by
  unfold logicalRead committedRead suffixMass
  rw [← Finset.sum_range_add_sum_Ico _ (Full.le_domainHeight pointer.family.capacity),
    Finset.sum_mul]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun record h => by
      rw [pointer.recordRead_of_lt_capacity data weight (Finset.mem_range.mp h)])
    (Finset.sum_congr rfl fun record h => by
      rw [pointer.recordRead_of_inSuffix data weight (Finset.mem_Ico.mp h)])

/-- **The suffix mass in Rust's form**: one plus the mass of the ranks below the capacity.

How to read it: the record point has $n = \lceil \log_2 B \rceil$ coordinates. The equality
weights of the whole cube sum to one, and in characteristic two one minus a mass is one plus it.
Rust sums the mass below the capacity span by span (`RecordPieces::new`).
`pieces.rs::RecordPieces::suffix_mass` -/
theorem suffixMass_eq_one_add (point : Fin (Full.clog2 pointer.family.capacity) → F128) :
    pointer.suffixMass point =
      1 + ∑ record ∈ Finset.range pointer.family.capacity, cubeWeight point record := by
  have total := Integer.sum_cubeWeight_eq_one point
  rw [show 2 ^ Full.clog2 pointer.family.capacity = Full.domainHeight pointer.family.capacity
      from rfl, ← Finset.sum_range_add_sum_Ico _ (Full.le_domainHeight pointer.family.capacity)]
    at total
  unfold suffixMass
  rw [← total, add_comm, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

end BinaryJoltQed.Piop.Binary.CommittedPointer
