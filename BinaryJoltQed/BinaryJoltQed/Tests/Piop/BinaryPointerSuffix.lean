import BinaryJoltQed.Piop.Binary.Proofs.CommittedPointer

/-!
# A binary pointer whose capacity is not a power of two

A binary family of capacity three runs its record check over a cube of four ranks. Rank three
has no committed cell. The verifier treats it as a record that names cycle zero. This file
builds such a family, with one digit of one bit and honest cells. Records zero to two name
cycles one, zero and one.

The committed pointer encodes the cycles at all four ranks, and the padding read vanishes at
rank three. When rank three read all zeros, both checks failed.

## Main results

* `encodes`: the honest cells satisfy `DigitPointer.Encodes` on the four-rank cube.
* `paddingRead_suffix`: the padding read vanishes at rank three for every padding vector.

`crates/binary-jolt-verifier/src/stages/link/binary.rs::BinaryRecordShape::read_claims`
-/

namespace BinaryJoltQed.Tests.Piop.BinaryPointerSuffix

open BinaryJoltQed.Piop.Binary Interactive Verifier.Transcript

/-- One digit of one bit, over a trace of two cycles. -/
def layout : DigitLayout 1 where
  digitCount := 1
  width _ := 1
  width_pos _ := Nat.one_pos
  covers := by simp

/-- The retained placement: two word rectangles, then the auxiliary rectangles of the span of
ranks zero and one and of the span of rank two. -/
def rects : List Full.Rect :=
  [⟨0, 1, 6, 1⟩, ⟨0, 3, 6, 0⟩, ⟨0, 0, 2, 0⟩, ⟨4, 0, 1, 0⟩]

/-- The cycle of each record: one, zero, one, then zero for the suffix rank. -/
def cycle (record : ℕ) : ℕ :=
  if record = 0 ∨ record = 2 then 1 else 0

/-- The honest cells: the column of the named cycle at ranks zero, one and two. -/
def honest (c : ℕ × ℕ) : Bool :=
  decide (c = (1, 0) ∨ c = (2, 0) ∨ c = (5, 0))

/-- The committed pointer of a family of capacity three with honest cells. -/
def pointer (O : OracleBundle) : CommittedPointer O 1 where
  layout := layout
  family := { gf := true, capacity := 3 }
  aux := 2
  rects := rects
  cell _ c := honest c

variable {O : OracleBundle}

/-- Two has two bits. -/
theorem bitWidth_two : Full.bitWidth 2 = 2 := by
  rw [Full.bitWidth, ite_eq_right (by decide), (Nat.log2_eq_iff (n := 2) (k := 1) (by decide)).2
    (by decide)]

/-- Three has two bits. -/
theorem bitWidth_three : Full.bitWidth 3 = 2 := by
  rw [Full.bitWidth, ite_eq_right (by decide), (Nat.log2_eq_iff (n := 3) (k := 1) (by decide)).2
    (by decide)]

/-- The logical cube of capacity three has four ranks. -/
theorem domainHeight_three : Full.domainHeight 3 = 4 := by
  rw [Full.domainHeight, Full.clog2, show 3 - 1 = 2 from rfl, bitWidth_two]
  rfl

/-- Capacity three splits into a span of two ranks and a span of one. -/
theorem capacityRanges_three : Full.capacityRanges 3 = [(0, 1), (2, 0)] := by
  rw [Full.capacityRanges, Full.capacitySpans, bitWidth_three]
  decide

/-- **The lookup of auxiliary column `v` at a rank below three.** Ranks zero and one sit in the
first auxiliary rectangle, two columns per rank. Rank two sits in the second, from column four. -/
theorem cell_eq : ∀ record < 3, ∀ v < 2,
    Full.Epoch1.BinaryFamily.cell { gf := true, capacity := 3 } 2 rects 1 v record =
      some (if record < 2 then (2 * record + v, 0) else (4 + v, 0)) := by
  simp only [Full.Epoch1.BinaryFamily.cell, capacityRanges_three]
  decide

/-- The only digit has no earlier digit, so any sum over the earlier digits is zero. -/
theorem sum_earlier_eq_zero (digit : Fin layout.digitCount) (f : Fin layout.digitCount → ℕ) :
    ∑ earlier ∈ Finset.Iio digit, f earlier = 0 :=
  Finset.sum_eq_zero fun earlier he => by
    have h1 : earlier < digit := Finset.mem_Iio.mp he
    have h2 : earlier.val < digit.val := h1
    have h3 : digit.val < 1 := digit.isLt
    omega

/-- Value `v` of the only digit sits at auxiliary column `v`. -/
theorem column_eq (digit : Fin layout.digitCount) (value : Fin (2 ^ layout.width digit)) :
    (pointer O).column digit value = value.val :=
  (congrArg (· + value.val) (sum_earlier_eq_zero digit fun e => 2 ^ layout.width e)).trans
    (zero_add _)

/-- The only digit of a cycle is its low bit. -/
theorem digitOf_eq (cycle : ℕ) (digit : Fin layout.digitCount) :
    layout.digitOf cycle digit = cycle % 2 := by
  have h : layout.start digit = 0 := sum_earlier_eq_zero digit layout.width
  show cycle / 2 ^ layout.start digit % 2 ^ 1 = cycle % 2
  rw [h]
  simp

/-- Every stored indicator of the four ranks is the indicator of the named cycle's digit. -/
theorem stored_eq (data : O.Data) {record : ℕ} (hrecord : record < 4)
    (digit : Fin layout.digitCount) (value : Fin (2 ^ layout.width digit)) :
    (pointer O).stored data record digit value =
      if value.val = cycle record % 2 then 1 else 0 := by
  have hv : value.val < 2 := value.isLt
  unfold CommittedPointer.stored CommittedPointer.cellBit
  rw [column_eq]
  by_cases hs : (pointer O).InSuffix record
  · have h3 : record = 3 := by
      have h := hs.1
      change 3 ≤ record at h
      omega
    subst h3
    rw [ite_eq_left hs]
    simp [cycle]
  · rw [ite_eq_right hs]
    have hr : record < 3 := by
      by_contra h
      refine hs ⟨?_, ?_⟩
      · change 3 ≤ record
        omega
      · change record < Full.domainHeight 3
        rw [domainHeight_three]
        exact hrecord
    rw [show Full.Epoch1.BinaryFamily.cell (pointer O).family (pointer O).aux (pointer O).rects 1
        value.val record = _ from cell_eq record hr value.val hv]
    rcases value with ⟨v, hv'⟩
    change v < 2 at hv
    interval_cases record <;> interval_cases v <;> simp [pointer, honest, cycle]

/-- **The honest cells encode the cycles on the four-rank cube**, the suffix rank included. -/
theorem encodes (data : O.Data) : (pointer O).toDigitPointer.Encodes data 2 cycle := by
  intro record hrecord
  refine ⟨?_, fun digit value => ?_⟩
  · unfold cycle
    split_ifs <;> decide
  · rw [show (pointer O).toDigitPointer.layout.digitOf (cycle record) digit = cycle record % 2
      from digitOf_eq _ _]
    have h4 : (2 : ℕ) ^ 2 = 4 := rfl
    exact stored_eq data (by omega) digit value

/-- **The padding read vanishes at the suffix rank**, for every padding vector. -/
theorem paddingRead_suffix (data : O.Data)
    (padding : Fin (pointer O).toDigitPointer.layout.digitCount → F128) :
    (pointer O).toDigitPointer.paddingRead data padding 3 = 0 := by
  unfold DigitPointer.paddingRead
  refine Finset.sum_eq_zero fun digit _ => ?_
  have h : (pointer O).toDigitPointer.stored data 3 digit ⟨0, Nat.two_pow_pos _⟩ = 1 :=
    (stored_eq data (by decide) digit _).trans (by simp [cycle])
  rw [h, CharTwo.add_self_eq_zero, mul_zero]

end BinaryJoltQed.Tests.Piop.BinaryPointerSuffix
