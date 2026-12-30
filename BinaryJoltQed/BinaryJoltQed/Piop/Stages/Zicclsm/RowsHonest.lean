import BinaryJoltQed.Piop.Integer.Records.Proofs.Layout.Geometry
import BinaryJoltQed.Piop.Stages.Zicclsm.Rows

/-!
# Decoding inverts the honest straddle writer

The honest prover writes each live record of a declared straddle family into the placed
rectangles: the 128 bits of a store's increment, and for each digit of the cycle and base
pointers the one indicator of the digit's value, or none for the value zero. Ranks from the live
count up are left blank.

This module proves that `decodedRows` reads those records back when the rectangles are
pairwise disjoint, inside the committed table and sized to their pieces
(`ZicclsmPlacement.Valid`), and the committed cells inside the rectangles are the cells the
writer sets (`StraddleCellsHonest`). The verifier does not check `ZicclsmPlacement.Valid`: it
recomputes the placement with the segment allocator and never runs `Rect::valid_set` on the
straddle rectangles, so the property is one of the allocator.

## Main definitions

* `StraddleSegment.logSize`, `straddlePointerDigit`, `straddleIndicator`, `straddleHonestBit`:
  the cells per record of a segment and the bit the writer puts in each.
* `ZicclsmPlacement.Valid`: the rectangles are disjoint, inside the table and correctly sized.
* `StraddleWritten`, `StraddleCellsHonest`, `straddleHonestRows`, `StraddleRecordFits`: the
  cells the writer sets, the committed data that holds them, the rows it encodes and the
  records it can encode.

## Main statements

* `recordCell_injective`: distinct committed bits of distinct records use distinct cells.
* `straddleRecordBit_eq_honest`: every committed bit reads what the writer put there.
* `decodedRows_eq_honest`: decoding returns the honest rows.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open scoped BigOperators
open Interactive (OracleBundle)
open BinaryJoltQed.Piop.Straddle (Family Projected)
open BinaryJoltQed.Piop.Integer.Records (dyadicRanges)

/-! ## The honest bits of a record -/

/-- **The local cells per record of a segment**, as an exponent: $2^7$ increment bits, or the
$2^{\ell}$ indicators of block $\ell$.
`crates/binary-jolt-arith/src/straddle/geometry.rs::Segment::log_size` (lines 32-38) -/
def StraddleSegment.logSize : StraddleSegment → ℕ
  | .delta => 7
  | .cycle _ logBlock => logBlock
  | .base _ logBlock => logBlock

/-- **Digit `digit` of a pointer value**, digits low first: the `widths[digit]` bits of `value`
above the lower digits.
`crates/binary-jolt-prover/src/stages/link/ports/straddle.rs::write_straddle_records`
(line 711) -/
def straddlePointerDigit (widths : List ℕ) (value digit : ℕ) : ℕ :=
  value / 2 ^ (widths.take digit).sum % 2 ^ widths.getD digit 0

/-- **The honest indicator**: cell `h` of block $\ell$ of a digit of width $k$ is set exactly
when the digit's value is $2^k - 2^{\ell+1} + h + 1$, the value that cell stands for. -/
def straddleIndicator (value width logBlock h : ℕ) : Bool :=
  decide (value = 2 ^ width - 2 ^ (logBlock + 1) + h + 1)

/-- **The bit the honest writer puts in local cell `x` of `segment`** of a record: bit `x` of a
store's increment, or the indicator of the pointer digit's value.
`crates/binary-jolt-prover/src/stages/link/ports/straddle.rs::write_straddle_records`
(lines 618-643 for the increment, 676-704 for the pointers) -/
def straddleHonestBit (cycleWidths baseWidths : List ℕ) (row : Projected) :
    StraddleSegment → ℕ → Bool
  | .delta, x => (row.delta.getD 0).getLsbD x
  | .cycle digit logBlock, h =>
    straddleIndicator (straddlePointerDigit cycleWidths row.cycle digit)
      (cycleWidths.getD digit 0) logBlock h
  | .base digit logBlock, h =>
    straddleIndicator (straddlePointerDigit baseWidths row.baseWord digit)
      (baseWidths.getD digit 0) logBlock h

/-- The blank row sets no cell. -/
theorem straddleHonestBit_blank (cycleWidths baseWidths : List ℕ) (family : Family)
    (segment : StraddleSegment) (x : ℕ) :
    straddleHonestBit cycleWidths baseWidths (Projected.blank family) segment x = false := by
  have zero : ∀ width logBlock h, straddleIndicator 0 width logBlock h = false :=
    fun _ _ _ => decide_eq_false fun e => Nat.succ_ne_zero _ e.symm
  cases segment with
  | delta =>
    show ((if family = .store then some 0 else none : Option (BitVec 128)).getD 0).getLsbD x =
      false
    split <;> exact BitVec.getLsbD_zero
  | cycle digit logBlock =>
    simp only [straddleHonestBit, Projected.blank, straddlePointerDigit, Nat.zero_div,
      Nat.zero_mod]
    exact zero _ _ _
  | base digit logBlock =>
    simp only [straddleHonestBit, Projected.blank, straddlePointerDigit, Nat.zero_div,
      Nat.zero_mod]
    exact zero _ _ _

/-! ## Decoding honest bits -/

/-- **The indicator blocks list the nonzero digit values once each**: block $\ell$ of a digit of
width $k$ holds the $2^{\ell}$ values from $2^k - 2^{\ell+1} + 1$, and the blocks together hold
$1, \dots, 2^k - 1$. -/
theorem sum_indicatorBlocks (f : ℕ → ℕ) (width : ℕ) :
    ∑ logBlock ∈ Finset.range width, ∑ h ∈ Finset.range (2 ^ logBlock),
        f (2 ^ width - 2 ^ (logBlock + 1) + h + 1) =
      ∑ u ∈ Finset.range (2 ^ width - 1), f (u + 1) := by
  induction width generalizing f with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, pow_zero, Nat.sub_self]
  | succ k ih =>
    have hk : 2 ^ (k + 1) - 1 = 2 ^ k + (2 ^ k - 1) := by
      have := Nat.one_le_two_pow (n := k)
      rw [pow_succ]
      omega
    rw [Finset.sum_range_succ, hk, Finset.sum_range_add,
      Nat.add_comm (∑ u ∈ Finset.range (2 ^ k), f (u + 1))]
    congr 1
    · calc ∑ ℓ ∈ Finset.range k, ∑ h ∈ Finset.range (2 ^ ℓ),
              f (2 ^ (k + 1) - 2 ^ (ℓ + 1) + h + 1)
          = ∑ ℓ ∈ Finset.range k, ∑ h ∈ Finset.range (2 ^ ℓ),
              f (2 ^ k + (2 ^ k - 2 ^ (ℓ + 1) + h + 1)) :=
            Finset.sum_congr rfl fun ℓ hl => Finset.sum_congr rfl fun h _ => by
              have : 2 ^ (ℓ + 1) ≤ 2 ^ k :=
                Nat.pow_le_pow_right (by norm_num) (Finset.mem_range.mp hl)
              rw [pow_succ 2 k]
              congr 1
              omega
        _ = ∑ u ∈ Finset.range (2 ^ k - 1), f (2 ^ k + u + 1) :=
            ih fun u => f (2 ^ k + u)
    · simp only [Nat.sub_self, Nat.zero_add]

variable {bit : StraddleSegment → ℕ → ℕ → Bool} {block : ℕ → ℕ → StraddleSegment}

/-- **A digit whose cells are the honest indicators of `value`** sums `c` over its set cells to
`c value`, or to zero for the value zero. -/
theorem sum_honestIndicators {digit width value : ℕ}
    (hbit : ∀ logBlock < width, ∀ h < 2 ^ logBlock,
      bit (block digit logBlock) logBlock h = straddleIndicator value width logBlock h)
    (hv : value < 2 ^ width) (c : ℕ → ℕ) :
    ∑ logBlock ∈ Finset.range width, ∑ h ∈ Finset.range (2 ^ logBlock),
        (if bit (block digit logBlock) logBlock h then
          c (2 ^ width - 2 ^ (logBlock + 1) + h + 1) else 0) =
      if value = 0 then 0 else c value := by
  calc _ = ∑ logBlock ∈ Finset.range width, ∑ h ∈ Finset.range (2 ^ logBlock),
          (fun u => if value = u then c u else 0) (2 ^ width - 2 ^ (logBlock + 1) + h + 1) :=
        Finset.sum_congr rfl fun logBlock hl => Finset.sum_congr rfl fun h hh => by
          simp only [hbit logBlock (Finset.mem_range.mp hl) h (Finset.mem_range.mp hh),
            straddleIndicator, decide_eq_true_eq]
    _ = ∑ u ∈ Finset.range (2 ^ width - 1), if value = u + 1 then c (u + 1) else 0 :=
        sum_indicatorBlocks (fun u => if value = u then c u else 0) width
    _ = _ := by
      cases value with
      | zero =>
        rw [ite_eq_left rfl]
        exact Finset.sum_eq_zero fun u _ => ite_eq_right (Nat.succ_ne_zero u).symm
      | succ n =>
        rw [ite_eq_right (Nat.succ_ne_zero n), Finset.sum_eq_single n, ite_eq_left rfl]
        · exact fun b _ hb => ite_eq_right fun e => hb (Nat.succ.inj e).symm
        · exact fun hn => absurd (Finset.mem_range.mpr (by omega)) hn

/-- **An honest digit decodes to its value.** -/
theorem straddleDigit_eq_of_indicators {digit width value : ℕ}
    (hbit : ∀ logBlock < width, ∀ h < 2 ^ logBlock,
      bit (block digit logBlock) logBlock h = straddleIndicator value width logBlock h)
    (hv : value < 2 ^ width) : straddleDigit bit block digit width = value :=
  (sum_honestIndicators hbit hv fun u => u).trans (by
    by_cases h : value = 0
    · rw [ite_eq_left h, h]
    · exact ite_eq_right h)

/-- **An honest digit is one-hot.** -/
theorem straddleDigitCount_le_of_indicators {digit width value : ℕ}
    (hbit : ∀ logBlock < width, ∀ h < 2 ^ logBlock,
      bit (block digit logBlock) logBlock h = straddleIndicator value width logBlock h)
    (hv : value < 2 ^ width) : straddleDigitCount bit block digit width ≤ 1 :=
  (sum_honestIndicators hbit hv fun _ => 1).trans_le (by
    split
    · exact Nat.zero_le 1
    · exact le_rfl)

/-- The digits of a value, each at the sum of the lower widths, add up to its low bits. -/
theorem sum_straddlePointerDigit (widths : List ℕ) (value : ℕ) :
    ∑ digit ∈ Finset.range widths.length,
        2 ^ (widths.take digit).sum * straddlePointerDigit widths value digit =
      value % 2 ^ widths.sum := by
  have step : ∀ n ≤ widths.length, ∑ digit ∈ Finset.range n,
      2 ^ (widths.take digit).sum * straddlePointerDigit widths value digit =
        value % 2 ^ (widths.take n).sum := by
    intro n
    induction n with
    | zero => intro _; simp only [Finset.range_zero, Finset.sum_empty, List.take_zero,
        List.sum_nil, pow_zero, Nat.mod_one]
    | succ n ih =>
      intro hn
      have hlt : n < widths.length := hn
      rw [Finset.sum_range_succ, ih (Nat.le_of_lt hlt), List.sum_take_succ _ _ hlt, pow_add,
        Nat.mod_mul, straddlePointerDigit, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hlt, Option.getD_some]
  have := step _ le_rfl
  rwa [List.take_length] at this

/-- **An honest pointer decodes to its value**, for a value below $2^n$ with digit widths
summing to $n$. -/
theorem straddlePointer_eq_of_indicators {widths : List ℕ} {value : ℕ}
    (hbit : ∀ digit < widths.length, ∀ logBlock < widths.getD digit 0, ∀ h < 2 ^ logBlock,
      bit (block digit logBlock) logBlock h =
        straddleIndicator (straddlePointerDigit widths value digit) (widths.getD digit 0)
          logBlock h)
    (hv : value < 2 ^ widths.sum) : straddlePointer bit block widths = value :=
  calc straddlePointer bit block widths
      = ∑ digit ∈ Finset.range widths.length,
          2 ^ (widths.take digit).sum * straddlePointerDigit widths value digit :=
        Finset.sum_congr rfl fun digit hdigit =>
          congrArg (2 ^ (widths.take digit).sum * ·)
            (straddleDigit_eq_of_indicators (hbit digit (Finset.mem_range.mp hdigit))
              (Nat.mod_lt _ (Nat.two_pow_pos _)))
    _ = value := by rw [sum_straddlePointerDigit, Nat.mod_eq_of_lt hv]

/-- **An honest pointer is one-hot.** -/
theorem pointerOneHot_of_indicators {widths : List ℕ} {value : ℕ}
    (hbit : ∀ digit < widths.length, ∀ logBlock < widths.getD digit 0, ∀ h < 2 ^ logBlock,
      bit (block digit logBlock) logBlock h =
        straddleIndicator (straddlePointerDigit widths value digit) (widths.getD digit 0)
          logBlock h) : PointerOneHot bit block widths :=
  fun digit hdigit =>
    straddleDigitCount_le_of_indicators (hbit digit hdigit) (Nat.mod_lt _ (Nat.two_pow_pos _))

private theorem sum_testBit_eq_mod (m n : ℕ) :
    ∑ i ∈ Finset.range n, (if m.testBit i then 2 ^ i else 0) = m % 2 ^ n := by
  induction n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, pow_zero, Nat.mod_one]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ, Nat.mod_mul, Nat.testBit_eq_decide_div_mod_eq]
    split
    next hc => rw [of_decide_eq_true hc, Nat.mul_one]
    next hc => rw [Nat.mod_two_ne_one.mp fun e => hc (decide_eq_true e), Nat.mul_zero]

/-- **An honest increment decodes to itself.** -/
theorem straddleDelta_eq {delta : BitVec 128}
    (hbit : ∀ i < 128, bit .delta 7 i = delta.getLsbD i) : straddleDelta bit = delta := by
  have hsum : (∑ i ∈ Finset.range 128, if bit .delta 7 i then 2 ^ i else 0) = delta.toNat :=
    calc _ = ∑ i ∈ Finset.range 128, if delta.toNat.testBit i then 2 ^ i else 0 :=
          Finset.sum_congr rfl fun i hi => by
            rw [hbit i (Finset.mem_range.mp hi), BitVec.testBit_toNat]
      _ = delta.toNat := by rw [sum_testBit_eq_mod, Nat.mod_eq_of_lt delta.isLt]
  apply BitVec.eq_of_toNat_eq
  rw [straddleDelta, BitVec.toNat_ofNat, hsum, Nat.mod_eq_of_lt delta.isLt]

/-- The block of $2^{\ell}$ indicators of digit `digit` is a segment of the pointer. -/
theorem mem_digitBlocks {widths : List ℕ} {digit logBlock : ℕ} (hd : digit < widths.length)
    (hl : logBlock < widths.getD digit 0) : block digit logBlock ∈ digitBlocks widths block :=
  List.mem_flatMap.mpr ⟨digit, List.mem_range.mpr hd,
    List.mem_map.mpr ⟨logBlock, List.mem_reverse.mpr (List.mem_range.mpr hl), rfl⟩⟩

/-- **A record the writer can encode**: its cycle is below $T$, its base word below $K$, and it
carries an increment exactly when it is a store. The writer rejects a pointer value at or above
$2^n$ (`crates/binary-jolt-prover/src/stages/link/ports/straddle.rs::write_straddle_records`,
lines 699-708). -/
def StraddleRecordFits (logT logKRam : ℕ) (family : Family) (row : Projected) : Prop :=
  row.cycle < 2 ^ logT ∧ row.baseWord < 2 ^ logKRam ∧ (row.delta.isSome ↔ family = .store)

/-- The blank row can be encoded. -/
theorem straddleRecordFits_blank (logT logKRam : ℕ) (family : Family) :
    StraddleRecordFits logT logKRam family (Projected.blank family) := by
  refine ⟨Nat.two_pow_pos _, Nat.two_pow_pos _, ?_⟩
  show (if family = .store then some 0 else none : Option (BitVec 128)).isSome ↔ family = .store
  split
  next h => exact ⟨fun _ => h, fun _ => rfl⟩
  next h => exact ⟨fun e => absurd e Bool.false_ne_true, fun e => absurd e h⟩

/-- **A record whose committed bits are the honest bits of `row` decodes to `row`**, for a row
the writer can encode with digit widths summing to `log T` and `log K_ram`. -/
theorem decoded_eq_of_honestBits {cycleWidths baseWidths : List ℕ} {family : Family}
    {row : Projected}
    (hbit : ∀ segment ∈ segmentOrder family cycleWidths baseWidths, ∀ x < 2 ^ segment.logSize,
      bit segment segment.logSize x = straddleHonestBit cycleWidths baseWidths row segment x)
    (hfit : StraddleRecordFits cycleWidths.sum baseWidths.sum family row) :
    (⟨straddlePointer bit .cycle cycleWidths, straddlePointer bit .base baseWidths,
      if family = .store then some (straddleDelta bit) else none⟩ : Projected) = row := by
  obtain ⟨hc, hb, hδ⟩ := hfit
  obtain ⟨cycle, base, delta⟩ := row
  rw [Projected.mk.injEq]
  refine ⟨straddlePointer_eq_of_indicators (fun digit hd logBlock hl h hh => hbit _
      (List.mem_append_left _ (List.mem_append_right _ (mem_digitBlocks hd hl))) h hh) hc,
    straddlePointer_eq_of_indicators (fun digit hd logBlock hl h hh => hbit _
      (List.mem_append_right _ (mem_digitBlocks hd hl)) h hh) hb, ?_⟩
  by_cases hs : family = .store
  · obtain ⟨δ, rfl⟩ := Option.isSome_iff_exists.mp (hδ.mpr hs)
    have mem : StraddleSegment.delta ∈ segmentOrder family cycleWidths baseWidths :=
      List.mem_append_left _ (List.mem_append_left _ (by
        rw [ite_eq_left hs]; exact List.mem_singleton_self _))
    rw [ite_eq_left hs, straddleDelta_eq fun i hi => hbit .delta mem i hi]
    rfl
  · rw [ite_eq_right hs]
    cases delta with
    | none => rfl
    | some δ => exact absurd (hδ.mp rfl) hs

/-! ## The placement and the honest cells -/

/-- **A placed rectangle holds its cells**: the cell of a local index below its size lies in
it. `crates/binary-jolt-arith/src/family/segments.rs::Rect::cell` (lines 69-75) -/
theorem StraddleRect.cell_contains (rect : StraddleRect) {x : ℕ}
    (hx : x < 2 ^ (rect.logColumns + rect.logRows)) :
    rect.Contains (rect.cell x).1 (rect.cell x).2 :=
  ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (Nat.mod_lt x (Nat.two_pow_pos _)) _,
    Nat.le_add_right _ _,
    Nat.add_lt_add_left (Nat.div_lt_of_lt_mul (by rwa [← pow_add])) _⟩

/-- **Distinct local indices have distinct cells.** -/
theorem StraddleRect.cell_injective (rect : StraddleRect) {x x' : ℕ}
    (h : rect.cell x = rect.cell x') : x = x' := by
  simp only [StraddleRect.cell, Prod.mk.injEq, Nat.add_left_cancel_iff] at h
  rw [← Nat.mod_add_div x (2 ^ rect.logColumns), ← Nat.mod_add_div x' (2 ^ rect.logColumns),
    h.1, h.2]

private theorem mul_add_div_of_lt {a x W : ℕ} (hx : x < W) : (a * W + x) / W = a := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hx),
    Nat.div_eq_of_lt hx, Nat.zero_add]

private theorem mul_add_mod_of_lt {a x W : ℕ} (hx : x < W) : (a * W + x) % W = x := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]

private theorem mul_add_inj {a a' x x' W : ℕ} (hx : x < W) (hx' : x' < W)
    (h : a * W + x = a' * W + x') : a = a' ∧ x = x' :=
  ⟨by rw [← mul_add_div_of_lt (a := a) hx, h, mul_add_div_of_lt hx'],
    by rw [← mul_add_mod_of_lt (a := a) hx, h, mul_add_mod_of_lt hx']⟩

private theorem mul_add_lt {a l w x : ℕ} (ha : a < 2 ^ l) (hx : x < 2 ^ w) :
    a * 2 ^ w + x < 2 ^ (w + l) :=
  calc a * 2 ^ w + x < a * 2 ^ w + 2 ^ w := Nat.add_lt_add_left hx _
    _ = (a + 1) * 2 ^ w := (Nat.succ_mul a _).symm
    _ ≤ 2 ^ l * 2 ^ w := Nat.mul_le_mul_right _ ha
    _ = 2 ^ (w + l) := by rw [pow_add, Nat.mul_comm]

private theorem mul_add_lt_mul {s p S P : ℕ} (hs : s < S) (hp : p < P) : s * P + p < S * P :=
  calc s * P + p < s * P + P := Nat.add_lt_add_left hp _
    _ = (s + 1) * P := (Nat.succ_mul s P).symm
    _ ≤ S * P := Nat.mul_le_mul_right _ hs

/-- **A rank below $R$ lies in a rank span.** -/
theorem rankSpanIndex_isSome {ranks g : ℕ} (h : g < ranks) : (rankSpanIndex ranks g).isSome := by
  have mem := List.mem_range.mpr h
  rw [← Integer.Records.LayoutProof.flatMap_dyadicExponents_eq_range] at mem
  obtain ⟨j, hj, hmem⟩ := List.mem_flatMap.mp mem
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hmem
  rw [Option.isSome_iff_ne_none]
  intro hnone
  unfold rankSpanIndex at hnone
  have := List.findIdx?_eq_none_iff.mp hnone _ (List.mem_map.mpr ⟨j, hj, rfl⟩)
  exact absurd ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (List.mem_range.mp hk) _⟩
    (of_decide_eq_false this)

/-- **The cell of a committed bit of a record**, unfolded: the rank's span `p`, the rectangle of
segment `s` and span `p`, and the record's local index in it. -/
theorem recordCell_eq_some {rects : List StraddleRect} {ranks segment logWidth g x : ℕ}
    {cell : ℕ × ℕ} (h : recordCell rects ranks segment logWidth g x = some cell) :
    ∃ p < (dyadicRanges ranks).length,
      ((dyadicRanges ranks).getD p (0, 0)).1 ≤ g ∧
      g < ((dyadicRanges ranks).getD p (0, 0)).1 + 2 ^ ((dyadicRanges ranks).getD p (0, 0)).2 ∧
      ∃ rect, rects[segment * (dyadicRanges ranks).length + p]? = some rect ∧
        rect.cell ((g - ((dyadicRanges ranks).getD p (0, 0)).1) * 2 ^ logWidth + x) = cell := by
  obtain ⟨p, hs, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rect, hr, h⟩ := Option.map_eq_some_iff.mp h
  unfold rankSpanIndex at hs
  obtain ⟨hp, hpred, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hs
  have hpred := of_decide_eq_true hpred
  have e : (dyadicRanges ranks).getD p (0, 0) = (dyadicRanges ranks)[p] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some]
  rw [← e] at hpred
  exact ⟨p, hp, hpred.1, hpred.2, rect, hr, h⟩

section Placement

variable (placement : ZicclsmPlacement) (ranks : Family → ℕ) (logT logKRam : ℕ)
  (declared : Family → Prop)

/-- **The straddle rectangles are disjoint, inside the committed table and sized to their
pieces**, for the declared families: every rectangle lies in the 256 columns of a sheet and the
$2^{\log T + \log P_C}$ committed rows; rectangles at distinct places of the families' lists
share no cell; and a declared family has one rectangle for each segment and rank span, of
$2^{w + h}$ cells for a segment of $2^w$ cells per record and a span of $2^h$ ranks.

This is `Rect::valid_set`
(`crates/binary-jolt-arith/src/family/segments.rs::Rect::valid_set`, lines 116-145, with
`Rect::fits_in`, lines 103-113) together with the piece sizes of `Segment::pieces`
(`crates/binary-jolt-arith/src/straddle/geometry.rs::Segment::pieces`, lines 25-29). The
verifier does not check it: it recomputes the placement with the segment allocator
(`crates/binary-jolt-arith/src/family/segments.rs::Placement::new`, lines 355-357, called at
`crates/binary-jolt-verifier/src/stages/link/binary/descriptor.rs:812`) and splits it per family
(`crates/binary-jolt-verifier/src/statement/straddle.rs::placed_straddles`, lines 368-392),
without running `Rect::valid_set` on the straddle rectangles. The allocator's output has this
property (`ZicclsmPlacement.valid_of_allocate`). -/
structure ZicclsmPlacement.Valid : Prop where
  /-- Every rectangle lies inside the committed table. -/
  fits : ∀ family, ∀ rect ∈ placement.rects family,
    rect.column + 2 ^ rect.logColumns ≤ 256 ∧
      rect.row + 2 ^ rect.logRows ≤ 2 ^ (logT + placement.logCommittedSheets)
  /-- Rectangles at distinct places share no cell. -/
  disjoint : ∀ family family' (i i' : ℕ) (rect rect' : StraddleRect),
    (placement.rects family)[i]? = some rect →
    (placement.rects family')[i']? = some rect' → (family, i) ≠ (family', i') →
      ∀ column row, rect.Contains column row → ¬ rect'.Contains column row
  /-- A declared family has one rectangle for each segment and rank span. -/
  length : ∀ family, declared family → (placement.rects family).length =
    (segmentOrder family (straddleDigitWidths logT) (straddleDigitWidths logKRam)).length *
      (dyadicRanges (ranks family)).length
  /-- The rectangle of segment `s` and span `p` has the size of its piece. -/
  sized : ∀ family, declared family →
    ∀ s < (segmentOrder family (straddleDigitWidths logT) (straddleDigitWidths logKRam)).length,
    ∀ p < (dyadicRanges (ranks family)).length, ∀ rect,
      (placement.rects family)[s * (dyadicRanges (ranks family)).length + p]? = some rect →
        rect.logColumns + rect.logRows =
          ((segmentOrder family (straddleDigitWidths logT) (straddleDigitWidths logKRam)).getD
            s .delta).logSize + ((dyadicRanges (ranks family)).getD p (0, 0)).2

variable {placement ranks logT logKRam declared}

/-- **Distinct committed bits of records use distinct cells**: two bits of declared families
with the same table cell are the same bit of the same rank. -/
theorem recordCell_injective (hv : placement.Valid ranks logT logKRam declared)
    {family family' : Family} (hd : declared family) (hd' : declared family')
    {g g' x x' : ℕ} {segment segment' : StraddleSegment}
    (hs : segment ∈ segmentOrder family (straddleDigitWidths logT) (straddleDigitWidths logKRam))
    (hs' : segment' ∈
      segmentOrder family' (straddleDigitWidths logT) (straddleDigitWidths logKRam))
    (hx : x < 2 ^ segment.logSize) (hx' : x' < 2 ^ segment'.logSize) {cell : ℕ × ℕ}
    (h : recordCell (placement.rects family) (ranks family)
      ((segmentOrder family (straddleDigitWidths logT) (straddleDigitWidths logKRam)).idxOf
        segment) segment.logSize g x = some cell)
    (h' : recordCell (placement.rects family') (ranks family')
      ((segmentOrder family' (straddleDigitWidths logT) (straddleDigitWidths logKRam)).idxOf
        segment') segment'.logSize g' x' = some cell) :
    family = family' ∧ g = g' ∧ segment = segment' ∧ x = x' := by
  obtain ⟨p, hp, lo, hi, rect, hr, hc⟩ := recordCell_eq_some h
  obtain ⟨p', hp', lo', hi', rect', hr', hc'⟩ := recordCell_eq_some h'
  have hsl := List.idxOf_lt_length_of_mem hs
  have hsl' := List.idxOf_lt_length_of_mem hs'
  have hsize := hv.sized family hd _ hsl p hp rect hr
  have hsize' := hv.sized family' hd' _ hsl' p' hp' rect' hr'
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsl, Option.getD_some,
    List.getElem_idxOf] at hsize
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsl', Option.getD_some,
    List.getElem_idxOf] at hsize'
  have hin : rect.Contains cell.1 cell.2 := by
    rw [← hc]
    exact rect.cell_contains (by rw [hsize]; exact mul_add_lt (by omega) hx)
  have hin' : rect'.Contains cell.1 cell.2 := by
    rw [← hc']
    exact rect'.cell_contains (by rw [hsize']; exact mul_add_lt (by omega) hx')
  have key : (family,
      (segmentOrder family (straddleDigitWidths logT) (straddleDigitWidths logKRam)).idxOf
        segment * (dyadicRanges (ranks family)).length + p) = (family',
      (segmentOrder family' (straddleDigitWidths logT) (straddleDigitWidths logKRam)).idxOf
        segment' * (dyadicRanges (ranks family')).length + p') := by
    by_contra hne
    exact hv.disjoint family family' _ _ rect rect' hr hr' hne _ _ hin hin'
  simp only [Prod.mk.injEq] at key
  obtain ⟨rfl, hidx⟩ := key
  obtain ⟨hss, rfl⟩ := mul_add_inj hp hp' hidx
  obtain rfl := (List.idxOf_inj hs).mp hss
  obtain rfl : rect = rect' := Option.some.inj (hr.symm.trans hr')
  obtain ⟨hg, rfl⟩ := mul_add_inj hx hx' (rect.cell_injective (hc.trans hc'.symm))
  exact ⟨rfl, by omega, rfl, rfl⟩

variable (placement ranks logT logKRam declared) (live : Family → ℕ)
  (records : Family → ℕ → Projected)

/-- **The cells the honest writer sets**: a table cell is set when it is the cell of a committed
bit of a live rank `g < L` of a declared family whose honest bit is set. Ranks from $L$ up get
no cells: the writer only walks the live records of each rank span.
`crates/binary-jolt-prover/src/stages/link/ports/straddle.rs::write_straddle_records`
(lines 573-591) -/
def StraddleWritten (cell : ℕ × ℕ) : Prop :=
  ∃ family, declared family ∧ ∃ g < live family,
    ∃ segment ∈ segmentOrder family (straddleDigitWidths logT) (straddleDigitWidths logKRam),
    ∃ x < 2 ^ segment.logSize,
      recordCell (placement.rects family) (ranks family)
          ((segmentOrder family (straddleDigitWidths logT) (straddleDigitWidths logKRam)).idxOf
            segment) segment.logSize g x = some cell ∧
        straddleHonestBit (straddleDigitWidths logT) (straddleDigitWidths logKRam)
          (records family g) segment x = true

variable {logT} {O : OracleBundle} (view : SizedTable logT O) (d : O.Data)

/-- **The committed data holds the honest arrangement on the placed rectangles**: a committed
cell inside a placed rectangle is $1$ exactly when the writer sets its table cell. The committed
cell of cycle `j` and column `z` is the table cell of in-sheet column `z mod 256` and row
`⌊z / 256⌋ · T + j`. -/
def StraddleCellsHonest : Prop :=
  ∀ family, ∀ rect ∈ placement.rects family, ∀ j z,
    rect.Contains (z.val % 256) (z.val / 256 * 2 ^ logT + j.val) →
      (view.cells d j z = 1 ↔ StraddleWritten placement ranks logT logKRam declared live records
        (z.val % 256, z.val / 256 * 2 ^ logT + j.val))

/-- **The rows the honest writer encodes**: the live records, and the blank row from rank $L$
up. -/
def straddleHonestRows (family : Family) (g : ℕ) : Projected :=
  if g < live family then records family g else Projected.blank family

variable {placement ranks logKRam declared live records view d}

/-- **Every committed bit reads what the honest writer put there**: bit `x` of `segment` of rank
`g` of a declared family is the honest bit of the honest row. -/
theorem straddleRecordBit_eq_honest (hv : placement.Valid ranks logT logKRam declared)
    (hsheets : view.logCommittedSheets = placement.logCommittedSheets)
    (hlive : ∀ family, declared family → live family ≤ ranks family)
    (hcells : StraddleCellsHonest placement ranks logKRam declared live records view d)
    {family : Family} (hd : declared family) (g : ℕ) {segment : StraddleSegment}
    (hs : segment ∈ segmentOrder family (straddleDigitWidths logT) (straddleDigitWidths logKRam))
    {x : ℕ} (hx : x < 2 ^ segment.logSize) :
    straddleRecordBit placement ranks logKRam view d family g segment segment.logSize x =
      straddleHonestBit (straddleDigitWidths logT) (straddleDigitWidths logKRam)
        (straddleHonestRows live records family g) segment x := by
  unfold straddleRecordBit
  cases hrc : recordCell (placement.rects family) (ranks family)
      ((segmentOrder family (straddleDigitWidths logT) (straddleDigitWidths logKRam)).idxOf
        segment) segment.logSize g x with
  | none =>
    have hg : ¬ g < live family := by
      intro hg
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp
        (rankSpanIndex_isSome (Nat.lt_of_lt_of_le hg (hlive family hd)))
      have hp' := hp
      unfold rankSpanIndex at hp'
      obtain ⟨hpl, -, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hp'
      have hidx := mul_add_lt_mul (List.idxOf_lt_length_of_mem hs) hpl
      rw [← hv.length family hd] at hidx
      rw [recordCell, hp, Option.bind_some, List.getElem?_eq_getElem hidx, Option.map_some]
        at hrc
      exact Option.some_ne_none _ hrc
    simp only [SizedTable.cellSet, straddleHonestRows, ite_eq_right hg, straddleHonestBit_blank]
  | some cell =>
    obtain ⟨column, row⟩ := cell
    obtain ⟨p, hp, lo, hi, rect, hr, hc⟩ := recordCell_eq_some hrc
    have hmem := List.mem_of_getElem? hr
    have hsize := hv.sized family hd _ (List.idxOf_lt_length_of_mem hs) p hp rect hr
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hs),
      Option.getD_some, List.getElem_idxOf] at hsize
    have hin : rect.Contains (column, row).1 (column, row).2 := by
      rw [← hc]
      exact rect.cell_contains (by rw [hsize]; exact mul_add_lt (by omega) hx)
    dsimp only at hin
    obtain ⟨hright, htop⟩ := hv.fits family rect hmem
    have hcol : column < 256 := by have := hin.2.1; omega
    have hrow : row / 2 ^ logT < 2 ^ view.logCommittedSheets := by
      rw [hsheets]
      exact Nat.div_lt_of_lt_mul (by rw [← pow_add]; have := hin.2.2.2; omega)
    have ez1 : (row / 2 ^ logT * 256 + column) % 256 = column := mul_add_mod_of_lt hcol
    have ez2 : (row / 2 ^ logT * 256 + column) / 256 * 2 ^ logT + row % 2 ^ logT = row := by
      rw [mul_add_div_of_lt hcol, Nat.div_add_mod']
    have hh := hcells family rect hmem ⟨row % 2 ^ logT, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
      ⟨row / 2 ^ logT * 256 + column, view.committedColumn_lt hcol hrow⟩
      (by dsimp only; rw [ez1, ez2]; exact hin)
    dsimp only at hh
    rw [ez1, ez2] at hh
    rw [SizedTable.cellSet, dite_eq_left ⟨hcol, hrow⟩, Bool.eq_iff_iff, decide_eq_true_iff]
    refine hh.trans ⟨?_, fun hbit => ?_⟩
    · rintro ⟨family', hd', g', hg', segment', hs', x', hx', hrc', hbit'⟩
      obtain ⟨rfl, rfl, rfl, rfl⟩ := recordCell_injective hv hd' hd hs' hs hx' hx hrc' hrc
      rwa [straddleHonestRows, ite_eq_left hg']
    · by_cases hg : g < live family
      · rw [straddleHonestRows, ite_eq_left hg] at hbit
        exact ⟨family, hd, g, hg, segment, hs, x, hx, hrc, hbit⟩
      · rw [straddleHonestRows, ite_eq_right hg, straddleHonestBit_blank] at hbit
        exact absurd hbit Bool.false_ne_true

/-- **Decoding inverts the honest writer**: when the rectangles are valid and the committed
cells inside them are those the writer sets for the live records, the decoded row of every rank
of a declared family is its live record, or the blank row from the live count up. The live count
is at most the rank count, and every live record can be encoded. -/
theorem decodedRows_eq_honest (hv : placement.Valid ranks logT logKRam declared)
    (hsheets : view.logCommittedSheets = placement.logCommittedSheets)
    (hlive : ∀ family, declared family → live family ≤ ranks family)
    (hfit : ∀ family, declared family → ∀ g < live family,
      StraddleRecordFits logT logKRam family (records family g))
    (hcells : StraddleCellsHonest placement ranks logKRam declared live records view d)
    {family : Family} (hd : declared family) (g : ℕ) :
    decodedRows placement ranks logKRam view d family g =
      straddleHonestRows live records family g := by
  have hrow : StraddleRecordFits (straddleDigitWidths logT).sum
      (straddleDigitWidths logKRam).sum family (straddleHonestRows live records family g) := by
    rw [straddleDigitWidths_sum, straddleDigitWidths_sum, straddleHonestRows]
    split
    next hg => exact hfit family hd g hg
    next => exact straddleRecordFits_blank _ _ family
  exact decoded_eq_of_honestBits
    (bit := straddleRecordBit placement ranks logKRam view d family g)
    (fun _ hs _ hx => straddleRecordBit_eq_honest hv hsheets hlive hcells hd g hs hx) hrow

/-- **The honest rows are one-hot**: under the same premises every digit of the decoded cycle
and base pointers of a rank of a declared family sets at most one indicator. -/
theorem decodedOneHot_of_honest (hv : placement.Valid ranks logT logKRam declared)
    (hsheets : view.logCommittedSheets = placement.logCommittedSheets)
    (hlive : ∀ family, declared family → live family ≤ ranks family)
    (hcells : StraddleCellsHonest placement ranks logKRam declared live records view d)
    {family : Family} (hd : declared family) (g : ℕ) :
    DecodedOneHot placement ranks logKRam view d family g := by
  have hbit : ∀ segment ∈
      segmentOrder family (straddleDigitWidths logT) (straddleDigitWidths logKRam),
      ∀ x < 2 ^ segment.logSize,
        straddleRecordBit placement ranks logKRam view d family g segment segment.logSize x =
          straddleHonestBit (straddleDigitWidths logT) (straddleDigitWidths logKRam)
            (straddleHonestRows live records family g) segment x :=
    fun _ hs _ hx => straddleRecordBit_eq_honest hv hsheets hlive hcells hd g hs hx
  exact ⟨pointerOneHot_of_indicators (value := (straddleHonestRows live records family g).cycle)
      fun _ hdigit _ hl _ hh => hbit _
        (List.mem_append_left _ (List.mem_append_right _ (mem_digitBlocks hdigit hl))) _ hh,
    pointerOneHot_of_indicators (value := (straddleHonestRows live records family g).baseWord)
      fun _ hdigit _ hl _ hh => hbit _
        (List.mem_append_right _ (mem_digitBlocks hdigit hl)) _ hh⟩

end Placement

end BinaryJoltQed.Piop.Stages
