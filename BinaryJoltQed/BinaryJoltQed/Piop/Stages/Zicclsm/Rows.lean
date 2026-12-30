import BinaryJoltQed.Piop.Integer.Records.Defs.Layout
import BinaryJoltQed.Piop.Integer.Records.Proofs.PointerDigits
import BinaryJoltQed.Piop.Stages.Cycles.Defs
import BinaryJoltQed.Piop.Straddle.Projection
import BinaryJoltQed.Protocol.Tables.Layout

/-!
# The decoded rows of the straddle tables

A declared straddle family commits, for each of its $R$ physical ranks, a record of segments:
for a store first the 128 bits of its increment $\Delta$, then the indicator blocks of the cycle
pointer and then those of the RAM base pointer, digits low first. A pointer of $n$ bits has
$\lceil n/4 \rceil$ balanced digits. A digit of width $k$ stores one indicator for each nonzero
value $v \in [1, 2^k)$; the value zero sets none. The $2^k - 1$ indicators, in value order, are
packed into blocks of $2^{k-1}, \dots, 2, 1$ cells, so block $\ell$ holds the values
$2^k - 2^{\ell+1} + h + 1$ for $h < 2^\ell$.

Each segment is split along the rank spans of $R$, widest first, and each piece is one placed
rectangle: segment $s$ and span $p$ use rectangle $s \cdot P + p$, where $P$ is the number of
spans. Inside a piece, record $g$ of the span starting at $f$ puts its local cell $x$ of a
segment of $2^w$ cells per record at index $(g - f) \cdot 2^w + x$, columns first.

This module reads a record back from the committed cells: a cell is set when it is $1$, a digit
is the sum of the values of its set indicators, and a pointer is the sum of its digits at their
bit offsets. The one-hot condition says that each digit sets at most one indicator; then the
digit is the value of that indicator, or zero.

## Main definitions

* `StraddleRect`, `ZicclsmPlacement`, `StraddleRows`: a placed rectangle, the placement of the
  families, the decoded rows.
* `StraddleSegment`, `segmentOrder`: the segments of a record, in allocation order.
* `recordCell`: the table cell of one committed bit of one record.
* `SizedTable.cellSet`: whether a table cell of the committed data is set.
* `straddleDigit`, `straddlePointer`, `straddleDelta`: the decoded digit, pointer and increment.
* `PointerOneHot`: every digit of a pointer sets at most one indicator.
* `decodedRows`, `DecodedOneHot`: the decoded rows of the committed data and their one-hot
  condition.

## Main statements

* `straddleDigit_le`, `straddlePointer_lt`: a one-hot digit of width $k$ is below $2^k$, and a
  one-hot pointer is below $2^n$ for widths summing to $n$.
* `decodedRows_cycle_lt`, `decodedRows_baseWord_lt`: a one-hot record names a cycle of the trace
  and a RAM word.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open scoped BigOperators
open Interactive (OracleBundle)
open BinaryJoltQed.Piop.Straddle (Family Projected)
open BinaryJoltQed.Piop.Integer.Records (dyadicRanges)
open BinaryJoltQed.Protocol.Layout (balancedWidths)

/-! ## The placement -/

/-- **A placed rectangle**: the `2^{logColumns}` in-sheet columns from `column` by the
`2^{logRows}` table rows from `row`. The committed table has `P_C · T` rows of 256 columns,
sheet-major: table row `y` is cycle `y mod T` of committed sheet `⌊y / T⌋`.
`crates/binary-jolt-arith/src/family/segments.rs::Rect` (lines 56-64; layout at lines 4-6) -/
structure StraddleRect where
  /-- The first in-sheet column. -/
  column : ℕ
  /-- The first table row. -/
  row : ℕ
  /-- The number of column bits. -/
  logColumns : ℕ
  /-- The number of row bits. -/
  logRows : ℕ
  deriving DecidableEq, Repr

/-- The rectangle holds table cell `(column, row)`.
`crates/binary-jolt-arith/src/family/segments.rs::Rect::contains` (lines 77-81) -/
def StraddleRect.Contains (rect : StraddleRect) (column row : ℕ) : Prop :=
  rect.column ≤ column ∧ column < rect.column + 2 ^ rect.logColumns ∧
    rect.row ≤ row ∧ row < rect.row + 2 ^ rect.logRows

/-- **The table cell of index `x`** of a rectangle, columns first: in-sheet column
`column + x mod 2^{logColumns}` and table row `row + ⌊x / 2^{logColumns}⌋`.
`crates/binary-jolt-arith/src/family/segments.rs::Rect::cell` (lines 69-75) -/
def StraddleRect.cell (rect : StraddleRect) (x : ℕ) : ℕ × ℕ :=
  (rect.column + x % 2 ^ rect.logColumns, rect.row + x / 2 ^ rect.logColumns)

/-- **The straddle placement**: the number of committed sheet bits `log P_C` and the rectangles
of each family's segments, in key order. Rust takes them from the descriptor's placement after
the Keccak and binary families' rectangles.
`crates/binary-jolt-verifier/src/statement/straddle.rs::FamilyDescriptor::straddle_rectangles`
(lines 157-179), `placed_straddles` (lines 368-392) -/
structure ZicclsmPlacement where
  /-- `log P_C`, the committed sheet bits. -/
  logCommittedSheets : ℕ
  /-- The rectangles of each family. -/
  rects : Family → List StraddleRect

/-- The decoded rows of the straddle tables of one committed data: the row of each rank of each
family. -/
abbrev StraddleRows : Type := Family → ℕ → Projected

/-! ## The segments of a record -/

/-- **One committed segment of a record**: the 128 increment bits of a store, or the block of
$2^{\ell}$ indicators of a cycle-pointer or base-pointer digit.
`crates/binary-jolt-arith/src/straddle/geometry.rs::Segment` (lines 13-21) -/
inductive StraddleSegment where
  /-- The increment $\Delta$ of a store, bit $64\ell + z$ for bit $z$ of lane $\ell$. -/
  | delta
  /-- The block of $2^{\ell}$ indicators of a cycle-pointer digit. -/
  | cycle (digit logBlock : ℕ)
  /-- The block of $2^{\ell}$ indicators of a base-pointer digit. -/
  | base (digit logBlock : ℕ)
  deriving DecidableEq, Repr

/-- The digit widths of a pointer of `bits` bits: $\lceil \mathit{bits}/4 \rceil$ balanced
digits, the wider ones low.
`crates/binary-jolt-verifier/src/statement/straddle.rs::digit_widths` (lines 27-31) -/
def straddleDigitWidths (bits : ℕ) : List ℕ := balancedWidths bits ((bits + 3) / 4)

/-- The indicator blocks of a pointer, digits low first and each digit's blocks widest first.
`crates/binary-jolt-arith/src/straddle/geometry.rs::blocks` (lines 41-48) -/
def digitBlocks (widths : List ℕ) (block : ℕ → ℕ → StraddleSegment) :
    List StraddleSegment :=
  (List.range widths.length).flatMap fun digit =>
    (List.range (widths.getD digit 0)).reverse.map (block digit)

/-- **The segments of a record** in allocation order: the store increment, then the cycle and
the base pointer blocks.
`crates/binary-jolt-arith/src/straddle/geometry.rs::Family::segments` (lines 53-66) -/
def segmentOrder (family : Family) (cycleWidths baseWidths : List ℕ) : List StraddleSegment :=
  (if family = .store then [.delta] else []) ++ digitBlocks cycleWidths .cycle ++
    digitBlocks baseWidths .base

/-- The rank span of $R$ that holds rank `g`, as its position among the spans, widest first.
`crates/binary-jolt-arith/src/family/capacity.rs::ranges` (lines 103-109) -/
def rankSpanIndex (ranks g : ℕ) : Option ℕ :=
  (dyadicRanges ranks).findIdx? fun span => decide (span.1 ≤ g ∧ g < span.1 + 2 ^ span.2)

/-- **The table cell of one committed bit of a record**: local cell `x` of segment number
`segment`, of $2^{w}$ cells per record, of rank `g`. Segment $s$ and rank span $p$ use rectangle
$s \cdot P + p$, and the record's cell has index $(g - f) \cdot 2^{w} + x$ in it. A rank outside
the spans, which is in the implicit suffix $[R, 2^m)$, has no cell.
`crates/binary-jolt-verifier/src/statement/straddle.rs::placed_straddles` (lines 377-388),
`crates/binary-jolt-prover/src/stages/link/ports/straddle.rs::write_straddle_records`
(lines 573-591, 601-627 and 692-703) -/
def recordCell (rects : List StraddleRect) (ranks segment logWidth g x : ℕ) :
    Option (ℕ × ℕ) :=
  (rankSpanIndex ranks g).bind fun span =>
    rects[segment * (dyadicRanges ranks).length + span]?.map fun rect =>
      rect.cell ((g - ((dyadicRanges ranks).getD span (0, 0)).1) * 2 ^ logWidth + x)

/-! ## The committed cells -/

namespace SizedTable

variable {logT : ℕ} {O : OracleBundle} (view : SizedTable logT O)

/-- A table cell of a committed sheet is a committed column of the view. -/
theorem committedColumn_lt {column sheet : ℕ} (hc : column < 256)
    (hs : sheet < 2 ^ view.logCommittedSheets) :
    sheet * 256 + column < 256 * 2 ^ view.logCommittedSheets := by
  generalize 2 ^ view.logCommittedSheets = n at hs ⊢
  omega

/-- **Whether a table cell of the committed data is set**: table cell `(column, row)` is the
committed cell of cycle `row mod T` and committed column `⌊row / T⌋ · 256 + column`, and it is
set when that cell is $1$. No cell, or a cell outside the committed table, is clear. -/
def cellSet (d : O.Data) : Option (ℕ × ℕ) → Bool
  | none => false
  | some (column, row) =>
    if h : column < 256 ∧ row / 2 ^ logT < 2 ^ view.logCommittedSheets then
      decide (view.cells d ⟨row % 2 ^ logT, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
        ⟨row / 2 ^ logT * 256 + column, view.committedColumn_lt h.1 h.2⟩ = 1)
    else false

end SizedTable

/-! ## Decoding -/

section Decode

variable (bit : StraddleSegment → ℕ → ℕ → Bool) (block : ℕ → ℕ → StraddleSegment)

/-- **The value of a digit** of width $k$: the sum, over the set indicators, of their values. The
indicator $h$ of block $\ell$ stands for $2^k - 2^{\ell+1} + h + 1$. `bit segment w x` is local
cell `x` of a segment of $2^w$ cells per record.
`crates/binary-jolt-verifier/src/stages/link/binary/descriptor.rs::PointerLayout::encoded_columns`
(lines 216-235),
`crates/binary-jolt-verifier/src/stages/reduce/ports/straddle/geometry.rs::straddle_family`
(lines 37-70) -/
def straddleDigit (digit width : ℕ) : ℕ :=
  ∑ logBlock ∈ Finset.range width, ∑ h ∈ Finset.range (2 ^ logBlock),
    if bit (block digit logBlock) logBlock h then 2 ^ width - 2 ^ (logBlock + 1) + h + 1 else 0

/-- The number of set indicators of a digit of width $k$. -/
def straddleDigitCount (digit width : ℕ) : ℕ :=
  ∑ logBlock ∈ Finset.range width, ∑ h ∈ Finset.range (2 ^ logBlock),
    if bit (block digit logBlock) logBlock h then 1 else 0

/-- **The value of a pointer**: each digit at the sum of the widths below it.
`crates/binary-jolt-verifier/src/stages/link/binary/descriptor.rs::PointerLayout::affine_digits`
(lines 112-144) -/
def straddlePointer (widths : List ℕ) : ℕ :=
  ∑ digit ∈ Finset.range widths.length,
    2 ^ (widths.take digit).sum * straddleDigit bit block digit (widths.getD digit 0)

/-- **Every digit of the pointer sets at most one indicator.** The verifier enforces it with
the `OneHot` member on the cycle pointer
(`crates/binary-jolt-verifier/src/stages/reduce/ports/straddle/members.rs:96-141`) and the
`PortOneHot` member on the base pointer
(`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/members.rs:98`). -/
def PointerOneHot (widths : List ℕ) : Prop :=
  ∀ digit < widths.length, straddleDigitCount bit block digit (widths.getD digit 0) ≤ 1

/-- The increment $\Delta$ of a store: bit $i$ is local cell $i$ of the increment segment, of
$2^7$ cells per record.
`crates/binary-jolt-arith/src/straddle/geometry.rs::Segment::log_size` (lines 32-38) -/
def straddleDelta : BitVec 128 :=
  BitVec.ofNat 128 (∑ i ∈ Finset.range 128, if bit .delta 7 i then 2 ^ i else 0)

/-- **A one-hot digit of width $k$ is below $2^k$**: each indicator stands for a value of
at most $2^k - 1$, and at most one is set. -/
theorem straddleDigit_le {digit width : ℕ} (h : straddleDigitCount bit block digit width ≤ 1) :
    straddleDigit bit block digit width ≤ 2 ^ width - 1 := by
  have term : ∀ logBlock ∈ Finset.range width, ∀ x ∈ Finset.range (2 ^ logBlock),
      (if bit (block digit logBlock) logBlock x then 2 ^ width - 2 ^ (logBlock + 1) + x + 1
        else 0) ≤ (2 ^ width - 1) * (if bit (block digit logBlock) logBlock x then 1 else 0) := by
    intro logBlock hl x hx
    rw [Finset.mem_range] at hl hx
    have hp : 2 ^ (logBlock + 1) ≤ 2 ^ width := Nat.pow_le_pow_right (by norm_num) hl
    have e : 2 ^ (logBlock + 1) = 2 ^ logBlock * 2 := pow_succ _ _
    split <;> omega
  calc straddleDigit bit block digit width
      ≤ ∑ logBlock ∈ Finset.range width, ∑ x ∈ Finset.range (2 ^ logBlock),
          (2 ^ width - 1) * (if bit (block digit logBlock) logBlock x then 1 else 0) :=
        Finset.sum_le_sum fun l hl => Finset.sum_le_sum fun x hx => term l hl x hx
    _ = (2 ^ width - 1) * straddleDigitCount bit block digit width := by
        simp only [straddleDigitCount, Finset.mul_sum]
    _ ≤ 2 ^ width - 1 := mul_le_of_le_one_right (Nat.zero_le _) h

/-- **A one-hot pointer is below $2^n$**, for digit widths summing to $n$. -/
theorem straddlePointer_lt {widths : List ℕ} (h : PointerOneHot bit block widths) :
    straddlePointer bit block widths < 2 ^ widths.sum := by
  have step : ∀ n ≤ widths.length,
      (∑ digit ∈ Finset.range n,
        2 ^ (widths.take digit).sum * straddleDigit bit block digit (widths.getD digit 0)) + 1 ≤
        2 ^ (widths.take n).sum := by
    intro n
    induction n with
    | zero => intro _; simp only [Finset.range_zero, Finset.sum_empty, List.take_zero,
        List.sum_nil, pow_zero, zero_add, le_refl]
    | succ n ih =>
      intro hn
      have hlt : n < widths.length := hn
      have ih' := ih (Nat.le_of_lt hlt)
      have hd := straddleDigit_le bit block (h n hlt)
      have e : widths.getD n 0 = widths[n] := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      rw [Finset.sum_range_succ, List.sum_take_succ _ _ hlt, pow_add]
      rw [e] at hd ⊢
      generalize 2 ^ (widths.take n).sum = P at ih' ⊢
      generalize straddleDigit bit block n widths[n] = D at hd ⊢
      have hQ : 0 < 2 ^ widths[n] := Nat.two_pow_pos _
      generalize 2 ^ widths[n] = Q at hd hQ ⊢
      have hPD : P * D ≤ P * Q - P := (Nat.mul_le_mul_left P hd).trans_eq (Nat.mul_sub_one P Q)
      have hPQ : P ≤ P * Q := Nat.le_mul_of_pos_right P hQ
      omega
  have := step _ le_rfl
  rw [List.take_length] at this
  unfold straddlePointer
  omega

end Decode

/-- The digit widths of a pointer of `bits` bits sum to `bits`. -/
theorem straddleDigitWidths_sum (bits : ℕ) : (straddleDigitWidths bits).sum = bits := by
  rcases Nat.eq_zero_or_pos bits with rfl | hb
  · rfl
  · exact Protocol.Layout.balancedWidths_sum _ _ (by omega)

section Rows

variable (placement : ZicclsmPlacement) (ranks : Family → ℕ) (logKRam : ℕ) {logT : ℕ}
  {O : OracleBundle} (view : SizedTable logT O) (d : O.Data)

/-- **The committed bit of a record**: local cell `x` of `segment`, of $2^w$ cells per record,
of rank `g` of `family`, with the cycle pointer over `log T` bits and the base pointer over
`log K_ram` bits. -/
def straddleRecordBit (family : Family) (g : ℕ) (segment : StraddleSegment) (logWidth x : ℕ) :
    Bool :=
  view.cellSet d (recordCell (placement.rects family) (ranks family)
    ((segmentOrder family (straddleDigitWidths logT) (straddleDigitWidths logKRam)).idxOf
      segment) logWidth g x)

/-- **The decoded rows**: rank `g` of `family` decodes to its cycle pointer, its base pointer
and, for a store, its increment. A rank without cells decodes to the blank row.
`crates/binary-jolt-prover/src/stages/link/ports/straddle.rs::write_straddle_records`
(lines 562-733) writes the rows that this reads. -/
def decodedRows : StraddleRows := fun family g =>
  ⟨straddlePointer (straddleRecordBit placement ranks logKRam view d family g) .cycle
      (straddleDigitWidths logT),
    straddlePointer (straddleRecordBit placement ranks logKRam view d family g) .base
      (straddleDigitWidths logKRam),
    if family = .store then
      some (straddleDelta (straddleRecordBit placement ranks logKRam view d family g))
    else none⟩

/-- **Both pointers of rank `g` of `family` are one-hot.** -/
def DecodedOneHot (family : Family) (g : ℕ) : Prop :=
  PointerOneHot (straddleRecordBit placement ranks logKRam view d family g) .cycle
      (straddleDigitWidths logT) ∧
    PointerOneHot (straddleRecordBit placement ranks logKRam view d family g) .base
      (straddleDigitWidths logKRam)

/-- **A one-hot cycle pointer names a cycle of the trace**: the decoded cycle of a rank whose
pointers are one-hot is below $T$. -/
theorem decodedRows_cycle_lt {family : Family} {g : ℕ}
    (h : DecodedOneHot placement ranks logKRam view d family g) :
    (decodedRows placement ranks logKRam view d family g).cycle < 2 ^ logT := by
  have := straddlePointer_lt _ _ h.1
  rwa [straddleDigitWidths_sum] at this

/-- **A one-hot base pointer names a RAM word**: the decoded base word is below $K$. -/
theorem decodedRows_baseWord_lt {family : Family} {g : ℕ}
    (h : DecodedOneHot placement ranks logKRam view d family g) :
    (decodedRows placement ranks logKRam view d family g).baseWord < 2 ^ logKRam := by
  have := straddlePointer_lt _ _ h.2
  rwa [straddleDigitWidths_sum] at this

end Rows

end BinaryJoltQed.Piop.Stages
