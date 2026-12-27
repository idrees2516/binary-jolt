import BinaryJoltQed.Piop.Integer.Proofs.SelectedCovers
import Batteries.Tactic.OpenPrivate

/-!
# The prime-field products of the P1 layout of admitted capacities

The P1 layout gives each rank span of each present class its own block of slots and its own bit
pieces, and the verifier pays prime-field products for every block and every piece. A span of
$2^h$ ranks in a layout of $2^m$ slots and $2^n$ bits pays the products of its block constant and,
for each piece of $2^w$ columns, $2h + (n - w - h)$ products, whatever the widen mask. The weight
plan of a piece is paid only at the first span of its class, so the weight plans add at most 276
products over all classes.

Every class has at least 128 logical bits, so a layout of at most $2^{20}$ bits has at most
$2^{13}$ slots. The rank spans of a class are the set bits of its capacity, so each pair of class
and height occurs at most once. A dual bound with a price per slot then bounds the sum over the
spans by a sum over all pairs of class and height below 28, which the kernel evaluates for each bit
count up to $2^{36}$.

## Main results

* `primaryProductsWithin`: the P1 layout of capacities summing to at most $2^{27}$ prices at most
  `Spec.frontierProductLimit` products at its bit count, up to $2^{36}$ bits.
-/

namespace BinaryJoltQed.Piop.Integer

open Spec (frontierProductLimit primaryTotal rangeTotal)
open BinaryJoltQed.Piop.Integer.Records (MLayout MOpcode Block Rectangle SlotSpan BitPiece
  p1Layout optimalWidenMask slotSpansWith dyadicExponents dyadicRanges isPowerOfTwo widenBit
  rectangleLogSize)
open Spec.BitzPlanner (frontProducts weightProducts constantForms)
open private maxLimit opcodeBounds from BinaryJoltQed.Spec.Proofs.SharedPlan

/-! ### The pieces of one rank span -/

/-- The bit pieces of a span before placement, as `slotSpansWith` builds them. -/
private def spanPieces (mask : ℕ) (span : SlotSpan) : List BitPiece :=
  let width := span.opcode.integerClass.logicalBits
  if isPowerOfTwo width || (mask &&& widenBit span.opcode != 0) then
    [(⟨span, 0, Nat.clog 2 width, 0⟩ : BitPiece)]
  else (dyadicRanges width).map fun (first, log) => (⟨span, first, log, 0⟩ : BitPiece)

/-- The base-two logarithms of the column counts of the pieces of a span of `op`. -/
private def pieceWidths (mask : ℕ) (op : MOpcode) : List ℕ :=
  if isPowerOfTwo op.integerClass.logicalBits || (mask &&& widenBit op != 0) then
    [Nat.clog 2 op.integerClass.logicalBits]
  else dyadicExponents op.integerClass.logicalBits

/-- The pieces of a span carry the span and the widths of `pieceWidths`. -/
private theorem spanPieces_widths (mask : ℕ) (span : SlotSpan) :
    (spanPieces mask span).map (fun piece => (piece.span, piece.logWidth)) =
      (pieceWidths mask span.opcode).map (span, ·) := by
  unfold spanPieces pieceWidths
  dsimp only
  split_ifs <;> simp [dyadicRanges, Function.comp_def]

/-- A sum over the pieces of a span is at most its value for one widened piece or for the dyadic
pieces of the class width. -/
private theorem widths_sum_le (mask : ℕ) (op : MOpcode) (g : ℕ → ℕ) :
    ((pieceWidths mask op).map g).sum ≤
      max (g (Nat.clog 2 op.integerClass.logicalBits))
        ((dyadicExponents op.integerClass.logicalBits).map g).sum := by
  unfold pieceWidths
  split
  · simp
  · exact le_max_right _ _

/-- The dyadic parts of a number sum to it. -/
private theorem exponents_total (c : ℕ) : ((dyadicExponents c).map (2 ^ ·)).sum = c := by
  simpa [dyadicRanges, Function.comp_def] using rangeTotal c

/-- Every class has at least 128 logical bits. -/
private theorem width_ge (op : MOpcode) : 2 ^ 7 ≤ op.integerClass.logicalBits := by
  rcases op with op | op <;> cases op <;> decide +kernel

private theorem opcode_mem (op : MOpcode) : op ∈ MOpcode.all := by
  rcases op with op | op <;> cases op <;> decide

/-! ### Sorting and placement keep the spans and pieces -/

/-- A sum over pairs of an item and one of its widths, grouped by item. -/
private theorem flatMap_sum {α β : Type} (spans : List α) (widths : α → List β)
    (φ : α × β → ℕ) :
    ((spans.flatMap fun a => (widths a).map (a, ·)).map φ).sum =
      (spans.map fun a => ((widths a).map fun b => φ (a, b)).sum).sum := by
  induction spans with
  | nil => rfl
  | cons a spans ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons,
      List.sum_cons, List.map_map]
    rfl

/-- The class and height of the P1 spans are the set bits of the capacities. -/
private theorem spans_perm (caps : MOpcode → ℕ) (mask : ℕ) :
    ((slotSpansWith caps mask).spans.map fun span => (span.opcode, span.logHeight)).Perm
      (MOpcode.all.flatMap fun op => (dyadicExponents (caps op)).map (op, ·)) := by
  have sorted (ranks : List (MOpcode × ℕ × ℕ)) (cmp : MOpcode × ℕ × ℕ → MOpcode × ℕ × ℕ → Bool)
      (place : (MOpcode × ℕ × ℕ) × ℕ → SlotSpan)
      (keep : ∀ x, ((place x).opcode, (place x).logHeight) = (x.1.1, x.1.2.2))
      (heights : ranks.map (fun r => (r.1, r.2.2)) =
        MOpcode.all.flatMap fun op => (dyadicExponents (caps op)).map (op, ·)) :
      (((ranks.mergeSort cmp).zipIdx.map place).map fun span =>
        (span.opcode, span.logHeight)).Perm
        (MOpcode.all.flatMap fun op => (dyadicExponents (caps op)).map (op, ·)) := by
    rw [List.map_map, show (fun span : SlotSpan => (span.opcode, span.logHeight)) ∘ place =
      (fun r : MOpcode × ℕ × ℕ => (r.1, r.2.2)) ∘ Prod.fst from funext keep, ← List.map_map,
      List.zipIdx_map_fst, ← heights]
    exact (List.mergeSort_perm _ _).map _
  unfold slotSpansWith
  dsimp only
  refine sorted _ _ _ (fun _ => rfl) ?_
  simp [List.map_flatMap, dyadicRanges, Function.comp_def]

/-- The pieces of the P1 layout are the pieces of its spans. -/
private theorem pieces_perm (caps : MOpcode → ℕ) (mask : ℕ) :
    ((slotSpansWith caps mask).pieces.map fun piece => (piece.span, piece.logWidth)).Perm
      ((slotSpansWith caps mask).spans.flatMap fun span =>
        (pieceWidths mask span.opcode).map (span, ·)) := by
  have packed (spans : List SlotSpan) (cmp : BitPiece → BitPiece → Bool)
      (place : BitPiece × ℕ → BitPiece)
      (keep : ∀ x, ((place x).span, (place x).logWidth) = (x.1.span, x.1.logWidth)) :
      ((((spans.flatMap (spanPieces mask)).mergeSort cmp).zipIdx.map place).map
        fun piece => (piece.span, piece.logWidth)).Perm
        (spans.flatMap fun span => (pieceWidths mask span.opcode).map (span, ·)) := by
    rw [List.map_map, show (fun piece : BitPiece => (piece.span, piece.logWidth)) ∘ place =
      (fun piece : BitPiece => (piece.span, piece.logWidth)) ∘ Prod.fst from funext keep,
      ← List.map_map, List.zipIdx_map_fst]
    refine ((List.mergeSort_perm _ _).map _).trans ?_
    rw [List.map_flatMap]
    simp only [spanPieces_widths]
    exact List.Perm.refl _
  unfold slotSpansWith
  dsimp only
  exact packed _ _ _ fun _ => rfl

/-- A sum over the P1 spans of a function of class and height is a sum over the set bits of the
capacities. -/
private theorem spans_sum (caps : MOpcode → ℕ) (mask : ℕ) (φ : MOpcode × ℕ → ℕ) :
    ((slotSpansWith caps mask).spans.map fun span => φ (span.opcode, span.logHeight)).sum =
      (MOpcode.all.map fun op => ((dyadicExponents (caps op)).map fun e => φ (op, e)).sum).sum := by
  rw [← flatMap_sum, ← ((spans_perm caps mask).map φ).sum_eq, List.map_map]
  rfl

/-- A sum over the P1 pieces of a function of span and width is a sum over the spans. -/
private theorem pieces_sum (caps : MOpcode → ℕ) (mask : ℕ) (φ : SlotSpan × ℕ → ℕ) :
    ((slotSpansWith caps mask).pieces.map fun piece => φ (piece.span, piece.logWidth)).sum =
      ((slotSpansWith caps mask).spans.map fun span =>
        ((pieceWidths mask span.opcode).map fun w => φ (span, w)).sum).sum := by
  rw [← flatMap_sum, ← ((pieces_perm caps mask).map φ).sum_eq, List.map_map]
  rfl

/-- No two P1 spans coincide, since no class has two spans of one height. -/
private theorem spans_nodup (caps : MOpcode → ℕ) (mask : ℕ) :
    (slotSpansWith caps mask).spans.Nodup := by
  refine List.Nodup.of_map (fun span => (span.opcode, span.logHeight))
    ((spans_perm caps mask).nodup_iff.mpr ?_)
  rw [List.nodup_flatMap]
  refine ⟨fun op _ => ?_, ?_⟩
  · unfold dyadicExponents
    exact (List.nodup_reverse.mpr (List.nodup_range.filter _)).map
      fun _ _ same => (Prod.ext_iff.mp same).2
  · have all : MOpcode.all.Nodup := by decide
    refine all.imp fun {a b} ne x inA inB => ne ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp inA
    obtain ⟨_, _, same⟩ := List.mem_map.mp inB
    exact (Prod.ext_iff.mp same).1.symm

/-- Every P1 piece belongs to a P1 span. -/
private theorem span_mem {caps : MOpcode → ℕ} {mask : ℕ} {piece : BitPiece}
    (mem : piece ∈ (slotSpansWith caps mask).pieces) :
    piece.span ∈ (slotSpansWith caps mask).spans := by
  obtain ⟨span, inSpans, inPieces⟩ := List.mem_flatMap.mp ((pieces_perm caps mask).subset
    (List.mem_map_of_mem (f := fun piece : BitPiece => (piece.span, piece.logWidth)) mem))
  obtain ⟨_, _, same⟩ := List.mem_map.mp inPieces
  exact (Prod.mk.inj same).1 ▸ inSpans

/-- The P1 layout has at least 128 bits per slot. -/
private theorem bits_ge (caps : MOpcode → ℕ) (mask : ℕ) :
    2 ^ 7 * (slotSpansWith caps mask).equations ≤ (slotSpansWith caps mask).bits := by
  calc 2 ^ 7 * (slotSpansWith caps mask).equations
      = ((slotSpansWith caps mask).spans.map fun span => 2 ^ 7 * 2 ^ span.logHeight).sum := by
        rw [List.sum_map_mul_left]
        rfl
    _ ≤ ((slotSpansWith caps mask).spans.map fun span =>
        ((pieceWidths mask span.opcode).map fun w => 2 ^ (w + span.logHeight)).sum).sum :=
        List.sum_le_sum fun span _ => ?_
    _ = (slotSpansWith caps mask).bits :=
        (pieces_sum caps mask fun x => 2 ^ (x.2 + x.1.logHeight)).symm
  have low := width_ge span.opcode
  unfold pieceWidths
  split
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, pow_add]
    exact Nat.mul_le_mul_right _ (low.trans (Nat.le_pow_clog (by decide) _))
  · simp only [pow_add, List.sum_map_mul_right]
    rw [exponents_total]
    exact Nat.mul_le_mul_right _ low

/-! ### The products of one layout -/

/-- The products of the weight plan and the bit point of one rectangle.
`crates/binary-jolt-verifier/src/bitz/plan/frontend.rs::multiplications` -/
private def rectangleProducts (layout : MLayout) (rectangle : Rectangle) : ℕ :=
  match layout.blocks[rectangle.block]? with
  | none => 0
  | some block =>
    (if layout.rankStarts.getD rectangle.block 0 = 0 then
      weightProducts block.opcode rectangle.logWidth else 0) +
      2 * block.logCapacity + (layout.logBits - rectangleLogSize layout.blocks rectangle)

/-- The products of a per-class layout, term by term.
`crates/binary-jolt-verifier/src/bitz/plan/frontend.rs::multiplications` -/
private theorem front_perClass (layout : MLayout) (rectangles : List Rectangle)
    (placed : layout.placement = .perClass rectangles) :
    frontProducts layout = 3 * layout.logSlots + 5 * layout.equationCount + 2 * layout.logBits +
      (layout.blocks.map fun block => layout.logSlots - block.logCapacity +
        constantForms block.opcode + (if constantForms block.opcode > 0 ∧
          layout.logSlots > block.logCapacity then 1 else 0)).sum +
      (rectangles.map (rectangleProducts layout)).sum +
      2 * ((layout.blocks.map fun block => Nat.log 2 block.opcode.width).foldr max 0 - 1) := by
  obtain ⟨_, _, _, _, placement, _⟩ := layout
  subst placed
  rfl

/-- The class data a span bound reads: the constant forms, the padded width exponent and the
dyadic width exponents. -/
private def classShape (op : MOpcode) : ℕ × ℕ × List ℕ :=
  (constantForms op, Nat.clog 2 op.integerClass.logicalBits,
    dyadicExponents op.integerClass.logicalBits)

/-- The products the pieces of a span of height $2^h$ pay at $2^n$ bits, other than weights. -/
private def piecePart (n : ℕ) (shape : ℕ × ℕ × List ℕ) (h : ℕ) : ℕ :=
  max (2 * h + (n - (shape.2.1 + h))) ((shape.2.2.map fun e => 2 * h + (n - (e + h))).sum)

/-- The products a span of height $2^h$ pays at $2^m$ slots and $2^n$ bits, other than weights. -/
private def spanCost (m n : ℕ) (shape : ℕ × ℕ × List ℕ) (h : ℕ) : ℕ :=
  (m - h) + shape.1 + (if 0 < shape.1 ∧ h < m then 1 else 0) + piecePart n shape h

/-- More slots cost more products. -/
private theorem spanCost_mono {m M : ℕ} (le : m ≤ M) (n : ℕ) (shape : ℕ × ℕ × List ℕ) (h : ℕ) :
    spanCost m n shape h ≤ spanCost M n shape h := by
  unfold spanCost
  apply Nat.add_le_add_right
  split_ifs <;> omega

/-- The weight products of the pieces of the first span of a class. -/
private def firstWeights (op : MOpcode) : ℕ :=
  max (weightProducts op (Nat.clog 2 op.integerClass.logicalBits))
    ((dyadicExponents op.integerClass.logicalBits).map (weightProducts op)).sum

private theorem firstWeights_total : (MOpcode.all.map firstWeights).sum ≤ 276 := by
  decide +kernel

/-- The pieces of one span pay at most its piece products, and at most the class's first weights
when the span is the first of its class. -/
private theorem span_le (mask n : ℕ) (span : SlotSpan) (first : Prop) [Decidable first] :
    ((pieceWidths mask span.opcode).map fun w =>
      (if first then weightProducts span.opcode w else 0) + 2 * span.logHeight +
        (n - (w + span.logHeight))).sum ≤
      (if first then firstWeights span.opcode else 0) +
        piecePart n (classShape span.opcode) span.logHeight := by
  have weights := widths_sum_le mask span.opcode (weightProducts span.opcode)
  have pieces := widths_sum_le mask span.opcode fun w =>
    2 * span.logHeight + (n - (w + span.logHeight))
  rw [show (fun w => (if first then weightProducts span.opcode w else 0) + 2 * span.logHeight +
      (n - (w + span.logHeight))) = fun w => (if first then weightProducts span.opcode w else 0) +
      (2 * span.logHeight + (n - (w + span.logHeight))) from funext fun _ => Nat.add_assoc ..,
    List.sum_map_add]
  apply Nat.add_le_add _ pieces
  by_cases hfirst : first
  · simp only [hfirst, ↓reduceIte]
    exact weights
  · simp [hfirst]

/-- A sum of a function over the spans that satisfy a predicate is a sum over a filter. -/
private theorem filter_sum (spans : List SlotSpan) (first : SlotSpan → Prop)
    [DecidablePred first] (f : SlotSpan → ℕ) :
    (spans.map fun span => if first span then f span else 0).sum =
      ((spans.filter fun span => decide (first span)).map f).sum := by
  induction spans with
  | nil => rfl
  | cons span spans ih => by_cases h : first span <;> simp [h, ih]

/-- The first spans of distinct classes pay their weight plans at most once per class, 276
products over all classes. -/
private theorem first_total (spans : List SlotSpan) (first : SlotSpan → Prop)
    [DecidablePred first] (nodup : spans.Nodup)
    (unique : ∀ s ∈ spans, ∀ t ∈ spans, first s → first t → s.opcode = t.opcode → s = t) :
    (spans.map fun span => if first span then firstWeights span.opcode else 0).sum ≤ 276 := by
  rw [filter_sum]
  have distinct : ((spans.filter fun span => decide (first span)).map SlotSpan.opcode).Nodup :=
    (nodup.filter _).map_on fun s hs t ht same =>
      unique s (List.mem_of_mem_filter hs) t (List.mem_of_mem_filter ht)
        (of_decide_eq_true (List.mem_filter.mp hs).2)
        (of_decide_eq_true (List.mem_filter.mp ht).2) same
  obtain ⟨l, perm, sub⟩ := distinct.subperm fun op _ => opcode_mem op
  calc ((spans.filter fun span => decide (first span)).map fun span =>
          firstWeights span.opcode).sum
      = (((spans.filter fun span => decide (first span)).map SlotSpan.opcode).map
          firstWeights).sum := by rw [List.map_map]; rfl
    _ = (l.map firstWeights).sum := ((perm.map _).sum_eq).symm
    _ ≤ (MOpcode.all.map firstWeights).sum := (sub.map _).sum_le_sum fun _ _ => Nat.zero_le _
    _ ≤ 276 := firstWeights_total

/-- An earlier block of the same class gives a later block a positive rank start. -/
private theorem rankStart_pos (layout : MLayout) (rectangles : List Rectangle)
    (placed : layout.placement = .perClass rectangles) {i j : ℕ} (lt : i < j)
    (hj : j < layout.blocks.length)
    (same : (layout.blocks[i]'(lt.trans hj)).opcode = layout.blocks[j].opcode) :
    layout.rankStarts.getD j 0 ≠ 0 := by
  have mem : layout.blocks[i]'(lt.trans hj) ∈ (layout.blocks.take j).filter fun prior =>
      prior.opcode == layout.blocks[j].opcode :=
    List.mem_filter.mpr ⟨List.mem_take_iff_getElem.mpr ⟨i, by omega, rfl⟩, by simp [same]⟩
  have pos := (Nat.two_pow_pos _).trans_le (List.single_le_sum (fun _ _ => Nat.zero_le _) _
    (List.mem_map_of_mem (f := fun prior : Block => 2 ^ prior.logCapacity) mem))
  unfold MLayout.rankStarts
  rw [placed]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx,
    List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some, Nat.zero_add]
  omega

/-- The first span of a class in slot order is the only one with rank start zero. -/
private theorem first_unique (caps : MOpcode → ℕ) (mask : ℕ) {s t : SlotSpan}
    (hs : s ∈ (slotSpansWith caps mask).spans) (ht : t ∈ (slotSpansWith caps mask).spans)
    (firstS : (p1Layout caps caps mask).rankStarts.getD
      ((slotSpansWith caps mask).spans.findIdx (· == s)) 0 = 0)
    (firstT : (p1Layout caps caps mask).rankStarts.getD
      ((slotSpansWith caps mask).spans.findIdx (· == t)) 0 = 0)
    (same : s.opcode = t.opcode) : s = t := by
  have nodup := spans_nodup caps mask
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
  have indexI : (slotSpansWith caps mask).spans.findIdx (· == (slotSpansWith caps mask).spans[i]) =
      i := nodup.idxOf_getElem i hi
  have indexJ : (slotSpansWith caps mask).spans.findIdx (· == (slotSpansWith caps mask).spans[j]) =
      j := nodup.idxOf_getElem j hj
  rw [indexI] at firstS
  rw [indexJ] at firstT
  have length : (p1Layout caps caps mask).blocks.length = (slotSpansWith caps mask).spans.length :=
    List.length_map ..
  rcases Nat.lt_trichotomy i j with lt | rfl | gt
  · exact absurd firstT (rankStart_pos _ _ rfl lt (length ▸ hj) (by simpa [p1Layout] using same))
  · rfl
  · exact absurd firstS
      (rankStart_pos _ _ rfl gt (length ▸ hi) (by simpa [p1Layout] using same.symm))

/-- The block at the index of a span is the block of that span. -/
private theorem block_at (caps : MOpcode → ℕ) (mask : ℕ) {span : SlotSpan}
    (mem : span ∈ (slotSpansWith caps mask).spans) :
    (p1Layout caps caps mask).blocks[(slotSpansWith caps mask).spans.findIdx (· == span)]? =
      some ⟨span.opcode, min (caps span.opcode - span.firstRank) (2 ^ span.logHeight),
        span.logHeight, span.slotBase⟩ := by
  have found : ∃ x ∈ (slotSpansWith caps mask).spans, (x == span) = true :=
    ⟨span, mem, beq_self_eq_true span⟩
  have at_index : (slotSpansWith caps mask).spans[(slotSpansWith caps mask).spans.findIdx
      (· == span)]'(List.findIdx_lt_length_of_exists found) = span :=
    eq_of_beq (List.findIdx_getElem (w := List.findIdx_lt_length_of_exists found))
  show ((slotSpansWith caps mask).spans.map _)[_]? = _
  rw [List.getElem?_map, List.findIdx_getElem?_eq_getElem_of_exists found, at_index]
  rfl

/-- The products of the rectangle of a piece, in terms of its span and width. -/
private theorem rectangle_eq (caps : MOpcode → ℕ) (mask : ℕ) (piece : BitPiece)
    (mem : piece.span ∈ (slotSpansWith caps mask).spans) :
    rectangleProducts (p1Layout caps caps mask)
        ⟨(slotSpansWith caps mask).spans.findIdx (· == piece.span), piece.firstBit,
          piece.logWidth, piece.offset⟩ =
      (if (p1Layout caps caps mask).rankStarts.getD
          ((slotSpansWith caps mask).spans.findIdx (· == piece.span)) 0 = 0 then
        weightProducts piece.span.opcode piece.logWidth else 0) + 2 * piece.span.logHeight +
        ((p1Layout caps caps mask).logBits - (piece.logWidth + piece.span.logHeight)) := by
  unfold rectangleProducts rectangleLogSize
  dsimp only
  rw [block_at caps mask mem]
  rfl

/-- **The P1 layout prices at most its span costs plus 306 products.** -/
private theorem front_le (caps : MOpcode → ℕ) (mask : ℕ) :
    frontProducts (p1Layout caps caps mask) ≤ 3 * (p1Layout caps caps mask).logSlots + 306 +
      2 * (p1Layout caps caps mask).logBits + ((slotSpansWith caps mask).spans.map fun span =>
        spanCost (p1Layout caps caps mask).logSlots (p1Layout caps caps mask).logBits
          (classShape span.opcode) span.logHeight).sum := by
  rw [front_perClass _ ((slotSpansWith caps mask).pieces.map fun piece =>
    ⟨(slotSpansWith caps mask).spans.findIdx (· == piece.span), piece.firstBit, piece.logWidth,
      piece.offset⟩) rfl]
  have equations : (p1Layout caps caps mask).equationCount ≤ 4 :=
    max_le (by decide) (maxLimit _ _ fun block _ => (opcodeBounds block.opcode).2.2.2.1)
  have height := maxLimit (p1Layout caps caps mask).blocks
    (fun block => Nat.log 2 block.opcode.width) (k := 6) fun block _ =>
      (opcodeBounds block.opcode).2.2.2.2.2
  have constants : ((p1Layout caps caps mask).blocks.map fun block =>
      (p1Layout caps caps mask).logSlots - block.logCapacity + constantForms block.opcode +
        (if constantForms block.opcode > 0 ∧
          (p1Layout caps caps mask).logSlots > block.logCapacity then 1 else 0)).sum =
      ((slotSpansWith caps mask).spans.map fun span =>
        (p1Layout caps caps mask).logSlots - span.logHeight + (classShape span.opcode).1 +
          (if 0 < (classShape span.opcode).1 ∧
            span.logHeight < (p1Layout caps caps mask).logSlots then 1 else 0)).sum := by
    simp only [p1Layout, List.map_map]
    rfl
  have costs : ((slotSpansWith caps mask).spans.map fun span =>
      spanCost (p1Layout caps caps mask).logSlots (p1Layout caps caps mask).logBits
        (classShape span.opcode) span.logHeight).sum =
      ((slotSpansWith caps mask).spans.map fun span =>
        (p1Layout caps caps mask).logSlots - span.logHeight + (classShape span.opcode).1 +
          (if 0 < (classShape span.opcode).1 ∧
            span.logHeight < (p1Layout caps caps mask).logSlots then 1 else 0)).sum +
      ((slotSpansWith caps mask).spans.map fun span => piecePart (p1Layout caps caps mask).logBits
        (classShape span.opcode) span.logHeight).sum := by
    rw [← List.sum_map_add]
    rfl
  have weights : (((slotSpansWith caps mask).pieces.map fun piece =>
      (⟨(slotSpansWith caps mask).spans.findIdx (· == piece.span), piece.firstBit, piece.logWidth,
        piece.offset⟩ : Rectangle)).map (rectangleProducts (p1Layout caps caps mask))).sum ≤
      276 + ((slotSpansWith caps mask).spans.map fun span =>
        piecePart (p1Layout caps caps mask).logBits (classShape span.opcode)
          span.logHeight).sum := by
    let first := fun span : SlotSpan => (p1Layout caps caps mask).rankStarts.getD
      ((slotSpansWith caps mask).spans.findIdx (· == span)) 0 = 0
    let B := fun x : SlotSpan × ℕ => (if first x.1 then weightProducts x.1.opcode x.2 else 0) +
      2 * x.1.logHeight + ((p1Layout caps caps mask).logBits - (x.2 + x.1.logHeight))
    calc _ = ((slotSpansWith caps mask).pieces.map fun piece =>
            B (piece.span, piece.logWidth)).sum := by
          rw [List.map_map]
          exact congrArg _ (List.map_congr_left fun piece mem =>
            rectangle_eq caps mask piece (span_mem mem))
      _ = ((slotSpansWith caps mask).spans.map fun span =>
            ((pieceWidths mask span.opcode).map fun w => B (span, w)).sum).sum := pieces_sum ..
      _ ≤ ((slotSpansWith caps mask).spans.map fun span =>
            (if first span then firstWeights span.opcode else 0) +
              piecePart (p1Layout caps caps mask).logBits (classShape span.opcode)
                span.logHeight).sum :=
          List.sum_le_sum fun span _ => span_le mask _ span (first span)
      _ ≤ _ := by
          rw [List.sum_map_add]
          exact Nat.add_le_add_right (first_total _ first (spans_nodup caps mask)
            fun s hs t ht => first_unique caps mask hs ht) _
  omega

/-! ### The dual bound -/

/-- The slack of the span costs of one class over a price of `p` per $2^M$ slots, summed over all
heights below 28. -/
private def slackOf (M p n : ℕ) (shape : ℕ × ℕ × List ℕ) : ℕ :=
  ((List.range 28).map fun h => spanCost M n shape h - p * 2 ^ h / 2 ^ M).sum

/-- **Weak duality for one class**: the spans of a capacity below $2^{28}$ cost at most `p` per
$2^M$ slots plus the slack of every height below 28. -/
private theorem class_le (c M p : ℕ) (g : ℕ → ℕ) (small : c < 2 ^ 28) :
    2 ^ M * ((dyadicExponents c).map g).sum ≤
      p * c + 2 ^ M * ((List.range 28).map fun h => g h - p * 2 ^ h / 2 ^ M).sum := by
  have split : ((dyadicExponents c).map g).sum ≤
      ((dyadicExponents c).map fun h => p * 2 ^ h / 2 ^ M).sum +
        ((dyadicExponents c).map fun h => g h - p * 2 ^ h / 2 ^ M).sum := by
    rw [← List.sum_map_add]
    exact List.sum_le_sum fun h _ => by omega
  have price : 2 ^ M * ((dyadicExponents c).map fun h => p * 2 ^ h / 2 ^ M).sum ≤ p * c := by
    rw [← List.sum_map_mul_left]
    calc _ ≤ ((dyadicExponents c).map fun h => p * 2 ^ h).sum :=
          List.sum_le_sum fun h _ => Nat.mul_div_le _ _
      _ = p * c := by rw [List.sum_map_mul_left, exponents_total]
  have top : c.log2 + 1 ≤ 28 := by
    by_cases zero : c = 0
    · simp [zero]
    · exact (Nat.log2_lt zero).mpr small
  have slack : ((dyadicExponents c).map fun h => g h - p * 2 ^ h / 2 ^ M).sum ≤
      ((List.range 28).map fun h => g h - p * 2 ^ h / 2 ^ M).sum := by
    unfold dyadicExponents
    rw [List.map_reverse, List.sum_reverse]
    exact (((List.filter_sublist).trans (List.range_sublist.mpr top)).map _).sum_le_sum
      fun _ _ => Nat.zero_le _
  calc _ ≤ 2 ^ M * (((dyadicExponents c).map fun h => p * 2 ^ h / 2 ^ M).sum +
        ((dyadicExponents c).map fun h => g h - p * 2 ^ h / 2 ^ M).sum) :=
        Nat.mul_le_mul_left _ split
    _ ≤ _ := by
        rw [Nat.mul_add]
        exact Nat.add_le_add price (Nat.mul_le_mul_left _ slack)

/-- The class data of the thirteen classes in catalogue order. -/
private def classShapes : List (ℕ × ℕ × List ℕ) :=
  [(0, 8, [8]), (0, 8, [8]), (0, 8, [8]), (0, 8, [8]), (2, 9, [8, 1]), (1, 9, [8, 0]),
    (2, 9, [8, 6]), (1, 9, [8, 0]), (0, 7, [7]), (2, 8, [7, 1]), (1, 8, [7, 0]), (2, 8, [7, 5]),
    (1, 8, [7, 0])]

/-- The kernel evaluates the class data once for all classes. -/
private theorem classShapes_eq : MOpcode.all.map classShape = classShapes := by
  decide +kernel

/-- The P1 spans of the capacities fill as many slots as the capacities sum to. -/
private theorem equations_total (caps : MOpcode → ℕ) (mask : ℕ) :
    (slotSpansWith caps mask).equations = (MOpcode.all.map caps).sum := by
  refine (spans_sum caps mask fun x => 2 ^ x.2).trans ?_
  simp only [exponents_total]

/-- **Weak duality over all classes**: if the capacities sum to at most $2^M$, the spans cost at
most `p` plus the slack of every class and height. -/
private theorem dual_le (caps : MOpcode → ℕ) (M p n : ℕ) (fits : (MOpcode.all.map caps).sum ≤ 2 ^ M)
    (small : ∀ op, caps op < 2 ^ 28) :
    (MOpcode.all.map fun op => ((dyadicExponents (caps op)).map fun e =>
      spanCost M n (classShape op) e).sum).sum ≤ p + (classShapes.map (slackOf M p n)).sum := by
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos M)
  rw [← List.sum_map_mul_left]
  calc _ ≤ (MOpcode.all.map fun op => p * caps op + 2 ^ M * slackOf M p n (classShape op)).sum :=
        List.sum_le_sum fun op _ => class_le _ M p _ (small op)
    _ = p * (MOpcode.all.map caps).sum +
          2 ^ M * ((MOpcode.all.map classShape).map (slackOf M p n)).sum := by
        rw [List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_left, List.map_map]
        rfl
    _ ≤ _ := by
        rw [classShapes_eq, Nat.mul_add, Nat.mul_comm (2 ^ M) p]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left p fits) _

/-! ### The check for every bit count -/

/-- The slot exponent of the dual bound: $2^{13}$ slots up to $2^{20}$ bits, else $2^{27}$. -/
private def dualSlots (n : ℕ) : ℕ := if n ≤ 20 then 13 else 27

/-- The price per $2^M$ slots of the dual bound. -/
private def dualPrice (n : ℕ) : ℕ := if n ≤ 20 then 896 else 1792

/-- The dual bound at $2^n$ bits fits the frontier product limit. -/
private def closes (n : ℕ) : Bool :=
  decide (3 * dualSlots n + 306 + 2 * n + dualPrice n +
    (classShapes.map (slackOf (dualSlots n) (dualPrice n) n)).sum ≤ frontierProductLimit n)

/-- The dual bound fits at every bit count up to $2^{36}$. -/
private theorem closes_all : ∀ n < 37, closes n = true := by
  decide +kernel

/-- The P1 layout of capacities summing to at most $2^{27}$, with at most $2^{36}$ bits, prices
at most the frontier product limit for every widen mask. -/
private theorem products_le (caps : MOpcode → ℕ) (mask : ℕ)
    (total : (MOpcode.all.map caps).sum ≤ 2 ^ 27) (bits : (p1Layout caps caps mask).logBits ≤ 36) :
    frontProducts (p1Layout caps caps mask) ≤
      frontierProductLimit (p1Layout caps caps mask).logBits := by
  have small (op : MOpcode) : caps op < 2 ^ 28 :=
    ((List.single_le_sum (fun _ _ => Nat.zero_le _) _
      (List.mem_map_of_mem (f := caps) (opcode_mem op))).trans total).trans_lt (by decide)
  have fits : (MOpcode.all.map caps).sum ≤ 2 ^ dualSlots (p1Layout caps caps mask).logBits := by
    unfold dualSlots
    split
    · rename_i low
      have area : 128 * (slotSpansWith caps mask).equations ≤ (slotSpansWith caps mask).bits :=
        bits_ge caps mask
      have room : (slotSpansWith caps mask).bits ≤ 2 ^ 20 :=
        (Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide) low)
      rw [equations_total] at area
      rw [show (2 : ℕ) ^ 20 = 1048576 from rfl] at room
      rw [show (2 : ℕ) ^ 13 = 8192 from rfl]
      omega
    · exact total
  have slots : (p1Layout caps caps mask).logSlots ≤ dualSlots (p1Layout caps caps mask).logBits :=
    Nat.clog_le_of_le_pow ((equations_total caps mask).trans_le fits)
  have mono := List.sum_le_sum (l := (slotSpansWith caps mask).spans) fun span _ =>
    spanCost_mono slots (p1Layout caps caps mask).logBits (classShape span.opcode) span.logHeight
  have regroup : ((slotSpansWith caps mask).spans.map fun span =>
      spanCost (dualSlots (p1Layout caps caps mask).logBits) (p1Layout caps caps mask).logBits
        (classShape span.opcode) span.logHeight).sum =
      (MOpcode.all.map fun op => ((dyadicExponents (caps op)).map fun e =>
        spanCost (dualSlots (p1Layout caps caps mask).logBits) (p1Layout caps caps mask).logBits
          (classShape op) e).sum).sum :=
    spans_sum caps mask fun x => spanCost (dualSlots (p1Layout caps caps mask).logBits)
      (p1Layout caps caps mask).logBits (classShape x.1) x.2
  have dual := dual_le caps (dualSlots (p1Layout caps caps mask).logBits)
    (dualPrice (p1Layout caps caps mask).logBits) (p1Layout caps caps mask).logBits fits small
  have check := of_decide_eq_true (closes_all _ (Nat.lt_succ_of_le bits))
  have front := front_le caps mask
  have pos : 0 ≤ dualSlots (p1Layout caps caps mask).logBits := Nat.zero_le _
  omega

/-- **The P1 layout of admitted capacities prices at most the frontier product limit**: for
capacities summing to at most $2^{27}$ whose P1 layout has at most $2^{36}$ bits, the layout
prices at most `Spec.frontierProductLimit` prime-field products at its bit count. The bound holds
for every widen mask. Its margin is smallest at $2^{36}$ bits: 26,235 products against a limit of
27,300.
`crates/binary-jolt-verifier/src/bitz/plan/frontend.rs::multiplications` -/
theorem primaryProductsWithin : PrimaryProductsWithin := by
  intro counts total byOpcode layout bits
  have sum : (MOpcode.all.map fun op => counts op.index).sum ≤ 2 ^ 27 := by
    rw [← equations_total _ 0, primaryTotal]
    exact total
  exact products_le _ _ sum bits

end BinaryJoltQed.Piop.Integer
