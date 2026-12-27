import BinaryJoltQed.Piop.Bigint.Defs.Rectangles
import BinaryJoltQed.Piop.Bigint.Defs.Spans
import BinaryJoltQed.Piop.Integer.Records.Proofs.Spans
import BinaryJoltQed.Records.PublicTiles.Class
import BinaryJoltQed.Spec.Full.Proofs.Registration

/-!
# The layout facts of the packed pointer rectangles

`RecordReduction.PackedSpans` assumes four facts about the pointer's rectangles. This module
derives them from the way `RecordRects::new` builds the rectangles. The rank spans of a count
tile the ranks below it, in order, so they are aligned, fit and never overlap. The cell spans
behave the same way. Two pieces differ in their cell span or in their rank span, so they never
hold the same rank and offset.

## Main statements

* `flatMap_dyadicRanges`: the rank spans of a count tile the ranks below it, in order.
* `dyadicRanges_aligned`, `dyadicRanges_fits`, `dyadicRanges_pairwise_disjoint`: each rank span
  is aligned, fits below the count, and overlaps no other.
* `recordPieces_pairwise_disjoint`, `recordRects_pairwise_disjoint`: no two rectangles hold the
  same rank and offset.
* `recordRects_rankSpan`: rectangle `k` holds rank span `k` modulo the number of rank spans.
* `RecordReduction.packedSpans_of_recordRects`: a pointer laid out by `RecordRects::new` has
  the four facts.
-/

namespace BinaryJoltQed.Piop.Bigint

open Interactive Verifier.Transcript
open Integer.Records (dyadicRanges getElem?_flatMap_map)
open Integer.Bridge (RecordSpan)

/-! ### The rank spans of a count -/

/-- The ranks of a span, low first. -/
private def spanRanks (span : ℕ × ℕ) : List ℕ := (List.range (2 ^ span.2)).map (span.1 + ·)

private theorem mem_spanRanks {span : ℕ × ℕ} {rank : ℕ} :
    rank ∈ spanRanks span ↔ span.1 ≤ rank ∧ rank < span.1 + 2 ^ span.2 := by
  simp only [spanRanks, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨hLow, hHigh⟩
    exact ⟨rank - span.1, by omega, by omega⟩

/-- **The rank spans of a count tile the ranks below it**, in order: listing the ranks of each
span, widest span first, gives $0, 1, \ldots, n - 1$.
`crates/binary-jolt-arith/src/family/capacity.rs::ranges` -/
theorem flatMap_dyadicRanges (n : ℕ) :
    (dyadicRanges n).flatMap (fun span => (List.range (2 ^ span.2)).map (span.1 + ·)) =
      List.range n := by
  rw [dyadicRanges, List.flatMap_map]
  exact Records.PublicTiles.dyadic_ranges n

/-- **Each rank span lies below the count.**
`crates/binary-jolt-arith/src/family/capacity.rs::ranges` -/
theorem dyadicRanges_fits {n : ℕ} {span : ℕ × ℕ} (h : span ∈ dyadicRanges n) :
    span.1 + 2 ^ span.2 ≤ n := by
  have hPos : 1 ≤ 2 ^ span.2 := Nat.one_le_two_pow
  have hMem : span.1 + (2 ^ span.2 - 1) ∈ List.range n := by
    rw [← flatMap_dyadicRanges]
    exact List.mem_flatMap.mpr
      ⟨span, h, List.mem_map.mpr ⟨_, List.mem_range.mpr (by omega), rfl⟩⟩
  have := List.mem_range.mp hMem
  omega

/-- **Each rank span starts at a multiple of its size.**
`crates/binary-jolt-arith/src/family/capacity.rs::ranges` -/
theorem dyadicRanges_aligned {n : ℕ} {span : ℕ × ℕ} (h : span ∈ dyadicRanges n) :
    2 ^ span.2 ∣ span.1 := by
  obtain ⟨exponent, -, rfl⟩ := List.mem_map.mp h
  exact (pow_dvd_pow 2 (Nat.le_succ exponent)).mul_left _

/-- **Two rank spans at different positions share no rank.**
`crates/binary-jolt-arith/src/family/capacity.rs::ranges` -/
theorem dyadicRanges_pairwise_disjoint (n : ℕ) :
    (dyadicRanges n).Pairwise fun s t =>
      ∀ rank, ¬ (s.1 ≤ rank ∧ rank < s.1 + 2 ^ s.2 ∧ t.1 ≤ rank ∧ rank < t.1 + 2 ^ t.2) := by
  have hNodup : ((dyadicRanges n).flatMap spanRanks).Nodup := by
    rw [show (dyadicRanges n).flatMap spanRanks = List.range n from flatMap_dyadicRanges n]
    exact List.nodup_range (n := n)
  refine (List.nodup_flatMap.mp hNodup).2.imp fun hDisjoint rank hRank => ?_
  exact hDisjoint (mem_spanRanks.mpr ⟨hRank.1, hRank.2.1⟩)
    (mem_spanRanks.mpr ⟨hRank.2.2.1, hRank.2.2.2⟩)

/-! ### The pieces and their rectangles -/

/-- **The pieces of a table, cell span outside and rank span inside.** This restates the shared
spans `Integer.Records.recordSpans` over the first index and exponent of each span.
`crates/binary-jolt-arith/src/family/capacity/table.rs::pieces` -/
theorem recordPieces_eq_flatMap (width ranks : ℕ) :
    recordPieces width ranks = (dyadicRanges width).flatMap fun cells =>
      (dyadicRanges ranks).map fun span => (⟨span.1, span.2, cells.1, cells.2⟩ : RecordPiece) := by
  simp only [recordPieces, Integer.Records.recordSpans, dyadicRanges, List.flatMap_map,
    List.map_map, Function.comp_def]

/-- **A piece pairs a cell span of the width with a rank span of the ranks.** -/
theorem mem_recordPieces {width ranks : ℕ} {piece : RecordPiece}
    (h : piece ∈ recordPieces width ranks) :
    (piece.offset, piece.logWidth) ∈ dyadicRanges width ∧
      (piece.first, piece.logRecords) ∈ dyadicRanges ranks := by
  rw [recordPieces_eq_flatMap] at h
  obtain ⟨cells, hCells, hPiece⟩ := List.mem_flatMap.mp h
  obtain ⟨span, hSpan, rfl⟩ := List.mem_map.mp hPiece
  exact ⟨hCells, hSpan⟩

/-- **No two pieces hold the same rank and offset.** Pieces with the same cell span have
different rank spans, and the other pieces have different cell spans. -/
theorem recordPieces_pairwise_disjoint (width ranks : ℕ) :
    (recordPieces width ranks).Pairwise fun p q =>
      ∀ rank offset, ¬ (p.Holds rank offset ∧ q.Holds rank offset) := by
  rw [recordPieces_eq_flatMap, List.pairwise_flatMap]
  refine ⟨fun cells _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    refine (dyadicRanges_pairwise_disjoint ranks).imp fun hRanks rank offset hBoth => ?_
    obtain ⟨⟨h1, h2, -, -⟩, ⟨h3, h4, -, -⟩⟩ := hBoth
    exact hRanks rank ⟨h1, h2, h3, h4⟩
  · refine (dyadicRanges_pairwise_disjoint width).imp fun hCells p hp q hq rank offset hBoth => ?_
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp hp
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hq
    obtain ⟨⟨-, -, h1, h2⟩, ⟨-, -, h3, h4⟩⟩ := hBoth
    exact hCells offset ⟨h1, h2, h3, h4⟩

/-- An entry of a zipped list comes from an entry of its left list. -/
private theorem mem_zipWith_left {α β γ : Type} {f : α → β → γ} :
    ∀ {l₁ : List α} {l₂ : List β} {c : γ}, c ∈ List.zipWith f l₁ l₂ → ∃ a ∈ l₁, ∃ b, c = f a b
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | a :: l₁, b :: l₂, c, h => by
    rw [List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨a, by simp, b, rfl⟩
    · obtain ⟨a', ha', b', rfl⟩ := mem_zipWith_left h
      exact ⟨a', List.mem_cons_of_mem _ ha', b', rfl⟩

/-- A relation between left entries passes to the zipped entries. -/
private theorem pairwise_zipWith_left {α β γ : Type} {f : α → β → γ} {R : α → α → Prop}
    {S : γ → γ → Prop} (hRS : ∀ a a' b b', R a a' → S (f a b) (f a' b')) :
    ∀ {l₁ : List α} {l₂ : List β}, l₁.Pairwise R → (List.zipWith f l₁ l₂).Pairwise S
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | a :: l₁, b :: l₂, h => by
    rw [List.zipWith_cons_cons, List.pairwise_cons]
    obtain ⟨hHead, hTail⟩ := List.pairwise_cons.mp h
    refine ⟨fun c hc => ?_, pairwise_zipWith_left hRS hTail⟩
    obtain ⟨a', ha', b', rfl⟩ := mem_zipWith_left hc
    exact hRS a a' b b' (hHead a' ha')

/-- **No two rectangles hold the same rank and offset**: at each rank and offset, one of any
two rectangles has no address.
`crates/binary-jolt-arith/src/family/pointer/packed.rs::RecordRects::new` -/
theorem recordRects_pairwise_disjoint (rects : List Full.Rect) (ranks width logT : ℕ) :
    (recordRects rects ranks width).Pairwise fun s t =>
      ∀ rank offset, s.address logT rank offset = none ∨ t.address logT rank offset = none := by
  refine pairwise_zipWith_left (fun p q r r' hpq rank offset => ?_)
    (recordPieces_pairwise_disjoint width ranks)
  by_cases hp : p.Holds rank offset
  · right
    have hq : ¬ q.Holds rank offset := fun hq => hpq rank offset ⟨hp, hq⟩
    unfold Integer.Bridge.RecordSpan.address
    exact ite_eq_right hq
  · left
    unfold Integer.Bridge.RecordSpan.address
    exact ite_eq_right hp

/-- **Rectangle `k` holds rank span `k` modulo the number of rank spans**, as `linear_claims`
pairs them.
`crates/binary-jolt-arith/src/family/pointer/packed.rs::RecordRects::rank_spans` -/
theorem recordRects_rankSpan {rects : List Full.Rect} {ranks width k : ℕ}
    (hk : k < (recordRects rects ranks width).length) :
    (dyadicRanges ranks).getD (k % (dyadicRanges ranks).length) (0, 0) =
      ((recordRects rects ranks width)[k].first, (recordRects rects ranks width)[k].logRecords) := by
  have hPieces : k < (recordPieces width ranks).length := by
    have := hk
    simp only [recordRects, List.length_zipWith] at this
    omega
  have hm : 0 < (dyadicRanges ranks).length := by
    rcases Nat.eq_zero_or_pos (dyadicRanges ranks).length with h | h
    · simp [recordPieces_eq_flatMap, List.length_eq_zero_iff.mp h] at hPieces
    · exact h
  have hx : (dyadicRanges ranks)[k % (dyadicRanges ranks).length]? =
      some ((dyadicRanges ranks)[k % (dyadicRanges ranks).length]'(Nat.mod_lt _ hm)) :=
    List.getElem?_eq_getElem _
  generalize (dyadicRanges ranks)[k % (dyadicRanges ranks).length]'(Nat.mod_lt _ hm) = x at hx
  have hGet := getElem?_flatMap_map (dyadicRanges ranks)
    (fun (cells span : ℕ × ℕ) => (⟨span.1, span.2, cells.1, cells.2⟩ : RecordPiece)) hm
    (dyadicRanges width) k
  rw [← recordPieces_eq_flatMap] at hGet
  rw [List.getElem?_eq_getElem hPieces, hx] at hGet
  cases hw : (dyadicRanges width)[k / (dyadicRanges ranks).length]? with
  | none =>
    rw [hw] at hGet
    simp at hGet
  | some c =>
    rw [hw] at hGet
    simp only [Option.bind_some, Option.map_some, Option.some.injEq] at hGet
    rw [List.getD_eq_getElem?_getD, hx, Option.getD_some]
    simp only [recordRects, List.getElem_zipWith, RecordPiece.place,
      Integer.Records.RecordSpan.place, hGet]

namespace RecordReduction

variable {O : OracleBundle} (R : RecordReduction O)

/-- **A pointer laid out by `RecordRects::new` has the four layout facts.**

Read it as: if the pointer's rectangles are those that `RecordRects::new` builds from the
capacity, some cell width and the allocator's rectangles, then `PackedSpans` holds.

Why the premise: Rust builds the pointer's rectangles with `pointer_rects`, which calls
`RecordRects::new` on the class capacity and the number of stored indicators. The four facts do
not depend on the width or on the rectangles' positions.
`crates/binary-jolt-arith/src/family/pointer/packed.rs::RecordRects::new`,
`crates/binary-jolt-verifier/src/bitz/bigint/pointer.rs::BigintPointer::placed_spans` -/
theorem packedSpans_of_recordRects {rects : List Full.Rect} {width : ℕ}
    (h : R.pointer.spans = recordRects rects R.capacity width) : R.PackedSpans where
  disjoint := by
    rw [h]
    exact recordRects_pairwise_disjoint rects R.capacity width R.logT
  rank_span k := by
    have key : ∀ (spans : List RecordSpan) (hs : spans = recordRects rects R.capacity width)
        (hk : k.1 < spans.length),
        (dyadicRanges R.capacity).getD (k.1 % (dyadicRanges R.capacity).length) (0, 0) =
          (spans[k.1].first, spans[k.1].logRecords) := by
      rintro spans rfl hk
      exact recordRects_rankSpan hk
    exact key _ h k.2
  aligned span hSpan := by
    rw [h] at hSpan
    obtain ⟨piece, hPiece, rect, rfl⟩ := mem_zipWith_left hSpan
    exact dyadicRanges_aligned (mem_recordPieces hPiece).2
  fits span hSpan := by
    rw [h] at hSpan
    obtain ⟨piece, hPiece, rect, rfl⟩ := mem_zipWith_left hSpan
    exact (dyadicRanges_fits (mem_recordPieces hPiece).2).trans (Full.le_two_pow_clog2 _)

end RecordReduction

end BinaryJoltQed.Piop.Bigint
