import BinaryJoltQed.Piop.Bigint.Proofs.Fused

/-!
# The segments of the rectangles that `RecordRects::new` builds

`Fused.lean` proves that the claims of the path Rust takes agree with the logical claims, under
the segment facts `FusedSpans`. This module derives those facts from the rectangles of
`RecordRects::new`. It then states the agreement with no segment premise.

The pieces come in segments: one cell span, repeated once per rank span. So the rectangles of a
segment share their offset span. The rectangles split into whole segments when their number is
the number of pieces. Rust checks that count before it builds the rectangles.

## Main statements

* `length_recordPieces`: the number of pieces is the product of the two span counts.
* `recordRects_sameSegment`: two rectangles of one segment share their offset span.
* `RecordReduction.fusedSpans_of_recordRects`: the rectangles of `RecordRects::new` have the
  segment facts.
* `RecordReduction.verifierReadClaimsHold_iff_of_recordRects`: whichever path Rust takes, its
  claims hold exactly when the logical claims hold.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Bigint

open Interactive Verifier.Transcript
open Integer.Records (dyadicRanges getElem?_flatMap_map)
open Integer.Bridge (RecordSpan)

/-- **The number of pieces** of a table is the number of cell spans times the number of rank
spans.
`crates/binary-jolt-arith/src/family/pointer/packed.rs::RecordRects::new` -/
theorem length_recordPieces (width ranks : ℕ) :
    (recordPieces width ranks).length =
      (dyadicRanges width).length * (dyadicRanges ranks).length := by
  rw [recordPieces_eq_flatMap]
  induction dyadicRanges width with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons]
    ring

/-- **Piece `j` lies on cell span `j / S`**, where $S$ is the number of rank spans.

How to read it: the piece's first cell and size exponent are those of that cell span.
`crates/binary-jolt-arith/src/family/capacity/table.rs::pieces` -/
theorem recordPieces_getElem_cells {width ranks j : ℕ}
    (hj : j < (recordPieces width ranks).length) :
    ∃ cells, (dyadicRanges width)[j / (dyadicRanges ranks).length]? = some cells ∧
      (recordPieces width ranks)[j].offset = cells.1 ∧
        (recordPieces width ranks)[j].logWidth = cells.2 := by
  have hm : 0 < (dyadicRanges ranks).length := by
    rcases Nat.eq_zero_or_pos (dyadicRanges ranks).length with h | h
    · simp [recordPieces_eq_flatMap, List.length_eq_zero_iff.mp h] at hj
    · exact h
  have hGet := getElem?_flatMap_map (dyadicRanges ranks)
    (fun (cells span : ℕ × ℕ) => (⟨span.1, span.2, cells.1, cells.2⟩ : RecordPiece)) hm
    (dyadicRanges width) j
  rw [← recordPieces_eq_flatMap] at hGet
  rw [List.getElem?_eq_getElem hj] at hGet
  cases hw : (dyadicRanges width)[j / (dyadicRanges ranks).length]? with
  | none =>
    rw [hw] at hGet
    simp at hGet
  | some c =>
    rw [hw] at hGet
    cases hx : (dyadicRanges ranks)[j % (dyadicRanges ranks).length]? with
    | none =>
      rw [hx] at hGet
      simp at hGet
    | some x =>
      rw [hx] at hGet
      simp only [Option.bind_some, Option.map_some, Option.some.injEq] at hGet
      exact ⟨c, rfl, by rw [hGet], by rw [hGet]⟩

/-- **Two rectangles of one segment share their offset span**: same first cell, same size.

How to read it: rectangles `j` and `k` lie in one segment when `j / S = k / S`, with $S$ the
number of rank spans.
`crates/binary-jolt-arith/src/family/pointer/packed.rs::RecordRects::new` -/
theorem recordRects_sameSegment {rects : List Full.Rect} {ranks width j k : ℕ}
    (hj : j < (recordRects rects ranks width).length)
    (hk : k < (recordRects rects ranks width).length)
    (hjk : j / (dyadicRanges ranks).length = k / (dyadicRanges ranks).length) :
    (recordRects rects ranks width)[j].offset = (recordRects rects ranks width)[k].offset ∧
      (recordRects rects ranks width)[j].logWidth =
        (recordRects rects ranks width)[k].logWidth := by
  have hj' : j < (recordPieces width ranks).length := by
    simp only [recordRects, List.length_zipWith] at hj
    omega
  have hk' : k < (recordPieces width ranks).length := by
    simp only [recordRects, List.length_zipWith] at hk
    omega
  obtain ⟨c, hc, hco, hcw⟩ := recordPieces_getElem_cells hj'
  obtain ⟨d, hd, hdo, hdw⟩ := recordPieces_getElem_cells hk'
  rw [hjk, hd] at hc
  obtain rfl := Option.some.inj hc
  simp only [recordRects, List.getElem_zipWith, RecordPiece.place,
    Integer.Records.RecordSpan.place, hco, hcw, hdo, hdw, and_self]

namespace RecordReduction

variable {O : OracleBundle} (R : RecordReduction O)

/-- **A pointer laid out by `RecordRects::new` has the segment facts.**

Read it as: if the pointer's rectangles are those that `RecordRects::new` builds, and there are
as many allocator rectangles as pieces, then `FusedSpans` holds.

Why the premises: `h` says Rust built the pointer's rectangles with `RecordRects::new`.
`rectangleCount` is the first check of `RecordRects::new`, which rejects any other count. With it
the rectangles split into whole segments.
`crates/binary-jolt-arith/src/family/pointer/packed.rs::RecordRects::new` -/
theorem fusedSpans_of_recordRects {rects : List Full.Rect} {width : ℕ}
    (h : R.pointer.spans = recordRects rects R.capacity width)
    (rectangleCount : rects.length = (recordPieces width R.capacity).length) :
    R.FusedSpans where
  segments := by
    rw [h]
    simp only [recordRects, List.length_zipWith, ← rectangleCount, min_self]
    rw [rectangleCount, length_recordPieces]
    exact Dvd.intro_left _ rfl
  sameSegment j k hj hk hjk := by
    have key : ∀ (spans : List RecordSpan) (hs : spans = recordRects rects R.capacity width)
        (hj : j < spans.length) (hk : k < spans.length),
        spans[j].offset = spans[k].offset ∧ spans[j].logWidth = spans[k].logWidth := by
      rintro spans rfl hj hk
      exact recordRects_sameSegment hj hk hjk
    exact key _ h hj hk

/-- **Whichever path Rust takes, its claims hold exactly when the logical claims hold**, for a
pointer laid out by `RecordRects::new`.

How to read it: this is `verifierReadClaimsHold_iff` with both families of layout facts derived
from the rectangles.

Why the premises: `h` says Rust built the pointer's rectangles with `RecordRects::new`.
`rectangleCount` is that function's count check.
`crates/binary-jolt-verifier/src/bitz/bridge/certificate.rs::linear_claims`,
`crates/binary-jolt-arith/src/family/pointer/packed.rs::RecordRects::new` -/
theorem verifierReadClaimsHold_iff_of_recordRects {rects : List Full.Rect} {width : ℕ}
    (h : R.pointer.spans = recordRects rects R.capacity width)
    (rectangleCount : rects.length = (recordPieces width R.capacity).length)
    (data : O.Data) (cycle : Fin R.logT → F128) (draws : Fin R.mirrorCount → F128)
    (point : Fin R.logRecords → F128) (values : Fin R.outputCount → F128) :
    R.VerifierReadClaimsHold data cycle draws point values ↔
      R.ReadClaimsHold data cycle draws point values :=
  R.verifierReadClaimsHold_iff (R.packedSpans_of_recordRects h)
    (R.fusedSpans_of_recordRects h rectangleCount) data cycle draws point values

end RecordReduction

end BinaryJoltQed.Piop.Bigint
