import BinaryJoltQed.Piop.Bigint.Defs.FusedChecks
import BinaryJoltQed.Piop.Bigint.Proofs.Bounds
import BinaryJoltQed.Piop.Bigint.Proofs.Segments

/-!
# Rust's fused path accepts the rectangles of an admitted pointer

`FusedChecks.lean` states where Rust's fused path fails. This module shows that
`RecordPieces::new` accepts the rectangles that `RecordRects::new` builds, once the trace
exponent is admitted. It proves the same for the whole fused path.

## Main statements

* `sweepFits_of_pairwise`: falling exponents below the coordinates always fit the sweep.
* `RecordReduction.exponent_lt_logRecords`: with more than one rank span, each span exponent is
  below the record point's length.
* `RecordReduction.piecesAccept_of_recordRects`: `RecordPieces::new` accepts the rectangles.
* `RecordReduction.paddedChecks_of_fusedPath`: a segment's padded table passes its checks.
* `RecordReduction.segmentReadAccepts_of_recordRects`: every segment's read passes its checks.
* `fusedAcceptsWhenAdmitted`: the whole fused path accepts them.
-/

namespace BinaryJoltQed.Piop.Bigint

open Interactive Verifier.Transcript
open Integer.Records (dyadicRanges dyadicExponents dyadicExponents_pairwise mem_dyadicExponents
  dyadicExponents_two_pow length_dyadicExponents_le_of_lt)
open Integer.Bridge (RecordSpan)

/-- **Falling exponents below the coordinates fit the sweep.**

Why the premises: each span then finds its exponent below the coordinates its wider neighbour
left. -/
theorem sweepFits_of_pairwise {logs : List ℕ} {left : ℕ} (falling : logs.Pairwise (· > ·))
    (below : ∀ log ∈ logs, log < left) : SweepFits left logs := by
  induction logs generalizing left with
  | nil => simp [SweepFits]
  | cons log logs ih =>
    obtain ⟨above, rest⟩ := List.pairwise_cons.mp falling
    simp only [SweepFits]
    exact ⟨below log (List.mem_cons.mpr (Or.inl rfl)), ih rest fun other mem => above other mem⟩

namespace RecordReduction

variable {O : OracleBundle} (R : RecordReduction O)

/-- **With more than one rank span, each span exponent is below the record point's length.**

Why: a set bit $e$ of the capacity $B$ has $2^e \le B \le 2^{\lceil \log_2 B \rceil}$. Equality
forces $B = 2^e$, a capacity with one rank span.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/pieces.rs::RecordPieces::new` -/
theorem exponent_lt_logRecords (several : R.spanCount ≠ 1) {e : ℕ}
    (he : e ∈ dyadicExponents R.capacity) : e < R.logRecords := by
  by_contra hc
  have bit := mem_dyadicExponents.mp he
  have low : 2 ^ e ≤ R.capacity := Nat.ge_two_pow_of_testBit bit
  have high : R.capacity ≤ 2 ^ R.logRecords := Full.le_two_pow_clog2 _
  have mono : 2 ^ R.logRecords ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
  have power : R.capacity = 2 ^ e := by omega
  apply several
  simp [spanCount, dyadicRanges, power, dyadicExponents_two_pow]

/-- **`RecordPieces::new` accepts the rectangles that `RecordRects::new` builds.**

Why the premises: `h` and `rectangleCount` are as in `fusedSpans_of_recordRects`. `hT` bounds
the record point, which has at most $\log T$ coordinates. An admitted trace has
$\log T \le 31$, by `logT_le_of_traceAdmitted`.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/pieces.rs::RecordPieces::new` -/
theorem piecesAccept_of_recordRects {rects : List Full.Rect} {width : ℕ}
    (h : R.pointer.spans = recordRects rects R.capacity width)
    (rectangleCount : rects.length = (recordPieces width R.capacity).length)
    (hT : R.logT ≤ 64) : R.PiecesAccept rects := by
  refine ⟨R.pointer.records_le.trans hT, ?_, fun several => ?_⟩
  · have segments := (R.fusedSpans_of_recordRects h rectangleCount).segments
    rwa [h, recordRects, List.length_zipWith, ← rectangleCount, min_self] at segments
  · exact sweepFits_of_pairwise (dyadicExponents_pairwise _)
      fun _ he => R.exponent_lt_logRecords several he

/-- **On the fused path, a segment's padded table passes its checks.**

Read it as: if the claim's weights reach the segment, then the kept weights lie inside the
claim's weights and the window, and the four sizes fit 32 bits.

Why the premises: `fused` bounds the window by $2^{12}$ entries. `hT` bounds the stored
indicators by $2^{32}$, so every offset below them fits. An admitted trace has $\log T \le 31$.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family.rs::SharedTable::padded` -/
theorem paddedChecks_of_fusedPath (fused : R.FusedPath) (hT : R.logT ≤ 32)
    {first len segment : ℕ} (head : segment * R.spanCount < R.pointer.spans.length)
    (reach : max first R.pointer.spans[segment * R.spanCount].offset <
      min (min (first + len) R.indicatorCount) (R.pointer.spans[segment * R.spanCount].offset +
        2 ^ R.pointer.spans[segment * R.spanCount].logWidth)) :
    let base := R.pointer.spans[segment * R.spanCount].offset
    let log := R.pointer.spans[segment * R.spanCount].logWidth
    let start := max first base
    let stop := min (min (first + len) R.indicatorCount) (base + 2 ^ log)
    (stop - first ≤ len ∧ start - base + (stop - start) ≤ 2 ^ log) ∧
      (start - first < 2 ^ 32 ∧ stop - start < 2 ^ 32 ∧ start - base < 2 ^ 32 ∧
        2 ^ log < 2 ^ 32) := by
  dsimp only
  have hlog : R.pointer.spans[segment * R.spanCount].logWidth ≤ 12 :=
    fused _ (List.getElem_mem head)
  have hpow : 2 ^ R.pointer.spans[segment * R.spanCount].logWidth ≤ 4096 :=
    (Nat.pow_le_pow_right (by norm_num) hlog).trans (by norm_num)
  have hind : R.indicatorCount < 4294967296 :=
    lt_of_lt_of_le R.indicatorCount_lt
      ((Nat.pow_le_pow_right (by norm_num) hT).trans (by norm_num))
  simp only [show (2 : ℕ) ^ 32 = 4294967296 by norm_num] at *
  generalize 2 ^ R.pointer.spans[segment * R.spanCount].logWidth = size at *
  generalize R.pointer.spans[segment * R.spanCount].offset = base at *
  omega

end RecordReduction

/-! ### The segments and record windows of `RecordRects::new` -/

/-- **A rectangle of a segment has the segment's cells per rank and its rank span's ranks.**

Read it as: rectangle `segment * S + i` of the allocator, with $S$ rank spans, has
$2^{w + e}$ cells. Here $w$ is the cell exponent of the segment's first span, and $e$ is rank
span `i`'s exponent.

Why the premises: `rectangleCount` and `rectangleSize` are Rust's checks in `RecordRects::new`.
`hS` names the number of rank spans. `hi`, `hk` and `head` keep the indices in range.
`crates/binary-jolt-arith/src/family/pointer/packed.rs::RecordRects::new` -/
theorem logCells_of_recordRects {rects : List Full.Rect} {ranks width segment i S : ℕ}
    (hS : S = (dyadicRanges ranks).length)
    (rectangleCount : rects.length = (recordPieces width ranks).length)
    (rectangleSize : ∀ (k : ℕ) (hk : k < rects.length)
        (hp : k < (recordPieces width ranks).length),
      rects[k].logCells = (recordPieces width ranks)[k].logWidth +
        (recordPieces width ranks)[k].logRecords)
    (hi : i < (dyadicExponents ranks).length) (hk : segment * S + i < rects.length)
    (head : segment * S < (recordRects rects ranks width).length) :
    rects[segment * S + i].logCells =
      (recordRects rects ranks width)[segment * S].logWidth + (dyadicExponents ranks)[i] := by
  subst hS
  have hlen : (dyadicRanges ranks).length = (dyadicExponents ranks).length := by
    simp [dyadicRanges]
  have hpos : 0 < (dyadicRanges ranks).length := by omega
  have hkL : segment * (dyadicRanges ranks).length + i <
      (recordRects rects ranks width).length := by
    simp only [recordRects, List.length_zipWith, ← rectangleCount, min_self]
    exact hk
  have hp : segment * (dyadicRanges ranks).length + i < (recordPieces width ranks).length :=
    rectangleCount ▸ hk
  have same := (recordRects_sameSegment hkL head (by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos,
      Nat.div_eq_of_lt (show i < (dyadicRanges ranks).length by omega), zero_add,
      Nat.mul_div_cancel _ hpos])).2
  have rank := recordRects_rankSpan hkL
  have hmod : (segment * (dyadicRanges ranks).length + i) % (dyadicRanges ranks).length = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (show i < (dyadicRanges ranks).length by omega)]
  rw [hmod] at rank
  have hr : ((dyadicRanges ranks).getD i (0, 0)).2 = (dyadicExponents ranks)[i] := by
    simp [dyadicRanges, List.getD_eq_getElem?_getD, hi]
  have r2 : (dyadicExponents ranks)[i] =
      (recordRects rects ranks width)[segment * (dyadicRanges ranks).length + i].logRecords :=
    hr.symm.trans (congrArg Prod.snd rank)
  rw [rectangleSize _ hk hp, r2, ← same]
  simp [recordRects, List.getElem_zipWith, RecordPiece.place, Integer.Records.RecordSpan.place]

namespace RecordReduction

variable {O : OracleBundle} (R : RecordReduction O)

/-- **A segment that the pointer has lies whole among the rectangles.**

Read it as: there is a rank span, and the `spanCount` rectangles from the segment's first one
all exist.

Why the premises: `layout` and `rectangleCount` are as in `fusedSpans_of_recordRects`. `head`
says the segment's first rectangle exists.
`crates/binary-jolt-arith/src/family/pointer/packed.rs::RecordRects::new` -/
theorem segment_le_of_recordRects {rects : List Full.Rect} {width segment : ℕ}
    (layout : R.pointer.spans = recordRects rects R.capacity width)
    (rectangleCount : rects.length = (recordPieces width R.capacity).length)
    (head : segment * R.spanCount < R.pointer.spans.length) :
    0 < R.spanCount ∧ segment * R.spanCount + R.spanCount ≤ rects.length := by
  have hlen : R.pointer.spans.length = rects.length := by
    rw [layout]
    simp only [recordRects, List.length_zipWith, ← rectangleCount, min_self]
  have hcount : rects.length = (dyadicRanges width).length * R.spanCount := by
    rw [rectangleCount, length_recordPieces, spanCount]
  rw [hlen] at head
  have hpos : 0 < R.spanCount := by
    rcases Nat.eq_zero_or_pos R.spanCount with h | h
    · rw [h, mul_zero] at hcount
      rw [hcount] at head
      simp at head
    · exact h
  refine ⟨hpos, ?_⟩
  rw [hcount] at head ⊢
  have below : segment + 1 ≤ (dyadicRanges width).length := by
    exact Nat.lt_of_mul_lt_mul_right head
  calc segment * R.spanCount + R.spanCount = (segment + 1) * R.spanCount := by ring
    _ ≤ _ := Nat.mul_le_mul below le_rfl

/-- **An admitted pointer has fewer than $2^{32}$ rectangles.**

Why: there are at most 32 cell spans, as the stored indicators number below $2^{32}$. There
are at most 33 rank spans, as the capacity is at most $2^{32}$. So there are at most 1056.

Why the premises: `layout` and `rectangleCount` are as in `fusedSpans_of_recordRects`. `hT`
bounds the stored indicators and the capacity. An admitted trace has $\log T \le 31$. -/
theorem length_lt_of_recordRects {rects : List Full.Rect}
    (rectangleCount : rects.length = (recordPieces R.indicatorCount R.capacity).length)
    (hT : R.logT ≤ 32) : rects.length < 2 ^ 32 := by
  have hW : R.indicatorCount < 2 ^ 32 :=
    lt_of_lt_of_le R.indicatorCount_lt (Nat.pow_le_pow_right (by norm_num) hT)
  have hB : R.capacity < 2 ^ 33 :=
    lt_of_le_of_lt ((Full.le_two_pow_clog2 _).trans
      (Nat.pow_le_pow_right (by norm_num) (R.pointer.records_le.trans hT))) (by norm_num)
  have cells := length_dyadicExponents_le_of_lt hW
  have ranks := length_dyadicExponents_le_of_lt hB
  rw [rectangleCount, length_recordPieces]
  simp only [dyadicRanges, List.length_map]
  calc _ ≤ 32 * 33 := Nat.mul_le_mul cells ranks
    _ < 2 ^ 32 := by norm_num

/-- **The top rank span exponent fits 32 bits.**

Why: a set bit $e$ of the capacity has $e < 2^e \le B \le 2^{32}$.

Why the premise: `hT` bounds the capacity by $2^{\log T}$. An admitted trace has $\log T \le 31$.
`binary-jolt-verifier/src/stages/reduce/cycles/family.rs::RecordWindows::fused_window` -/
theorem headD_dyadicExponents_lt (hT : R.logT ≤ 32) :
    (dyadicExponents R.capacity).headD 0 < 2 ^ 32 := by
  cases h : dyadicExponents R.capacity with
  | nil => simp
  | cons e rest =>
    have mem : e ∈ dyadicExponents R.capacity := by
      rw [h]
      simp
    have low : 2 ^ e ≤ R.capacity := Nat.ge_two_pow_of_testBit (mem_dyadicExponents.mp mem)
    have high : R.capacity ≤ 2 ^ 32 := (Full.le_two_pow_clog2 _).trans
      (Nat.pow_le_pow_right (by norm_num) (R.pointer.records_le.trans hT))
    have self : e < 2 ^ e := Nat.lt_two_pow_self
    simp only [List.headD_cons]
    omega

/-- **Each segment of a fused read has one cell width**, that of its first rectangle.

Read it as: Rust's `segment_widths` entry for the segment is its first span's cell exponent.

Why the premises: `layout`, `rectangleCount` and `rectangleSize` are what `RecordRects::new`
builds and checks. `fused` bounds the width by 12, below Rust's mismatch mark. `head` says the
segment exists.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/pieces.rs::RecordPieces::new` -/
theorem segmentWidthIs_of_recordRects {rects : List Full.Rect} {width segment : ℕ}
    (layout : R.pointer.spans = recordRects rects R.capacity width)
    (rectangleCount : rects.length = (recordPieces width R.capacity).length)
    (rectangleSize : ∀ (k : ℕ) (hk : k < rects.length)
        (hp : k < (recordPieces width R.capacity).length),
      rects[k].logCells = (recordPieces width R.capacity)[k].logWidth +
        (recordPieces width R.capacity)[k].logRecords)
    (fused : R.FusedPath) (head : segment * R.spanCount < R.pointer.spans.length) :
    R.SegmentWidthIs rects segment R.pointer.spans[segment * R.spanCount].logWidth := by
  obtain ⟨hpos, hseg⟩ := R.segment_le_of_recordRects layout rectangleCount head
  have hE : (dyadicExponents R.capacity).length = R.spanCount := by
    simp [spanCount, dyadicRanges]
  have hw : ∀ (spans : List RecordSpan) (hs : spans = recordRects rects R.capacity width)
      (h1 : segment * R.spanCount < spans.length),
      spans[segment * R.spanCount].logWidth =
        ((recordRects rects R.capacity width)[segment * R.spanCount]'(hs ▸ h1)).logWidth := by
    rintro spans rfl h1
    rfl
  have headL : segment * R.spanCount < (recordRects rects R.capacity width).length :=
    layout ▸ head
  refine ⟨?_, ?_, ?_⟩
  · apply List.ne_nil_of_length_pos
    simp only [List.length_zip, List.length_take, List.length_drop, hE]
    omega
  · exact lt_of_le_of_lt (fused _ (List.getElem_mem head)) (by norm_num [maxTableVariables])
  · intro pair mem
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
    simp only [List.length_zip, List.length_take, List.length_drop, hE] at hi
    simp only [List.getElem_zip, List.getElem_take, List.getElem_drop]
    have hk : segment * R.spanCount + i < rects.length := by omega
    have key := logCells_of_recordRects (S := R.spanCount) rfl rectangleCount rectangleSize
      (i := i) (by omega) hk headL
    rw [hw _ layout head]
    omega

/-- **The record window of a segment finds a whole segment and 32-bit indices.**

Why the premises: `layout` and `rectangleCount` are as in `fusedSpans_of_recordRects`. `hT`
bounds the rectangle count and the capacity. An admitted trace has $\log T \le 31$.
`binary-jolt-verifier/src/stages/reduce/cycles/family.rs::RecordWindows::fused_window` -/
theorem recordWindow_of_recordRects {rects : List Full.Rect} {segment : ℕ}
    (layout : R.pointer.spans = recordRects rects R.capacity R.indicatorCount)
    (rectangleCount : rects.length = (recordPieces R.indicatorCount R.capacity).length)
    (hT : R.logT ≤ 32) (head : segment * R.spanCount < R.pointer.spans.length) :
    segment * R.spanCount + R.spanCount ≤ rects.length ∧ 0 < R.spanCount ∧
      segment * R.spanCount < 2 ^ 32 ∧ (dyadicExponents R.capacity).headD 0 < 2 ^ 32 := by
  obtain ⟨hpos, hseg⟩ := R.segment_le_of_recordRects layout rectangleCount head
  have := R.length_lt_of_recordRects rectangleCount hT
  exact ⟨hseg, hpos, by omega, R.headD_dyadicExponents_lt hT⟩

/-- **Every segment's read passes Rust's checks**, for any claim, on a pointer laid out by
`RecordRects::new`.

Why the premises: they are those of `FusedAcceptsWhenAdmitted`, with `hT` the trace bound that
admission gives.
`crates/binary-jolt-verifier/src/bitz/bridge/certificate.rs::fused_claims` -/
theorem segmentReadAccepts_of_recordRects {rects : List Full.Rect}
    (layout : R.pointer.spans = recordRects rects R.capacity R.indicatorCount)
    (rectangleCount : rects.length = (recordPieces R.indicatorCount R.capacity).length)
    (rectangleSize : ∀ (k : ℕ) (hk : k < rects.length)
        (hp : k < (recordPieces R.indicatorCount R.capacity).length),
      rects[k].logCells = (recordPieces R.indicatorCount R.capacity)[k].logWidth +
        (recordPieces R.indicatorCount R.capacity)[k].logRecords)
    (hT : R.logT ≤ 32) (fused : R.FusedPath) (first len segment : ℕ) :
    R.SegmentReadAccepts rects first len segment := by
  intro head base log start stop reach
  obtain ⟨padded, sizes⟩ := R.paddedChecks_of_fusedPath fused hT head reach
  exact ⟨padded, sizes, R.segmentWidthIs_of_recordRects layout rectangleCount rectangleSize fused
    head, R.recordWindow_of_recordRects layout rectangleCount hT head⟩

end RecordReduction

/-- **Rust's fused path accepts the rectangles of an admitted pointer.**

Read it as: take a pointer whose rectangles `RecordRects::new` built from the allocator's
rectangles `rects` and the stored indicators. Suppose its trace exponent is admitted and Rust
takes the fused path. Then `fused_claims` returns its claims without an error.

Why each premise:
* `layout`: Rust built the pointer's rectangles with `RecordRects::new`.
* `rectangleCount`: the count check of `RecordRects::new`, at `pointer/packed.rs:167`.
* `rectangleSize`: the size check of `RecordRects::new`, at `packed.rs:172`.
* `rectangleFits`: the fit check of `RecordRects::new`, at `packed.rs:173`. Each rectangle is
  aligned and lies inside one sheet and $2^{32}$ rows. The proof does not need it.
* `admitted`: the registration's trace bound, from `logT_le_of_traceAdmitted`.
* `fused`: the condition under which Rust takes the fused path.

The verifier's key construction establishes `layout`, `rectangleCount`, `rectangleSize` and
`rectangleFits`. It places each class's pointer through `BigintPointer::placed_spans`, which
calls `RecordRects::new` and rejects the key when any of the three checks fails.
`crates/binary-jolt-verifier/src/bitz/bridge/certificate.rs::fused_claims`,
`crates/binary-jolt-arith/src/family/pointer/packed.rs::RecordRects::new`,
`crates/binary-jolt-arith/src/family/pointer/packed.rs::RecordRects::new`,
`crates/binary-jolt-verifier/src/bitz/bigint/pointer.rs::BigintPointer::placed_spans`,
`crates/binary-jolt-verifier/src/statement/bigint.rs::ClassShape::placed` -/
def FusedAcceptsWhenAdmitted : Prop :=
  ∀ (O : OracleBundle) (R : RecordReduction O) (rects : List Full.Rect),
    (layout : R.pointer.spans = recordRects rects R.capacity R.indicatorCount) →
    (rectangleCount : rects.length = (recordPieces R.indicatorCount R.capacity).length) →
    (rectangleSize : ∀ (k : ℕ) (hk : k < rects.length)
        (hp : k < (recordPieces R.indicatorCount R.capacity).length),
      rects[k].logCells = (recordPieces R.indicatorCount R.capacity)[k].logWidth +
        (recordPieces R.indicatorCount R.capacity)[k].logRecords) →
    (rectangleFits : ∀ rect ∈ rects, rect.fitsIn Full.maxLogRows = true) →
    (admitted : R.logT ≤ Full.logTMax) → (fused : R.FusedPath) → R.FusedAccepts rects

/-- **Rust's fused path accepts the rectangles of an admitted pointer**: the proof.

How to read it: `RecordPieces::new` accepts by `piecesAccept_of_recordRects`. Each segment's
read passes by `segmentReadAccepts_of_recordRects`. An admitted trace has $\log T \le 31$.
`crates/binary-jolt-verifier/src/bitz/bridge/certificate.rs::fused_claims` -/
theorem fusedAcceptsWhenAdmitted : FusedAcceptsWhenAdmitted := by
  intro _ R _ layout rectangleCount rectangleSize _ admitted fused
  have hT : R.logT ≤ 32 := admitted.trans (by norm_num [Full.logTMax])
  exact ⟨R.piecesAccept_of_recordRects layout rectangleCount (by omega),
    fun _ _ => R.segmentReadAccepts_of_recordRects layout rectangleCount rectangleSize hT fused
      _ _ _,
    fun _ => R.segmentReadAccepts_of_recordRects layout rectangleCount rectangleSize hT fused
      _ _ _⟩

end BinaryJoltQed.Piop.Bigint
