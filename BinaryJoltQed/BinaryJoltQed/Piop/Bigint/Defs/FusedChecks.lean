import BinaryJoltQed.Piop.Bigint.Defs.Fused
import BinaryJoltQed.Piop.Bigint.Defs.Rectangles

/-!
# Where Rust's fused path fails

`Fused.lean` states the values of the fused reads. Rust's `fused_claims` also returns an error
in three places. This module states, as one predicate, that none of them fires.

* `RecordPieces::new` fails. It needs a record point of at most 64 coordinates, a rectangle
  count that is a multiple of the number of rank spans, and room in the point for each rank
  span's sweep. The point's length is the capacity's rounded-up logarithm by construction, and
  the capacity is positive, so those two checks of Rust always pass here.
* `SharedTable::padded` fails. It checks that the kept weights lie in the claim's weights and
  that the padded window holds them. It also converts four sizes to 32-bit words.
* `RecordPieces::append_fused` fails. It needs the segment's rectangles to agree on one cell
  width, below the 16-bit maximum, and that width to be the table window's. Its record window
  needs a whole segment and two 32-bit indices.

Rust checks the last two only for a segment that a claim's weights reach. The predicate does
the same.

Rust items and their Lean names:

* The sweep's split checks in `RecordPieces::new`: `SweepFits`.
* `RecordPieces::new`: `RecordReduction.PiecesAccept`.
* A segment's entry of `segment_widths`: `RecordReduction.SegmentWidthIs`.
* One pass of the loop of `fused_claims`: `RecordReduction.SegmentReadAccepts`.
* `fused_claims` returns claims: `RecordReduction.FusedAccepts`.

## Main definitions

* `RecordReduction.FusedAccepts`: Rust's fused path returns its claims without an error.
-/

namespace BinaryJoltQed.Piop.Bigint

open Interactive Verifier.Transcript
open Integer.Records (dyadicExponents)

/-- **The sweep finds room for each rank span**: each exponent is below the coordinates left.

How to read it: `left` is the number of record coordinates not yet consumed. A span of size
$2^l$ needs $l$ low coordinates and one more for its own bit, then leaves $l$.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/pieces.rs::RecordPieces::new` -/
def SweepFits : ℕ → List ℕ → Prop
  | _, [] => True
  | left, log :: logs => log < left ∧ SweepFits log logs

namespace RecordReduction

variable {O : OracleBundle} (R : RecordReduction O)

/-- **`RecordPieces::new` accepts the rectangles.**

Read it as: the record point has at most 64 coordinates, the rectangles split into whole
segments, and with more than one rank span the sweep finds room for each.

How to read the arguments: `rects` are the allocator's rectangles of the pointer, in order.
Rust passes the point of `logRecords` coordinates and the capacity.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/pieces.rs::RecordPieces::new`,
`crates/binary-jolt-verifier/src/bitz/bridge/certificate.rs::fused_claims` -/
def PiecesAccept (rects : List Full.Rect) : Prop :=
  R.logRecords ≤ 64 ∧ R.spanCount ∣ rects.length ∧
    (R.spanCount ≠ 1 → SweepFits R.logRecords (dyadicExponents R.capacity))

/-- **Segment `segment` has cell width `width`**: Rust's entry of `segment_widths` is `width`.

Read it as: the segment's rectangles, paired with the rank span exponents, are not empty. Each
holds at least its exponent's variables, and has exactly `width` more. The width is below
$2^{16} - 1$, Rust's mark of a mismatch.

How to read it: the segment's rectangles are the `spanCount` ones from `segment * spanCount`.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/pieces.rs::RecordPieces::new` -/
def SegmentWidthIs (rects : List Full.Rect) (segment width : ℕ) : Prop :=
  let column := ((rects.drop (segment * R.spanCount)).take R.spanCount).zip
    (dyadicExponents R.capacity)
  column ≠ [] ∧ width < 2 ^ 16 - 1 ∧
    ∀ pair ∈ column, pair.2 ≤ pair.1.logCells ∧ pair.1.logCells - pair.2 = width

/-- **One segment's read passes Rust's checks** for a claim whose `len` weights start at `first`.

Read it as: if the claim's weights reach the segment, then the padded table's bounds hold, its
four sizes fit 32 bits, the segment has the table window's width, and the record window finds a
whole segment with 32-bit indices.

How to read it: the offsets run as in `fusedRead`. The table window has $2^w$ entries, so it
has $w$ variables.
`crates/binary-jolt-verifier/src/bitz/bridge/certificate.rs::fused_claims`,
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family.rs::SharedTable::padded`,
`pieces.rs::RecordPieces::append_fused`,
`binary-jolt-verifier/src/stages/reduce/cycles/family.rs::RecordWindows::fused_window` -/
def SegmentReadAccepts (rects : List Full.Rect) (first len segment : ℕ) : Prop :=
  ∀ head : segment * R.spanCount < R.pointer.spans.length,
    let base := R.pointer.spans[segment * R.spanCount].offset
    let log := R.pointer.spans[segment * R.spanCount].logWidth
    let start := max first base
    let stop := min (min (first + len) R.indicatorCount) (base + 2 ^ log)
    start < stop →
      (stop - first ≤ len ∧ start - base + (stop - start) ≤ 2 ^ log) ∧
      (start - first < 2 ^ 32 ∧ stop - start < 2 ^ 32 ∧ start - base < 2 ^ 32 ∧
        2 ^ log < 2 ^ 32) ∧
      R.SegmentWidthIs rects segment log ∧
      (segment * R.spanCount + R.spanCount ≤ rects.length ∧ 0 < R.spanCount ∧
        segment * R.spanCount < 2 ^ 32 ∧ (dyadicExponents R.capacity).headD 0 < 2 ^ 32)

/-- **Rust's fused path returns its claims**: `RecordPieces::new` accepts the rectangles, and
every segment's read passes for the digit claims and the combined claim.

How to read it: the claims are those of `FusedReadClaimsHold`. Digit `index` has its weights
from its first stored indicator. The combined claim has a weight per stored indicator.

Why it is a separate predicate: Rust returns an error on the fused path in these cases, and the
values of `FusedReadClaimsHold` assume it does not.
`crates/binary-jolt-verifier/src/bitz/bridge/certificate.rs::fused_claims`,
`crates/binary-jolt-verifier/src/bitz/bridge/bigint_record/terminal.rs::bigint_claims_with` -/
def FusedAccepts (rects : List Full.Rect) : Prop :=
  R.PiecesAccept rects ∧
    (∀ index segment, R.SegmentReadAccepts rects (R.pointer.offset index)
      (2 ^ R.pointer.width index - 1) segment) ∧
    ∀ segment, R.SegmentReadAccepts rects 0 R.indicatorCount segment

end RecordReduction

end BinaryJoltQed.Piop.Bigint
