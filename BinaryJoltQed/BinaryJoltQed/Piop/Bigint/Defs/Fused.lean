import BinaryJoltQed.Piop.Bigint.Defs.Spans

/-!
# Xbigint record claims on the fused path

`Spans.lean` states the record claims as Rust's `linear_claims` forms them: one tensor read per
rectangle and aligned block. The verifier's Xbigint call takes a second path, `fused_claims`,
whenever it can. This module states the claims in that fused form.

## Which path Rust takes

The verifier calls `bigint_claims_with` with `fused` set (`verifier_claims`). Then
`linear_claims` takes the fused path exactly when every rectangle's offset span has at most
$2^{12}$ cells, so its table window fits Rust's table limit `MAX_TABLE_VARIABLES`. Otherwise it
falls back to the aligned blocks of `Spans.lean`.

## What the fused claims are

The rectangles come in segments. A segment holds one offset span, repeated once per rank span
of the capacity, widest rank span first. The fused path forms one tensor read per segment and
claim. The read's table window is the claim's weights, padded with zeros to the whole offset
span. Its record window is fused: it adds, over the segment's rank spans, a scale times the
equality weight of the low record coordinates at the rank.

The scale of a rank span is the equality weight of the high record coordinates at the span's
position, as in `Spans.lean`. Rust computes all scales in one sweep from the top coordinate
down. Each claim's value is the one of `Spans.lean`.

Rust items and their Lean names:

* `MAX_TABLE_VARIABLES`: `maxTableVariables`.
* The path choice in `linear_claims`: `RecordReduction.FusedPath`.
* The scales of `RecordPieces::new`: `RecordReduction.fusedScales`, `RecordReduction.fusedScale`.
* `SharedTable::padded`: `paddedTable`.
* The read of `RecordPieces::append_fused`: `RecordReduction.fusedRead`.
* `fused_claims`: `RecordReduction.FusedClaimHolds`, `RecordReduction.FusedReadClaimsHold`.
* The verifier's choice of the two paths: `RecordReduction.VerifierReadClaimsHold`.

## Main definitions

* `RecordReduction.fusedRead`: the value of one segment's fused read.
* `RecordReduction.FusedReadClaimsHold`: the verifier's fused claims hold.
* `RecordReduction.VerifierReadClaimsHold`: the claims of the path Rust takes hold.
* `RecordReduction.FusedSpans`: the segment facts that the agreement with `Spans.lean` uses.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Bigint

open Interactive Verifier.Transcript
open Integer (cubeWeight)
open Integer.Records (subPoint dyadicRanges dyadicExponents)

/-- **The most variables of a table window**: a table has at most $2^{12}$ entries.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family.rs::MAX_TABLE_VARIABLES` -/
def maxTableVariables : ℕ := 12

/-- **A claim's weights padded to a whole offset span**. Entry `index` of the window weighs
stored offset `base + index`. It is the claim's weight there when that offset lies from `start`
to `stop`, and zero otherwise.

How to read it: `table` is indexed from the claim's first offset `first`, as in `Spans.lean`.
Rust keeps the slice of the weights from `start` to `stop` and pads it on both sides.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family.rs::SharedTable::padded`,
`crates/binary-jolt-verifier/src/bitz/bridge/certificate.rs::fused_claims` -/
def paddedTable (table : ℕ → F128) (first start stop base index : ℕ) : F128 :=
  if start ≤ base + index ∧ base + index < stop then table (base + index - first) else 0

/-- **Rust's sweep of the rank-span scales**, from the top record coordinate down.

How to read it: `logs` are the rank spans' size exponents, widest first. `top` is the lowest
coordinate already consumed, and `pre` the equality weight of the consumed coordinates at the
next span's position. A span of size $2^l$ multiplies in $1 + x_j$ for the coordinates $j$
strictly between $l$ and `top`. Its scale then takes $1 + x_l$, and the next span takes $x_l$.
Over $\mathbb{F}_{2^{128}}$, $1 + x$ is $1 - x$, the equality weight at a zero bit.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/pieces.rs::RecordPieces::new` -/
def scaleSweep (x : ℕ → F128) : ℕ → F128 → List ℕ → List F128
  | _, _, [] => []
  | top, pre, log :: logs =>
    let below := pre * ∏ j ∈ Finset.Ico (log + 1) top, (1 + x j)
    (below + below * x log) :: scaleSweep x log (below * x log) logs

namespace RecordReduction

variable {O : OracleBundle} (R : RecordReduction O)

/-- **The number of rank spans** of the capacity, one per set bit.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/pieces.rs::RecordPieces::new` -/
def spanCount : ℕ := (dyadicRanges R.capacity).length

/-- **Rust takes the fused path**: every rectangle's offset span fits one table window.
`crates/binary-jolt-verifier/src/bitz/bridge/certificate.rs::linear_claims`,
`crates/binary-jolt-verifier/src/bitz/bridge/bigint_record.rs::verifier_claims` -/
def FusedPath : Prop := ∀ span ∈ R.pointer.spans, span.logWidth ≤ maxTableVariables

instance : Decidable R.FusedPath := by
  unfold FusedPath
  infer_instance

/-- **The scales of the rank spans**, widest span first. A single rank span has scale one.

How to read it: the sweep reads the record point as a list, low coordinate first.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/pieces.rs::RecordPieces::new`,
`crates/binary-jolt-arith/src/family/capacity.rs::spans` -/
def fusedScales (point : Fin R.logRecords → F128) : List F128 :=
  if R.spanCount = 1 then [1]
  else scaleSweep (fun j => if h : j < R.logRecords then point ⟨j, h⟩ else 0) R.logRecords 1
    (dyadicExponents R.capacity)

/-- **The scale of rank span `k`**, one past the last span.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family.rs::PlacedEq::span_scale` -/
def fusedScale (point : Fin R.logRecords → F128) (k : ℕ) : F128 :=
  (R.fusedScales point).getD k 1

/-- **The fused read of one segment**: over the segment's rank spans $k$, the scale of $k$ times,
over the ranks $i$ of span $k$, $\mathrm{eq}(\rho_{<l_k}, i)$ times the padded weights of the
cells of rank $i$.

How to read it: segment `segment` holds the rectangles from `segment * spanCount`, one per rank
span. Its first rectangle gives the offset span: `base` and $2^w$ cells. The covered offsets run
from `start` to `stop`. Rust skips a segment that covers none.
`crates/binary-jolt-verifier/src/bitz/bridge/certificate.rs::fused_claims`,
`pieces.rs::RecordPieces::append_fused`,
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family.rs::PlacedEq::span_at`,
`stages/reduce/cycles/family/terminal/plan.rs::TerminalPlan::compile` -/
def fusedRead (data : O.Data) (point : Fin R.logRecords → F128) (first len : ℕ)
    (table : ℕ → F128) (segment : ℕ) : F128 :=
  if head : segment * R.spanCount < R.pointer.spans.length then
    let base := R.pointer.spans[segment * R.spanCount].offset
    let start := max first base
    let stop := min (min (first + len) R.indicatorCount)
      (base + 2 ^ R.pointer.spans[segment * R.spanCount].logWidth)
    if start < stop then
      ∑ k ∈ Finset.range R.spanCount,
        if h : segment * R.spanCount + k < R.pointer.spans.length then
          R.fusedScale point k * ∑ i ∈ Finset.range (2 ^ (R.rankSpan k).2),
            cubeWeight (subPoint point 0 (R.rankSpan k).2) i *
              ∑ index ∈ Finset.range (2 ^ R.pointer.spans[segment * R.spanCount].logWidth),
                paddedTable table first start stop base index *
                  R.spanCell data R.pointer.spans[segment * R.spanCount + k]
                    (R.pointer.spans[segment * R.spanCount + k].first + i) (base + index)
        else 0
    else 0
  else 0

/-- **A fused claim holds**: the sum of its segment reads is the claimed value.

How to read it: `first` and `len` place the weights `table` as in `PackedClaimHolds`.
`crates/binary-jolt-verifier/src/bitz/bridge/certificate.rs::fused_claims` -/
def FusedClaimHolds (data : O.Data) (point : Fin R.logRecords → F128) (first len : ℕ)
    (table : ℕ → F128) (value : F128) : Prop :=
  ∑ segment ∈ Finset.range (R.pointer.spans.length / R.spanCount),
    R.fusedRead data point first len table segment = value

/-- **The claims that the verifier forms on the fused path**: the claims of
`PackedReadClaimsHold`, each read segment by segment.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint_record/terminal.rs::bigint_claims_with` -/
def FusedReadClaimsHold (data : O.Data) (cycle : Fin R.logT → F128)
    (draws : Fin R.mirrorCount → F128) (point : Fin R.logRecords → F128)
    (values : Fin R.outputCount → F128) : Prop :=
  (∀ index, R.FusedClaimHolds data point (R.pointer.offset index)
    (2 ^ R.pointer.width index - 1) (R.digitTable cycle draws index)
    (R.digitClaimValue cycle draws values index)) ∧
  R.FusedClaimHolds data point 0 R.indicatorCount
    (R.flatWeight (R.combinedWeight cycle draws point values))
    (R.combinedClaimValue cycle draws point values)

/-- **The claims of the path that the verifier takes**: the fused claims when every offset span
fits one table window, the aligned-block claims of `Spans.lean` otherwise.
`crates/binary-jolt-verifier/src/bitz/bridge/certificate.rs::linear_claims` -/
def VerifierReadClaimsHold (data : O.Data) (cycle : Fin R.logT → F128)
    (draws : Fin R.mirrorCount → F128) (point : Fin R.logRecords → F128)
    (values : Fin R.outputCount → F128) : Prop :=
  if R.FusedPath then R.FusedReadClaimsHold data cycle draws point values
  else R.PackedReadClaimsHold data cycle draws point values

/-- **The segment facts of the packed pointer**.

Why each fact: `segments` says the rectangles split into whole segments. Rust's
`RecordPieces::new` rejects any other count. `sameSegment` says the rectangles of one segment
share their offset span. `RecordRects::new` builds the rectangles this way.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/pieces.rs::RecordPieces::new`,
`crates/binary-jolt-arith/src/family/pointer/packed.rs::RecordRects::new` -/
structure FusedSpans : Prop where
  /-- The rectangles split into whole segments. -/
  segments : R.spanCount ∣ R.pointer.spans.length
  /-- Two rectangles of one segment have the same offset span. -/
  sameSegment : ∀ j k (hj : j < R.pointer.spans.length) (hk : k < R.pointer.spans.length),
    j / R.spanCount = k / R.spanCount →
      R.pointer.spans[j].offset = R.pointer.spans[k].offset ∧
        R.pointer.spans[j].logWidth = R.pointer.spans[k].logWidth

end RecordReduction

end BinaryJoltQed.Piop.Bigint
