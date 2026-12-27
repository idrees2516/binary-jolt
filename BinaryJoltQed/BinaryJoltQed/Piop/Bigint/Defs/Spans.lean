import BinaryJoltQed.Piop.Bigint.Defs.Records

/-!
# Xbigint record claims on the packed rank spans

`Records.lean` states each record claim on the logical record table. Rust does not read that
table. It reads the committed pointer rectangles, one tensor read per pair of a rectangle and an
aligned block of stored offsets. This module states the claims in that packed form.

A rectangle holds an aligned range of record ranks and an aligned range of stored offsets. The
claim's record point $\rho$ splits at the rank span's size. The low coordinates weigh the ranks
inside the span. The high coordinates give a scale, the equality weight of the span's position.
Each read's weights cover one digit, or every stored indicator for the combined claim. Inside
one rectangle the covered offsets split into the largest aligned blocks. A table window weighs
the cells of a block, and a fixed-bit selector places the block.

Rust items and their Lean names:

* `aligned_blocks`, `block_log`: `alignedBlocks`, `blockLog`.
* `RecordRects::rank_spans`, `ranges`: `RecordReduction.rankSpan`.
* `Pointer::committed_bits`: `RecordReduction.indicatorCount`.
* A rectangle cell, `Rect::cell`: `RecordReduction.spanCell`.
* One `TensorRead` of `linear_claims`: `RecordReduction.blockRead`.
* The sum of a `TensorClaim`'s reads: `RecordReduction.packedRead`.
* `bigint_claims_with`: `RecordReduction.PackedReadClaimsHold`.

## Main definitions

* `RecordReduction.packedRead`: the value of one packed claim's reads.
* `RecordReduction.PackedReadClaimsHold`: the verifier's packed claims hold.
* `RecordReduction.PackedSpans`: the layout facts that the agreement with `Records.lean` uses.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Bigint

open Interactive Verifier.Transcript
open Integer (cubeWeight)
open Integer.Records (subPoint dyadicRanges)

/-- **The size exponent of the next aligned block** of the offsets from `start` to `stop`: the
largest $l$ with $2^l$ dividing `start` and $2^l \le$ `stop - start`.

How to read it: `multiplicity 2 start` is Rust's `trailing_zeros`. Rust caps a zero start at 63.
The cap never binds on a range that ends below $2^{64}$. `cappedBlockLog_eq_blockLog` proves it.
`crates/binary-jolt-verifier/src/bitz/bridge/certificate.rs::block_log` -/
def blockLog (start stop : ℕ) : ℕ :=
  if start = 0 then Nat.log 2 (stop - start)
  else min (multiplicity 2 start) (Nat.log 2 (stop - start))

/-- **The largest aligned blocks** that cover the offsets from `start` to `stop`, low first. Each
entry is a block's first offset and size exponent.
`crates/binary-jolt-verifier/src/bitz/bridge/certificate.rs::aligned_blocks` -/
def alignedBlocks (start stop : ℕ) : List (ℕ × ℕ) :=
  if lt : start < stop then
    (start, blockLog start stop) :: alignedBlocks (start + 2 ^ blockLog start stop) stop
  else []
termination_by stop - start
decreasing_by
  have : 0 < 2 ^ blockLog start stop := pow_pos (by norm_num) _
  generalize 2 ^ blockLog start stop = width at *
  omega

namespace RecordReduction

variable {O : OracleBundle} (R : RecordReduction O)

/-- **The rank span of a rectangle**: its first rank and size exponent. Rust pairs the
rectangles with the rank spans in turn, since each span of offsets repeats every rank span.

How to read it: the capacity's rank spans, widest first, taken at position `k` modulo their
count.
`crates/binary-jolt-verifier/src/bitz/bridge/certificate.rs::linear_claims`,
`crates/binary-jolt-arith/src/family/pointer/packed.rs::RecordRects::rank_spans`,
`crates/binary-jolt-verifier/src/bitz/bigint/pointer.rs::BigintPointer::placed_spans`
(`pointer_rects`) -/
def rankSpan (k : ℕ) : ℕ × ℕ :=
  (dyadicRanges R.capacity).getD (k % (dyadicRanges R.capacity).length) (0, 0)

/-- **The number of stored indicators** of one record: $\sum_u (2^{w_u} - 1)$.
`crates/binary-jolt-arith/src/family/pointer.rs::Pointer::committed_bits` -/
def indicatorCount : ℕ :=
  ∑ index, (2 ^ R.pointer.width index - 1)

/-- **A committed cell as a field element**: one for a set bit, zero for a clear bit, an absent
cell or a cell outside the table.
`crates/binary-jolt-arith/src/family/segments.rs::Rect::cell` -/
def cellValue (data : O.Data) : Option (ℕ × ℕ) → F128
  | none => 0
  | some (cycle, column) =>
    if inBounds : cycle < 2 ^ R.logT ∧ column < 256 * 2 ^ R.pointer.committedSheetsLog then
      if R.pointer.cell data ⟨cycle, inBounds.1⟩ ⟨column, inBounds.2⟩ then 1 else 0
    else 0

/-- **The stored indicator at a rank and offset inside one rectangle**, zero outside it.
`crates/binary-jolt-arith/src/family/pointer/packed.rs::RecordRects::locate` -/
def spanCell (data : O.Data) (span : Integer.Bridge.RecordSpan) (rank offset : ℕ) : F128 :=
  R.cellValue data (span.address R.logT rank offset)

/-- **The stored indicator at a rank and offset**, summed over the rectangles. Disjoint
rectangles make this the indicator of the one rectangle that holds the cell. -/
def flatStored (data : O.Data) (rank offset : ℕ) : F128 :=
  (R.pointer.spans.map fun span => R.spanCell data span rank offset).sum

/-- **The read of one stored offset in rectangle `k`**: over the ranks $i$ of the rectangle,
the scale times the weight times $\mathrm{eq}(\rho_{<l}, i)$ times the stored indicator.

How to read it: `first` is the absolute offset of the read's first weight, so the weight of
offset $o$ is `table (o - first)`. The rank span $(f, l)$ gives the low point $\rho_{<l}$ and
the scale $\mathrm{eq}(\rho_{\ge l}, f / 2^l)$.
`crates/binary-jolt-verifier/src/bitz/bridge/certificate.rs::linear_claims`,
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family.rs::RecordWindows::window` -/
def offsetRead (data : O.Data) (point : Fin R.logRecords → F128) (table : ℕ → F128)
    (first : ℕ) (k : Fin R.pointer.spans.length) (offset : ℕ) : F128 :=
  ∑ i ∈ Finset.range (2 ^ R.pointer.spans[k.1].logRecords),
    cubeWeight (subPoint point (R.rankSpan k.1).2 (R.logRecords - (R.rankSpan k.1).2))
        ((R.rankSpan k.1).1 / 2 ^ (R.rankSpan k.1).2) *
      table (offset - first) * cubeWeight (subPoint point 0 (R.rankSpan k.1).2) i *
      R.spanCell data R.pointer.spans[k.1] (R.pointer.spans[k.1].first + i) offset

/-- **One tensor read**: an aligned block $(s, l)$ of rectangle `k`, given by its local first
offset $s$ and size exponent $l$.

How to read it: the table window weighs the $2^l$ cells from $s$. The fixed-bit selector
matches the higher local bits of $s$. Since $2^l$ divides $s$, together they pick the local
offsets $s + j$ for $j < 2^l$.
`crates/binary-jolt-verifier/src/bitz/bridge/certificate.rs::linear_claims` -/
def blockRead (data : O.Data) (point : Fin R.logRecords → F128) (table : ℕ → F128)
    (first : ℕ) (k : Fin R.pointer.spans.length) (block : ℕ × ℕ) : F128 :=
  ∑ j ∈ Finset.range (2 ^ block.2),
    R.offsetRead data point table first k (R.pointer.spans[k.1].offset + (block.1 + j))

/-- **The value of one packed claim's reads**. A read's weights start at stored offset `first`
and have length `len`. Each rectangle reads the aligned blocks of the covered offsets.

How to read it: the covered offsets run from `first` to the end of the weights, cut at the
indicator count. A rectangle's local range is that range shifted by its first offset and cut
at its width.
`crates/binary-jolt-verifier/src/bitz/bridge/certificate.rs::linear_claims` -/
def packedRead (data : O.Data) (point : Fin R.logRecords → F128) (first len : ℕ)
    (table : ℕ → F128) : F128 :=
  ∑ k : Fin R.pointer.spans.length,
    ((alignedBlocks (max first R.pointer.spans[k.1].offset - R.pointer.spans[k.1].offset)
        (min (min (first + len) R.indicatorCount)
          (R.pointer.spans[k.1].offset + 2 ^ R.pointer.spans[k.1].logWidth) -
          R.pointer.spans[k.1].offset)).map
      (R.blockRead data point table first k)).sum

/-- **A packed claim holds**: the sum of its reads is the claimed value.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family.rs::TensorClaim` -/
def PackedClaimHolds (data : O.Data) (point : Fin R.logRecords → F128) (first len : ℕ)
    (table : ℕ → F128) (value : F128) : Prop :=
  R.packedRead data point first len table = value

/-- **The weights of a digit's direct read**, from the digit's first stored offset.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::AuxRead::stored_weights` -/
def digitTable (cycle : Fin R.logT → F128) (draws : Fin R.mirrorCount → F128)
    (index : Fin R.digitCount) : ℕ → F128 :=
  fun j => if h : j < 2 ^ R.pointer.width index - 1 then
    R.readWeight cycle draws (R.digit index) index ⟨j, h⟩ else 0

/-- **A digit-indexed weight as one array** over all stored offsets. Offset
`offset u + e` holds the weight of entry `e` of digit `u`.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint_record/terminal.rs::bigint_claims_with` -/
def flatWeight (weight : ∀ index : Fin R.digitCount, Fin (2 ^ R.pointer.width index - 1) → F128) :
    ℕ → F128 :=
  fun offset => ∑ index, ∑ entry,
    if R.pointer.offset index + entry.val = offset then weight index entry else 0

/-- **The claims that the verifier forms, on the packed spans**: one direct read per digit over
its own offsets, then the combined read over all stored offsets.

How to read it: the values are those of `ReadClaimsHold`. Rust also has a fused form for narrow
spans. It reads the same cells with the same weights.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint_record/terminal.rs::bigint_claims_with` -/
def PackedReadClaimsHold (data : O.Data) (cycle : Fin R.logT → F128)
    (draws : Fin R.mirrorCount → F128) (point : Fin R.logRecords → F128)
    (values : Fin R.outputCount → F128) : Prop :=
  (∀ index, R.PackedClaimHolds data point (R.pointer.offset index)
    (2 ^ R.pointer.width index - 1) (R.digitTable cycle draws index)
    (R.digitClaimValue cycle draws values index)) ∧
  R.PackedClaimHolds data point 0 R.indicatorCount
    (R.flatWeight (R.combinedWeight cycle draws point values))
    (R.combinedClaimValue cycle draws point values)

/-- **The layout facts of the packed pointer**.

Why each fact: `disjoint` says no cell lies in two rectangles, so a stored indicator has at
most one home. `rank_span` says rectangle `k` holds the rank span that Rust pairs with it. `aligned`
says a rank span starts at a multiple of its size, so its scale and low point give the equality
weight of each rank. `fits` says the ranks lie in the record space. `RecordRects::new` builds
the rectangles this way from the capacity.

What the facts leave out: they do not say that every cell has a rectangle. A cell outside every
rectangle reads zero, so the packed and logical claims still agree. Accepted placement supplies
the rest. `RecordRects::new` checks the rectangle count, each rectangle's exponent and its row
bound. It also pairs the rectangles with an exact partition of the record cells.
`crates/binary-jolt-arith/src/family/pointer/packed.rs::RecordRects::new` -/
structure PackedSpans : Prop where
  /-- No two rectangles hold the same rank and offset. -/
  disjoint : R.pointer.spans.Pairwise fun s t =>
    ∀ rank offset, s.address R.logT rank offset = none ∨ t.address R.logT rank offset = none
  /-- Rectangle `k` holds the rank span paired with it. -/
  rank_span : ∀ k : Fin R.pointer.spans.length,
    R.rankSpan k.1 = (R.pointer.spans[k.1].first, R.pointer.spans[k.1].logRecords)
  /-- Each rank span starts at a multiple of its size. -/
  aligned : ∀ span ∈ R.pointer.spans, 2 ^ span.logRecords ∣ span.first
  /-- Each rank span lies in the record space. -/
  fits : ∀ span ∈ R.pointer.spans, span.first + 2 ^ span.logRecords ≤ 2 ^ R.logRecords

end RecordReduction

end BinaryJoltQed.Piop.Bigint
