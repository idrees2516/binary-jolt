import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.Layouts

/-!
# The committed segments of a base pointer, and which bases have a padding read

A base pointer's indicators are committed in segments. Rust records, for each base, the
committed column range of each digit and the segment blocks over those columns
(`PointerSegments`). The family checks that the blocks cover every indicator
(`PointerSegments::covers`). This file states that data and that check.

Port $\pi$ has a padding read $G_\pi$ when some block holds a padding indicator. Rust decides
this twice. The family tests each block against each digit's columns (`base_padding_blocks`).
The endpoint walks the blocks in one of three ways, by the base's kind (`BlockRuns::new`):

* **packed**: the digits and the blocks tile one column interval, and the read takes every block;
* **selected**: the blocks are in segment and column order, and the scan marks each block it
  reads;
* **by segment**: otherwise, the read takes every block of a segment the family test lists.

`Proofs/Ported/PaddedBases.lean` proves that both decisions agree when the blocks cover the
columns.

Every base of a ported family is affine: Keccak bases, Xbigint bases and straddle bases all
come from `PointerLayout::affine_digits`, or are rejected otherwise. So the non-affine branches
below, and the non-affine branch of `Linear::support`, are never reached by a ported family.
They are stated for fidelity only.

## Main definitions

* `ColumnRange`, `PointerSegment`, `PointerSegments`, `BaseLayout`: the data.
* `PointerSegments.packedStart`, `PointerSegments.covers`: Rust's packing test and cover check.
* `PointerSegments.padsBlock`, `PointerSegments.padded`: the family's overlap test.
* `BaseKind`, `PointerSegments.kind`, `PointerSegments.endpointPadded`: the endpoint's test.
-/

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

/-- **A half-open range of committed columns** $[\mathit{start}, \mathit{stop})$, as Rust's
`Range<usize>`. A range with `stop ≤ start` is empty.

`crates/binary-jolt-verifier/src/stages/reduce/ports/family.rs::PointerSegment` -/
structure ColumnRange where
  /-- The first column. -/
  start : ℕ
  /-- One past the last column. -/
  stop : ℕ
  deriving DecidableEq, Repr

namespace ColumnRange

/-- The number of columns of a range, zero when it is empty, as Rust's `Range::len`. -/
def width (r : ColumnRange) : ℕ := r.stop - r.start

/-- Whether a range holds at least one column. -/
def nonempty (r : ColumnRange) : Bool := decide (r.start < r.stop)

/-- Whether a range is nonempty and ends inside the first `aux` columns. -/
def inside (aux : ℕ) (r : ColumnRange) : Bool := decide (r.start < r.stop ∧ r.stop ≤ aux)

end ColumnRange

/-- **One segment's block of a pointer's committed indicators.** `segment` is the committed
segment's number and `columns` the block's columns in the pointer's committed coordinates.

`crates/binary-jolt-verifier/src/stages/reduce/ports/family.rs::PointerSegment` -/
structure PointerSegment where
  /-- The number of the committed segment. -/
  segment : ℕ
  /-- The block's committed columns. -/
  columns : ColumnRange
  deriving DecidableEq, Repr

/-- **A committed pointer in its descriptor's coordinates.** `chunks` gives each digit's
committed columns, lowest digit first, and `blocks` the segment blocks over them.

`crates/binary-jolt-verifier/src/stages/reduce/ports/family.rs::PointerSegments` -/
structure PointerSegments where
  /-- The committed columns of each digit, lowest digit first. -/
  chunks : List ColumnRange
  /-- The segment blocks over those columns. -/
  blocks : List PointerSegment
  deriving DecidableEq, Repr

/-- **The parts of a pointer layout that the segment checks read.** `affine` says digit value
zero is implicit. `chunkColumns` gives the column count of each digit, and `auxColumns` the
padded column count.

`crates/binary-jolt-verifier/src/stages/link/binary/descriptor.rs::is_affine`,
`crates/binary-jolt-verifier/src/stages/link/binary/descriptor.rs::aux_columns` -/
structure BaseLayout where
  /-- Whether digit value zero is implicit. -/
  affine : Bool
  /-- The column count of each digit, lowest digit first. -/
  chunkColumns : List ℕ
  /-- The padded auxiliary column count. -/
  auxColumns : ℕ

/-- **The affine layout of digit widths.** A digit of width $w$ has $2^w - 1$ columns after the
three flag columns. The column count is padded to a power of two.

`binary/descriptor.rs::PointerLayout::affine_digits` -/
def BaseLayout.ofAffineWidths (widths : List ℕ) : BaseLayout where
  affine := true
  chunkColumns := widths.map fun w => 2 ^ w - 1
  auxColumns := Nat.nextPowerOfTwo (3 + (widths.map fun w => 2 ^ w - 1).sum)

/-- **The layout of base `π` of a ported family**: the affine layout of its digit widths.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/shape.rs::PackedPointer::new`,
`statement/bigint/ports.rs::port_family`, `:403` (in the Xbigint family) -/
def PortedLayouts.baseLayout {ports : ℕ} (layouts : PortedLayouts ports) (π : Fin ports) :
    BaseLayout :=
  BaseLayout.ofAffineWidths (layouts.baseWidths π)

namespace PointerSegments

/-- **The end of consecutive digit ranges.** Starting at `column`, each range starts where the
last ended and has its digit's column count. The result is the last end, or `none`. -/
def packedChunksEnd : ℕ → List ColumnRange → List ℕ → Option ℕ
  | column, [], [] => some column
  | column, r :: rs, w :: ws =>
    if r.start = column ∧ r.width = w then packedChunksEnd r.stop rs ws else none
  | _, _, _ => none

/-- **The end of consecutive nonempty blocks.** Starting at `column`, each block is nonempty and
starts where the last ended. The result is the last end, or `none`. -/
def blocksEnd : ℕ → List PointerSegment → Option ℕ
  | column, [] => some column
  | column, b :: bs =>
    if b.columns.start = column ∧ b.columns.start < b.columns.stop then
      blocksEnd b.columns.stop bs
    else none

/-- **The start of a packed base**, if the base is packed. The layout is affine, the digits
are consecutive ranges of their widths, and the blocks are consecutive nonempty ranges over the
same interval, inside the padded columns.

`crates/binary-jolt-verifier/src/stages/reduce/ports/family.rs::packed_start` -/
def packedStart (layout : BaseLayout) (g : PointerSegments) : Option ℕ :=
  if layout.affine = false then none else
  match g.chunks with
  | [] => none
  | c :: _ =>
    match packedChunksEnd c.start g.chunks layout.chunkColumns with
    | none => none
    | some stop =>
      if layout.auxColumns < stop then none
      else if blocksEnd c.start g.blocks = some stop then some c.start else none

/-- Whether each range of a list ends no later than the next one starts. -/
def adjacentDisjoint : List ColumnRange → Bool
  | a :: b :: rest => decide (a.stop ≤ b.start) && adjacentDisjoint (b :: rest)
  | _ => true

/-- **One step of the block scan of `covers`.** The blocks come by start. `stop` is the furthest
end so far. A gap before the block, or an overlap with earlier blocks, is invalid when it
meets a digit's columns.

How to read it. Rust finds the first digit ending after the invalid range's start by binary
search. Here `find?` takes it in list order, which is the same digit since the sorted digits
are disjoint and nonempty. -/
def coverStep (chunks : List ColumnRange) : Option ℕ → ColumnRange → Option ℕ
  | none, _ => none
  | some stop, b =>
    let invalid : ColumnRange :=
      if b.start < stop then ⟨b.start, min b.stop stop⟩ else ⟨stop, b.start⟩
    if invalid.nonempty && (chunks.find? fun c => invalid.start < c.stop).any
        (fun c => c.start < invalid.stop) then none
    else some (max stop b.stop)

/-- **Every indicator lies in exactly one block.** A packed base passes. Otherwise each digit's
range has its width, every range is nonempty and inside the padded columns, the digits are
disjoint, and the sorted blocks leave no gap or overlap on a digit.

How to read it. Rust sorts with an unstable sort; Lean sorts with the stable `mergeSort`.

`crates/binary-jolt-verifier/src/stages/reduce/ports/family.rs::covers` -/
def covers (layout : BaseLayout) (g : PointerSegments) : Bool :=
  (packedStart layout g).isSome ||
    (g.chunks.map ColumnRange.width == layout.chunkColumns &&
      g.chunks.all (ColumnRange.inside layout.auxColumns) &&
      g.blocks.all (fun b => b.columns.inside layout.auxColumns) &&
      (let chunks := g.chunks.mergeSort fun a b => decide (a.start ≤ b.start)
       let blocks := (g.blocks.map (·.columns)).mergeSort fun a b => decide (a.start ≤ b.start)
       adjacentDisjoint chunks &&
         match blocks.foldl (coverStep chunks) (some 0) with
         | none => false
         | some stop => chunks.getLast?.all fun c => c.stop ≤ stop))

/-! ## The family's test -/

/-- **Whether block `b` holds a padding indicator of some digit.** On an affine base, every
indicator of a digit is a padding indicator, so the block need only meet a nonempty digit. On
a stored base, only a digit's zero indicator, its first column, is.

`crates/binary-jolt-verifier/src/stages/reduce/ports/family.rs::base_padding_blocks` -/
def padsBlock (affine : Bool) (g : PointerSegments) (b : PointerSegment) : Bool :=
  g.chunks.any fun c =>
    if affine then
      b.columns.nonempty && decide (c.start < b.columns.stop) &&
        decide (b.columns.start < c.stop) && c.nonempty
    else c.nonempty && decide (b.columns.start ≤ c.start) && decide (c.start < b.columns.stop)

/-- **The padding blocks of a base**, in block order, as the family lists them.

`crates/binary-jolt-verifier/src/stages/reduce/ports/family.rs::base_padding_blocks` -/
def paddingBlocks (affine : Bool) (g : PointerSegments) : List PointerSegment :=
  g.blocks.filter (padsBlock affine g)

/-- **Whether a base has a padding block**, by the family's test. The member planner reads
$G_\pi$ exactly when this holds.

`crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs::PortFamily::plan_one_hot`, `:325`
(in the base reads),
`crates/binary-jolt-verifier/src/stages/reduce/ports/family.rs::base_padding_blocks` -/
def padded (affine : Bool) (g : PointerSegments) : Bool :=
  g.blocks.any (padsBlock affine g)

/-! ## The endpoint's test -/

end PointerSegments

/-- **How the endpoint walks a base's blocks.**

`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::Padding` -/
inductive BaseKind where
  /-- The digits and blocks tile one interval. -/
  | packed
  /-- The blocks are in segment and column order, and the scan marks the blocks it reads. -/
  | selected
  /-- The read takes every block of a segment that the family lists. -/
  | bySegment
  deriving DecidableEq, Repr

namespace PointerSegments

/-- Whether the blocks' segment numbers strictly increase. -/
def segmentOrdered : List PointerSegment → Bool
  | a :: b :: rest => decide (a.segment < b.segment) && segmentOrdered (b :: rest)
  | _ => true

/-- Whether each block ends no later than the next one starts. -/
def columnOrdered : List PointerSegment → Bool
  | a :: b :: rest => decide (a.columns.stop ≤ b.columns.start) && columnOrdered (b :: rest)
  | _ => true

/-- **The kind of a base.** Blocks out of segment order are sorted, and then read by segment. In
segment order, a packed base is packed. Otherwise blocks in column order are selected.

`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::BlockRuns::new` -/
def kind (layout : BaseLayout) (g : PointerSegments) : BaseKind :=
  if segmentOrdered g.blocks = false then .bySegment
  else if (packedStart layout g).isSome then .packed
  else if columnOrdered g.blocks then .selected
  else .bySegment

/-- **Whether the selected scan marks block `b`.** The scan pairs each committed digit range with
a layout digit. It marks a block that meets the digit's range: anywhere on an affine base, at
the range's first column on a stored base.

How to read it. Rust's scan skips blocks that end before the digit and stops at the first block
that starts after it. With nonempty blocks in column order, which `covers` gives, every skipped
block misses the digit. This existential form drops the skips.

`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::BlockRuns::new` -/
def selectsBlock (layout : BaseLayout) (g : PointerSegments) (b : PointerSegment) : Bool :=
  (g.chunks.zip layout.chunkColumns).any fun p =>
    decide (max p.1.start b.columns.start < min p.1.stop b.columns.stop) &&
      (layout.affine || decide (max p.1.start b.columns.start = p.1.start))

/-- **Whether the endpoint reads $G_\pi$**: its padding blocks are nonempty. A packed base reads
every block. A selected base reads the marked blocks. Otherwise it reads every block of a
segment that the family test lists.

How to read it. Rust walks the blocks sorted by segment; `any` does not depend on the order.

`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::grouped`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::padding_blocks` -/
def endpointPadded (layout : BaseLayout) (g : PointerSegments) : Bool :=
  match kind layout g with
  | .packed => !g.blocks.isEmpty
  | .selected => g.blocks.any (selectsBlock layout g)
  | .bySegment => g.blocks.any fun b =>
    (paddingBlocks layout.affine g).any fun p => p.segment == b.segment

end PointerSegments

end BinaryJoltQed.Piop.Reduce.Ports.Ported
