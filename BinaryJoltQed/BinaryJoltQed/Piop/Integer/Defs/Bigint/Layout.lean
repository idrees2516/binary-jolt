import BinaryJoltQed.Piop.Integer.Defs.Bigint.Front

/-!
# The per-class layout of the Xbigint plan

Rust lays out the record slots of the Xbigint version from the declared capacity of each
catalogue class. The construction is the per-class layout of the M version, now over all
catalogue classes.

* Each class's capacity splits into dyadic rank spans. The spans of all classes, sorted by
  decreasing height, then class number, then first rank, take consecutive slots from zero.
* Each span splits its logical bits into bit pieces. A class whose width is a power of two, or
  which the widen mask widens, has one piece of the padded width. Any other class has one piece
  per set bit of its width.
* The pieces, sorted by decreasing area, then class number, first rank and first bit, take
  consecutive bits from zero. Column $c$ of the span's local slot $j$ sits at bit
  `offset + c + 2^w * j` of a piece of width $2^w$.

The plan names a widen mask through its rectangles. Rust accepts the plan when its rectangles are
the pieces of that mask and the bit count rounds to the same power of two as the default mask's.

Rust plans an M-only layout with this planner and zero Xbigint capacities. The M planner
`Records.slotSpansWith` stays as its own definition for the M development.
`Proofs/Bigint/Layout/MPlanner.lean` proves that the two planners agree on M capacities.

## Main definitions

* `ClassSpan`, `ClassPiece`: a rank span and a bit piece.
* `placeSpans`, `placePieces`: consecutive placement from a start.
* `classSpans`, `classPieces`, `ClassSpan.pieces`: the spans and pieces of the capacities.
* `classWidenMask`: Rust's default widen mask over the catalogue.
* `planLayout`: the class layout of the plan.
* `PlanAdmitted`: the checks that Rust makes on the plan.
-/

namespace BinaryJoltQed.Piop.Integer

open Records (dyadicRanges isPowerOfTwo setBits maxLogBits)

/-- **The widen bit of a class**: bit $6 + k$ for the class of number $k$. Rust numbers record
types with the M classes from six and the Xbigint classes from nineteen.
`crates/binary-jolt-arith/src/family/capacity/entries.rs:126-127` (`RecordType::id`) -/
def CatalogueClass.widenBit (cls : CatalogueClass) : ℕ := 2 ^ (6 + cls.number)

/-- **One rank span of a class**: the $2^h$ class ranks from `firstRank`, in the slots from
`slotBase`.
`crates/binary-jolt-arith/src/family/capacity/slots.rs:8` (`SlotSpan`) -/
structure ClassSpan where
  /-- The class of the span's records. -/
  cls : CatalogueClass
  /-- The first class rank of the span. -/
  firstRank : ℕ
  /-- The base-two logarithm $h$ of the number of ranks. -/
  logHeight : ℕ
  /-- The first slot of the span. -/
  slotBase : ℕ
  deriving DecidableEq

/-- **One bit piece**: the $2^w$ logical bits from `firstBit` of every rank of a span, at bit
`offset` of the bit vector.
`crates/binary-jolt-arith/src/family/capacity/slots.rs:16` (`BitPiece`) -/
structure ClassPiece where
  /-- The rank span of the piece. -/
  span : ClassSpan
  /-- The first logical bit. -/
  firstBit : ℕ
  /-- The base-two logarithm $w$ of the number of columns. -/
  logWidth : ℕ
  /-- The first bit in the bit vector. -/
  offset : ℕ

/-- The base-two logarithm of the number of bits of a piece: $w + h$.
`crates/binary-jolt-arith/src/family/capacity/slots.rs:34` (`BitPiece::area`) -/
def ClassPiece.logArea (piece : ClassPiece) : ℕ := piece.logWidth + piece.span.logHeight

/-- **Consecutive slots for sorted ranks.** Each rank `(class, first, h)` takes $2^h$ slots from
`base`, and the next rank starts after them.
`crates/binary-jolt-arith/src/family/capacity/slots.rs:142` (`SlotSpans::with_widen_mask`) -/
def placeSpans : ℕ → List (CatalogueClass × ℕ × ℕ) → List ClassSpan
  | _, [] => []
  | base, (cls, first, log) :: rest => ⟨cls, first, log, base⟩ :: placeSpans (base + 2 ^ log) rest

/-- **Consecutive bits for sorted pieces.** Each piece takes $2^{w+h}$ bits from `offset`, and
the next piece starts after them.
`crates/binary-jolt-arith/src/family/capacity/slots.rs:142` (`SlotSpans::with_widen_mask`) -/
def placePieces : ℕ → List ClassPiece → List ClassPiece
  | _, [] => []
  | offset, piece :: rest =>
      { piece with offset := offset } :: placePieces (offset + 2 ^ piece.logArea) rest

/-- **The rank spans of the capacities, unplaced**: for each class in catalogue order, the
dyadic ranges of its capacity, widest first. Each entry is `(class, first rank, h)`.
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs:426` (`IntegerLayout::from_bigint_plan`),
`crates/binary-jolt-arith/src/family/capacity.rs:103` (`ranges`) -/
def classRanks (capacities : CatalogueClass → ℕ) : List (CatalogueClass × ℕ × ℕ) :=
  BitzVersion.xbigint.catalogue.flatMap fun cls =>
    (dyadicRanges (capacities cls)).map fun (first, log) => (cls, first, log)

/-- **Rust's order of rank spans**: decreasing height, then class number, then first rank.
`crates/binary-jolt-arith/src/family/capacity/slots.rs:142` (`SlotSpans::with_widen_mask`) -/
def classRankBefore (left right : CatalogueClass × ℕ × ℕ) : Bool :=
  decide (right.2.2 < left.2.2 ∨ right.2.2 = left.2.2 ∧
    (left.1.number < right.1.number ∨ left.1.number = right.1.number ∧ left.2.1 ≤ right.2.1))

/-- **The rank spans in slot order.** Rust sorts the ranks by `classRankBefore` and places them
from slot zero.
`crates/binary-jolt-arith/src/family/capacity/slots.rs:142` (`SlotSpans::with_widen_mask`) -/
def classSpans (capacities : CatalogueClass → ℕ) : List ClassSpan :=
  placeSpans 0 ((classRanks capacities).mergeSort classRankBefore)

/-- **The bit pieces of one span, unplaced.** A class whose width $b$ is a power of two, or
which the widen mask widens, has one piece of $2^{\lceil \log_2 b \rceil}$ columns. Any other
class has one piece per set bit of $b$, widest first.
`crates/binary-jolt-arith/src/family/capacity/slots.rs:142` (`SlotSpans::with_widen_mask`) -/
def ClassSpan.pieces (widenMask : ℕ) (span : ClassSpan) : List ClassPiece :=
  let width := span.cls.logicalBits
  if isPowerOfTwo width || (widenMask &&& span.cls.widenBit != 0) then
    [⟨span, 0, Nat.clog 2 width, 0⟩]
  else (dyadicRanges width).map fun (first, log) => ⟨span, first, log, 0⟩

/-- **Rust's order of bit pieces**: decreasing area, then class number, first rank and first
bit. `crates/binary-jolt-arith/src/family/capacity/slots.rs:142` (`SlotSpans::with_widen_mask`) -/
def classPieceBefore (left right : ClassPiece) : Bool :=
  decide (right.logArea < left.logArea ∨ right.logArea = left.logArea ∧
    (left.span.cls.number < right.span.cls.number ∨
      left.span.cls.number = right.span.cls.number ∧
        (left.span.firstRank < right.span.firstRank ∨
          left.span.firstRank = right.span.firstRank ∧ left.firstBit ≤ right.firstBit)))

/-- **The bit pieces in bit order.** Rust sorts the pieces of all spans by `classPieceBefore`
and places them from bit zero.
`crates/binary-jolt-arith/src/family/capacity/slots.rs:142` (`SlotSpans::with_widen_mask`) -/
def classPieces (capacities : CatalogueClass → ℕ) (widenMask : ℕ) : List ClassPiece :=
  placePieces 0 (((classSpans capacities).flatMap (ClassSpan.pieces widenMask)).mergeSort
    classPieceBefore)

/-- The number of slots that the spans fill.
`crates/binary-jolt-arith/src/family/capacity/slots.rs:218` (`SlotSpans::assigned_slots`) -/
def classSlotCount (capacities : CatalogueClass → ℕ) : ℕ :=
  ((classSpans capacities).map fun span => 2 ^ span.logHeight).sum

/-- The number of bits that the pieces fill.
`crates/binary-jolt-arith/src/family/capacity/slots.rs:226` (`SlotSpans::assigned_bits`) -/
def classBitCount (capacities : CatalogueClass → ℕ) (widenMask : ℕ) : ℕ :=
  ((classPieces capacities widenMask).map fun piece => 2 ^ piece.logArea).sum

/-- **The default widen mask over the catalogue.** A class whose width $b$ is not a power of
two can widen to $2^{\lceil \log_2 b \rceil}$ columns. That costs
$(2^{\lceil \log_2 b \rceil} - b) B$ bits for capacity $B$. It saves
$(\mathrm{popcount}(b) - 1) \cdot \mathrm{popcount}(B)$ pieces. Among the sets of such classes
whose cost fits the spare bits below the next power of two of $\sum b B$, Rust picks the most
saved pieces, then the least cost, then the least mask. This is `Records.optimalWidenMask`
over the whole catalogue.
`crates/binary-jolt-arith/src/family/capacity/slots.rs:58` (`optimal_widen_mask`) -/
def classWidenMask (capacities : CatalogueClass → ℕ) : ℕ :=
  let classes := BitzVersion.xbigint.catalogue
  let logical := (classes.map fun cls => cls.logicalBits * capacities cls).sum
  let spare := 2 ^ Nat.clog 2 logical - logical
  let candidates := classes.filterMap fun cls =>
    let width := cls.logicalBits
    let cost := (2 ^ Nat.clog 2 width - width) * capacities cls
    if capacities cls = 0 ∨ isPowerOfTwo width ∨ spare < cost then none
    else some (cls.widenBit, cost, (setBits width - 1) * setBits (capacities cls))
  let key := fun (chosen : List (ℕ × ℕ × ℕ)) =>
    ((chosen.map fun candidate => candidate.2.2).sum,
      (chosen.map fun candidate => candidate.2.1).sum, (chosen.map Prod.fst).sum)
  let feasible := candidates.sublists.filter fun chosen => (key chosen).2.1 ≤ spare
  let better := fun (left right : ℕ × ℕ × ℕ) =>
    right.1 < left.1 ∨ right.1 = left.1 ∧ (left.2.1 < right.2.1 ∨
      left.2.1 = right.2.1 ∧ left.2.2 < right.2.2)
  (feasible.foldl (fun best chosen => if better (key chosen) best then key chosen else best)
    (0, 0, 0)).2.2

/-- Whether a span holds slot `slot`. -/
def ClassSpan.holds (slot : ℕ) (span : ClassSpan) : Bool :=
  decide (span.slotBase ≤ slot ∧ slot < span.slotBase + 2 ^ span.logHeight)

/-- Whether a piece holds logical bit `bit` of span `span`. -/
def ClassPiece.holds (span : ClassSpan) (bit : ℕ) (piece : ClassPiece) : Bool :=
  decide (piece.span = span ∧ piece.firstBit ≤ bit ∧ bit < piece.firstBit + 2 ^ piece.logWidth)

/-- **The class layout of the plan with widen mask `widenMask`.** The blocks are the spans in
slot order. A slot's class is the class of the span that holds it. Logical bit `bit` of a slot
sits in the piece of the slot's span that holds the bit. Its position is
`offset + (bit - firstBit) + 2^w * j` for the slot's local index $j$ in the span. $2^m$ and
$2^n$ are the slot and bit counts rounded up to powers of two.

Rust's prover writes column $c$ of local slot $j$ to that position. Its verifier reads it back
there with the same formula.
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs:426` (`IntegerLayout::from_bigint_plan`),
`crates/binary-jolt-prover/src/bitz/witness/packed.rs:400` (`PackedLogical::new_bigint`) -/
def planLayout (capacities : CatalogueClass → ℕ) (widenMask : ℕ) : ClassLayout where
  logSlots := Nat.clog 2 (classSlotCount capacities)
  logBits := Nat.clog 2 (classBitCount capacities widenMask)
  blocks := (classSpans capacities).map ClassSpan.cls
  slotClass slot := ((classSpans capacities).find? (ClassSpan.holds slot)).map ClassSpan.cls
  bitPosition slot bit := ((classSpans capacities).find? (ClassSpan.holds slot)).bind fun span =>
    ((classPieces capacities widenMask).find? (ClassPiece.holds span bit)).map fun piece =>
      piece.offset + (bit - piece.firstBit) + 2 ^ piece.logWidth * (slot - span.slotBase)

/-- **Rust accepts the plan with widen mask `widenMask`.** Read the Lean as four checks.

* Every capacity fits in 32 bits, as Rust's record entries store it.
* Some capacity is positive, else Rust reports an empty layout.
* The bit count rounds to the same power of two as with the default mask. Rust rebuilds the
  spans with the plan's mask and rejects a different bit exponent.
* The bit exponent is at most 48.

The plan's rectangles must equal the pieces of its mask, one for one, and its bit exponent
must equal the layout's. `planLayout` builds its positions from those pieces, so these checks
hold by construction there.
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs:475` (`IntegerLayout::spans_for_layout`),
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs:515` (`IntegerLayout::check_rectangles`) -/
def PlanAdmitted (capacities : CatalogueClass → ℕ) (widenMask : ℕ) : Prop :=
  (∀ cls, capacities cls < 2 ^ 32) ∧ 0 < classSlotCount capacities ∧
    Nat.clog 2 (classBitCount capacities widenMask) =
      Nat.clog 2 (classBitCount capacities (classWidenMask capacities)) ∧
    Nat.clog 2 (classBitCount capacities widenMask) ≤ maxLogBits

end BinaryJoltQed.Piop.Integer
