import BinaryJoltQed.Piop.Integer.Exponent.Defs.Schedule

/-!
# The Xbigint leaf classes of the exponent argument

The library's leaf model (`PieceClass`, `LeafSources`) has the M-extension classes only. The
Xbigint front's leaf step also binds pieces of two Xbigint classes
(`crates/binary-jolt-verifier/src/bitz/leaves.rs:93-101`). The compiler cuts each Xbigint record's
logical bits into 64-bit chunks (`crates/binary-jolt-verifier/src/bitz/leaves/compile.rs:130-162`,
`BigintChunk::for_rectangle`): the chunks below the hint bits are RAM words, the ones before the
output words read before the call and the output words after it; the rest are advice. A RAM
chunk joins the piece of its class and side, one weight per word offset; an advice chunk is its
own piece, of a whole word or of one scalar bit.

Each bound piece yields one endpoint (`crates/binary-jolt-verifier/src/bitz/leaves.rs:278-321`,
in `normalize_endpoints`): an advice piece an advice endpoint, which the opening of the
committed advice checks, and a RAM piece a native endpoint, which the Xbigint registration adds
to the RAM gather of its side. Each endpoint claims a value for a weighted sum of the class's
logical bits.

This file models the two classes, their weights, their endpoints and the endpoints' claims, and
states the leaf-step fact they need. It changes nothing in the M-extension model.

## Main definitions

* `XbigintLeafClass`, `XbigintLeafWeight`, `XbigintBoundLeaf`: the classes, their weights and a
  bound piece.
* `XbigintEndpoint`, `XbigintBoundLeaf.endpoint?`: the endpoint of a bound piece.
* `XbigintClassBits`, `XbigintEndpoint.Holds`: the class's logical bits and the endpoint's claim
  on them.
* `XbigintBoundLeaf.PieceClaim`: the piece's claim on the logical vector, at the query weight.
* `XbigintEndpointsGivePieces`: true endpoints give the piece's claim
  (proved as `xbigintEndpointsGivePieces`).
-/

namespace BinaryJoltQed.Piop.Integer

open BF128Ghash

/-- **The bit coordinates of a compact weight table**: a word of 64 bits, or one scalar bit,
which weighs only bit zero.
`crates/binary-jolt-verifier/src/bitz/bridge/weights.rs:113-116` (`TableBits`) -/
inductive XbigintTableBits
  /-- A 64-bit word. -/
  | word
  /-- One bit. -/
  | scalar
  deriving DecidableEq

/-- The number of bits a table reads.
`crates/binary-jolt-verifier/src/bitz/bridge/weights.rs:119-124` (`TableBits::width`) -/
def XbigintTableBits.width : XbigintTableBits → ℕ
  | .word => 64
  | .scalar => 1

/-- **The RAM side of a word chunk**: the words before the output are read before the call, the
output words after it.
`crates/binary-jolt-verifier/src/bitz/leaves/compile.rs:153-157` -/
inductive XbigintRamSide
  /-- `SourceId::RamPre`. -/
  | pre
  /-- `SourceId::RamPost`. -/
  | post
  deriving DecidableEq

/-- **The two Xbigint leaf classes.** `advice ordinal firstBit bits` is the advice chunk of the
class with that ordinal, from logical bit `firstBit`; `native ordinal side` gathers the class's
RAM word chunks of one side.
`crates/binary-jolt-verifier/src/bitz/leaves.rs::PieceClass::BigintAdvice`,
`PieceClass::BigintNative`,
`crates/binary-jolt-verifier/src/bitz/leaves/compile.rs:165-174` (`BigintChunk::class`) -/
inductive XbigintLeafClass
  /-- An advice chunk. -/
  | advice (ordinal firstBit : ℕ) (bits : XbigintTableBits)
  /-- The RAM word chunks of one side. -/
  | native (ordinal : ℕ) (side : XbigintRamSide)
  deriving DecidableEq

/-- A public weight on a class's record ranks and bits. Rust stores it as a sum of tensors
(`crates/binary-jolt-verifier/src/bitz/bridge/weights.rs:653-657`, `Omega`); here it is its value
at each record and bit. -/
abbrev XbigintWeight : Type := ℕ → ℕ → ConcreteBF128Ghash

/-- **The weight of a piece**: one weight on the chunk's bits for an advice piece, and one per
word offset for a RAM piece.
`crates/binary-jolt-verifier/src/bitz/leaves.rs::PieceWeight::Original`,
`PieceWeight::Offsets` -/
inductive XbigintLeafWeight
  /-- A weight on the chunk's bits. -/
  | original (weight : XbigintWeight)
  /-- A weight per word offset, in offset order. -/
  | offsets (weights : List (ℕ × XbigintWeight))

/-- The weight a piece of the class starts from, before compilation adds to it.
`crates/binary-jolt-verifier/src/bitz/leaves.rs:118-129` (`Piece::new`) -/
def XbigintLeafClass.initialWeight : XbigintLeafClass → XbigintLeafWeight
  | .advice .. => .original fun _ _ => 0
  | .native .. => .offsets []

/-- **A bound Xbigint piece**: its class, its compiled weight and the value the prover bound.
`crates/binary-jolt-verifier/src/bitz/leaves.rs:224-227` (`BoundPiece`) -/
structure XbigintBoundLeaf where
  /-- The class. -/
  leafClass : XbigintLeafClass
  /-- The compiled weight. -/
  weight : XbigintLeafWeight
  /-- The bound value. -/
  value : ConcreteBF128Ghash

/-- **An Xbigint endpoint.** An advice endpoint keeps the chunk, its weight and its value
(`crates/binary-jolt-verifier/src/bitz/leaves.rs::AdviceKind::Bigint`,
`crates/binary-jolt-verifier/src/bitz/leaves.rs::AdviceEndpoint`);
a native endpoint keeps the class, its side, one weight per word offset and
its value (`crates/binary-jolt-verifier/src/bitz/leaves.rs:459-464`, `BigintNativeEndpoint`). -/
inductive XbigintEndpoint
  /-- An advice endpoint. -/
  | advice (ordinal firstBit : ℕ) (bits : XbigintTableBits) (weight : XbigintWeight)
      (value : ConcreteBF128Ghash)
  /-- A native endpoint. -/
  | native (ordinal : ℕ) (side : XbigintRamSide) (weights : List (ℕ × XbigintWeight))
      (value : ConcreteBF128Ghash)

/-- **The endpoint of a bound piece.** An advice piece with one weight gives an advice endpoint
and a RAM piece with offset weights a native endpoint. Any other pairing is rejected.
`crates/binary-jolt-verifier/src/bitz/leaves.rs:278-321` (`normalize_endpoints`), and the
rejection at `crates/binary-jolt-verifier/src/bitz/leaves.rs:338-358` -/
def XbigintBoundLeaf.endpoint? : XbigintBoundLeaf → Option XbigintEndpoint
  | ⟨.advice ordinal firstBit bits, .original weight, value⟩ =>
    some (.advice ordinal firstBit bits weight value)
  | ⟨.native ordinal side, .offsets weights, value⟩ => some (.native ordinal side weights value)
  | ⟨.advice .., .offsets _, _⟩ | ⟨.native .., .original _, _⟩ => none

/-- **The Xbigint records' logical bits**: for each class ordinal its live record count, and
logical bit `bit` of record `record`. Word offset `k` holds logical bits $64k$ to $64k + 63$. -/
structure XbigintClassBits where
  /-- The live records of each class. -/
  count : ℕ → ℕ
  /-- Logical bit `bit` of record `record` of class `ordinal`. -/
  bit : (ordinal record bit : ℕ) → Bool

/-- The weighted sum of a chunk of a class's logical bits: `width` bits from `first`. -/
def XbigintClassBits.chunkSum (bits : XbigintClassBits) (ordinal first width : ℕ)
    (weight : XbigintWeight) : ConcreteBF128Ghash :=
  ∑ record ∈ Finset.range (bits.count ordinal), ∑ b ∈ Finset.range width,
    weight record b * bitValue (bits.bit ordinal record (first + b))

/-- **The claim of an endpoint on the class's logical bits.** An advice endpoint claims its value
for its weight on the chunk's bits. A native endpoint claims its value for the sum over its
word offsets of each offset's weight on that word. The registration then reads these words in
RAM on the endpoint's side.
`crates/binary-jolt-verifier/src/bitz/bigint/reads.rs:99` (`advice_claims_with_plan`),
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs:345-359` (`RegisteredBigint::register`) -/
def XbigintEndpoint.Holds (bits : XbigintClassBits) : XbigintEndpoint → Prop
  | .advice ordinal firstBit width weight value =>
    value = bits.chunkSum ordinal firstBit width.width weight
  | .native ordinal _ weights value =>
    value = (weights.map fun entry => bits.chunkSum ordinal (64 * entry.1) 64 entry.2).sum

/-- **The piece's claim on the logical vector.** `position ordinal record bit` places a class's
logical bit in the logical vector of `logBits` coordinates, and `weight` is the query weight on
that vector. The piece claims its value for the query weight's pairing with the vector on its
chunks: from `firstBit` for an advice piece, and on each of its word offsets for a RAM piece.
`crates/binary-jolt-verifier/src/bitz/leaves/compile.rs:583` (`original`) -/
def XbigintBoundLeaf.PieceClaim {logBits : ℕ}
    (position : ℕ → ℕ → ℕ → Option (Fin (2 ^ logBits))) (count : ℕ → ℕ)
    (weight : Fin (2 ^ logBits) → ConcreteBF128Ghash) (vector : Fin (2 ^ logBits) → Bool)
    (piece : XbigintBoundLeaf) : Prop :=
  let onVector : ℕ → ℕ → ℕ → ConcreteBF128Ghash := fun ordinal first width =>
    ∑ record ∈ Finset.range (count ordinal), ∑ b ∈ Finset.range width,
      match position ordinal record (first + b) with
      | none => 0
      | some index => weight index * bitValue (vector index)
  match piece.leafClass, piece.weight with
  | .advice ordinal firstBit width, .original _ =>
    piece.value = onVector ordinal firstBit width.width
  | .native ordinal _, .offsets weights =>
    piece.value = (weights.map fun entry => onVector ordinal (64 * entry.1) 64).sum
  | .advice .., .offsets _ | .native .., .original _ => False

/-- The compiled weights of a piece pull back the query weight along the placement: an advice
piece's weight on its chunk, and each offset weight of a RAM piece on its word.
`crates/binary-jolt-verifier/src/bitz/leaves/compile.rs:190-206` (`BigintChunk::weight`) -/
def XbigintBoundLeaf.Compiled {logBits : ℕ}
    (position : ℕ → ℕ → ℕ → Option (Fin (2 ^ logBits))) (count : ℕ → ℕ)
    (weight : Fin (2 ^ logBits) → ConcreteBF128Ghash) (piece : XbigintBoundLeaf) : Prop :=
  let pulls : ℕ → ℕ → ℕ → XbigintWeight → Prop := fun ordinal first width w =>
    ∀ record < count ordinal, ∀ b < width,
      w record b = match position ordinal record (first + b) with
        | none => 0
        | some index => weight index
  match piece.leafClass, piece.weight with
  | .advice ordinal firstBit width, .original w => pulls ordinal firstBit width.width w
  | .native ordinal _, .offsets weights =>
    ∀ entry ∈ weights, pulls ordinal (64 * entry.1) 64 entry.2
  | .advice .., .offsets _ | .native .., .original _ => False

/-- **The leaf step for the Xbigint classes: true endpoints give the piece's claim.** It holds
(`xbigintEndpointsGivePieces`): the two sums agree term by term. For a bound Xbigint piece
whose compiled weight pulls back the query weight along the placement
(`XbigintBoundLeaf.Compiled`), and logical bits that the placement puts into the logical vector,
a true endpoint (`XbigintEndpoint.Holds`) gives the piece's claim on the logical vector
(`XbigintBoundLeaf.PieceClaim`). It is the Xbigint counterpart of what
`CompiledSourceSumEq` gives the M-extension classes; the leaf step joins the pieces' claims into
the claim of the original table.
`crates/binary-jolt-verifier/src/bitz/leaves.rs:272-363` (`normalize_endpoints`),
`crates/binary-jolt-verifier/src/bitz/leaves/compile.rs:583` (`original`) -/
def XbigintEndpointsGivePieces : Prop :=
  ∀ (logBits : ℕ) (position : ℕ → ℕ → ℕ → Option (Fin (2 ^ logBits)))
    (bits : XbigintClassBits) (weight : Fin (2 ^ logBits) → ConcreteBF128Ghash)
    (vector : Fin (2 ^ logBits) → Bool) (piece : XbigintBoundLeaf) (endpoint : XbigintEndpoint),
    (∀ ordinal record bit index, position ordinal record bit = some index →
      vector index = bits.bit ordinal record bit) →
    piece.Compiled position bits.count weight →
    piece.endpoint? = some endpoint →
    endpoint.Holds bits →
    piece.PieceClaim position bits.count weight vector

end BinaryJoltQed.Piop.Integer
