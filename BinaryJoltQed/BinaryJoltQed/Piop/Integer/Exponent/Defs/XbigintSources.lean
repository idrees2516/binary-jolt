import BinaryJoltQed.Piop.Integer.Exponent.Defs.SplitParts
import BinaryJoltQed.Piop.Integer.Exponent.Defs.XbigintLeaves

/-!
# The Xbigint classes as split sources

The Xbigint classes of a layout read the logical vector through the placement of each class's
record bits. An advice class reads one chunk of each live record, from its first bit; a native
class reads the 64-bit words of its RAM side, at the word offsets that the flavour's ports fix
(`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs:228-241`, `ram_offsets`). The honest
value of a class under a logical weight is the weight's pairing with the logical vector on the
bits the class reads, which is what a true endpoint of its piece claims
(`XbigintBoundLeaf.PieceClaim`).

The classes form a group (`SplitPart`) over any base whose logical vector has the placement's
coordinates, and the group closes into split sources once the bits that no class reads are public.

## Main definitions

* `XbigintLayout`: the class list, the placement, the live counts and the RAM word offsets.
* `XbigintLayout.classSum`: a class's pairing with a functional on the logical vector.
* `XbigintLayout.Covers`: the classes read each logical bit of a region once and no other bit.
* `XbigintLayout.part`, `XbigintLayout.readValues`: the group, and its values through entries.
* `XbigintLayout.toSplitSources`, `XbigintLayout.leafMode`: the split sources and their modes.
* `XbigintLayout.jointSources`, `XbigintLayout.jointMode`: the joint front with M classes first.
* `XbigintLayout.Binds`: a bound piece belongs to a class and carries the verifier's weights.
-/

namespace BinaryJoltQed.Piop.Integer

open BF128Ghash

/-- **The public layout of the Xbigint classes** on a logical vector of `logBits` coordinates.
`crates/binary-jolt-verifier/src/bitz/leaves/compile.rs:77-113` (`bigint_sizes`) -/
structure XbigintLayout (logBits : ℕ) where
  /-- The classes in split order: each block's chunks in bit order, consecutive chunks of one
  class merged. `crates/binary-jolt-verifier/src/bitz/leaves/compile.rs:93-96` -/
  classes : List XbigintLeafClass
  /-- The place of logical bit `bit` of record `record` of the class with ordinal `ordinal`. -/
  position : ℕ → ℕ → ℕ → Option (Fin (2 ^ logBits))
  /-- The live records of each class ordinal. -/
  count : ℕ → ℕ
  /-- The word offsets of each RAM side.
  `crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs:228-241` (`ram_offsets`) -/
  offsets : ℕ → XbigintRamSide → List ℕ

namespace XbigintLayout

variable {logBits : ℕ} (layout : XbigintLayout logBits)

/-- The functional's value at a place, and zero where a bit has no place. -/
def pick (f : Fin (2 ^ logBits) → ConcreteBF128Ghash) :
    Option (Fin (2 ^ logBits)) → ConcreteBF128Ghash
  | none => 0
  | some index => f index

/-- The pairing of a functional with `width` bits of each live record of a class, from `first`. -/
def chunk (f : Fin (2 ^ logBits) → ConcreteBF128Ghash) (ordinal first width : ℕ) :
    ConcreteBF128Ghash :=
  ∑ record ∈ Finset.range (layout.count ordinal), ∑ b ∈ Finset.range width,
    pick f (layout.position ordinal record (first + b))

/-- **A class's pairing with a functional on the logical vector**: on its chunk for an advice
class, and on each word of its RAM side for a native class. -/
def classSum (f : Fin (2 ^ logBits) → ConcreteBF128Ghash) :
    XbigintLeafClass → ConcreteBF128Ghash
  | .advice ordinal firstBit bits => layout.chunk f ordinal firstBit bits.width
  | .native ordinal side =>
    ((layout.offsets ordinal side).map fun k => layout.chunk f ordinal (64 * k) 64).sum

/-- **The classes read each logical bit of `region` once and no other bit**: counted in the
field, every bit of the region is read by an odd number of class bits and every other bit by an
even number. Rust's chunks partition each record's logical bits and the placement is injective,
which gives each bit of the region exactly one read.
`crates/binary-jolt-verifier/src/bitz/leaves/compile.rs:130-162` (`BigintChunk::for_rectangle`) -/
def Covers (region : Finset (Fin (2 ^ logBits))) : Prop :=
  ∀ index, ∑ i : Fin layout.classes.length,
      layout.classSum (fun position => if position = index then 1 else 0) (layout.classes.get i) =
    if index ∈ region then 1 else 0

end XbigintLayout

namespace XbigintLayout

variable {base : SplitBase} (layout : XbigintLayout base.system.logBits)

/-- The class values read through a table of entries. -/
def readValues (entry : base.Entries) :
    base.bundle.Data → base.Weight → Fin layout.classes.length → ConcreteBF128Ghash :=
  fun data weight i => layout.classSum (fun index => weight index * entry data index)
    (layout.classes.get i)

/-- **The Xbigint classes as a group** over the base: no dummy contribution of their own, and
the honest value of each class the weight's pairing with the logical bits it reads. -/
def part : SplitPart base where
  classCount := layout.classes.length
  constant _ := 0
  honestSplit := layout.readValues base.bitEntry

/-- **The split sources of an Xbigint front**: the Xbigint classes over the base, with the bits
outside `region` public padding `pad`. -/
@[reducible]
def toSplitSources (region : Finset base.Index) (pad : base.Index → Bool) : SplitSources :=
  layout.part.close region pad

/-- **The leaf mode of the Xbigint front**: the Boolean bits, or the committed cells `entry`
read at every logical bit, the advice chunks among them.
`crates/binary-jolt-verifier/src/bitz/front.rs::advice_claims` -/
def leafMode (region : Finset base.Index) (pad : base.Index → Bool)
    (entry? : Option base.Entries) : LeafMode (layout.toSplitSources region pad) :=
  layout.part.closeMode region pad (entry?.map fun entry => (entry, layout.readValues entry))

/-- **The split sources of a joint front**: the M classes of `mPart`, then the Xbigint classes,
over one base, with the bits outside `region` public padding `pad`.
`crates/binary-jolt-verifier/src/bitz/leaves/compile/sizes.rs:16-86` (`original_sizes`) -/
@[reducible]
def jointSources (mPart : SplitPart base) (region : Finset base.Index) (pad : base.Index → Bool) :
    SplitSources :=
  (mPart.append layout.part).close region pad

/-- **The leaf mode of a joint front**: the Boolean bits, or the committed cells `entry` read at
every logical bit with the M classes' values `mValues` and the Xbigint classes read through
the same cells. -/
def jointMode (mPart : SplitPart base) (region : Finset base.Index) (pad : base.Index → Bool)
    (read : Option (base.Entries × mPart.Values)) :
    LeafMode (layout.jointSources mPart region pad) :=
  (mPart.append layout.part).closeMode region pad (read.map fun choice =>
    (choice.1, mPart.appendValues (other := layout.part) choice.2 (layout.readValues choice.1)))

end XbigintLayout

namespace XbigintLayout

variable {logBits : ℕ} (layout : XbigintLayout logBits)

/-- **A bound piece of a class with the verifier's weights.** The piece has the class and the
value, its compiled weights pull back the logical weight along the placement, and a native
piece's weights sit at the side's word offsets in order.
`crates/binary-jolt-verifier/src/bitz/leaves/compile.rs:190-206` (`BigintChunk::weight`) -/
def Binds (weight : Fin (2 ^ logBits) → ConcreteBF128Ghash) (cls : XbigintLeafClass)
    (value : ConcreteBF128Ghash) (piece : XbigintBoundLeaf) : Prop :=
  piece.leafClass = cls ∧ piece.value = value ∧
    piece.Compiled layout.position layout.count weight ∧
    ∀ ordinal side weights, cls = .native ordinal side → piece.weight = .offsets weights →
      weights.map Prod.fst = layout.offsets ordinal side

end XbigintLayout

end BinaryJoltQed.Piop.Integer
