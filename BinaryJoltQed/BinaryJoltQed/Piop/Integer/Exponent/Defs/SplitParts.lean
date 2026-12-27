import BinaryJoltQed.Piop.Integer.Exponent.Defs.SplitSources

/-!
# The classes of one layout in parts

A layout with both M-extension and Xbigint records has one configured table and one logical
vector, and its source classes come in two groups: the M classes first, then the Xbigint classes
of each block (`crates/binary-jolt-verifier/src/bitz/leaves/compile/sizes.rs:16-86`,
`original_sizes`). Each group reads its own region of the logical vector. This file states a
group of classes over a shared base, its identity on its region, the join of two groups, and the
split sources of a group whose remaining logical bits are public padding.

A region identity is stated for any table of field entries at the logical bits: the Boolean
table of the logical bits gives the split identity, and committed cells give the total identity
of a physical read (`PhysicalRead.TotalEq`).

## Main definitions

* `SplitBase`: the committed data, the integer system and the logical bits that the classes read.
* `SplitPart`, `SplitPart.RegionEq`: a group of classes and its identity on a region.
* `SplitPart.append`, `appendValues`: two groups in split order.
* `SplitPart.close`, `SplitPart.closeRead`, `SplitPart.closeMode`: the split sources, a physical
  read and the leaf modes of a group whose bits outside the region are public.
-/

namespace BinaryJoltQed.Piop.Integer

open BF128Ghash Interactive

/-- The committed data, the integer system and the logical bits that the source classes of one
layout read. -/
structure SplitBase where
  /-- The committed oracle data of the configured records. -/
  bundle : OracleBundle
  /-- The integer equations of the layout. -/
  system : IntegerSystem
  /-- The logical bits read from the configured data, with public padding. -/
  bitsOf : bundle.Data → system.Bits

namespace SplitBase

variable (base : SplitBase)

/-- A logical index of the base. -/
abbrev Index : Type := Fin (2 ^ base.system.logBits)

/-- A weight on the logical vector. -/
abbrev Weight : Type := base.Index → ConcreteBF128Ghash

/-- A table of field entries at the logical bits of each committed datum. -/
abbrev Entries : Type := base.bundle.Data → base.Index → ConcreteBF128Ghash

/-- The Boolean table of the logical bits. -/
def bitEntry : base.Entries := fun data index => bitValue (base.bitsOf data index)

/-- Outside the region every entry is the public padding bit, for all committed data. -/
def Padded (region : Finset base.Index) (pad : base.Index → Bool) (entry : base.Entries) : Prop :=
  ∀ data index, index ∉ region → entry data index = bitValue (pad index)

/-- The weighted padding outside the region. -/
def padding (region : Finset base.Index) (pad : base.Index → Bool) (weight : base.Weight) :
    ConcreteBF128Ghash :=
  ∑ index ∈ regionᶜ, weight index * bitValue (pad index)

end SplitBase

/-- A group of source classes over a shared base: their number, the known contribution of their
dummy records and their honest values under a logical weight, in split order. -/
structure SplitPart (base : SplitBase) where
  /-- The number of classes of the group. -/
  classCount : ℕ
  /-- The known contribution of the group's dummy records under a logical weight. -/
  constant : base.Weight → ConcreteBF128Ghash
  /-- The honest value of each class under a logical weight. -/
  honestSplit : base.bundle.Data → base.Weight → Fin classCount → ConcreteBF128Ghash

namespace SplitPart

variable {base : SplitBase} (part : SplitPart base)

/-- Class values of the group read through some table of entries. -/
abbrev Values : Type :=
  base.bundle.Data → base.Weight → Fin part.classCount → ConcreteBF128Ghash

/-- **The region identity of a group.** For every committed datum and weight, the class values
sum to the weighted entries on the region plus the group's dummy contribution. With the Boolean
entries and the honest values it is the group's share of the split identity.
`crates/binary-jolt-verifier/src/bitz/leaves.rs::CompiledLeaves::bind` -/
def RegionEq (entry : base.Entries) (values : part.Values) (region : Finset base.Index) : Prop :=
  ∀ data weight, ∑ index, values data weight index =
    (∑ position ∈ region, weight position * entry data position) + part.constant weight

/-- **Two groups in split order**: the classes of the first, then those of the second. -/
def append (other : SplitPart base) : SplitPart base where
  classCount := part.classCount + other.classCount
  constant weight := part.constant weight + other.constant weight
  honestSplit data weight :=
    Fin.append (part.honestSplit data weight) (other.honestSplit data weight)

/-- The class values of two groups in split order. -/
def appendValues {other : SplitPart base} (values : part.Values) (others : other.Values) :
    (part.append other).Values :=
  fun data weight => Fin.append (values data weight) (others data weight)

/-- **The split sources of a group** whose logical bits outside `region` are public padding
`pad`. The logical sum counts the padding, which no class reads, so the dummy contribution
subtracts the weighted padding. -/
@[reducible]
def close (region : Finset base.Index) (pad : base.Index → Bool) : SplitSources where
  bundle := base.bundle
  system := base.system
  bitsOf := base.bitsOf
  classCount := part.classCount
  constant weight := part.constant weight - base.padding region pad weight
  honestSplit := part.honestSplit

/-- **A physical read of the closed group**: the entries at the logical bits, zero past the
vector, and the class values read through them.
`crates/binary-jolt-verifier/src/bitz/front.rs::advice_claims` -/
def closeRead (region : Finset base.Index) (pad : base.Index → Bool) (entry : base.Entries)
    (values : part.Values) : PhysicalRead (part.close region pad) where
  entry data index := if h : index < 2 ^ base.system.logBits then entry data ⟨index, h⟩ else 0
  value := values

/-- The entries a choice of reading uses: the Boolean bits, or the chosen cells. -/
def choiceEntry : Option (base.Entries × part.Values) → base.Entries
  | none => base.bitEntry
  | some choice => choice.1

/-- The class values a choice of reading uses: the honest values, or the chosen ones. -/
def choiceValues : Option (base.Entries × part.Values) → part.Values
  | none => part.honestSplit
  | some choice => choice.2

/-- **The leaf mode of the closed group**: the Boolean bits, or a physical read through the
chosen entries with the chosen class values. -/
def closeMode (region : Finset base.Index) (pad : base.Index → Bool) :
    Option (base.Entries × part.Values) → LeafMode (part.close region pad)
  | none => .boolean
  | some choice => .physical (part.closeRead region pad choice.1 choice.2)

end SplitPart

end BinaryJoltQed.Piop.Integer
