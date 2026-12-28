import BinaryJoltQed.Piop.Integer.Exponent.Defs.Sources

/-!
# The split sources that the exponent front reads

The product forest, the leaf check and the split binding read the configured sources through
a short interface: the oracle bundle, the integer system, the logical bits, the number of
source classes, the public dummy contribution and the honest value of each class. The leaf
model reads the original level either as Boolean bits or through a physical read of the
committed cells. This file states both interfaces and the M-extension model as an instance.

## Main definitions

* `SplitSources`: the sources of the split vector before the auxiliary levels.
* `SplitSources.SplitSumEq`: the honest class values sum to the logical claim.
* `PhysicalRead`, `PhysicalRead.TotalEq`: a field-valued read of the original level.
* `LeafMode`, `LeafMode.TotalEq`: the Boolean reading or a physical read, and its identity.
* `LeafSources.toSplitSources`: the M-extension sources.
-/

namespace BinaryJoltQed.Piop.Integer

open BF128Ghash Interactive OracleComp

/-- The configured sources of the split vector. Rust compiles one class per source in
first-use order and appends one class per auxiliary level; under Xbigint the class list mixes
the M-extension, Xbigint advice and Xbigint native classes of one joint layout.
`crates/binary-jolt-verifier/src/bitz/leaves.rs:82-101` (`PieceClass`),
`crates/binary-jolt-verifier/src/bitz/leaves/compile.rs:225-261` (`classes_for_tables`) -/
structure SplitSources where
  /-- The committed oracle data of the configured records. -/
  bundle : OracleBundle
  /-- The integer equations of the joint layout. -/
  system : IntegerSystem
  /-- The logical bits read from the configured data, with public padding. -/
  bitsOf : bundle.Data → system.Bits
  /-- The number of source classes before the auxiliary levels. -/
  classCount : ℕ
  /-- The known contribution of the dummy records under a logical weight. -/
  constant : (Fin (2 ^ system.logBits) → ConcreteBF128Ghash) → ConcreteBF128Ghash
  /-- The honest value of each class under a logical weight, in split order. -/
  honestSplit : bundle.Data → (Fin (2 ^ system.logBits) → ConcreteBF128Ghash) →
    Fin classCount → ConcreteBF128Ghash

namespace SplitSources

variable (sources : SplitSources)

/-- The honest class values sum to the logical weighted sum plus the dummy contribution,
for every weight and arbitrary configured data. The split check relies on this identity.
`crates/binary-jolt-verifier/src/bitz/leaves.rs::CompiledLeaves::bind` -/
def SplitSumEq : Prop :=
  ∀ (data : sources.bundle.Data) (weight : Fin (2 ^ sources.system.logBits) → ConcreteBF128Ghash),
    ∑ index, sources.honestSplit data weight index =
      (∑ index, weight index * bitValue (sources.bitsOf data index)) + sources.constant weight

end SplitSources

/-- A field-valued read of the original level, for sources that the verifier reads through
committed cells rather than Boolean bits. `entry` is the field element at one logical bit and
`value` the pending value of one class under a logical weight.
`crates/binary-jolt-verifier/src/bitz/front.rs::advice_claims` -/
structure PhysicalRead (sources : SplitSources) where
  /-- The field element read at one logical bit of the original level. -/
  entry : sources.bundle.Data → ℕ → ConcreteBF128Ghash
  /-- The value of one class under a logical weight. -/
  value : sources.bundle.Data → (Fin (2 ^ sources.system.logBits) → ConcreteBF128Ghash) →
    Fin sources.classCount → ConcreteBF128Ghash

/-- The class values of a physical read sum to the weighted entries plus the dummy
contribution, for arbitrary committed data.
`crates/binary-jolt-verifier/src/bitz/leaves.rs::CompiledLeaves::bind` -/
def PhysicalRead.TotalEq {sources : SplitSources} (read : PhysicalRead sources) : Prop :=
  ∀ (data : sources.bundle.Data) (weight : Fin (2 ^ sources.system.logBits) → ConcreteBF128Ghash),
    ∑ index, read.value data weight index =
      (∑ index, weight index * read.entry data index) + sources.constant weight

/-- How the leaf model reads the original level: as the Boolean bits, or through a physical
read of the committed cells. All later levels are Boolean. -/
inductive LeafMode (sources : SplitSources) where
  /-- The original level is the Boolean table of the logical bits. -/
  | boolean
  /-- The original level is read through committed cells. -/
  | physical (read : PhysicalRead sources)

/-- The split identity of the mode: the honest split identity for Boolean bits, the total
identity of the read otherwise. The leaf check reduces the split values to the weighted level
sums through this identity.
`crates/binary-jolt-verifier/src/bitz/leaves.rs::CompiledLeaves::bind` -/
def LeafMode.TotalEq {sources : SplitSources} : LeafMode sources → Prop
  | .boolean => sources.SplitSumEq
  | .physical read => read.TotalEq

/-- The M-extension layout as split sources. Its classes are the opcode and source pairs in
first-use order.
`crates/binary-jolt-verifier/src/bitz/leaves/compile/sizes.rs::original_sizes` -/
@[reducible]
noncomputable def LeafSources.toSplitSources (sources : LeafSources) : SplitSources where
  bundle := sources.bundle
  system := sources.system
  bitsOf := sources.bitsOf
  classCount := sources.classes.length
  constant := sources.constant
  honestSplit := sources.honestSplit

noncomputable instance : Coe LeafSources SplitSources := ⟨LeafSources.toSplitSources⟩

end BinaryJoltQed.Piop.Integer
