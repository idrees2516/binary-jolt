import BinaryJoltQed.Ext.Bigint.Defs

/-!
# The Xbigint flavour index

Rust numbers the ten Xbigint instructions by flavour index: twice the slot of the modulus, plus
one for `INVMOD`. The instruction words, the integer class numbers and the record types all use
this index.

## Main definitions

* `Modulus.slot`: the position of a modulus in the moduli table.
* `Call.index`: the flavour index of an instruction.
-/

namespace BinaryJoltQed.Ext.Bigint

/-- The position of a modulus in `crates/binary-jolt-xbigint/src/lib.rs::MODULI`. -/
def Modulus.slot : Modulus → ℕ
  | .secp256k1Base => 0
  | .secp256k1Scalar => 1
  | .p256Base => 2
  | .p256Scalar => 3
  | .bn254Base => 4

/-- The index of an instruction, as in
`crates/binary-jolt-xbigint/src/lib.rs::BigintFlavour::index`: twice the slot of the modulus, plus
one for `INVMOD`. -/
def Call.index : Call → ℕ
  | .mulmod m => 2 * m.slot
  | .invmod m => 2 * m.slot + 1

end BinaryJoltQed.Ext.Bigint
