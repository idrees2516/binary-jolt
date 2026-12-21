import BinaryJoltQed.Piop.Sha256.Defs.Word
import BinaryJoltQed.Piop.Sha256.Defs.Carry

/-!
# The XOR transport

The composition theorems of `BinaryJoltQed/Piop/Sha256/Proofs/Composition.lean` and
`BinaryJoltQed/Piop/Blake2s/Proofs/Soundness.lean` take their hypotheses as word-level
equations; the netlist checks them through affine forms over the committed bits. The
XOR bridge here is the first of the three Fin transport lemmas that close the gap: the
value of the bit-wise XOR of two words is the word-level XOR of their values. The
proof rides the test-bit characterization: `bitValue_testBit` reads one word's value
bit by bit, `Nat.eq_of_testBit_eq` decides equality from matching test bits, and
`Nat.testBit_xor` is the XOR's own bit law.

## Main statements

* `xor_bridge`: the bit-wise XOR's value is the word-level XOR.
-/

namespace BinaryJoltQed.Piop.Sha256

open Nat (testBit)

/-- The XOR transport: the value of the bit-wise XOR of two words is the word-level
XOR of their values — the netlist's linear forms read the committed bits, and their
word images follow this bridge. -/
theorem xor_bridge (x y : Fin 32 → Bool) :
    bitValue (fun i => (x i).xor (y i)) = xor32 (bitValue x) (bitValue y) := by
  rw [xor32_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [bitValue_testBit, Nat.testBit_xor, bitValue_testBit, bitValue_testBit]
  by_cases h : i < 32
  · rw [dite_eq_left h, dite_eq_left h, dite_eq_left h]
  · rw [dite_eq_right h, dite_eq_right h, dite_eq_right h]
    rfl

end BinaryJoltQed.Piop.Sha256
