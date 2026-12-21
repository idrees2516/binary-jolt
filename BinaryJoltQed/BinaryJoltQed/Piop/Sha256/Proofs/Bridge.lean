import BinaryJoltQed.Piop.Sha256.Defs.Word
import BinaryJoltQed.Piop.Sha256.Defs.Carry

/-!
# The gate-level bridge the composition still owes

The composition theorem of
`BinaryJoltQed/Piop/Sha256/Proofs/Composition.lean` takes its hypotheses as
word-level equations; the netlist checks them through affine forms over the
committed bits. Closing the last gap needs the evaluation bridges this module
declares: the value of a bit-wise XOR of words is the word-level XOR of their
values, and the value of a rotation of a word is the word-level rotation of
its value. Both are recorded in `owed-proofs.txt` and owed as proofs; the
carry-checked sums already cross the bridge through
`carryChain_twoAddend` and `carrySave_threeAddend`.

## Main statements

* `xor_bridge`: the bit-wise XOR's value is the word-level XOR.
* `rotr_bridge`: a rotation's value is the word-level rotation.
-/

namespace BinaryJoltQed.Piop.Sha256

/-- The XOR bridge: the value of the bit-wise XOR of two words is the
word-level XOR of their values — the netlist's linear forms read the committed
bits, and their word images follow this bridge. -/
theorem xor_bridge (x y : Fin 32 → Bool) :
    bitValue (fun i => (x i).xor (y i)) = xor32 (bitValue x) (bitValue y) := by
  sorry

/-- The rotation bridge: the value of the rotation of a word by `r` bits is
the word-level rotation of its value. -/
theorem rotr_bridge (r : Nat) (x : Fin 32 → Bool) :
    bitValue (fun i : Fin 32 => x ⟨(i.val + r) % 32, by omega⟩)
      = rotr32 r (bitValue x) := by
  sorry

end BinaryJoltQed.Piop.Sha256
