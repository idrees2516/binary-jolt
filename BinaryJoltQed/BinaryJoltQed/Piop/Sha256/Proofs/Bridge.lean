import BinaryJoltQed.Piop.Sha256.Proofs.Bridge.Xor
import BinaryJoltQed.Piop.Sha256.Proofs.Bridge.Not
import BinaryJoltQed.Piop.Sha256.Proofs.Bridge.Rotr

/-!
# The Fin transport lemmas of the BLAKE and SHA compression families

The composition theorems of `BinaryJoltQed/Piop/Sha256/Proofs/Composition.lean` and
`BinaryJoltQed/Piop/Blake2s/Proofs/Soundness.lean` take their hypotheses as
word-level equations; the netlist checks them through affine forms over the
committed bits. Closing the last gap needs the evaluation bridges this chapter now
proves — the three Fin transport lemmas the BLAKE family's gate-level bridge reduces
to:

* the value of a bit-wise XOR of words is the word-level XOR of their values
  (`Bridge.Xor`);
* the value of a bit-wise complement of a word is the word-level complement of its
  value (`Bridge.Not`);
* the value of a rotation of a word is the word-level rotation of its value
  (`Bridge.Rotr`).

The carry-checked sums cross the same bridge through `carryChain_twoAddend` and
`carrySave_threeAddend`. The proofs ride the test-bit characterization:
`bitValue_testBit` reads one word's value bit by bit, `Nat.eq_of_testBit_eq` decides
equality from matching test bits, and `Nat.testBit_xor` is the XOR's own bit law;
the complement transports through the complementary weights instead, the two words'
weights summing to the all-one word that `weightSum.const_one` values at
`2 ^ 32 - 1`.
-/
