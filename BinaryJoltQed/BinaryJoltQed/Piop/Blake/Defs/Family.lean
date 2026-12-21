import Mathlib.Algebra.BigOperators.Fin

/-!
# The BLAKE family's parameters

`crates/binary-jolt-blake-family-gkr` proves the family — BLAKE2s, BLAKE3 and
BLAKE2b/BLAKE2F, the EIP-152 precompile at `0x09` — over one shared, parameterized
netlist. This module holds the family record the netlist builder and the Lean
composition read: the members share one G mixing function at word level and differ
in the record's fields.

| Member | Word | Rounds | Rotations | Use |
|---|---|---|---|---|
| BLAKE2s | 32 | 10 | 16, 12, 8, 7 | guest and recursion hash |
| BLAKE3 | 32 | 7 | 16, 12, 8, 7 | guest and recursion hash |
| BLAKE2b / BLAKE2F | 64 | variable (12 standard) | 32, 24, 16, 63 | EIP-152 precompile 0x09 |

## Main definitions

* `FamilyParams`: the record of the members' differences.
* `G_INDICES`: the G-index quadruples of one round's eight G calls.
-/

namespace BinaryJoltQed.Piop.Blake

/-- The differences between the family's members the netlist builder reads
(`crates/binary-jolt-blake-family-gkr/src/params.rs::FamilyParams`): the word
width, the round count, the four G rotations, the message schedule and the
feedforward mode. -/
structure FamilyParams where
  /-- Bits per word: thirty-two or sixty-four. -/
  wordBits : ℕ
  /-- Bits per word is positive. -/
  wordBits_pos : 0 < wordBits
  /-- Compression rounds: ten for BLAKE2s, seven for BLAKE3, one for a
  BLAKE2F round row. -/
  rounds : ℕ
  /-- The G function's four rotation amounts. -/
  rotations : ℕ × ℕ × ℕ × ℕ
  /-- The message schedule, one row of sixteen block-word indices per round. -/
  sigma : List (List ℕ)
  /-- Whether the feedforward XORs the chaining value into the output
  (`cv ⊕ v ⊕ v'`, BLAKE2s) or not (`v ⊕ v'`, BLAKE3's chaining value; the
  root output's second half `v' ⊕ cv` stays in the lincheck). -/
  chainingXor : Bool

/-- The G-index quadruples of one round's eight G calls, shared by every
member: four column calls then four diagonal calls
(`crates/binary-jolt-blake-family-gkr/src/params.rs::G_INDICES`). -/
def G_INDICES : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0, 4, 8, 12), (1, 5, 9, 13), (2, 6, 10, 14), (3, 7, 11, 15),
    (0, 5, 10, 15), (1, 6, 11, 12), (2, 7, 8, 13), (3, 4, 9, 14)]

end BinaryJoltQed.Piop.Blake
