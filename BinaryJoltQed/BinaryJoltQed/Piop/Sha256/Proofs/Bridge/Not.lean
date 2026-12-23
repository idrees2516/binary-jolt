import BinaryJoltQed.Piop.Sha256.Defs.Word
import BinaryJoltQed.Piop.Sha256.Defs.Carry

/-!
# The complement transport

The complement bridge is the second of the three Fin transport lemmas: the value of
the bit-wise complement of a word is the word-level complement of its value. The
BLAKE initialization reads the final-block flag through this bridge: `not32 (IV 6)`
is the complement of the constant word, the netlist's XOR with the all-one word. The
proof transports through the complementary weights instead of test bits: the two
words' weights sum to the all-one word, which `weightSum.const_one` values at
`2 ^ 32 - 1`.

## Main statements

* `not_bridge`: the bit-wise complement's value is the word-level complement.
-/

namespace BinaryJoltQed.Piop.Sha256

open Nat (testBit)

/-- The complement transport: the value of the bit-wise complement of a word is the
word-level complement of its value. The BLAKE initialization reads the final-block
flag through this bridge: `not32 (IV 6)` is the complement of the constant word,
the netlist's XOR with the all-one word. -/
theorem not_bridge (x : Fin 32 → Bool) :
    bitValue (fun i => !(x i)) = not32 (bitValue x) := by
  -- The two words' weights complement each other below the top.
  have hcomp : ∀ i, i < 32 →
      bitWeight (fun i : Fin 32 => !(x i)) i + bitWeight x i = 1 := by
    intro i hi
    have e1 : bitWeight (fun i : Fin 32 => !(x i)) i = if !(x ⟨i, hi⟩) then 1 else 0 := by
      unfold bitWeight
      rw [dite_eq_left hi]
    have e2 : bitWeight x i = if x ⟨i, hi⟩ then 1 else 0 := by
      unfold bitWeight
      rw [dite_eq_left hi]
    rw [e1, e2]
    cases hx : x ⟨i, hi⟩ <;> rfl
  -- So the two values sum to the all-one word, `2 ^ 32 - 1`.
  have hdist : weightSum (fun i => bitWeight (fun i : Fin 32 => !(x i)) i + bitWeight x i) 32
      = weightSum (bitWeight (fun i : Fin 32 => !(x i))) 32
        + weightSum (bitWeight x) 32 :=
    weightSum.add_distrib _ _ _
  have hcongr : weightSum (fun i => bitWeight (fun i : Fin 32 => !(x i)) i + bitWeight x i) 32
      = weightSum (fun _ => 1) 32 :=
    weightSum.congr _ _ 32 (fun i hi => hcomp i hi)
  have hone : weightSum (fun _ => 1) 32 = 2 ^ 32 - 1 := weightSum.const_one 32
  have hvl : bitValue (fun i : Fin 32 => !(x i))
      = weightSum (bitWeight (fun i : Fin 32 => !(x i))) 32 := rfl
  have hvr : bitValue x = weightSum (bitWeight x) 32 := rfl
  have hsum : bitValue (fun i => !(x i)) + bitValue x = 2 ^ 32 - 1 := by
    rw [hvl, hvr, ← hdist, hcongr, hone]
  -- The value stays below the modulus, so the complement is the subtrahend.
  have hlt : bitValue x < 2 ^ 32 := bitValue_lt x
  have hM : M32 = 2 ^ 32 := M32_two_pow
  unfold not32
  omega

end BinaryJoltQed.Piop.Sha256
