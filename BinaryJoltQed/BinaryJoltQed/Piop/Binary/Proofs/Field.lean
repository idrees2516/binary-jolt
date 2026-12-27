import BinaryJoltQed.Piop.Binary.Defs.Typed

/-!
# Field facts for typed words

A 64-bit word sits in $\mathbb{F}_{2^{128}}$ as the polynomial $\sum_b w_b X^b$. This file
proves the facts about that embedding that the typed dictionary of `Proofs/Typed.lean` uses.

* A Boolean word column packs to the field reading of the word (`wordValue_bitColumn`).
* Multiplying a word by $X^s$ shifts it left by $s$, for $s \le 64$ (`rawField_mul_word`,
  `sum_shifted_bitColumn`).
* The `CLMULR` mask keeps bits 0 to 62 (`bitColumn_mask`).

They are proved here, since this development may not edit the extension modules.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Verifier.Transcript
open Integer.Bridge (rawField)
open Constraints.Run (shiftedWord)
open BF128Ghash Polynomial

/-- The bit vector $2^s$ is the unit shifted left by $s$. -/
theorem ofNat_two_pow (s : ℕ) : BitVec.ofNat 128 (2 ^ s) = (1 : BitVec 128) <<< s := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.shiftLeft_eq]

/-- A word at shift $s$ in the record roles is $X^s$ times the word. -/
theorem shiftedWord_eq (w : Rv64i.Word) (s : ℕ) :
    shiftedWord w s = rawField (2 ^ s) * ofBitVec (w.setWidth 128) := by
  rw [shiftedWord, rawField, Nat.one_shiftLeft]
  rfl

/-- The polynomial of the bit vector $2^n$ is $X^n$ for $n < 128$. -/
theorem toPoly_two_pow {n : ℕ} (h : n < 128) :
    toPoly (BitVec.ofNat 128 (2 ^ n)) = (X : (ZMod 2)[X]) ^ n := by
  rw [ofNat_two_pow]
  exact toPoly_one_shiftLeft n h

/-- The quotient map sums term by term. -/
theorem toQuot_sum (s : Finset ℕ) (f : ℕ → F128) :
    toQuot (∑ i ∈ s, f i) = ∑ i ∈ s, toQuot (f i) :=
  map_sum (AddMonoidHom.mk' toQuot toQuot_add) f s

/-- The polynomial of a zero-extended word is the sum of $X^b$ over its set bits. -/
theorem toPoly_word (w : Rv64i.Word) :
    toPoly (w.setWidth 128) =
      ∑ bit ∈ Finset.range 64, if w.getLsbD bit then (X : (ZMod 2)[X]) ^ bit else 0 := by
  rw [show w.setWidth 128 = BinaryField.zeroExtendTo (w := 128) w from rfl,
    BinaryField.toPoly_zeroExtendTo w (by omega), toPoly,
    ← Fin.sum_univ_eq_sum_range (fun bit => if w.getLsbD bit then (X : (ZMod 2)[X]) ^ bit else 0)]
  rfl

/-- **A Boolean word column packs to the word**: $\sum_b X^b w_b$ is the field reading of the
word, zero-extended to 128 bits. -/
theorem wordValue_bitColumn (w : Rv64i.Word) :
    wordValue (bitColumn w) = ofBitVec (w.setWidth 128) := by
  apply eq_of_toQuot_eq
  rw [wordValue, toQuot_sum]
  simp only [toQuot, toBitVec_ofBitVec, toPoly_word, map_sum]
  refine Finset.sum_congr rfl fun bit hb => ?_
  have hBit : bit < 128 := by have := Finset.mem_range.mp hb; omega
  rw [← toQuot, toQuot_mul, bitColumn]
  split_ifs
  · rw [toQuot_one, _root_.mul_one, toQuot, rawField, toBitVec_ofBitVec, toPoly_two_pow hBit]
  · rw [toQuot_zero, MulZeroClass.mul_zero, map_zero]

/-- A word times $X^s$ is the word shifted left by $s$, for $s \le 64$. -/
theorem rawField_mul_word (w : Rv64i.Word) {s : ℕ} (hs : s ≤ 64) :
    rawField (2 ^ s) * ofBitVec (w.setWidth 128) = ofBitVec (w.setWidth 128 <<< s) := by
  have hA : (w.setWidth 128).toNat < 2 ^ 64 := by
    rw [BitVec.toNat_setWidth]
    exact lt_of_le_of_lt (Nat.mod_le _ _) w.isLt
  apply eq_of_toQuot_eq
  rw [toQuot_mul]
  simp only [toQuot, toBitVec_ofBitVec, rawField, toPoly_two_pow (by omega : s < 128),
    toPoly_shiftLeft_no_overflow _ hA (by omega : 64 + s ≤ 128)]
  rw [_root_.mul_comm, map_mul]

/-- $X^{a+b} = X^a X^b$ when $a + b < 128$. -/
theorem rawField_two_pow_add {a b : ℕ} (h : a + b < 128) :
    rawField (2 ^ (a + b)) = rawField (2 ^ a) * rawField (2 ^ b) := by
  apply eq_of_toQuot_eq
  rw [toQuot_mul]
  simp only [toQuot, rawField, toBitVec_ofBitVec]
  rw [toPoly_two_pow h, toPoly_two_pow (by omega : a < 128), toPoly_two_pow (by omega : b < 128),
    pow_add, map_mul]

/-- A word placed at bits $s$ to $s + 63$ packs to $X^s$ times the word, for $s \le 64$. -/
theorem sum_shifted_bitColumn (w : Rv64i.Word) {s : ℕ} (hs : s ≤ 64) :
    ∑ bit ∈ Finset.range 64, rawField (2 ^ (s + bit)) * bitColumn w bit =
      ofBitVec (w.setWidth 128 <<< s) := by
  rw [← rawField_mul_word w hs, ← wordValue_bitColumn, wordValue, Finset.mul_sum]
  refine Finset.sum_congr rfl fun bit hb => ?_
  have := Finset.mem_range.mp hb
  rw [rawField_two_pow_add (by omega), mul_assoc]

/-- The `CLMULR` mask keeps bits 0 to 62 of a word. -/
theorem bitColumn_mask (h : Rv64i.Word) (bit : ℕ) :
    bitColumn (h &&& (BitVec.allOnes 64 >>> 1)) bit = if bit < 63 then bitColumn h bit else 0 := by
  have hMask : (BitVec.allOnes 64 >>> 1).getLsbD bit = decide (bit < 63) := by
    rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes, decide_eq_decide]
    constructor <;> intro <;> omega
  unfold bitColumn
  rw [BitVec.getLsbD_and, hMask]
  by_cases hb : bit < 63 <;> simp [hb]

end BinaryJoltQed.Piop.Binary
