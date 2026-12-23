import BinaryJoltQed.Piop.Sha256.Defs.Word
import BinaryJoltQed.Piop.Sha256.Defs.Carry

/-!
# The rotation transport

The rotation bridge is the third of the three Fin transport lemmas: the value of the
rotation of a word by `r` bits, `r ≤ 32`, is the word-level rotation of its value.
The rotated word's bit `i` reads bit `(i + r) mod 32`, the netlist's cyclic form
permutation. The proof rides the test-bit characterization: the value splits into its
high and low halves around the boundary `32 - r`, the high half's bit `i` below the
boundary is the value's bit `i + r`, and the low half's bit `i` above it is the
value's bit `i + r - 32` through `split_bit`.

## Main statements

* `rotr_bridge`: a rotation's value is the word-level rotation.
-/

namespace BinaryJoltQed.Piop.Sha256

open Nat (testBit)

/-- A shifted product is even: the power of two in it clears the modulus. -/
private theorem pow_mul_even (k A : Nat) (hk : 1 ≤ k) : 2 ^ k * A % 2 = 0 := by
  obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  subst hk'
  have hp : 2 ^ (k' + 1) = 2 * 2 ^ k' := by
    rw [Nat.pow_succ, Nat.mul_comm]
  rw [hp, Nat.mul_assoc, Nat.mul_mod_right]

/-- The bit of a split sum below the shift: with `v = 2^r·A + B` and `d < r`, bit
`d` of `B` is bit `d` of `v`, the carry word never reaching the addend's range. -/
private theorem split_bit (v A B r d : Nat) (hd : d < r)
    (hdm : 2 ^ r * A + B = v) :
    B / 2 ^ d % 2 = v / 2 ^ d % 2 := by
  have hpowr : 2 ^ r = 2 ^ d * 2 ^ (r - d) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [← hdm, hpowr, Nat.mul_assoc]
  rw [Nat.add_comm (2 ^ d * (2 ^ (r - d) * A)) B]
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos d)]
  rw [Nat.add_mod, pow_mul_even (r - d) A (by omega), Nat.add_zero]
  rw [Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.succ_pos 1))]

/-- The rotation transport: the value of the rotation of a word by `r` bits,
`r ≤ 32`, is the word-level rotation of its value. The rotated word's bit `i` reads
bit `(i + r) mod 32`, the netlist's cyclic form permutation. -/
theorem rotr_bridge (r : Nat) (hr : r ≤ 32) (x : Fin 32 → Bool) :
    bitValue (fun i : Fin 32 => x ⟨(i.val + r) % 32, by omega⟩)
      = rotr32 r (bitValue x) := by
  -- The rotated word enters generically, so the checks below elaborate on a
  -- variable's bits rather than the full form permutation.
  have key : ∀ z : Fin 32 → Bool, (∀ j (hj : j < 32),
      z ⟨j, hj⟩ = x ⟨(j + r) % 32, Nat.mod_lt _ (Nat.succ_pos 31)⟩) →
      bitValue z = rotr32 r (bitValue x) := by
    intro z hz
    have hv : bitValue x < 2 ^ 32 := bitValue_lt x
    have h2r : 0 < 2 ^ r := Nat.two_pow_pos r
    have hm : 2 ^ 32 = 2 ^ r * 2 ^ (32 - r) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    have hA : bitValue x / 2 ^ r < 2 ^ (32 - r) := by
      rw [Nat.div_lt_iff_lt_mul h2r, Nat.mul_comm, ← hm]
      exact hv
    have hB : bitValue x % 2 ^ r < 2 ^ r := Nat.mod_lt _ h2r
    -- The rotation stays below the modulus.
    have hR : rotr32 r (bitValue x) < 2 ^ 32 := by
      unfold rotr32
      have hBr : bitValue x % 2 ^ r * 2 ^ (32 - r) ≤ (2 ^ r - 1) * 2 ^ (32 - r) :=
        Nat.mul_le_mul_right _ (by omega)
      have h1 : (2 ^ r - 1) * 2 ^ (32 - r) = 2 ^ 32 - 2 ^ (32 - r) := by
        rw [Nat.sub_mul, Nat.one_mul, ← hm]
      have hBr' : bitValue x % 2 ^ r * 2 ^ (32 - r) ≤ 2 ^ 32 - 2 ^ (32 - r) := by
        rw [← h1]
        exact hBr
      have hA' : bitValue x / 2 ^ r ≤ 2 ^ (32 - r) - 1 := by omega
      have hle : 2 ^ (32 - r) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    apply Nat.eq_of_testBit_eq
    intro i
    rw [bitValue_testBit, Nat.testBit_eq_decide_div_mod_eq]
    by_cases h : i < 32
    · rw [dite_eq_left h, hz i h]
      -- The RHS's bit `i` splits at the boundary `32 - r`.
      by_cases hip : i + r < 32
      · -- Below the boundary the high word's bit lands on `i`.
        have hfin : x ⟨(i + r) % 32, Nat.mod_lt _ (Nat.succ_pos 31)⟩
            = x ⟨i + r, hip⟩ :=
          congrArg x (Fin.ext (Nat.mod_eq_of_lt hip))
        rw [hfin]
        unfold rotr32 at *
        -- `(A + B·2^m) / 2^i = v / 2^(i+r) + B·2^(m-i)`, the tail even.
        have hpow : 2 ^ (32 - r) = 2 ^ i * 2 ^ (32 - r - i) := by
          rw [← Nat.pow_add]
          congr 1
          omega
        have hshape : bitValue x % 2 ^ r * 2 ^ (32 - r)
            = 2 ^ i * (bitValue x % 2 ^ r * 2 ^ (32 - r - i)) := by
          rw [hpow, Nat.mul_left_comm]
        have hdivpow : (bitValue x / 2 ^ r + bitValue x % 2 ^ r * 2 ^ (32 - r)) / 2 ^ i
            = bitValue x / 2 ^ (i + r) + bitValue x % 2 ^ r * 2 ^ (32 - r - i) := by
          rw [hshape, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
          rw [Nat.div_div_eq_div_mul, ← Nat.pow_add']
        have heven : (bitValue x % 2 ^ r * 2 ^ (32 - r - i)) % 2 = 0 := by
          rw [Nat.mul_comm (bitValue x % 2 ^ r) (2 ^ (32 - r - i))]
          exact pow_mul_even (32 - r - i) (bitValue x % 2 ^ r) (by omega)
        rw [hdivpow, Nat.add_mod, heven, Nat.add_zero,
          Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.succ_pos 1))]
        rw [← Nat.testBit_eq_decide_div_mod_eq, bitValue_testBit, dite_eq_left hip]
      · -- Above the boundary the low word's bit lands on `i`.
        have hmod : (i + r) % 32 = i + r - 32 := by
          have hback : i + r = 32 + (i + r - 32) := by omega
          have hlt : i + r - 32 < 32 := by omega
          rw [hback, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
          omega
        have hfin : x ⟨(i + r) % 32, Nat.mod_lt _ (Nat.succ_pos 31)⟩
            = x ⟨i + r - 32, by omega⟩ :=
          congrArg x (Fin.ext hmod)
        rw [hfin]
        unfold rotr32 at *
        -- `i` splits as `(32 - r) + d` with `d = i + r - 32`.
        have hd : i - (32 - r) = i + r - 32 := by omega
        have hpow : 2 ^ i = 2 ^ (32 - r) * 2 ^ (i - (32 - r)) := by
          rw [← Nat.pow_add]
          congr 1
          omega
        have hshape : bitValue x % 2 ^ r * 2 ^ (32 - r)
            = 2 ^ (32 - r) * (bitValue x % 2 ^ r) := Nat.mul_comm _ _
        have hdiv : (bitValue x / 2 ^ r + bitValue x % 2 ^ r * 2 ^ (32 - r)) / 2 ^ i
            = bitValue x % 2 ^ r / 2 ^ (i - (32 - r)) := by
          rw [hpow, hshape, ← Nat.div_div_eq_div_mul]
          rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos (32 - r))]
          rw [Nat.div_eq_of_lt hA, Nat.zero_add]
        have hbit := split_bit (bitValue x) (bitValue x / 2 ^ r) (bitValue x % 2 ^ r) r
          (i - (32 - r)) (by omega) (Nat.div_add_mod (bitValue x) (2 ^ r))
        rw [hdiv, hbit, hd]
        rw [← Nat.testBit_eq_decide_div_mod_eq, bitValue_testBit, dite_eq_left (by omega)]
    · -- Above the word both bits are false, the values below the modulus.
      rw [dite_eq_right h]
      have h2le : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      have hdiv : rotr32 r (bitValue x) / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
      rw [hdiv]
      rfl
  exact key (fun i : Fin 32 => x ⟨(i.val + r) % 32, by omega⟩) (fun _ _ => rfl)

end BinaryJoltQed.Piop.Sha256
