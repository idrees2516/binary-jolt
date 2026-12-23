/-!
# The carry relations of the checked sums

The SHA-256 netlist checks every modular sum instead of computing it
(`crates/binary-jolt-sha256-gkr/src/sha256.rs`): a two-addend sum `s = x + y mod
2^32` is checked by the linear carry vector `c_i = s_i ⊕ x_i ⊕ y_i` with `c_0 = 0`
and the per-bit relation `(s_i ⊕ y_i)(s_i ⊕ x_i) = c_i ⊕ c_{i+1}`, one AND per
bit, and a `k`-addend sum reduces to two with `k − 2` carry-save adders
`x + y + z = u + 2v`. This module holds the bit-vector machinery those relations
share; the soundness statements themselves live in
`BinaryJoltQed/Piop/Sha256/Proofs/Soundness.lean`.

The module is core-only: the weighted bit sum is a plain recursion on the bit
index (`weightSum`), so no `Finset` machinery is needed and the file compiles
without Mathlib.

## Main definitions

* `bitValue`: the natural number a little-endian bit vector over `n` bits
  represents.
* `weightSum`: the weighted sum `∑ i < k, w i * 2 ^ i` that `bitValue` unfolds
  to, and that the proofs below split and recombine.
-/

namespace BinaryJoltQed.Piop.Sha256

open Nat (testBit)

/-- The weighted sum `∑ i < k, w i * 2 ^ i`, by recursion on the bound. -/
def weightSum (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => weightSum w k + w k * 2 ^ k

/-- The natural number a little-endian bit vector over `n` bits represents: bit
`i` weighs `2 ^ i`. -/
def bitValue {n : Nat} (v : Fin n → Bool) : Nat :=
  weightSum (fun i => if h : i < n then if v ⟨i, h⟩ then 1 else 0 else 0) n

/-- The weights of one word's bits, zero above the word. -/
def bitWeight {n : Nat} (v : Fin n → Bool) (i : Nat) : Nat :=
  if h : i < n then if v ⟨i, h⟩ then 1 else 0 else 0

namespace weightSum

/-- The defining equations. -/
theorem eq_zero (w : Nat → Nat) : weightSum w 0 = 0 := rfl

theorem eq_succ (w : Nat → Nat) (k : Nat) :
    weightSum w (k + 1) = weightSum w k + w k * 2 ^ k := rfl

/-- One word's value is the weighted sum of its bits' weights. -/
theorem bitValue_eq {n : Nat} (v : Fin n → Bool) :
    bitValue v = weightSum (bitWeight v) n := rfl

/-- The weights of a bounded bit function stay at most one. -/
theorem weights_le_one {n : Nat} (v : Fin n → Bool) (i : Nat) :
    bitWeight v i ≤ 1 := by
  unfold bitWeight
  by_cases h : i < n
  · by_cases b : v ⟨i, h⟩ <;> simp [h, b]
  · simp [h]

/-- The sum of a pointwise sum is the sum of the sums. -/
theorem add_distrib (u w : Nat → Nat) (k : Nat) :
    weightSum (fun i => u i + w i) k = weightSum u k + weightSum w k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have step : weightSum (fun i => u i + w i) (k + 1)
        = weightSum (fun i => u i + w i) k + (u k + w k) * 2 ^ k := rfl
    have stepu : weightSum u (k + 1) = weightSum u k + u k * 2 ^ k := rfl
    have stepw : weightSum w (k + 1) = weightSum w k + w k * 2 ^ k := rfl
    rw [step, ih, stepu, stepw]
    have h : (u k + w k) * 2 ^ k = u k * 2 ^ k + w k * 2 ^ k := by
      rw [Nat.add_mul]
    omega

/-- Pointwise-equal weights give equal sums. -/
theorem congr (u w : Nat → Nat) (k : Nat) (h : ∀ i : Nat, i < k → u i = w i) :
    weightSum u k = weightSum w k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have stepu : weightSum u (k + 1) = weightSum u k + u k * 2 ^ k := rfl
    have stepw : weightSum w (k + 1) = weightSum w k + w k * 2 ^ k := rfl
    rw [stepu, stepw, ih (fun i hi => h i (by omega)), h k (by omega)]

/-- The sum of a pointwise three-way sum. -/
theorem add3_distrib (u w t : Nat → Nat) (k : Nat) :
    weightSum (fun i => u i + w i + t i) k
      = weightSum u k + weightSum w k + weightSum t k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have step : weightSum (fun i => u i + w i + t i) (k + 1)
        = weightSum (fun i => u i + w i + t i) k + (u k + w k + t k) * 2 ^ k := rfl
    have stepu : weightSum u (k + 1) = weightSum u k + u k * 2 ^ k := rfl
    have stepw : weightSum w (k + 1) = weightSum w k + w k * 2 ^ k := rfl
    have stept : weightSum t (k + 1) = weightSum t k + t k * 2 ^ k := rfl
    rw [step, ih, stepu, stepw, stept]
    have h : (u k + w k + t k) * 2 ^ k
        = u k * 2 ^ k + w k * 2 ^ k + t k * 2 ^ k := by
      rw [Nat.add_mul, Nat.add_mul]
    omega

/-- A sum of weights below one stays below the power of two. -/
theorem bound (w : Nat → Nat) (hw : ∀ i, w i ≤ 1) (k : Nat) :
    weightSum w k < 2 ^ k := by
  induction k with
  | zero =>
    show 0 < 1
    decide
  | succ k ih =>
    have step : weightSum w (k + 1) = weightSum w k + w k * 2 ^ k := rfl
    have wk : w k ≤ 1 := hw k
    have wdk : w k * 2 ^ k ≤ 2 ^ k := by
      have hmul := Nat.mul_le_mul_right (2 ^ k) wk
      omega
    have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
      rw [Nat.pow_succ]
      omega
    omega

/-- A constant multiple distributes over the sum. -/
theorem const_mul (c : Nat) (w : Nat → Nat) (k : Nat) :
    weightSum (fun i => c * w i) k = c * weightSum w k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have step : weightSum (fun i => c * w i) (k + 1)
        = weightSum (fun i => c * w i) k + (c * w k) * 2 ^ k := rfl
    have stepw : weightSum w (k + 1) = weightSum w k + w k * 2 ^ k := rfl
    rw [step, ih, stepw, Nat.mul_assoc, Nat.mul_add]

/-- The constant-one sum is the power of two less one. -/
theorem const_one (k : Nat) : weightSum (fun _ => 1) k = 2 ^ k - 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have step : weightSum (fun _ => 1) (k + 1) = weightSum (fun _ => 1) k + 2 ^ k := by
      have h := weightSum.eq_succ (fun _ => 1) k
      simpa using h
    have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
      rw [Nat.pow_succ, Nat.mul_two]
    rw [step, ih, h2]
    omega

end weightSum

/-- An even-shifted product: a factor times a power of two above one is even. -/
private theorem pow_mul_even_left (k A : Nat) (hk : 1 ≤ k) : A * 2 ^ k % 2 = 0 := by
  obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  subst hk'
  have hp : 2 ^ (k' + 1) = 2 * 2 ^ k' := by
    rw [Nat.pow_succ, Nat.mul_comm]
  rw [hp, Nat.mul_left_comm, Nat.mul_mod_right]

/-- The bits of a weighted sum of weights below one: bit `i` of the value is weight
`i` below the top, and zero above. -/
theorem weightSum_bits (w : Nat → Nat) (hw : ∀ i, w i ≤ 1) :
    ∀ k i, i < k → weightSum w k / 2 ^ i % 2 = w i % 2 := by
  intro k
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    have step : weightSum w (k + 1) = weightSum w k + w k * 2 ^ k := rfl
    by_cases hik : i = k
    · rw [hik]
      -- The top weight's own bit: the sum below the top divides to zero.
      have hbound : weightSum w k < 2 ^ k := weightSum.bound w hw k
      have hdiv : weightSum w k / 2 ^ k = 0 := Nat.div_eq_of_lt hbound
      have hshape : weightSum w k + w k * 2 ^ k
          = weightSum w k + 2 ^ k * w k := by
        rw [Nat.mul_comm]
      rw [step, hshape, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), hdiv, Nat.zero_add]
    · have hik' : i < k := by omega
      -- The tail weight is even below the top, so the inner bits alone decide.
      have hshape : w k * 2 ^ k = 2 ^ i * (w k * 2 ^ (k - i)) := by
        have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by
          rw [← Nat.pow_add]
          congr 1
          omega
        rw [hpow, Nat.mul_left_comm]
      have hcomm : weightSum w k + w k * 2 ^ k
          = weightSum w k + 2 ^ i * (w k * 2 ^ (k - i)) := by rw [hshape]
      rw [step, hcomm, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
      rw [Nat.add_mod, pow_mul_even_left (k - i) (w k) (by omega), Nat.add_zero]
      rw [Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.succ_pos 1))]
      exact ih i hik'

/-- The test bits of one word's value: bit `i` of `bitValue v` is `v i` below the
top and false above it. -/
theorem bitValue_testBit {n : Nat} (v : Fin n → Bool) (i : Nat) :
    testBit (bitValue v) i = (if h : i < n then v ⟨i, h⟩ else false) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : i < n
  · have hb := weightSum_bits (bitWeight v) (fun j => weightSum.weights_le_one v j) n i h
    have hval : bitValue v = weightSum (bitWeight v) n := rfl
    rw [hval, hb, dite_eq_left h]
    simp only [bitWeight, dite_eq_left h]
    cases v ⟨i, h⟩ <;> rfl
  · have hbound : bitValue v < 2 ^ n := by
      have h1 := weightSum.bitValue_eq v
      have h2 := weightSum.bound (bitWeight v) (weightSum.weights_le_one v) n
      rw [← h1] at h2
      exact h2
    have h2 : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    have hdiv : bitValue v / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
    rw [hdiv]
    simp [h]

/-- The value of a word's bits stays below the power of two: the bound the
transport lemmas use to place a word's test bits. -/
theorem bitValue_lt {n : Nat} (v : Fin n → Bool) : bitValue v < 2 ^ n := by
  have h1 := weightSum.bitValue_eq v
  have h2 := weightSum.bound (bitWeight v) (weightSum.weights_le_one v) n
  rw [← h1] at h2
  exact h2

end BinaryJoltQed.Piop.Sha256
