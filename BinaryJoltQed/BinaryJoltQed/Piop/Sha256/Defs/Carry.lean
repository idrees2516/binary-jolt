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

end weightSum

end BinaryJoltQed.Piop.Sha256
