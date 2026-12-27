import BinaryJoltQed.Spec.Full.Epoch1.Planner.BadPrimeSearch

/-!
# Rust's defect test, branch by branch

Rust's `below_defect` decides whether `(e · 2^s)^k < 2^D`. It computes the power `e^k` in
`u128`. When that power overflows, it first compares the room `D - k s` with two bounds on the
bit width of `e^k`. Only when neither bound decides does it compute the power exactly.

`belowDefect` keeps only the comparison that every branch makes. This module writes out Rust's
branches one by one and proves that they give the same answer.

## Main definitions

* `belowDefectBranches`: Rust's `below_defect`, with the `u128` overflow test and its two bounds.

## Main results

* `belowDefectBranches_eq`: the branches agree with `belowDefect` at every input.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open _root_.BinaryJoltQed.Full (bitWidth)

/-- **Rust's `below_defect`, branch by branch.** The test takes the room `D - k s` and fails
when the subtraction underflows. If `e^k` fits in `u128`, it compares the bit width of `e^k` with
the room. Otherwise let `w` be the bit width of `e`. The test fails when the room is below
`(w-1)k + 1`. It passes when `e` is a power of two or the room is at least `w k`. In the last
case it compares the exact bit width.

Read `belowDefectBranches D s e k`. `D` is the defect bound, `s` the low shift, `e` the
interval's eighths and `k` the exponent. Rust's arguments are `u32`, `u8`, `u8` and `u32`. At
those widths no `u64` product or sum overflows, so natural-number arithmetic matches Rust. The
test `e = 2^⌊log₂ e⌋` is false at `e = 0`, as Rust's `is_power_of_two` is.

`crates/binary-jolt-verifier/src/bitz/plan/prime.rs::below_defect` -/
def belowDefectBranches (defectBits lowShift eighths k : ℕ) : Bool :=
  if defectBits < k * lowShift then false
  else
    let room := defectBits - k * lowShift
    if eighths ^ k < 2 ^ 128 then decide (bitWidth (eighths ^ k) ≤ room)
    else
      let width := bitWidth eighths
      if room < (width - 1) * k + 1 then false
      else if eighths = 2 ^ Nat.log2 eighths ∨ width * k ≤ room then true
      else decide (bitWidth (eighths ^ k) ≤ room)

/-- **In the overflow branch the base is at least two and the exponent is positive.** A base of
zero or one, or a zero exponent, gives a power of at most one. -/
theorem overflow_base_exponent {eighths k : ℕ} (h : ¬eighths ^ k < 2 ^ 128) :
    2 ≤ eighths ∧ k ≠ 0 := by
  constructor
  · by_contra hlt
    interval_cases eighths
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp at h
      · simp [Nat.zero_pow hk] at h
    · simp at h
  · rintro rfl
    simp at h

/-- **The bit width of `e` is `⌊log₂ e⌋ + 1` for nonzero `e`.** -/
theorem bitWidth_of_ne_zero {n : ℕ} (hn : n ≠ 0) : bitWidth n = Nat.log2 n + 1 := by
  simp [bitWidth, hn]

/-- **The lower bound on the bit width of `e^k`.** The power is at least `2^((w-1)k)`, with `w`
the bit width of `e`. So a room of at most `(w-1)k` fails the test. -/
theorem bitWidth_pow_gt {eighths k room : ℕ} (he : eighths ≠ 0)
    (hroom : room ≤ (bitWidth eighths - 1) * k) :
    ¬bitWidth (eighths ^ k) ≤ room := by
  rw [BinaryJoltQed.Spec.Full.Epoch1.bitWidth_le_iff, not_lt, bitWidth_of_ne_zero he,
    Nat.add_sub_cancel] at *
  calc 2 ^ room ≤ 2 ^ (Nat.log2 eighths * k) := Nat.pow_le_pow_right (by norm_num) hroom
    _ = (2 ^ Nat.log2 eighths) ^ k := pow_mul _ _ _
    _ ≤ eighths ^ k := Nat.pow_le_pow_left (Nat.log2_self_le he) k

/-- **The upper bound on the bit width of `e^k`.** The power is below `2^(w k)` when `k` is
positive. So a room of at least `w k` passes the test. -/
theorem bitWidth_pow_le {eighths k room : ℕ} (he : eighths ≠ 0) (hk : k ≠ 0)
    (hroom : bitWidth eighths * k ≤ room) :
    bitWidth (eighths ^ k) ≤ room := by
  rw [BinaryJoltQed.Spec.Full.Epoch1.bitWidth_le_iff]
  rw [bitWidth_of_ne_zero he] at hroom
  calc eighths ^ k < (2 ^ (Nat.log2 eighths + 1)) ^ k :=
        Nat.pow_lt_pow_left Nat.lt_log2_self hk
    _ = 2 ^ ((Nat.log2 eighths + 1) * k) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ room := Nat.pow_le_pow_right (by norm_num) hroom

/-- **A power of two passes once the room reaches the lower bound.** For `e = 2^(w-1)` the bit
width of `e^k` is exactly `(w-1)k + 1`. -/
theorem bitWidth_pow_two_pow {eighths k room : ℕ} (hpow : eighths = 2 ^ Nat.log2 eighths)
    (hroom : (bitWidth eighths - 1) * k + 1 ≤ room) :
    bitWidth (eighths ^ k) ≤ room := by
  have he : eighths ≠ 0 := by rw [hpow]; exact (Nat.pow_pos (by norm_num)).ne'
  rw [BinaryJoltQed.Spec.Full.Epoch1.bitWidth_le_iff]
  rw [bitWidth_of_ne_zero he, Nat.add_sub_cancel] at hroom
  rw [hpow, ← pow_mul]
  exact Nat.pow_lt_pow_right (by norm_num) (by omega)

/-- **Rust's branches agree with `belowDefect`.** Each overflow bound decides only where the
exact comparison gives the same answer. So the two tests are equal at every input. -/
theorem belowDefectBranches_eq (defectBits lowShift eighths k : ℕ) :
    belowDefectBranches defectBits lowShift eighths k = belowDefect defectBits lowShift eighths k := by
  unfold belowDefectBranches belowDefect
  by_cases hsub : defectBits < k * lowShift
  · simp only [hsub, ↓reduceIte]
  simp only [hsub, ↓reduceIte]
  by_cases hfit : eighths ^ k < 2 ^ 128
  · simp only [hfit, ↓reduceIte]
  simp only [hfit, ↓reduceIte]
  obtain ⟨he2, hk⟩ := overflow_base_exponent hfit
  have he : eighths ≠ 0 := by omega
  by_cases hlow : defectBits - k * lowShift < (bitWidth eighths - 1) * k + 1
  · simp only [hlow, ↓reduceIte]
    exact (decide_eq_false
      (bitWidth_pow_gt (room := defectBits - k * lowShift) he (by omega))).symm
  simp only [hlow, ↓reduceIte]
  by_cases hshort :
      eighths = 2 ^ Nat.log2 eighths ∨ bitWidth eighths * k ≤ defectBits - k * lowShift
  · simp only [hshort, ↓reduceIte]
    refine (decide_eq_true ?_).symm
    rcases hshort with hpow | hwide
    · exact bitWidth_pow_two_pow hpow (by omega)
    · exact bitWidth_pow_le he hk hwide
  · simp only [hshort, ↓reduceIte]

end BinaryJoltQed.Spec.Full.Epoch1
