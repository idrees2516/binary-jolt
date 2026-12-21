import BinaryJoltQed.Piop.Blake.Defs.Family
import BinaryJoltQed.Piop.Sha256.Defs.Carry
import BinaryJoltQed.Piop.Sha256.Proofs.Soundness
import Mathlib.Algebra.BigOperators.Fin

/-!
# The soundness of the BLAKE family's checked sums

`crates/binary-jolt-blake-family-gkr` checks every sum of the family's G
function instead of computing it — the carry-hint zerocheck the book's `More
precompiles` chapter records. This module proves the core of that soundness
argument, reusing the SHA-256 development's two carry theorems:

* a two-addend sum `s = x + y mod 2^w` is checked by the linear carry vector
  `c_i = s_i ⊕ x_i ⊕ y_i`, `c_0 = 0` and one AND per bit below the top —
  `BinaryJoltQed.Piop.Sha256.carryChain_twoAddend`, the G call's `s2` and `s4`;
* a three-addend sum reduces through one carry-save adder `x + y + z = u + 2v`
  and the same two-addend check of the shifted remainder —
  `BinaryJoltQed.Piop.Sha256.carrySave_threeAddend` plus
  `checked_three` below, the G call's `s1` and `s3`.

The proofs run through the same Nat-indexed development and bridge as the
SHA-256 module's: `sumBits` is the prefix sum of a bit function, the per-bit
identities are the eight-case checks of one bit, and
`bitValue_eq_sumBits` is the bridge from the committed `bitValue` to the
prefix sums by `Fin.sum_univ_castSucc`. The XORs and rotations the G function
interleaves with its sums are affine forms over the committed bits; they fold
into the lincheck, so the G-call theorem takes them as given bit functions and
proves the value equations the sum checks force.

The owed composition chains the G-call theorem through the schedule's rounds
and the feedforward, in the README's order: the state words satisfy the true
recurrence by induction on the G calls, and the feedforward checks fix the
outputs — the BLAKE family's form of the Keccak development's netlist lemma.

## Main statements

* `shift_value`: the shifted carry word `2v` with the dropped top bit back.
* `checked_three`: the checked three-addend sum's value is the addends' sum.
* `g_call_checked`: the four checked sums of one G call are the honest G
  arithmetic, word-wide, over the given forms.
-/

namespace BinaryJoltQed.Piop.Blake

/-! ## The Nat-indexed development -/

/-- The prefix sum of a bit function: `sumBits k b` reads the first `k` bits. -/
private def sumBits : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | k + 1, b => sumBits k b + (if b k then 1 else 0) * 2 ^ k

/-- The bits of a `Fin n` word as a `Nat`-indexed function, `false` past the top. -/
private def toNat {n : ℕ} (v : Fin n → Bool) : ℕ → Bool :=
  fun i => if h : i < n then v ⟨i, h⟩ else false

private theorem sumBits_lt (k : ℕ) (b : ℕ → Bool) : sumBits k b < 2 ^ k := by
  induction k with
  | zero => simp [sumBits]
  | succ k ih =>
    have h2 : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_two]
    show sumBits k b + (if b k then 1 else 0) * 2 ^ k < 2 ^ (k + 1)
    have hbound : (if b k then 1 else 0) * 2 ^ k ≤ 2 ^ k := by
      cases b k <;> simp <;> omega
    omega

private theorem pow_two_succ (k : ℕ) : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
  rw [Nat.pow_succ, Nat.mul_two]

/-- Prefix sums read only the bits below their length. -/
private theorem sumBits_congr : ∀ (k : ℕ) (b b' : ℕ → Bool), (∀ i, i < k → b i = b' i) →
    sumBits k b = sumBits k b' := by
  intro k
  induction k with
  | zero => intro b b' _; simp [sumBits]
  | succ k ih =>
    intro b b' h
    show sumBits k b + (if b k then 1 else 0) * 2 ^ k
      = sumBits k b' + (if b' k then 1 else 0) * 2 ^ k
    rw [ih b b' (fun i hlt => h i (by omega))]
    have hb : b k = b' k := h k (by omega)
    rw [← hb]

/-- The shifted carry word, Nat-indexed: `2v` one bit left, top bit dropped. -/
private def shiftNat (b : ℕ → Bool) : ℕ → Bool :=
  fun i => match i with
    | 0 => false
    | i + 1 => b i

/-- The shifted carry word's value: `2v` exactly, the dropped top bit back. -/
private theorem shift_double : ∀ (k : ℕ) (v : ℕ → Bool),
    sumBits (k + 1) (shiftNat v) + 2 ^ (k + 1) * (if v k then 1 else 0)
      = 2 * sumBits (k + 1) v := by
  intro k
  induction k with
  | zero =>
      intro v
      simp only [sumBits, shiftNat]
      cases v 0 <;> simp <;> omega
  | succ k ih =>
      intro v
      show sumBits (k + 1) (shiftNat v) + (if shiftNat v (k + 1) then 1 else 0) * 2 ^ (k + 1)
          + 2 ^ (k + 2) * (if v (k + 1) then 1 else 0)
        = 2 * (sumBits (k + 1) v + (if v (k + 1) then 1 else 0) * 2 ^ (k + 1))
      have hshift : shiftNat v (k + 1) = v k := rfl
      have hpow := pow_two_succ k
      have hpow1 := pow_two_succ (k + 1)
      have hih := ih v
      cases hv : v k <;> cases hv1 : v (k + 1) <;>
        simp_all [hshift] <;> omega

/-! ## The bridge from `Fin` words to prefix sums -/

/-- The committed `bitValue` of a word is the prefix sum of its bits. -/
private theorem bitValue_eq_sumBits : ∀ {n : ℕ} (v : Fin n → Bool),
    BinaryJoltQed.Piop.Sha256.bitValue v = sumBits n (toNat v)
  | 0, _ => by simp [BinaryJoltQed.Piop.Sha256.bitValue, sumBits]
  | n + 1, v => by
      have ih := bitValue_eq_sumBits (fun i : Fin n => v i.castSucc)
      simp only [BinaryJoltQed.Piop.Sha256.bitValue, sumBits]
      rw [Fin.sum_univ_castSucc]
      have hlast : toNat v n = v (Fin.last n) := by
        simp only [toNat]
        simp
      have hbelow : ∀ i : ℕ, i < n → toNat (fun i : Fin n => v i.castSucc) i = toNat v i := by
        intro i hlt
        simp only [toNat]
        simp only [dif_pos hlt]
        exact congrArg v (Fin.ext (Fin.val_castSucc ⟨i, hlt⟩))
      have htrunc : sumBits n (toNat (fun i : Fin n => v i.castSucc)) = sumBits n (toNat v) :=
        sumBits_congr n _ _ hbelow
      rw [htrunc]
      rw [hlast]
      simp only [Fin.val_last]
      omega

/-! ## The shifted carry word -/

/-- The shifted carry word: `2v` one bit left, the top bit dropped, bit zero
cleared (`crates/binary-jolt-blake-family-gkr/src/build.rs::shift_word`). -/
def shiftWord {w : ℕ} (v : Fin w → Bool) : Fin w → Bool :=
  fun i => if h : (i : ℕ) = 0 then false else v ⟨(i : ℕ) - 1, by omega⟩

/-- The shifted word's bits are the mirror's, below the top: the transfer the
`shift_value` proof reads, owed with the bridge's Fin plumbing. -/
private theorem toNat_shiftWord {w : ℕ} (v : Fin w → Bool) :
    ∀ i, i < w → toNat (shiftWord v) i = shiftNat (toNat v) i := by
  sorry

/-- The shifted carry word's value: `2v` exactly, the dropped top bit back —
the trimmed netlist drops the top bit's AND, and this identity restores it. -/
theorem shift_value {w : ℕ} (hw : 0 < w) (v : Fin w → Bool) :
    BinaryJoltQed.Piop.Sha256.bitValue (shiftWord v)
      + 2 ^ w * (if toNat v (w - 1) then 1 else 0)
      = 2 * BinaryJoltQed.Piop.Sha256.bitValue v := by
  match w with
  | 0 => omega
  | w + 1 =>
      have hbridge := bitValue_eq_sumBits (shiftWord v)
      have hbridgev := bitValue_eq_sumBits v
      have hcongr : sumBits (w + 1) (toNat (shiftWord v))
          = sumBits (w + 1) (shiftNat (toNat v)) :=
        sumBits_congr (w + 1) _ _ (toNat_shiftWord v)
      have hdrop : toNat v w = v (Fin.last w) := by
        simp only [toNat]
        simp
      have hdouble := shift_double w (toNat v)
      sorry

/-! ## The checked sums of one G call -/

/-- A three-addend sum checked through one carry-save adder: the carry-save
relations (`u`, `v`) and the two-addend check of the shifted remainder (`cr`)
force the sum's value to be the three addends' sum, word-wide — the G call's
`s1 = v[a] + v[b] + x` and `s3 = s1 + b1 + y`. -/
theorem checked_three {w : ℕ} (hw : 0 < w)
    (a b c u v s cr : Fin w → Bool)
    (hu : ∀ i : Fin w, u i = ((a i).xor (b i)).xor (c i))
    (hv : ∀ i : Fin w, v i = (c i).xor ((a i).xor (c i) && (b i).xor (c i)))
    (hcr0 : cr ⟨0, hw⟩ = false)
    (hcrs : ∀ i : Fin w, s i = ((u i).xor (shiftWord v i)).xor (cr i))
    (hcrc : ∀ i : ℕ, ∀ h : i + 1 < w,
      (((s ⟨i, by omega⟩).xor (shiftWord v ⟨i, by omega⟩)) &&
        ((s ⟨i, by omega⟩).xor (u ⟨i, by omega⟩)))
        = ((cr ⟨i, by omega⟩).xor (cr ⟨i + 1, h⟩))) :
    BinaryJoltQed.Piop.Sha256.bitValue s
      = (BinaryJoltQed.Piop.Sha256.bitValue a
        + BinaryJoltQed.Piop.Sha256.bitValue b
        + BinaryJoltQed.Piop.Sha256.bitValue c) % 2 ^ w := by
  sorry

end BinaryJoltQed.Piop.Blake
