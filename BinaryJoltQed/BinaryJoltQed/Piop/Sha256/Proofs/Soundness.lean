import BinaryJoltQed.Piop.Sha256.Defs.Carry
import BinaryJoltQed.Piop.Sha256.Defs.Netlist
import Mathlib.Algebra.BigOperators.Fin

/-!
# The soundness of the checked sums

The README of `crates/binary-jolt-sha256-gkr` records the soundness argument; this
module carries its Lean form. The carry relations make each checked vector the true
carry vector by induction from `c_0 = 0`, so each committed word equals its sum of
addends; the carry-save adders compose the same way, `x + y + z = u + 2v`.

The proofs run through a Nat-indexed development and one bridge. `sumBits` is the
prefix sum of a bit function, the mirror of `bitValue` over `Fin`; the per-bit
identities `csa_bit` and `carry_bit` are the eight-case checks of one bit; the
prefix invariant `carry_prefix` is the induction that makes the checked vector the
true carry vector; and `bitValue_eq_sumBits` is the bridge from the committed
`bitValue` to the prefix sums, by `Fin.sum_univ_castSucc`.

The owed composition, in the README's order, composes these statements with the
netlist model of `BinaryJoltQed/Piop/Sha256/Defs/Netlist.lean`: the schedule words
satisfy the expansion, so `W` is the true schedule; the round words then satisfy
the true recurrence, so `a_1..a_64` and `e_1..e_64` are the honest registers by
induction on rounds; and the feedforward checks fix the outputs. The full lemma —
an assignment passing every check equals the honest compression, in the form of the
Keccak development's — follows.

## Main statements

* `carryChain_twoAddend`: the carry relations of a two-addend sum force the sum.
* `carrySave_threeAddend`: the carry-save relations force `x + y + z = u + 2v`.
-/

namespace BinaryJoltQed.Piop.Sha256

/-! ## The Nat-indexed development -/

/-- The prefix sum of a bit function: `sumBits k b` reads the first `k` bits. -/
private def sumBits : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | k + 1, b => sumBits k b + (if b k then 1 else 0) * 2 ^ k

private theorem sumBits_bound (k : ℕ) (b : ℕ → Bool) : sumBits k b < 2 ^ k := by
  induction k with
  | zero => simp [sumBits, sumBits]
  | succ k ih =>
    have h2 : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by
      rw [Nat.pow_succ, Nat.mul_two]
    show sumBits k b + (if b k then 1 else 0) * 2 ^ k < 2 ^ (k + 1)
    have hbound : (if b k then 1 else 0) * 2 ^ k ≤ 2 ^ k := by
      cases b k <;> simp <;> omega
    omega

private theorem pow_two_succ (k : ℕ) : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
  rw [Nat.pow_succ, Nat.mul_two]

/-- The mod split the final step uses: a word carrier vanishes under the
modulus, and the sum bits sit below it. -/
private theorem mod_split (S X Y k co : ℕ) (h : X + Y = S + 2 ^ k * co) (hlt : S < 2 ^ k) :
    S = (X + Y) % 2 ^ k := by
  rw [h]
  rw [Nat.add_mul_mod_self_left]
  exact (Nat.mod_eq_of_lt hlt).symm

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

/-! ## The per-bit identities -/

/-- The three-addend carry-save identity per bit: `u + 2 * v = x + y + z`. -/
private theorem csa_bit (x y z u v : Bool)
    (hu : u = (x.xor y).xor z)
    (hv : v = z.xor ((x.xor z) && (y.xor z))) :
    (if u then 1 else 0) + 2 * (if v then 1 else 0)
      = (if x then 1 else 0) + (if y then 1 else 0) + (if z then 1 else 0) := by
  cases x <;> cases y <;> cases z <;> simp_all [hu, hv]

/-- The two-addend per-bit identity from the checked relations: the carry
relations force `x + y + c = s + 2 * c'`. -/
private theorem carry_bit (x y s c c' : Bool)
    (hs : s = (x.xor y).xor c)
    (hc : ((s.xor y) && (s.xor x)) = (c.xor c')) :
    (if x then 1 else 0) + (if y then 1 else 0) + (if c then 1 else 0)
      = (if s then 1 else 0) + 2 * (if c' then 1 else 0) := by
  cases x <;> cases y <;> cases c <;> cases c' <;> simp_all [hs, hc]

/-! ## The prefix invariant of the carry chain -/

/-- The checked prefix identity: for every prefix length `k` below `n`, the sum
of the addends and the initial carry equals the sum bits plus the running carry
times `2 ^ k`. -/
private theorem carry_prefix (x y s c : ℕ → Bool) (n : ℕ)
    (hs : ∀ i, i < n → s i = ((x i).xor (y i)).xor (c i))
    (hc : ∀ i, i + 1 < n → ((s i).xor (y i) && (s i).xor (x i)) = (c i).xor (c (i + 1))) :
    ∀ k, k < n →
      sumBits k x + sumBits k y + (if c 0 then 1 else 0)
        = sumBits k s + 2 ^ k * (if c k then 1 else 0) := by
  intro k
  induction k with
  | zero => simp [sumBits, sumBits]
  | succ k ih =>
    intro hk
    have hpow := pow_two_succ k
    have hsk := hs k (by omega)
    have hck := hc k (by omega)
    show sumBits k x + (if x k then 1 else 0) * 2 ^ k + (sumBits k y
        + (if y k then 1 else 0) * 2 ^ k) + (if c 0 then 1 else 0)
      = sumBits k s + (if s k then 1 else 0) * 2 ^ k
      + 2 ^ (k + 1) * (if c (k + 1) then 1 else 0)
    cases hx : x k <;> cases hy : y k <;> cases hckc : c k <;> cases hck1 : c (k + 1) <;>
      simp_all [hsk, hck] <;> omega

/-- The Nat-indexed mirror of `carryChain_twoAddend`. -/
private theorem carryChain_sumBits (n : ℕ) (x y s c : ℕ → Bool)
    (hc0 : c 0 = false)
    (hsum : ∀ i, i < n → s i = ((x i).xor (y i)).xor (c i))
    (hcarry : ∀ i, i + 1 < n → ((s i).xor (y i) && (s i).xor (x i)) = (c i).xor (c (i + 1))) :
    sumBits n s = (sumBits n x + sumBits n y) % 2 ^ n := by
  match n with
  | 0 =>
      have h0 : sumBits 0 x + sumBits 0 y = 0 := by simp [sumBits, sumBits]
      have h1 : 2 ^ 0 = 1 := Nat.pow_zero 0
      simp [sumBits, sumBits, h0, h1]
  | n + 1 =>
      have hp := carry_prefix x y s c (n + 1) hsum hcarry n (by omega)
      have hb1 := sumBits_bound n s
      have hsn := hsum n (by omega)
      show sumBits n s + (if s n then 1 else 0) * 2 ^ n
        = (sumBits n x + (if x n then 1 else 0) * 2 ^ n
          + (sumBits n y + (if y n then 1 else 0) * 2 ^ n)) % 2 ^ (n + 1)
      cases hx : x n <;> cases hy : y n <;> cases hcn : c n <;>
        simp_all [hsn]
      all_goals
        have hpow := pow_two_succ n
        first
        | exact (Nat.mod_eq_of_lt (by omega)).symm
        | exact mod_split _ _ _ _ 0 (by omega) (by omega)
        | exact mod_split _ _ _ _ 1 (by omega) (by omega)

/-- The Nat-indexed mirror of `carrySave_threeAddend`. -/
private theorem carrySave_sumBits (n : ℕ) (x y z u v : ℕ → Bool)
    (hu : ∀ i, i < n → u i = ((x i).xor (y i)).xor (z i))
    (hv : ∀ i, i < n → v i = (z i).xor ((x i).xor (z i) && (y i).xor (z i))) :
    sumBits n u + 2 * sumBits n v = sumBits n x + sumBits n y + sumBits n z := by
  induction n with
  | zero => simp [sumBits, sumBits]
  | succ n ih =>
    have hun := hu n (by omega)
    have hvn := hv n (by omega)
    have hper := csa_bit (x n) (y n) (z n) (u n) (v n) hun hvn
    have ih' := ih (fun i h => hu i (by omega)) (fun i h => hv i (by omega))
    show sumBits n u + (if u n then 1 else 0) * 2 ^ n
        + 2 * (sumBits n v + (if v n then 1 else 0) * 2 ^ n)
      = sumBits n x + (if x n then 1 else 0) * 2 ^ n
        + (sumBits n y + (if y n then 1 else 0) * 2 ^ n)
        + (sumBits n z + (if z n then 1 else 0) * 2 ^ n)
    cases hx : x n <;> cases hy : y n <;> cases hz : z n <;>
      simp_all [hun, hvn, ih'] <;> omega

/-! ## The bridge from `Fin` words to prefix sums -/

/-- The bits of a `Fin n` word as a `Nat`-indexed function, `false` past the top. -/
private def toNat {n : ℕ} (v : Fin n → Bool) : ℕ → Bool :=
  fun i => if h : i < n then v ⟨i, h⟩ else false

/-- The committed `bitValue` of a word is the prefix sum of its bits. -/
private theorem bitValue_eq_sumBits : ∀ {n : ℕ} (v : Fin n → Bool),
    bitValue v = sumBits n (toNat v)
  | 0, _ => by simp [bitValue, sumBits]
  | n + 1, v => by
      have ih := bitValue_eq_sumBits (fun i : Fin n => v i.castSucc)
      simp only [bitValue, sumBits]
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

/-! ## The checked sums are the honest sums -/

/-- The carry relations of a two-addend sum `s = x + y mod 2 ^ n` force the sum:
`c_0 = 0`, `c_i = s_i ⊕ x_i ⊕ y_i` and `(s_i ⊕ y_i)(s_i ⊕ x_i) = c_i ⊕ c_{i+1}`
for every bit below the top, one AND per bit, imply `s = x + y` in the word. The
induction goes from `c_0 = 0` up: each relation makes `c_{i+1}` the true carry-out
of bit `i`, so `c` is the true carry vector and `s` the true sum
(`crates/binary-jolt-sha256-gkr/src/sha256.rs`). -/
theorem carryChain_twoAddend {n : ℕ} (hn : 0 < n) (x y s c : Fin n → Bool)
    (hc0 : c ⟨0, hn⟩ = false)
    (hsum : ∀ i : Fin n, c i = ((s i).xor (x i)).xor (y i))
    (hcarry : ∀ i : ℕ, ∀ h : i + 1 < n,
      (((s ⟨i, by omega⟩).xor (y ⟨i, by omega⟩)) &&
        ((s ⟨i, by omega⟩).xor (x ⟨i, by omega⟩)))
        = ((c ⟨i, by omega⟩).xor (c ⟨i + 1, h⟩)))
    : bitValue s = (bitValue x + bitValue y) % 2 ^ n := by
  -- The bit function of each word below the top.
  have h0 : toNat c 0 = false := by
    simp only [toNat, dif_pos hn]
    exact hc0
  -- The sum relation, in the induction's direction `s = x ⊕ y ⊕ c`.
  have hsum' : ∀ i : ℕ, i < n → toNat s i = ((toNat x i).xor (toNat y i)).xor (toNat c i) := by
    intro i hi
    simp only [toNat, dif_pos hi]
    have hci := hsum ⟨i, hi⟩
    cases s ⟨i, hi⟩ <;> cases x ⟨i, hi⟩ <;> cases y ⟨i, hi⟩ <;> simp_all [hci]
  -- The carry relation, pointwise.
  have hcarry' : ∀ i : ℕ, i + 1 < n →
      ((toNat s i).xor (toNat y i) && (toNat s i).xor (toNat x i))
        = (toNat c i).xor (toNat c (i + 1)) := by
    intro i hi
    have hi1 : i < n := by omega
    have hthis := hcarry i hi
    simp only [toNat, dif_pos hi1, dif_pos hi]
    exact hthis
  -- The mirror theorem over the Nat-indexed bits, and the bridge home.
  have hchain := carryChain_sumBits n (toNat x) (toNat y) (toNat s) (toNat c) h0 hsum' hcarry'
  rw [bitValue_eq_sumBits s, bitValue_eq_sumBits x, bitValue_eq_sumBits y]
  exact hchain

/-- The carry-save adder: `u = x ⊕ y ⊕ z` and `v = z ⊕ (x ⊕ z)(y ⊕ z)` force
`x + y + z = u + 2v` as natural numbers, the reduction a `k`-addend sum takes
(`k − 2` of these leave two addends for the two-addend check above). The `2v` is
the shifted carry word; the trimmed netlist drops its top bit's AND, which this
identity keeps on the right (`crates/binary-jolt-sha256-gkr/src/sha256.rs`). -/
theorem carrySave_threeAddend {n : ℕ} (x y z u v : Fin n → Bool)
    (hu : ∀ i : Fin n, u i = ((x i).xor (y i)).xor (z i))
    (hv : ∀ i : Fin n, v i = (z i).xor ((x i).xor (z i) && (y i).xor (z i)))
    : bitValue u + 2 * bitValue v = bitValue x + bitValue y + bitValue z := by
  have hu' : ∀ i : ℕ, i < n → toNat u i = ((toNat x i).xor (toNat y i)).xor (toNat z i) := by
    intro i hi
    simp only [toNat, dif_pos hi]
    exact hu ⟨i, hi⟩
  have hv' : ∀ i : ℕ, i < n →
      toNat v i = (toNat z i).xor ((toNat x i).xor (toNat z i) && (toNat y i).xor (toNat z i)) := by
    intro i hi
    simp only [toNat, dif_pos hi]
    exact hv ⟨i, hi⟩
  have hcsa := carrySave_sumBits n (toNat x) (toNat y) (toNat z) (toNat u) (toNat v) hu' hv'
  rw [bitValue_eq_sumBits u, bitValue_eq_sumBits v, bitValue_eq_sumBits x,
    bitValue_eq_sumBits y, bitValue_eq_sumBits z]
  exact hcsa

end BinaryJoltQed.Piop.Sha256
