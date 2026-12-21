import BinaryJoltQed.Piop.Sha256.Defs.Carry
import BinaryJoltQed.Piop.Sha256.Defs.Netlist

/-!
# The soundness of the checked sums

The README of `crates/binary-jolt-sha256-gkr` records the soundness argument; this
module carries its arithmetic core. The carry relations make each checked vector
the true carry vector by induction from `c_0 = 0`, so each committed word equals
its sum of addends; the carry-save adders compose the same way, `x + y + z =
u + 2v`.

The proof follows the README's own induction: the prefix lemma `key` shows, by
induction on the prefix length from `c_0 = 0` and the per-bit full adder
`adder_bit`, that the low `k` bits of `x + y` are the low `k` bits of `s` plus
the checked carry out of bit `k - 1` at weight `2 ^ k`; the top-bit parity
argument then turns the carry into the missing `2 ^ n`, and the sum is `s`.

The modules are core-only: the weighted sums are `weightSum` recursions, so no
`Finset` machinery is needed and everything below compiles without Mathlib.

## Main statements

* `carryChain_twoAddend`: the carry relations of a two-addend sum force the sum.
* `carrySave_threeAddend`: the carry-save relations force `x + y + z = u + 2v`.
* `partialSum_threeAddend`: the carry-hint split, two chained two-addend
  checks forcing the three-addend sum, the depth-1 netlists' bridge.
-/

namespace BinaryJoltQed.Piop.Sha256

/-- The full adder of one bit: with `c = s ⊕ x ⊕ y` and the netlist's carry
relation `(s ⊕ y)(s ⊕ x) = c ⊕ c'`, the addends' sum equals the sum bit plus the
doubled carry-out. -/
private theorem adder_bit : ∀ x y s c c' : Bool,
    c = ((s.xor x).xor y) → ((s.xor y) && (s.xor x)) = (c.xor c') →
    (if x then 1 else 0) + (if y then 1 else 0) + (if c then 1 else 0)
      = (if s then 1 else 0) + 2 * (if c' then 1 else 0) := by decide

/-- The carry-save adder of one bit: `u = x ⊕ y ⊕ z` and the netlist's relation
`v = z ⊕ (x ⊕ z)(y ⊕ z)` force the addends' sum. -/
private theorem save_bit : ∀ x y z u v : Bool,
    u = ((x.xor y).xor z) → v = (z.xor ((x.xor z) && (y.xor z))) →
    (if u then 1 else 0) + 2 * (if v then 1 else 0)
      = (if x then 1 else 0) + (if y then 1 else 0) + (if z then 1 else 0) := by
  decide

/-- The per-bit weight values of a word below its top. -/
private theorem wgt {n : Nat} (w : Fin n → Bool) (i : Nat) (hi : i < n) :
    bitWeight w i = (if w ⟨i, hi⟩ then 1 else 0) := by
  unfold bitWeight
  rw [dite_eq_left hi]

/-- The top-bit carry-out, scaled by the bit weight. -/
private theorem mul_t (a b c d e t : Nat) (h : a + b + c = d + 2 * e) :
    (a + b) * t + c * t = d * t + e * (2 * t) := by
  have hL2 : (a + b) * t = a * t + b * t := Nat.add_mul a b t
  have hL : (a + b + c) * t = a * t + b * t + c * t := by
    rw [Nat.add_mul, Nat.add_mul]
  have hR : (d + 2 * e) * t = d * t + (2 * e) * t := by
    rw [Nat.add_mul]
  have hE : (2 * e) * t = e * (2 * t) := by
    simp [Nat.mul_comm, Nat.mul_left_comm]
  have hM : (a + b + c) * t = (d + 2 * e) * t := by rw [h]
  omega

/-- The carry relations of a two-addend sum `s = x + y mod 2 ^ n` force the sum:
`c_0 = 0`, `c_i = s_i ⊕ x_i ⊕ y_i` and `(s_i ⊕ y_i)(s_i ⊕ x_i) = c_i ⊕ c_{i+1}`
for every bit below the top, one AND per bit, imply `s = x + y` in the word. The
induction goes from `c_0 = 0` up: each relation makes `c_{i+1}` the true carry-out
of bit `i`, so `c` is the true carry vector and `s` the true sum
(`crates/binary-jolt-sha256-gkr/src/sha256.rs`). -/
theorem carryChain_twoAddend {n : Nat} (hn : 0 < n) (x y s c : Fin n → Bool)
    (hc0 : c ⟨0, hn⟩ = false)
    (hsum : ∀ i : Fin n, c i = ((s i).xor (x i)).xor (y i))
    (hcarry : ∀ i : Nat, ∀ h : i + 1 < n,
      (((s ⟨i, by omega⟩).xor (y ⟨i, by omega⟩)) &&
        ((s ⟨i, by omega⟩).xor (x ⟨i, by omega⟩)))
        = ((c ⟨i, by omega⟩).xor (c ⟨i + 1, h⟩)))
    : bitValue s = (bitValue x + bitValue y) % 2 ^ n := by
  have hm : n - 1 < n := by omega
  have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with
    | zero => exact (Nat.lt_irrefl 0 hn).elim
    | succ m =>
        show 2 ^ (m + 1) = 2 * 2 ^ (m + 1 - 1)
        rw [Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_comm]

  -- The full-adder relation at every bit below the top, in weight form.
  have adder : ∀ i : Nat, i + 1 < n →
      bitWeight x i + bitWeight y i + bitWeight c i
        = bitWeight s i + 2 * bitWeight c (i + 1) := by
    intro i hi
    have hin : i < n := by omega
    have h1 := hsum ⟨i, hin⟩
    have h2 := hcarry i hi
    have hb := adder_bit (x ⟨i, hin⟩) (y ⟨i, hin⟩) (s ⟨i, hin⟩) (c ⟨i, hin⟩)
      (c ⟨i + 1, hi⟩) h1 h2
    rw [wgt x i hin, wgt y i hin, wgt s i hin, wgt c i hin, wgt c (i + 1) hi]
    exact hb

  -- The prefix identity: the checked carries are the true carries, so the low
  -- `k` bits of `x + y` are the low `k` bits of `s` plus the carry out of bit
  -- `k - 1` sitting at weight `2 ^ k`.
  have key : ∀ k : Nat, k < n →
      weightSum (fun i => bitWeight x i + bitWeight y i) k
        = weightSum (bitWeight s) k + bitWeight c k * 2 ^ k := by
    intro k
    induction k with
    | zero =>
      intro _
      have hc0' : bitWeight c 0 = 0 := by
        rw [wgt c 0 hn, hc0]
        decide
      show 0 = 0 + bitWeight c 0 * 2 ^ 0
      omega
    | succ k ih =>
      intro hk
      have hkm : k < n := by omega
      have ad := adder k hk
      have stepL : weightSum (fun i => bitWeight x i + bitWeight y i) (k + 1)
          = weightSum (fun i => bitWeight x i + bitWeight y i) k
            + (bitWeight x k + bitWeight y k) * 2 ^ k := rfl
      have stepR : weightSum (bitWeight s) (k + 1)
          = weightSum (bitWeight s) k + bitWeight s k * 2 ^ k := rfl
      have hp2 : 2 ^ (k + 1) = 2 * 2 ^ k := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [stepL, stepR, hp2]
      have admul : (bitWeight x k + bitWeight y k) * 2 ^ k + bitWeight c k * 2 ^ k
          = bitWeight s k * 2 ^ k + bitWeight c (k + 1) * (2 * 2 ^ k) :=
        mul_t (bitWeight x k) (bitWeight y k) (bitWeight c k) (bitWeight s k)
          (bitWeight c (k + 1)) (2 ^ k) ad
      have ih' := ih hkm
      omega

  -- The top bit's parity: the linear relation `c = s ⊕ x ⊕ y` alone fixes the
  -- carry out of the top bit, whatever value `t` it takes.
  have htop := hsum ⟨n - 1, hm⟩
  have parP : ∃ t : Nat,
      bitWeight x (n - 1) * 2 ^ (n - 1) + bitWeight y (n - 1) * 2 ^ (n - 1)
        + bitWeight c (n - 1) * 2 ^ (n - 1)
      = bitWeight s (n - 1) * 2 ^ (n - 1) + 2 ^ n * t := by
    refine ⟨(bitWeight x (n - 1) + bitWeight y (n - 1)
      + bitWeight c (n - 1)) / 2, ?_⟩
    rw [wgt x (n - 1) hm, wgt y (n - 1) hm, wgt c (n - 1) hm, wgt s (n - 1) hm]
    cases hx : x ⟨n - 1, hm⟩ <;> cases hy : y ⟨n - 1, hm⟩ <;>
      cases hcx : c ⟨n - 1, hm⟩ <;> cases hsx : s ⟨n - 1, hm⟩ <;>
      simp [hx, hy, hcx, hsx, h2n] at htop ⊢ <;> omega
  obtain ⟨t, parP⟩ := parP

  -- Split every word's value at the top bit.
  have splitW (w : Fin n → Bool) : weightSum (bitWeight w) n
      = weightSum (bitWeight w) (n - 1) + bitWeight w (n - 1) * 2 ^ (n - 1) := by
    have h := weightSum.eq_succ (bitWeight w) (n - 1)
    have hN : n - 1 + 1 = n := by omega
    rw [hN] at h
    exact h
  have hvx : bitValue x = weightSum (bitWeight x) n := rfl
  have hvy : bitValue y = weightSum (bitWeight y) n := rfl
  have hvs : bitValue s = weightSum (bitWeight s) n := rfl
  have splx := splitW x
  have sply := splitW y
  have spls := splitW s
  have keym := key (n - 1) hm
  have distrib : weightSum (fun i => bitWeight x i + bitWeight y i) (n - 1)
      = weightSum (bitWeight x) (n - 1) + weightSum (bitWeight y) (n - 1) :=
    weightSum.add_distrib (bitWeight x) (bitWeight y) (n - 1)
  have lowbound := weightSum.bound (bitWeight s) (weightSum.weights_le_one s) (n - 1)
  have topbound : bitWeight s (n - 1) * 2 ^ (n - 1) ≤ 2 ^ (n - 1) := by
    have hmul := Nat.mul_le_mul_right (2 ^ (n - 1)) (weightSum.weights_le_one s (n - 1))
    omega
  have hSn : bitValue s < 2 ^ n := by
    rw [hvs, spls]
    omega
  have asm : bitValue x + bitValue y = bitValue s + 2 ^ n * t := by omega
  rw [asm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hSn]

/-- The carry-save adder: `u = x ⊕ y ⊕ z` and `v = z ⊕ (x ⊕ z)(y ⊕ z)` force
`x + y + z = u + 2v` as natural numbers, the reduction a `k`-addend sum takes
(`k − 2` of these leave two addends for the two-addend check above). The `2v` is
the shifted carry word; the trimmed netlist drops its top bit's AND, which this
identity keeps on the right (`crates/binary-jolt-sha256-gkr/src/sha256.rs`). -/
theorem carrySave_threeAddend {n : Nat} (x y z u v : Fin n → Bool)
    (hu : ∀ i : Fin n, u i = ((x i).xor (y i)).xor (z i))
    (hv : ∀ i : Fin n, v i = (z i).xor ((x i).xor (z i) && (y i).xor (z i)))
    : bitValue u + 2 * bitValue v = bitValue x + bitValue y + bitValue z := by
  -- The per-bit identity below the word.
  have per : ∀ i : Nat, i < n →
      bitWeight u i + 2 * bitWeight v i
        = bitWeight x i + bitWeight y i + bitWeight z i := by
    intro i hi
    have h1 := hu ⟨i, hi⟩
    have h2 := hv ⟨i, hi⟩
    have hb := save_bit (x ⟨i, hi⟩) (y ⟨i, hi⟩) (z ⟨i, hi⟩) (u ⟨i, hi⟩)
      (v ⟨i, hi⟩) h1 h2
    rw [wgt u i hi, wgt v i hi, wgt x i hi, wgt y i hi, wgt z i hi]
    exact hb

  -- The values as weighted sums.
  have hu' : bitValue u = weightSum (bitWeight u) n := rfl
  have hv' : bitValue v = weightSum (bitWeight v) n := rfl
  have hx' : bitValue x = weightSum (bitWeight x) n := rfl
  have hy' : bitValue y = weightSum (bitWeight y) n := rfl
  have hz' : bitValue z = weightSum (bitWeight z) n := rfl

  -- The left side: `u + 2v` as one weighted sum.
  have lhs : weightSum (fun i => bitWeight u i + 2 * bitWeight v i) n
      = weightSum (bitWeight u) n + 2 * weightSum (bitWeight v) n := by
    have hA : weightSum (fun i => bitWeight u i + 2 * bitWeight v i) n
        = weightSum (bitWeight u) n
          + weightSum (fun i => 2 * bitWeight v i) n :=
      weightSum.add_distrib (bitWeight u) (fun i => 2 * bitWeight v i) n
    have hB : weightSum (fun i => 2 * bitWeight v i) n
        = 2 * weightSum (bitWeight v) n :=
      weightSum.const_mul 2 (bitWeight v) n
    rw [hA, hB]
  -- The right side: `x + y + z` as one weighted sum.
  have rhs : weightSum (fun i => bitWeight x i + bitWeight y i + bitWeight z i) n
      = weightSum (bitWeight x) n + weightSum (bitWeight y) n
        + weightSum (bitWeight z) n :=
    weightSum.add3_distrib (bitWeight x) (bitWeight y) (bitWeight z) n
  -- The two sums agree per bit, so they agree.
  have mid : weightSum (fun i => bitWeight u i + 2 * bitWeight v i) n
      = weightSum (fun i => bitWeight x i + bitWeight y i + bitWeight z i) n :=
    weightSum.congr _ _ n (fun i hi => per i hi)
  rw [hu', hv', hx', hy', hz', ← lhs, ← rhs, mid]

/-- The carry-hint split of a three-addend sum: the depth-1 netlists of the
carry-hint zerocheck (`specs/carry-hint-zerocheck.md`) commit a partial sum
`t` and check two chained two-addend sums `t = x + y` and `s = t + z` in the
word, in place of one carry-save adder and one two-addend check. This lemma is
that decomposition's bridge: the two chained checks force `s = x + y + z`,
exactly what [`carrySave_threeAddend`] plus [`carryChain_twoAddend`] force the
record-minimal netlists' checks to yield, so every composition soundness built
on those word equations — SHA-256's and BLAKE2s's alike — covers the carry-hint
netlists verbatim: their checks yield the same equations through this lemma. -/
theorem partialSum_threeAddend {n : Nat} (x y z t s : Fin n → Bool)
    (ht : bitValue t = (bitValue x + bitValue y) % 2 ^ n)
    (hs : bitValue s = (bitValue t + bitValue z) % 2 ^ n) :
    bitValue s = (bitValue x + bitValue y + bitValue z) % 2 ^ n := by
  rw [hs, ht]
  -- `(A % m + z) % m = (A + z) % m`: the arithmetic of the chained mod.
  have bridge : (bitValue x + bitValue y + bitValue z) % 2 ^ n
      = ((bitValue x + bitValue y) % 2 ^ n + bitValue z) % 2 ^ n := by
    have hdiv : 2 ^ n * ((bitValue x + bitValue y) / 2 ^ n)
        + (bitValue x + bitValue y) % 2 ^ n = bitValue x + bitValue y :=
      Nat.div_add_mod (bitValue x + bitValue y) (2 ^ n)
    have h2 : ((bitValue x + bitValue y) % 2 ^ n + bitValue z
        + 2 ^ n * ((bitValue x + bitValue y) / 2 ^ n)) % 2 ^ n
        = ((bitValue x + bitValue y) % 2 ^ n + bitValue z) % 2 ^ n :=
      Nat.add_mul_mod_self_left
        ((bitValue x + bitValue y) % 2 ^ n + bitValue z) (2 ^ n)
        ((bitValue x + bitValue y) / 2 ^ n)
    have hA : bitValue x + bitValue y + bitValue z
        = (bitValue x + bitValue y) % 2 ^ n + bitValue z
          + 2 ^ n * ((bitValue x + bitValue y) / 2 ^ n) := by omega
    rw [hA, h2]
  rw [bridge]

end BinaryJoltQed.Piop.Sha256
