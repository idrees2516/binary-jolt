/-!
# The fixed SHA-256 compression netlist: words, checks and the honest compression

This module defines the word-level model of the fixed SHA-256 compression netlist
(`crates/binary-jolt-sha256-gkr/src/sha256.rs`): thirty-two-bit words as bit
vectors, the bitwise rotations and shifts the round functions read, the
carry-save adders and the two-addend carry check the netlist's check gates
evaluate, and the record's register accessors.

The record commits `a_1..a_64`, `e_1..e_64` and the schedule words `W_16..W_63`
(176 words, 5,632 advice bits); the chaining value and block are read from the
boundary, and the outputs are checked against the feedforward. Every sum is checked
by carry relations instead of computed, and the checks below mirror the exact
structure of the netlist's gates: a `k`-addend sum reduces by carry-save adders
`u = x ⊕ y ⊕ z`, `v = z ⊕ (x ⊕ z)(y ⊕ z)` to the two-addend check
`s = x + y mod 2^32`, whose check gates read `c_i = s_i ⊕ x_i ⊕ y_i` with `c_0 = 0`
and `(s_i ⊕ y_i)(s_i ⊕ x_i) = c_i ⊕ c_{i+1}`, one AND per bit, the top one
dropped with the carry-out.

## Main definitions

* `Word`, `highValue`, `lowValue`, `value`: a thirty-two-bit word, least
  significant bit first, and its value as a natural number.
* `carryCheck`, `csa`, `shift`: the two-addend carry check, the carry-save adder
  and the doubled carry word.
* `roundChecks`, `scheduleCheck`, `feedforwardChecks`, `RowChecks`: the netlist's
  check gates as word-level predicates, in the exact shape the Rust builder wires.
* `addw`: the honest wrapping addition of words.
-/

namespace BinaryJoltQed.Piop.Sha256

/-! ## Words and their values -/

/-- One committed word: thirty-two bits, least significant first. -/
abbrev Word := Fin 32 → Bool

/-- Bit `i` of a word as a natural number, `0` or `1`; `0` past the word. -/
def b (w : Word) (i : Nat) : Nat := if h : i < 32 then (if w ⟨i, h⟩ then 1 else 0) else 0

/-- The value of the bits from `i` up, as the binary number they spell. -/
def highValue (w : Word) (i : Nat) : Nat :=
  if i < 32 then b w i + 2 * highValue w (i + 1) else 0
termination_by 32 - i
decreasing_by simp_wf; omega

/-- The value of a word: `sum_i 2^i * bit_i`, at most `2^32 - 1`. -/
def value (w : Word) : Nat := highValue w 0

/-- The value of a word's low `i` bits. -/
def lowValue (w : Word) : Nat → Nat
  | 0 => 0
  | i + 1 => lowValue w i + b w i * 2 ^ i

theorem lowValue_succ (w : Word) (i : Nat) :
    lowValue w (i + 1) = lowValue w i + b w i * 2 ^ i := rfl

theorem b_lt (w : Word) (i : Nat) : b w i < 2 := by
  unfold b
  by_cases h : i < 32 <;> simp [h] <;> split <;> simp

theorem highValue_top (w : Word) : highValue w 32 = 0 := by
  unfold highValue
  rw [if_neg (by omega : ¬32 < 32)]

theorem highValue_step (w : Word) (i : Nat) (h : i < 32) :
    highValue w i = b w i + 2 * highValue w (i + 1) := by
  conv => lhs; unfold highValue; rw [if_pos h]

/-- The high value is bounded by the remaining word, by induction on the length. -/
theorem highValue_lt (w : Word) : ∀ k i, i + k = 32 → highValue w i < 2 ^ k := by
  intro k
  induction k with
  | zero =>
      intro i hi
      rw [Nat.add_zero] at hi
      subst hi
      rw [highValue_top]
      decide
  | succ k ih =>
      intro i hsum
      have hi : i < 32 := by omega
      rw [highValue_step w i hi]
      have hnext : i + 1 + k = 32 := by omega
      specialize ih (i + 1) hnext
      have hb : b w i < 2 := b_lt w i
      have hp : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [Nat.pow_succ]
      omega

/-- The value splits into the high part and the low `i` bits. -/
theorem value_split (w : Word) : ∀ i, i ≤ 32 →
    value w = 2 ^ i * highValue w i + lowValue w i := by
  intro i
  induction i with
  | zero =>
      have hz : 2 ^ (0 : Nat) = 1 := Nat.pow_zero 2
      unfold value lowValue
      rw [hz]
      omega
  | succ i ih =>
      intro _
      have ih := ih (by omega)
      have hi : i < 32 := by omega
      rw [highValue_step w i hi] at ih
      rw [lowValue_succ]
      have hp : 2 ^ (i + 1) = 2 ^ i * 2 := by rw [Nat.pow_succ]
      rw [hp]
      rw [Nat.mul_comm (b w i) (2 ^ i)]
      have hdist : 2 ^ i * (b w i + 2 * highValue w (i + 1))
        = 2 ^ i * b w i + 2 ^ i * 2 * highValue w (i + 1) := by
        rw [Nat.mul_add, Nat.mul_assoc]
      rw [hdist] at ih
      omega

/-- The low `i` bits are bounded. -/
theorem lowValue_lt (w : Word) (i : Nat) : lowValue w i < 2 ^ i := by
  induction i with
  | zero => simp [lowValue]
  | succ i _ =>
      rw [lowValue_succ]
      have hb : b w i < 2 := b_lt w i
      have hp : 2 ^ (i + 1) = 2 ^ i * 2 := by rw [Nat.pow_succ]
      have hb0 : b w i ≠ 0 → b w i = 1 := by omega
      have hbcases : b w i * 2 ^ i ≤ 2 ^ i := by
        by_cases hz : b w i = 0
        · rw [hz, Nat.zero_mul]
          omega
        · rw [hb0 hz, Nat.one_mul]
          omega
      omega

/-- The value is below `2^32`. -/
theorem value_lt (w : Word) : value w < 2 ^ 32 := by
  have h := value_split w 32 (by omega)
  rw [highValue_top, Nat.mul_zero, Nat.zero_add] at h
  have hb := lowValue_lt w 32
  omega

/-- The high part halves at each step. -/
theorem high_half (w : Word) (k : Nat) (hk : k < 32) :
    highValue w (k + 1) = highValue w k / 2 := by
  have h := highValue_step w k hk
  have hb := b_lt w k
  omega

/-- Bit `k` is the parity of the high part. -/
theorem bit_par (w : Word) (k : Nat) (hk : k < 32) :
    b w k = highValue w k % 2 := by
  have h := highValue_step w k hk
  have hb := b_lt w k
  omega

/-- A true bit makes the natural bit one, and a one makes the bit true. -/
theorem b_true (w : Word) (i : Nat) (hi : i < 32) (h : w ⟨i, hi⟩ = true) :
    b w i = 1 := by
  unfold b
  simp [hi, h]

theorem b_false (w : Word) (i : Nat) (hi : i < 32) (h : w ⟨i, hi⟩ = false) :
    b w i = 0 := by
  unfold b
  simp [hi, h]

theorem true_of_b (w : Word) (i : Nat) (hi : i < 32) (h : b w i = 1) :
    w ⟨i, hi⟩ := by
  by_cases hw : w ⟨i, hi⟩
  · exact hw
  · simp [b, hi, hw] at h

theorem false_of_b (w : Word) (i : Nat) (hi : i < 32) (h : b w i = 0) :
    ¬w ⟨i, hi⟩ := by
  by_cases hw : w ⟨i, hi⟩
  · simp [b, hi, hw] at h
  · exact hw

/-- Two words of equal value are equal: the high parts halve to equal parities, so
every bit matches. -/
theorem value_inj (w v : Word) (h : value w = value v) : w = v := by
  funext i
  have hi : (i : Nat) < 32 := i.isLt
  have high_eq : ∀ k, k ≤ 32 → highValue w k = highValue v k := by
    intro k
    induction k with
    | zero => simpa [value] using h
    | succ k ih =>
        intro _
        have hk : k < 32 := by omega
        rw [high_half w k hk, high_half v k hk, ih (by omega)]
  have hw := bit_par w (i : Nat) hi
  have hv := bit_par v (i : Nat) hi
  have hbit : b w (i : Nat) = b v (i : Nat) := by
    rw [hw, hv, high_eq (i : Nat) (by omega)]
  show w ⟨(i : Nat), hi⟩ = v ⟨(i : Nat), hi⟩
  cases hw : w ⟨(i : Nat), hi⟩ with
  | true =>
      cases hv : v ⟨(i : Nat), hi⟩ with
      | true => rfl
      | false =>
          have h1 : b w (i : Nat) = 1 := b_true w (i : Nat) hi hw
          have h2 : b v (i : Nat) = 0 := b_false v (i : Nat) hi hv
          omega
  | false =>
      cases hv : v ⟨(i : Nat), hi⟩ with
      | false => rfl
      | true =>
          have h1 : b w (i : Nat) = 0 := b_false w (i : Nat) hi hw
          have h2 : b v (i : Nat) = 1 := b_true v (i : Nat) hi hv
          omega

/-! ## The bitwise round functions -/

/-- The XOR of two words. -/
def xorw (x y : Word) : Word := fun i => xor (x i) (y i)

/-- The XOR of three words. -/
def xor3w (x y z : Word) : Word := xorw (xorw x y) z

/-- `ROTR^n(x)`: result bit `i` is bit `(i + n) mod 32` of `x`. -/
def rotr (n : Nat) (x : Word) : Word := fun i => x ⟨(i.val + n) % 32, by omega⟩

/-- `SHR^n(x)`: result bit `i` is bit `i + n` of `x`, zero above. -/
def shr (n : Nat) (x : Word) : Word := fun i =>
  if h : i.val + n < 32 then x ⟨i.val + n, h⟩ else false

/-- `σ_0(x) = ROTR^7(x) ⊕ ROTR^18(x) ⊕ SHR^3(x)`. -/
def sigma0 (x : Word) : Word := xor3w (rotr 7 x) (rotr 18 x) (shr 3 x)

/-- `σ_1(x) = ROTR^17(x) ⊕ ROTR^19(x) ⊕ SHR^10(x)`. -/
def sigma1 (x : Word) : Word := xor3w (rotr 17 x) (rotr 19 x) (shr 10 x)

/-- `Σ_0(x) = ROTR^2(x) ⊕ ROTR^13(x) ⊕ ROTR^22(x)`. -/
def bigSigma0 (x : Word) : Word := xor3w (rotr 2 x) (rotr 13 x) (rotr 22 x)

/-- `Σ_1(x) = ROTR^6(x) ⊕ ROTR^11(x) ⊕ ROTR^25(x)`. -/
def bigSigma1 (x : Word) : Word := xor3w (rotr 6 x) (rotr 11 x) (rotr 25 x)

/-- `Ch(e, f, g) = e · (f ⊕ g) ⊕ g`, one AND per bit. -/
def ch (e f g : Word) : Word := fun i => xor (e i && xor (f i) (g i)) (g i)

/-- `Maj(a, b, c) = (a ⊕ c)(b ⊕ c) ⊕ c`, one AND per bit. -/
def maj (a b c : Word) : Word := fun i =>
  xor (xor (a i) (c i) && xor (b i) (c i)) (c i)

/-- The honest wrapping addition of two words, the bits of the value sum. -/
def addw (x y : Word) : Word := fun i =>
  (value x + value y) / 2 ^ (i : Nat) % 2 == 1

/-! ## The carry machinery the check gates evaluate -/

/-- One carry-save adder: `x + y + z = u + 2v` with `u = x ⊕ y ⊕ z` and
`v = z ⊕ (x ⊕ z)(y ⊕ z)`, one AND per bit. -/
def csa (x y z : Word) : Word × Word :=
  (xor3w x y z, fun i => xor (z i) (xor (x i) (z i) && xor (y i) (z i)))

/-- The doubled carry word `2v`: the carry word shifted one bit left, its top bit
dropped. -/
def shift (v : Word) : Word := fun i =>
  if h : 0 < (i : Nat) then v ⟨(i : Nat) - 1, by omega⟩ else false

/-- The two-addend carry check `s = x + y mod 2^32`: the linear carry vector
`c_i = s_i ⊕ x_i ⊕ y_i` with `c_0 = 0` and one AND relation per bit but the top,
whose product would constrain the dropped carry-out. -/
def carryCheck (s x y : Word) : Prop :=
  (xor (xor (s 0) (x 0)) (y 0) = false)
    ∧ ∀ i : Nat, (hi : i + 1 < 32) →
        (xor (s ⟨i, by omega⟩) (y ⟨i, by omega⟩))
          && (xor (s ⟨i, by omega⟩) (x ⟨i, by omega⟩))
        = xor (xor (xor (s ⟨i, by omega⟩) (x ⟨i, by omega⟩)) (y ⟨i, by omega⟩))
            (xor (xor (s ⟨i + 1, by omega⟩) (x ⟨i + 1, by omega⟩))
              (y ⟨i + 1, by omega⟩))

/-! ## The committed record and its register accessors -/

/-- One compression's committed record: the chaining value and block read from the
boundary, the advice words `a_1..a_64`, `e_1..e_64`, `W_16..W_63`, and the eight
output words. -/
structure Row where
  /-- The input chaining value `H_0..H_7`. -/
  cv : Fin 8 → Word
  /-- The message block `W_0..W_15`. -/
  block : Fin 16 → Word
  /-- The committed `a`-register sequence `a_1..a_64`. -/
  a : Fin 64 → Word
  /-- The committed `e`-register sequence `e_1..e_64`. -/
  e : Fin 64 → Word
  /-- The committed schedule words `W_16..W_63`. -/
  w : Fin 48 → Word
  /-- The output words `H'_0..H'_7`. -/
  out : Fin 8 → Word

/-- The `a`-register sequence as one run: the four chaining words the rounds read
as older values of the same sequence, oldest first, then the committed rounds.
Index `s + 3` is round entry `s`, `s` in `-3..=64`. -/
def aAt (row : Row) (j : Nat) : Word :=
  if h : j < 4 then row.cv ⟨3 - j, by omega⟩
  else row.a ⟨(j - 4) % 64, Nat.mod_lt _ (by omega)⟩

/-- The `e`-register sequence as one run, on the same indexing. -/
def eAt (row : Row) (j : Nat) : Word :=
  if h : j < 4 then row.cv ⟨7 - j, by omega⟩
  else row.e ⟨(j - 4) % 64, Nat.mod_lt _ (by omega)⟩

/-- The schedule word `W_k`, `k` in `0..=63`: the first sixteen are the block. -/
def wAt (row : Row) (k : Nat) : Word :=
  if h : k < 16 then row.block ⟨k, h⟩
  else row.w ⟨(k - 16) % 48, Nat.mod_lt _ (by omega)⟩

/-! ## The round constants -/

/-- The round constants `K_0..K_63`, FIPS 180-4, as a list. -/
def K_list : List Nat :=
  [0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1,
   0x923f82a4, 0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3,
   0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786,
   0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
   0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147,
   0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
   0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
   0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
   0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a,
   0x5b9cca4f, 0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208,
   0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- The round constant of round `s`, one-based, as a word. -/
def constK (s : Nat) : Word := fun i =>
  K_list.getD (s - 1) 0 / 2 ^ (i : Nat) % 2 == 1

/-! ## The netlist's check gates as word-level predicates -/

/-- The check gates of round `s`, one-based, `s` in `1..=64`: the `T` reduction
`h + Σ_1(e) + Ch(e, f, g) + K_{s-1} + W_{s-1}` folded by carry-save adders, and
the two final checks `e_s = a_{s-3} + T` and `a_s = T + Σ_0(a) + Maj(a, a', a'')`,
the registers entering round `s` read as older values of the same two sequences, as
`sha256.rs::round_gates` wires them. The register at round entry `t` is the
concatenated sequence at `t + 3`. -/
def roundChecks (row : Row) (s : Nat) : Prop :=
  1 ≤ s ∧ s ≤ 64 ∧
    let e_now := eAt row (s + 2)
    let e_prev := eAt row (s + 1)
    let e_prev2 := eAt row s
    let e_prev3 := eAt row (s - 1)
    let a_now := aAt row (s + 2)
    let a_prev := aAt row (s + 1)
    let a_prev2 := aAt row s
    let a_prev3 := aAt row (s - 1)
    let ch_gate := ch e_now e_prev e_prev2
    let maj_gate := maj a_now a_prev a_prev2
    let k_word := constK s
    let w_now := wAt row (s - 1)
    let (u1, v1) := csa e_prev3 (bigSigma1 e_now) w_now
    let (u2, v2) := csa ch_gate k_word u1
    let (u3, v3) := csa (shift v1) u2 (shift v2)
    let (u4, v4) := csa a_prev3 u3 (shift v3)
    let (u5, v5) := csa (bigSigma0 a_now) maj_gate u3
    let (u6, v6) := csa (shift v3) u5 (shift v5)
    carryCheck (eAt row (s + 3)) u4 (shift v4)
      ∧ carryCheck (aAt row (s + 3)) u6 (shift v6)

/-- The schedule check `W_k = σ_1(W_{k-2}) + W_{k-7} + σ_0(W_{k-15}) + W_{k-16}`
for `k` in `16..=63`, reduced by two carry-save adders, as
`sha256.rs::schedule_gates` wires it. -/
def scheduleCheck (row : Row) (k : Nat) : Prop :=
  16 ≤ k ∧ k ≤ 63 ∧
    let (u1, v1) := csa (sigma1 (wAt row (k - 2))) (wAt row (k - 7))
      (sigma0 (wAt row (k - 15)))
    let (u2, v2) := csa u1 (shift v1) (wAt row (k - 16))
    carryCheck (wAt row k) u2 (shift v2)

/-- The feedforward checks `H'_j = cv[j] + final register j`, the final registers
read as `a_64, a_63, a_62, a_61` and `e_64, e_63, e_62, e_61`, as
`sha256.rs::feedforward_gates` wires them. -/
def feedforwardChecks (row : Row) : Prop :=
  ∀ j : Fin 8, carryCheck (row.out j) (row.cv j)
    (if (j : Nat) < 4 then aAt row (67 - (j : Nat)) else eAt row (71 - (j : Nat)))

/-- Every check gate of the netlist accepts the row. -/
def RowChecks (row : Row) : Prop :=
  (∀ s : Nat, 1 ≤ s → s ≤ 64 → roundChecks row s)
    ∧ (∀ k : Nat, 16 ≤ k → k ≤ 63 → scheduleCheck row k)
    ∧ feedforwardChecks row

end BinaryJoltQed.Piop.Sha256
