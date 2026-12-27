import BinaryJoltQed.Piop.Stages.TableEval

/-!
# The shift weight of `memory.image` and its carry automaton

`memory.image` reads the image words of a committed program at the RAM address point `a_ram`
through the shift weight `ShiftEq(a_ram, start, u)`: the multilinear extension in the offset `u`
of `j ↦ eq(a_ram, start + j)`, where a sum `start + j` that overflows the `a` address bits
counts zero (`shiftTable`). Rust evaluates it with a two-state carry automaton (`shift_eq`,
`crates/binary-jolt-verifier/src/public/image_init.rs:9-41`). It reads the address bits from low
to high. Its state is a weight for each carry. At bit `b` it adds the bit of `start`, the offset
bit and the incoming carry, weighs the sum bit against `a_b`, and moves the weight to the
outgoing carry. The value is the weight of carry `0` at the end, so overflowing sums drop out.

## Main definitions

* `shiftStep`, `shiftCarry`, `shiftAutomaton`: the automaton, as Rust writes it.
* `shiftTable`: the table `j ↦ eq(a_ram, start + j)` of the offsets, zero on overflow.

## Main statements

* `shiftCarry_eq_sum`: after `n` bits, the weight of carry `c` sums the offsets `o < 2^n` whose
  sum with `start` has carry `c`.
* `shiftAutomaton_eq_mleAt`: for `start < 2^a` and at most `a` offset coordinates, the automaton
  is the multilinear extension of `shiftTable` at `u`.

## Implementation notes

Rust rejects more offset coordinates than address coordinates and more than 64 address
coordinates before it runs (`image_init.rs:10-15`); the Lean automaton runs on any dimensions,
and the theorem asks for the bound it needs. Rust writes `1 - x` for the weight of a clear bit;
in characteristic two that is `1 + x`, the factor of `eq`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Finset
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (mleAt)
open BinaryJoltQed.Verifier.Transcript (F128)

variable {m : ℕ}

/-! ## The automaton -/

/-- **Bit `bit` of the start address**, Rust `((start >> bit) & 1) != 0` as a number.
`crates/binary-jolt-verifier/src/public/image_init.rs:18` -/
def startBit (start bit : ℕ) : ℕ :=
  start / 2 ^ bit % 2

/-- **The weight of an offset bit at bit `bit`**: `1 - u_b` for a clear bit and `u_b` for a set
one. Above the offset's `m` bits the offset bit is clear: weight `1` if clear, `0` if set.
`crates/binary-jolt-verifier/src/public/image_init.rs:21-24` (`choices`) -/
def offsetWeight (u : Fin m → F128) (bit : ℕ) (set : Bool) : F128 :=
  if h : bit < m then (if set then u ⟨bit, h⟩ else 1 - u ⟨bit, h⟩)
  else (if set then 0 else 1)

/-- **The weight of an address bit**: `1 - a_b` for a clear bit and `a_b` for a set one. The
address bit is the parity of the sum.
`crates/binary-jolt-verifier/src/public/image_init.rs:27-31` (`address_weight`) -/
def addressWeight (address : F128) (set : Bool) : F128 :=
  if set then address else 1 - address

/-- **One step of the carry automaton**, at address bit `bit` with address coordinate `address`.
For each incoming carry and offset bit, the sum is the start bit plus the offset bit plus the
carry. The step adds the product of the old weight of the incoming carry, the offset weight and
the address weight of the sum's low bit to the new weight of the sum's carry `destination`. A
sum is at most `3`, so its carry is `0` or `1`.
`crates/binary-jolt-verifier/src/public/image_init.rs:17-38` -/
def shiftStep (start : ℕ) (u : Fin m → F128) (bit : ℕ) (address : F128)
    (carry : Fin 2 → F128) : Fin 2 → F128 :=
  fun destination => ∑ incoming : Fin 2, ∑ offsetBit : Fin 2,
    if (startBit start bit + offsetBit.val + incoming.val) / 2 = destination.val then
      carry incoming * offsetWeight u bit (decide (offsetBit.val = 1)) *
        addressWeight address (decide ((startBit start bit + offsetBit.val + incoming.val) % 2 = 1))
    else 0

/-- **The carry weights after the first `n` address bits.** They start at weight `1` for carry
`0` and weight `0` for carry `1`. Each bit runs `shiftStep` with its address coordinate.
`crates/binary-jolt-verifier/src/public/image_init.rs:16-38` -/
def shiftCarry (start : ℕ) (u : Fin m → F128) :
    (n : ℕ) → (Fin n → F128) → Fin 2 → F128
  | 0, _ => ![1, 0]
  | n + 1, address => shiftStep start u n (address (Fin.last n))
      (shiftCarry start u n fun bit => address bit.castSucc)

/-- **Rust's shift weight** `ShiftEq(a_ram, start, u)`: the weight of carry `0` after all `a`
address bits of the address point `a_ram`, for the offset point `u` of `m` coordinates.
`crates/binary-jolt-verifier/src/public/image_init.rs:9-41` (`shift_eq`) -/
def shiftAutomaton {a : ℕ} (aRam : Fin a → F128) (start : ℕ) (u : Fin m → F128) : F128 :=
  shiftCarry start u a aRam 0

/-- **The shift table** `j ↦ eq(a_ram, start + j)` of the offsets `j < 2^m`, zero when
`start + j` overflows the `a` address bits. Its multilinear extension in `u` is the shift
weight (`shiftAutomaton_eq_mleAt`). -/
def shiftTable {a : ℕ} (aRam : Fin a → F128) (start : ℕ) (j : Fin (2 ^ m)) : F128 :=
  if h : start + j.val < 2 ^ a then eq aRam (bits (⟨start + j.val, h⟩ : Fin (2 ^ a))) else 0

/-! ## The weights of one path -/

/-- **The offset weight of offset `offset`** over its first `n` bits: the product of the weights
of its bits. For an offset below `2^m` it is `eq(u, offset)`. -/
def offsetProduct (u : Fin m → F128) (n offset : ℕ) : F128 :=
  ∏ bit ∈ range n, offsetWeight u bit (offset.testBit bit)

/-- **The address weight of the number `sum`**: the product of the weights of its first `n`
bits. For `sum` below `2^n` it is `eq(a, sum)`. -/
def addressProduct {n : ℕ} (address : Fin n → F128) (sum : ℕ) : F128 :=
  ∏ bit : Fin n, addressWeight (address bit) (sum.testBit bit.val)

/-! ## Paths through the automaton -/

/-- Splits a sum over the offsets below `2^(n+1)` by the top offset bit. -/
private theorem sum_range_two_pow_succ (n : ℕ) (f : ℕ → F128) :
    ∑ o ∈ range (2 ^ (n + 1)), f o =
      ∑ top : Fin 2, ∑ o ∈ range (2 ^ n), f (2 ^ n * top.val + o) := by
  rw [pow_succ, mul_two, Finset.sum_range_add, Fin.sum_univ_two]
  simp

/-- The low bits of `2^n k + r` are those of `r`. -/
private theorem testBit_low {n k r b : ℕ} (hr : r < 2 ^ n) (hb : b < n) :
    (2 ^ n * k + r).testBit b = r.testBit b := by
  rw [Nat.testBit_two_pow_mul_add _ hr, ite_eq_left hb]

/-- Bit `n` of `2^n k + r` is the parity of `k`. -/
private theorem testBit_top {n k r : ℕ} (hr : r < 2 ^ n) :
    (2 ^ n * k + r).testBit n = decide (k % 2 = 1) := by
  rw [Nat.testBit_two_pow_mul_add _ hr, ite_eq_right (lt_irrefl n), Nat.sub_self, Nat.testBit_zero]

/-- The carry out of bit `n` of `2^n k + r` is `k / 2`. -/
private theorem div_two_pow_succ {n k r : ℕ} (hr : r < 2 ^ n) :
    (2 ^ n * k + r) / 2 ^ (n + 1) = k / 2 := by
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, Nat.mul_add_div (Nat.two_pow_pos n),
    Nat.div_eq_of_lt hr, Nat.add_zero]

/-- The offset weight of `2^n t + o` over `n + 1` bits splits off the top bit `t`. -/
private theorem offsetProduct_succ (u : Fin m → F128) {n o : ℕ} (ho : o < 2 ^ n)
    (top : Fin 2) :
    offsetProduct u (n + 1) (2 ^ n * top.val + o) =
      offsetProduct u n o * offsetWeight u n (decide (top.val = 1)) := by
  unfold offsetProduct
  rw [Finset.prod_range_succ, testBit_top ho, Nat.mod_eq_of_lt top.isLt]
  congr 1
  exact Finset.prod_congr rfl fun b hb => by rw [testBit_low ho (Finset.mem_range.1 hb)]

/-- Adding a multiple of `2^n` keeps the address weight over `n` bits. -/
private theorem addressProduct_low {n : ℕ} (address : Fin n → F128) {k r : ℕ}
    (hr : r < 2 ^ n) : addressProduct address (2 ^ n * k + r) = addressProduct address r :=
  Finset.prod_congr rfl fun b _ => by rw [testBit_low hr b.isLt]

/-- The address weight over `n + 1` bits splits off the top bit. -/
private theorem addressProduct_succ {n : ℕ} (address : Fin (n + 1) → F128) {k r : ℕ}
    (hr : r < 2 ^ n) :
    addressProduct address (2 ^ n * k + r) =
      addressProduct (fun b : Fin n => address b.castSucc) r *
        addressWeight (address (Fin.last n)) (decide (k % 2 = 1)) := by
  unfold addressProduct
  rw [Fin.prod_univ_castSucc, Fin.val_last, testBit_top hr]
  congr 1
  exact Finset.prod_congr rfl fun b _ => by rw [Fin.val_castSucc, testBit_low hr b.isLt]

/-- One automaton step on the paths through offset `o` below `2^n` and top offset bit `top`. -/
private theorem pathStep (start : ℕ) (u : Fin m → F128) {n o : ℕ}
    (address : Fin (n + 1) → F128) (ho : o < 2 ^ n) (top destination : Fin 2) :
    ∑ incoming : Fin 2,
      (if (startBit start n + top.val + incoming.val) / 2 = destination.val then
        offsetProduct u n o * addressProduct (fun b : Fin n => address b.castSucc)
            (start % 2 ^ n + o) *
            (if (start % 2 ^ n + o) / 2 ^ n = incoming.val then 1 else 0) *
          offsetWeight u n (decide (top.val = 1)) *
          addressWeight (address (Fin.last n))
            (decide ((startBit start n + top.val + incoming.val) % 2 = 1))
      else 0) =
    offsetProduct u (n + 1) (2 ^ n * top.val + o) *
        addressProduct address (start % 2 ^ (n + 1) + (2 ^ n * top.val + o)) *
      if (start % 2 ^ (n + 1) + (2 ^ n * top.val + o)) / 2 ^ (n + 1) = destination.val then 1
      else 0 := by
  obtain ⟨q, r, hr, hlow⟩ : ∃ q r, r < 2 ^ n ∧ start % 2 ^ n + o = 2 ^ n * q + r :=
    ⟨_, _, Nat.mod_lt _ (Nat.two_pow_pos n), (Nat.div_add_mod _ _).symm⟩
  have hS := Nat.mod_lt start (Nat.two_pow_pos n)
  have hq : (start % 2 ^ n + o) / 2 ^ n = q := by
    rw [hlow, Nat.mul_add_div (Nat.two_pow_pos n), Nat.div_eq_of_lt hr, Nat.add_zero]
  have hq2 : q < 2 := by
    by_contra hc
    have : 2 ^ n * 2 ≤ 2 ^ n * q := Nat.mul_le_mul_left _ (by omega)
    omega
  have hsplit : start % 2 ^ (n + 1) + (2 ^ n * top.val + o) =
      2 ^ n * startBit start n + 2 ^ n * top.val + (start % 2 ^ n + o) := by
    rw [Nat.mod_pow_succ, startBit]
    ring
  have hsum : start % 2 ^ (n + 1) + (2 ^ n * top.val + o) =
      2 ^ n * (startBit start n + top.val + q) + r := by
    rw [hsplit, hlow]
    ring
  rw [hsum, offsetProduct_succ u ho, addressProduct_succ address hr, div_two_pow_succ hr, hq,
    hlow, addressProduct_low _ hr, Fin.sum_univ_two]
  interval_cases q <;> simp <;> split_ifs <;> ring

/-- Pulls a sum out of a guarded term. -/
private theorem ite_sum_zero {ι : Type} (p : Prop) [Decidable p] (t : Finset ι) (g : ι → F128) :
    (if p then ∑ i ∈ t, g i else 0) = ∑ i ∈ t, if p then g i else 0 := by
  split_ifs <;> simp

/-- **The carry weights as a sum over paths.** After `n` bits, the weight of carry
`destination` sums, over the offsets `o < 2^n`, the offset weight of `o` times the address
weight of `(start mod 2^n) + o`. Only the sums whose carry out of bit `n - 1` is `destination`
count. -/
theorem shiftCarry_eq_sum (start : ℕ) (u : Fin m → F128) (n : ℕ) (address : Fin n → F128)
    (destination : Fin 2) :
    shiftCarry start u n address destination =
      ∑ offset ∈ range (2 ^ n), offsetProduct u n offset *
        addressProduct address (start % 2 ^ n + offset) *
          if (start % 2 ^ n + offset) / 2 ^ n = destination.val then 1 else 0 := by
  induction n generalizing destination with
  | zero =>
    rw [pow_zero, Finset.sum_range_one]
    fin_cases destination <;> simp [shiftCarry, offsetProduct, addressProduct, Nat.mod_one]
  | succ n ih =>
    simp only [shiftCarry, shiftStep, ih, Finset.sum_mul, ite_sum_zero]
    rw [sum_range_two_pow_succ]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun top _ => ?_
    conv_lhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun o ho =>
      pathStep start u address (Finset.mem_range.1 ho) top destination

/-! ## Offsets inside the image -/

/-- Offsets below `2^m` have no set bit at or above `m`, so those bits weigh one. -/
private theorem offsetProduct_low (u : Fin m → F128) {n o : ℕ} (hmn : m ≤ n) (ho : o < 2 ^ m) :
    offsetProduct u n o = offsetProduct u m o := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  unfold offsetProduct
  have hrest : ∏ b ∈ range k, offsetWeight u (m + b) (o.testBit (m + b)) = 1 := by
    refine Finset.prod_eq_one fun b _ => ?_
    have hb : o.testBit (m + b) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le ho (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)))
    simp [offsetWeight, hb, show ¬ m + b < m by omega]
  rw [Finset.prod_range_add, hrest, mul_one]

/-- An offset with a set bit at or above `m` has weight zero. -/
private theorem offsetProduct_eq_zero (u : Fin m → F128) {n o : ℕ} (ho : o < 2 ^ n)
    (hlow : ¬ o < 2 ^ m) : offsetProduct u n o = 0 := by
  obtain ⟨b, hb, hset⟩ : ∃ b, m ≤ b ∧ o.testBit b = true := by
    by_contra hc
    push Not at hc
    exact hlow (Nat.lt_pow_two_of_testBit o fun i hi => Bool.eq_false_iff.2 (hc i hi))
  have hbn : b < n := by
    by_contra hc
    have hzero := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le ho (Nat.pow_le_pow_right Nat.zero_lt_two (by omega : n ≤ b)))
    rw [hzero] at hset
    exact absurd hset (by decide)
  exact Finset.prod_eq_zero (Finset.mem_range.2 hbn)
    (by simp [offsetWeight, hset, show ¬ b < m by omega])

/-- The weight `1 - x` of a clear bit is the factor `1 + x + 0` of `eq`, and the weight `x` of a
set bit is the factor `1 + x + 1`, in characteristic two. -/
private theorem bitWeight_eq (x : F128) (set : Bool) :
    (if set then x else 1 - x) = 1 + x + (if set then 1 else 0) := by
  cases set
  · show 1 - x = 1 + x + 0
    rw [add_zero, CharTwo.sub_eq_add]
  · show x = 1 + x + 1
    rw [add_comm 1 x, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- Over its `m` bits, the offset weight is `eq(u, j)`. -/
private theorem offsetProduct_eq_eq (u : Fin m → F128) (j : Fin (2 ^ m)) :
    offsetProduct u m j = eq u (bits j) := by
  rw [offsetProduct, ← Fin.prod_univ_eq_prod_range, eq]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [offsetWeight, dite_eq_left i.isLt, Fin.eta, bitWeight_eq, bits]

/-- For a number below `2^n`, the address weight is `eq(a, x)`. -/
private theorem addressProduct_eq_eq {n : ℕ} (address : Fin n → F128) (x : Fin (2 ^ n)) :
    addressProduct address x = eq address (bits x) := by
  rw [addressProduct, eq]
  exact Finset.prod_congr rfl fun i _ => bitWeight_eq _ _

/-- **The carry automaton is the multilinear extension of the shift table.** For a start below
`2^a` and an offset point `u` of at most `a` coordinates, Rust's automaton at the address point
`a_ram` and `u` is `∑_j eq(u, j) eq(a_ram, start + j)` over the offsets `j < 2^m` whose sum
`start + j` does not overflow. `crates/binary-jolt-verifier/src/public/image_init.rs:9-41` -/
theorem shiftAutomaton_eq_mleAt {a : ℕ} (aRam : Fin a → F128) (start : ℕ) (u : Fin m → F128)
    (hm : m ≤ a) (hstart : start < 2 ^ a) :
    shiftAutomaton aRam start u = mleAt u (shiftTable aRam start) := by
  have hpow : 2 ^ m ≤ 2 ^ a := Nat.pow_le_pow_right Nat.zero_lt_two hm
  rw [shiftAutomaton, shiftCarry_eq_sum, Nat.mod_eq_of_lt hstart,
    ← Finset.sum_subset (Finset.range_subset_range.2 hpow) ?vanish, Finset.sum_range, mleAt]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [offsetProduct_low u hm j.isLt, offsetProduct_eq_eq, mul_assoc]
    congr 1
    simp only [shiftTable, Fin.val_zero]
    split_ifs with hdiv h h
    · exact (mul_one _).trans (addressProduct_eq_eq aRam ⟨start + j.val, h⟩)
    · have hd := Nat.div_add_mod (start + j.val) (2 ^ a)
      have hr := Nat.mod_lt (start + j.val) (Nat.two_pow_pos a)
      rw [hdiv, mul_zero, zero_add] at hd
      omega
    · exact absurd (Nat.div_eq_of_lt h) hdiv
    · exact mul_zero _
  case vanish =>
    intro o ho hno
    rw [offsetProduct_eq_zero u (Finset.mem_range.1 ho) fun h => hno (Finset.mem_range.2 h)]
    simp

end BinaryJoltQed.Piop.Stages
