import Mathlib.NumberTheory.Padics.PadicVal.Basic
import BinaryJoltQed.Piop.Memory.Advice.Defs.Admitted

/-!
# The closed forms of the advice weights

The verifier's terminal check needs the extension of the full-word mask at the Sum-check point
$u$: $\sum_{j<q} \mathrm{eq}(u, j)\,\mathrm{eq}(a, s + j)$, with $q$ full words from the start
word $s$. The model writes it as `mleAt u (fullMask config aRam)`, a sum over all $2^w$ words.
Rust computes it in closed form with $O(w)$ field operations (`full_weight`).

This module transcribes Rust's closed form as `fullWeight` and proves that it equals the modelled
sum on admitted regions. Rust's function returns an error on some inputs, so `fullWeight` returns
an `Option`. The equality holds under the checks of `AdviceRegion::new`, two dimension checks of
`validate_points`, and the bound $s < 2^{\mathrm{logKRam}}$. Rust checks all of them: the last one
inside `full_weight` itself (`fullWeight_eq_none_of_startWord_ge`).

The closed form splits the word index at $d = \min(w, c)$ bits, with $2^c$ the capacity in
words. Every full word $j < q$ is below $2^d$, and the start word is a multiple of $2^d$. So
$\mathrm{eq}(u, j)$ splits into the low $d$ coordinates of $u$ and a product over the rest, and
$\mathrm{eq}(a, s + j)$ splits into the low $d$ coordinates of $a$ and $\mathrm{eq}(a_{\rm high},
s / 2^d)$. The low part, summed over $j < q$, is `weightedPrefix`.

The partial word $q$ needs no closed form. Its weight $\mathrm{eq}(u, q)\,\mathrm{eq}(a, s + q)$ is
one product of two `eq_index` values (`tailWeight`).

## Main definitions

* `trailingZeros`, `alignedVariables`, `eqIndex`: Rust helpers.
* `prefixStep`, `weightedPrefix`: Rust's `weighted_prefix`, one step of its loop and the whole.
* `fullWeight`: Rust's `full_weight`.
* `tailWeight`: Rust's weight of the partial word in `finish`.

## Main results

* `fullWeight_eq`: on admitted regions, `fullWeight` is `mleAt u (fullMask config aRam)`.
* `fullWeight_eq_none_of_startWord_ge`: Rust rejects a start word past the RAM.
* `tailWeight_eq`: on admitted regions, `tailWeight` is `mleAt u (tailMask config aRam)`.
* `CheckedConfig.fullWeight_eq`, `CheckedConfig.tailWeight_eq`: both hold on every checked
  configuration.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Memory.Advice

open BinaryJoltQed.Protocol BinaryJoltQed.Verifier.Transcript
open EvalContext (mleAt eqAt coord slice)

/-! ## The Rust closed form -/

/-- Rust `u64::trailing_zeros`: the exponent of the largest power of two that divides `n`, and
64 for zero. -/
def trailingZeros (n : ℕ) : ℕ := if n = 0 then 64 else multiplicity 2 n

/-- The number $d$ of low word variables that the capacity and the table share:
$\min(w, \mathrm{tz}(\mathrm{capacity}/8))$. On an admitted region the capacity is $2^c$ words,
so $d = \min(w, c)$.
`crates/binary-jolt-verifier/src/advice/reduction.rs::aligned_variables` -/
def alignedVariables (region : Region) (capacityBytes : ℕ) : ℕ :=
  min region.logWords (trailingZeros (capacityBytes / 8))

/-- $\mathrm{eq}(x, k)$ for an index `k`, or nothing when `k` does not fit the dimension of `x`.
Rust rejects a point of more than 64 coordinates, and an index at or above $2^n$ for a point of
$n < 64$ coordinates. Rust's index is a `u64` and its dimension a `usize`, so the model assumes a
64-bit host. At 64 coordinates Rust accepts every `u64` index; the model accepts every natural
number, so it matches Rust only on indices below $2^{64}$. The callers here use at most 61
coordinates.
`crates/binary-jolt-verifier/src/points.rs::eq_index` -/
def eqIndex {n : ℕ} (point : Fin n → F128) (index : ℕ) : Option F128 :=
  if 64 < n ∨ (n < 64 ∧ 2 ^ n ≤ index) then none
  else some (∏ i : Fin n, if index.testBit i.val then point i else 1 - point i)

/-- One step of the loop of `weighted_prefix`, at bit `position` of the prefix $q$. The state is
the pair (`equal`, `less`). Coordinate $i$ contributes `zero` $= (1 + u_i)(1 + a_i)$ for bit 0
and `one` $= u_i a_i$ for bit 1. Rust updates `less` before `equal`, so both read the old `equal`.
`crates/binary-jolt-verifier/src/advice/reduction.rs::weighted_prefix` -/
def prefixStep {d : ℕ} (fullWords : ℕ) (address point : Fin d → F128) (state : F128 × F128)
    (position : Fin d) : F128 × F128 :=
  let zero := (1 + point position) * (1 + address position)
  let one := point position * address position
  let isOne := fullWords.testBit position
  (state.1 * (if isOne then one else zero),
    state.2 * (zero + one) + if isOne then state.1 * zero else 0)

/-- **Rust's `weighted_prefix`**: $\sum_{j < q} \mathrm{eq}(u, j)\,\mathrm{eq}(a, j)$ over the
$d$ low coordinates, for $q \le 2^d$. When $q = 2^d$ every index counts, and the sum is a product
of per-coordinate sums. Otherwise a loop runs over the bits of $q$ from the top. At each bit it
extends `equal`, the weight of the indices that agree with $q$ so far, and `less`, the weight of
those already below $q$.
`crates/binary-jolt-verifier/src/advice/reduction.rs::weighted_prefix` -/
def weightedPrefix {d : ℕ} (address point : Fin d → F128) (fullWords domain : ℕ) : F128 :=
  if fullWords = domain then ∏ i, ((1 + point i) * (1 + address i) + point i * address i)
  else ((List.finRange d).reverse.foldl (prefixStep fullWords address point) (1, 0)).2

/-- **Rust's `full_weight`**, the closed form of $\sum_{j<q} \mathrm{eq}(u, j)\,\mathrm{eq}(a,
s + j)$, or nothing where Rust returns an error.

With $d$ = `alignedVariables`, Rust splits the RAM point $a$ and the Sum-check point $u$ after $d$
coordinates. It rejects $d$ above the length of $a$, $d \ge 64$, $q > 2^d$, and a start word $s$
that is not a multiple of $2^d$. It returns the product of three factors.
* `high` $= \mathrm{eq}(a_{d:}, s / 2^d)$, which fails when $s / 2^d$ does not fit.
* The padding $\prod_{i \ge d} (1 + u_i)$, the weight of the high bits of $u$ at zero.
* `weightedPrefix` of the low coordinates.

The point $u$ has the type of $w$ coordinates, which is Rust's check `point.len() == variables`.

`crates/binary-jolt-verifier/src/advice/reduction.rs::full_weight` -/
def fullWeight (region : Region) (capacityBytes : ℕ) {A : ℕ} (address : Fin A → F128)
    (point : Fin region.logWords → F128) : Option F128 :=
  let d := alignedVariables region capacityBytes
  let fullWords := region.byteLength / 8
  if A < d ∨ 64 ≤ d then none
  else if 2 ^ d < fullWords ∨ region.startWord % 2 ^ d ≠ 0 then none
  else (eqIndex (slice address d (A - d)) (region.startWord / 2 ^ d)).map fun high =>
    high * (∏ i, (1 + slice point d (region.logWords - d) i)) *
      weightedPrefix (slice address 0 d) (slice point 0 d) fullWords (2 ^ d)

/-! ## Bit weights over a range of coordinates -/

/-- $1 + 1 = 0$ in $\mathbb{F}_{2^{128}}$. -/
private theorem one_add_one : (1 : F128) + 1 = 0 := CharTwo.add_self_eq_zero 1

/-- Bit `i` of `k` as a field element. -/
private def bitAt (k i : ℕ) : F128 := if k.testBit i then 1 else 0

/-- $\mathrm{eq}(x, k)$ over the first `n` coordinates of a point given by its coordinates. -/
private def wtN (n : ℕ) (x : ℕ → F128) (k : ℕ) : F128 :=
  ∏ i ∈ Finset.range n, (1 + x i + bitAt k i)

private theorem eq_bits_eq_wtN {n : ℕ} (x : Fin n → F128) (k : Fin (2 ^ n)) :
    Protocol.eq x (bits k) = wtN n (coord x) k.val := by
  rw [wtN, ← Fin.prod_univ_eq_prod_range (fun i => 1 + coord x i + bitAt k.val i), Protocol.eq]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [coord, bitAt, bits]

private theorem eqAt_eq_wtN {n : ℕ} (x : Fin n → F128) (k : ℕ) :
    eqAt x k = wtN n (coord x) (k % 2 ^ n) := by
  rw [eqAt, eq_bits_eq_wtN]

private theorem wtN_split {n d : ℕ} (h : d ≤ n) (x : ℕ → F128) (k : ℕ) :
    wtN n x k = wtN d x k * ∏ i ∈ Finset.range (n - d), (1 + x (d + i) + bitAt k (d + i)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, wtN, wtN, Finset.prod_range_add]

private theorem wtN_congr {n : ℕ} (x : ℕ → F128) {k l : ℕ}
    (h : ∀ i < n, k.testBit i = l.testBit i) : wtN n x k = wtN n x l :=
  Finset.prod_congr rfl fun i hi => by rw [bitAt, bitAt, h i (Finset.mem_range.mp hi)]

/-! ## The loop of `weighted_prefix` -/

/-- $\mathrm{eq}(u, k)\,\mathrm{eq}(a, k)$ over `d` coordinates, one factor per coordinate. -/
private def pairWeight {d : ℕ} (point address : Fin d → F128) (k : ℕ) : F128 :=
  ∏ i : Fin d, if k.testBit i.val then point i * address i else (1 + point i) * (1 + address i)

private theorem pairWeight_succ {d : ℕ} (point address : Fin (d + 1) → F128) (k : ℕ) :
    pairWeight point address k =
      (if k % 2 = 1 then point 0 * address 0 else (1 + point 0) * (1 + address 0)) *
        pairWeight (Fin.tail point) (Fin.tail address) (k / 2) := by
  rw [pairWeight, Fin.prod_univ_succ]
  congr 1
  · simp only [Fin.val_zero, Nat.testBit_zero, decide_eq_true_eq]
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Fin.tail, Fin.val_succ, Nat.testBit_div_two]

private theorem pairWeight_mod {d : ℕ} (point address : Fin d → F128) (k : ℕ) :
    pairWeight point address (k % 2 ^ d) = pairWeight point address k := by
  unfold pairWeight
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [Nat.testBit_mod_two_pow, i.isLt]

private theorem sum_range_double (f : ℕ → F128) (Q : ℕ) :
    ∑ k ∈ Finset.range (2 * Q), f k =
      ∑ k ∈ Finset.range Q, (f (2 * k) + f (2 * k + 1)) := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [show 2 * (Q + 1) = 2 * Q + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    ring

/-- Indices below $2Q$ pair up by their low bit. -/
private theorem sum_pairWeight_double {d : ℕ} (point address : Fin (d + 1) → F128) (Q : ℕ) :
    ∑ k ∈ Finset.range (2 * Q), pairWeight point address k =
      ((1 + point 0) * (1 + address 0) + point 0 * address 0) *
        ∑ k ∈ Finset.range Q, pairWeight (Fin.tail point) (Fin.tail address) k := by
  rw [sum_range_double, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pairWeight_succ, pairWeight_succ, show 2 * k % 2 = 0 by omega,
    show (2 * k + 1) % 2 = 1 by omega, show 2 * k / 2 = k by omega,
    show (2 * k + 1) / 2 = k by omega, ite_eq_right (by norm_num), ite_eq_left rfl]
  ring

/-- **The loop invariant of `weighted_prefix`.** After all $d$ bits, `equal` is the weight of the
index $q$ itself and `less` is the weight of the indices below $q \bmod 2^d$. -/
private theorem foldr_prefixStep : ∀ (d : ℕ) (address point : Fin d → F128) (P : ℕ),
    (List.finRange d).foldr (fun i state => prefixStep P address point state i) (1, 0) =
      (pairWeight point address P,
        ∑ k ∈ Finset.range (P % 2 ^ d), pairWeight point address k)
  | 0, _, _, P => by simp [pairWeight, Nat.mod_one]
  | d + 1, address, point, P => by
    simp only [List.finRange_succ, List.foldr_cons, List.foldr_map]
    have hShift :
        (fun (i : Fin d) (state : F128 × F128) => prefixStep P address point state i.succ) =
        fun i state => prefixStep (P / 2) (Fin.tail address) (Fin.tail point) state i := by
      funext i state
      simp only [prefixStep, Fin.tail, Fin.val_succ, Nat.testBit_div_two]
    rw [hShift, foldr_prefixStep d, pairWeight_succ point address P]
    have hMod : P % 2 ^ (d + 1) = 2 * (P / 2 % 2 ^ d) + P % 2 := by
      rw [pow_succ', Nat.mod_mul]
      ring
    simp only [prefixStep, Fin.val_zero, Nat.testBit_zero, decide_eq_true_eq]
    rw [hMod]
    rcases Nat.mod_two_eq_zero_or_one P with hP | hP
    · simp only [hP, add_zero, sum_pairWeight_double, zero_ne_one, ite_false]
      exact Prod.ext (mul_comm _ _) (by ring)
    · simp only [hP, ite_true, Finset.sum_range_succ, sum_pairWeight_double]
      rw [pairWeight_succ point address, show 2 * (P / 2 % 2 ^ d) % 2 = 0 by omega,
        show 2 * (P / 2 % 2 ^ d) / 2 = P / 2 % 2 ^ d by omega, ite_eq_right (by norm_num),
        pairWeight_mod]
      exact Prod.ext (mul_comm _ _) (by ring)

/-- When every index counts, the sum is the product of the per-coordinate sums. -/
private theorem prod_eq_sum : ∀ (d : ℕ) (address point : Fin d → F128),
    ∏ i, ((1 + point i) * (1 + address i) + point i * address i) =
      ∑ k ∈ Finset.range (2 ^ d), pairWeight point address k
  | 0, _, _ => by simp [pairWeight]
  | d + 1, address, point => by
    rw [Fin.prod_univ_succ, pow_succ', sum_pairWeight_double,
      ← prod_eq_sum d (Fin.tail address) (Fin.tail point)]
    rfl

/-- **`weighted_prefix` is the prefix sum** $\sum_{k<q} \mathrm{eq}(u,k)\,\mathrm{eq}(a,k)$ for
$q \le 2^d$. -/
private theorem weightedPrefix_eq {d : ℕ} (address point : Fin d → F128) {P : ℕ}
    (hP : P ≤ 2 ^ d) :
    weightedPrefix address point P (2 ^ d) =
      ∑ k ∈ Finset.range P, pairWeight point address k := by
  unfold weightedPrefix
  split_ifs with h
  · rw [prod_eq_sum, h]
  · rw [List.foldl_reverse, foldr_prefixStep, Nat.mod_eq_of_lt (lt_of_le_of_ne hP h)]

/-! ## The three factors -/

private theorem pairWeight_slice {A w : ℕ} (a : Fin A → F128) (u : Fin w → F128) (d k : ℕ) :
    pairWeight (slice u 0 d) (slice a 0 d) k = wtN d (coord u) k * wtN d (coord a) k := by
  rw [pairWeight, wtN, wtN, ← Finset.prod_mul_distrib,
    ← Fin.prod_univ_eq_prod_range
      (fun i => (1 + coord u i + bitAt k i) * (1 + coord a i + bitAt k i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [slice, zero_add, bitAt]
  split_ifs
  · linear_combination (-(coord u i + coord a i + 1 + 1)) * one_add_one
  · ring

private theorem high_eq {A : ℕ} (a : Fin A → F128) (d S : ℕ) :
    (∏ i : Fin (A - d), if S.testBit i then slice a d (A - d) i else 1 - slice a d (A - d) i) =
      ∏ i ∈ Finset.range (A - d), (1 + coord a (d + i) + bitAt S i) := by
  rw [← Fin.prod_univ_eq_prod_range (fun i => 1 + coord a (d + i) + bitAt S i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [slice, bitAt]
  split_ifs
  · linear_combination (-1 : F128) * one_add_one
  · linear_combination (-coord a (d + i)) * one_add_one

/-- The facts about $d$ = `alignedVariables` on an admitted region. -/
private theorem aligned_facts {region : Region} {capacityBytes : ℕ}
    (hAdmitted : region.Admitted capacityBytes) :
    alignedVariables region capacityBytes ≤ region.logWords ∧
      alignedVariables region capacityBytes ≤ 22 ∧
      region.byteLength / 8 ≤ 2 ^ alignedVariables region capacityBytes ∧
      region.startWord % 2 ^ alignedVariables region capacityBytes = 0 := by
  obtain ⟨c, hc⟩ := hAdmitted.capacityWords_eq
  have h22 : region.logWords ≤ 22 := hAdmitted.logWords_le
  have hd : alignedVariables region capacityBytes = min region.logWords c := by
    rw [alignedVariables, hc, trailingZeros, ite_eq_right (by positivity),
      Nat.multiplicity_prime_pow]
  rw [hd]
  refine ⟨min_le_left _ _, (min_le_left _ _).trans h22, ?_,
    hAdmitted.startWord_mod (hc ▸ pow_dvd_pow 2 (min_le_right _ _))⟩
  rcases min_cases region.logWords c with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · exact hAdmitted.fullWords_le_tableWords
  · exact hc ▸ hAdmitted.fullWords_le_capacityWords

/-! ## The closed form equals the modelled weight -/

variable (config : AdviceConfig)

/-- The model's weight as a sum over the full words. -/
private theorem mleAt_fullMask (aRam : Fin config.logKRam → F128)
    (u : Fin config.region.logWords → F128)
    (hq : config.region.byteLength / 8 ≤ 2 ^ config.region.logWords) :
    mleAt u (fullMask config aRam) =
      ∑ k ∈ Finset.range (config.region.byteLength / 8),
        wtN config.region.logWords (coord u) k *
          wtN config.logKRam (coord aRam) ((config.region.startWord + k) % 2 ^ config.logKRam) := by
  let F : ℕ → F128 := fun k => wtN config.region.logWords (coord u) k *
    if k < config.region.byteLength / 8 then
      wtN config.logKRam (coord aRam) ((config.region.startWord + k) % 2 ^ config.logKRam) else 0
  have hFin : mleAt u (fullMask config aRam) = ∑ k : Fin (2 ^ config.region.logWords), F k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eq_bits_eq_wtN, fullMask, eqAt_eq_wtN]
    rfl
  rw [hFin, Fin.sum_univ_eq_sum_range F, ← Finset.sum_range_add_sum_Ico _ hq]
  rw [Finset.sum_eq_zero (s := Finset.Ico _ _) fun k hk => by
    rw [Finset.mem_Ico] at hk
    simp only [F]
    rw [ite_eq_right (by omega), mul_zero], add_zero]
  exact Finset.sum_congr rfl fun k hk => by
    simp only [F, ite_eq_left (Finset.mem_range.mp hk)]

/-- The padding factor as a product over a range. -/
private theorem padding_eq {w : ℕ} (u : Fin w → F128) (d m : ℕ) :
    (∏ i : Fin m, (1 + slice u d m i)) = ∏ i ∈ Finset.range m, (1 + coord u (d + i)) :=
  Fin.prod_univ_eq_prod_range (fun i => 1 + coord u (d + i)) m

/-- **One full word.** For a word $k < 2^d$ and a start word $s = 2^d S$ with
$S < 2^{\mathrm{logKRam} - d}$, the model's term $\mathrm{eq}(u, k)\,\mathrm{eq}(a, s + k)$
factors into Rust's three factors: the low weights, the padding and `high`. -/
private theorem term_eq (aRam : Fin config.logKRam → F128)
    (u : Fin config.region.logWords → F128)
    {d k : ℕ} (hdw : d ≤ config.region.logWords) (hdA : d ≤ config.logKRam)
    (hsplit : 2 ^ d * (config.region.startWord / 2 ^ d) = config.region.startWord)
    (hS : config.region.startWord / 2 ^ d < 2 ^ (config.logKRam - d)) (hk : k < 2 ^ d) :
    (∏ i ∈ Finset.range (config.logKRam - d),
        (1 + coord aRam (d + i) + bitAt (config.region.startWord / 2 ^ d) i)) *
      (∏ i ∈ Finset.range (config.region.logWords - d), (1 + coord u (d + i))) *
      (wtN d (coord u) k * wtN d (coord aRam) k) =
    wtN config.region.logWords (coord u) k *
      wtN config.logKRam (coord aRam) ((config.region.startWord + k) % 2 ^ config.logKRam) := by
  have hBits : ∀ j, (config.region.startWord + k).testBit j =
      if j < d then k.testBit j else (config.region.startWord / 2 ^ d).testBit (j - d) :=
    fun j => by
      have h := Nat.testBit_two_pow_mul_add (config.region.startWord / 2 ^ d) hk j
      rwa [hsplit] at h
  have hRam : config.region.startWord + k < 2 ^ config.logKRam := by
    calc config.region.startWord + k
        < 2 ^ d * (config.region.startWord / 2 ^ d) + 2 ^ d := by omega
      _ = 2 ^ d * (config.region.startWord / 2 ^ d + 1) := by ring
      _ ≤ 2 ^ d * 2 ^ (config.logKRam - d) := Nat.mul_le_mul_left _ hS
      _ = 2 ^ config.logKRam := by rw [← pow_add, Nat.add_sub_cancel' hdA]
  have hPad : ∀ i ∈ Finset.range (config.region.logWords - d),
      1 + coord u (d + i) + bitAt k (d + i) = 1 + coord u (d + i) := fun i _ => by
    rw [bitAt, Nat.testBit_lt_two_pow (hk.trans_le (Nat.pow_le_pow_right (by norm_num)
      (Nat.le_add_right d i))), ite_eq_right Bool.false_ne_true, add_zero]
  have hHigh : ∀ i ∈ Finset.range (config.logKRam - d),
      1 + coord aRam (d + i) + bitAt (config.region.startWord + k) (d + i) =
        1 + coord aRam (d + i) + bitAt (config.region.startWord / 2 ^ d) i := fun i _ => by
    simp only [bitAt, hBits, show ¬(d + i < d) by omega, ite_false, Nat.add_sub_cancel_left]
  rw [Nat.mod_eq_of_lt hRam, wtN_split hdw, wtN_split hdA, Finset.prod_congr rfl hPad,
    Finset.prod_congr rfl hHigh,
    wtN_congr (k := config.region.startWord + k) (l := k) _
      fun i hi => by rw [hBits, ite_eq_left hi]]
  ring

/-- **Rust's closed form is the modelled full-word weight.** On an admitted region of capacity
`capacityBytes`, `fullWeight` returns `mleAt u (fullMask config aRam)`, the extension of the
full-word mask at the Sum-check point. The terminal check of the model therefore checks the same
equation as Rust's `finish`.

Each premise is a check that Rust makes before it uses the value.
* `hAdmitted`: the checks of `AdviceRegion::new`.
* `hVariables`, `hAddress`: the RAM point has at least $w$ and at most 61 coordinates
  (`validate_points`, which `finish` runs first).
* `hStart`: the start word is a RAM word. Rust rejects any other start in `full_weight`
  (`fullWeight_eq_none_of_startWord_ge`). The model reads the index $s + j$ modulo
  $2^{\mathrm{logKRam}}$, so without this premise the two can differ.

`crates/binary-jolt-verifier/src/advice/reduction.rs::full_weight`;
`crates/binary-jolt-verifier/src/advice/reduction.rs::validate_points` -/
theorem fullWeight_eq (capacityBytes : ℕ) (hAdmitted : config.region.Admitted capacityBytes)
    (hVariables : config.region.logWords ≤ config.logKRam) (hAddress : config.logKRam ≤ 61)
    (hStart : config.region.startWord < 2 ^ config.logKRam)
    (aRam : Fin config.logKRam → F128) (u : Fin config.region.logWords → F128) :
    fullWeight config.region capacityBytes aRam u = some (mleAt u (fullMask config aRam)) := by
  have hFacts := aligned_facts hAdmitted
  unfold fullWeight
  dsimp only
  generalize alignedVariables config.region capacityBytes = d at hFacts ⊢
  obtain ⟨hdw, hd22, hq, hs⟩ := hFacts
  have hdA : d ≤ config.logKRam := hdw.trans hVariables
  have hsplit : 2 ^ d * (config.region.startWord / 2 ^ d) = config.region.startWord :=
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hs)
  have hS : config.region.startWord / 2 ^ d < 2 ^ (config.logKRam - d) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hdA]
    exact hStart
  rw [ite_eq_right (by omega),
    ite_eq_right (not_or.mpr ⟨not_lt.mpr hq, not_not.mpr hs⟩), eqIndex,
    ite_eq_right (not_or.mpr ⟨by omega, fun h => absurd h.2 (not_le.mpr hS)⟩)]
  refine congrArg some ?_
  dsimp only
  rw [high_eq, padding_eq, weightedPrefix_eq _ _ hq, mleAt_fullMask config aRam u
    (hq.trans (Nat.pow_le_pow_right (by norm_num) hdw)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [pairWeight_slice]
  exact term_eq config aRam u hdw hdA hsplit hS (lt_of_lt_of_le (Finset.mem_range.mp hk) hq)

/-- **Rust rejects a start word past the RAM.** On an admitted region with the dimension checks
of `validate_points`, `fullWeight` fails when the start word is at least
$2^{\mathrm{logKRam}}$: `eq_index` rejects $s / 2^d$. So the premise `hStart` of `fullWeight_eq`
is a check that Rust makes.

`crates/binary-jolt-verifier/src/advice/reduction.rs::full_weight`;
`crates/binary-jolt-verifier/src/points.rs::eq_index` -/
theorem fullWeight_eq_none_of_startWord_ge (capacityBytes : ℕ)
    (hAdmitted : config.region.Admitted capacityBytes)
    (hVariables : config.region.logWords ≤ config.logKRam) (hAddress : config.logKRam ≤ 61)
    (hStart : 2 ^ config.logKRam ≤ config.region.startWord)
    (aRam : Fin config.logKRam → F128) (u : Fin config.region.logWords → F128) :
    fullWeight config.region capacityBytes aRam u = none := by
  have hFacts := aligned_facts hAdmitted
  unfold fullWeight
  dsimp only
  generalize alignedVariables config.region capacityBytes = d at hFacts ⊢
  obtain ⟨hdw, hd22, hq, hs⟩ := hFacts
  have hdA : d ≤ config.logKRam := hdw.trans hVariables
  have hS : 2 ^ (config.logKRam - d) ≤ config.region.startWord / 2 ^ d := by
    rw [Nat.le_div_iff_mul_le (by positivity), ← pow_add, Nat.sub_add_cancel hdA]
    exact hStart
  rw [ite_eq_right (by omega),
    ite_eq_right (not_or.mpr ⟨not_lt.mpr hq, not_not.mpr hs⟩), eqIndex,
    ite_eq_left (Or.inr ⟨by omega, hS⟩)]
  rfl

/-! ## The partial-word weight -/

/-- **`eq_index` is the equality weight** at an index that fits: for a point of at most 64
coordinates and an index below $2^n$, Rust's `eq_index` returns $\mathrm{eq}(x, k)$.
`crates/binary-jolt-verifier/src/points.rs::eq_index` -/
theorem eqIndex_eq_some {n : ℕ} (x : Fin n → F128) {k : ℕ} (hn : n ≤ 64) (hk : k < 2 ^ n) :
    eqIndex x k = some (eqAt x k) := by
  rw [eqIndex, ite_eq_right (not_or.mpr ⟨by omega, fun h => absurd h.2 (not_le.mpr hk)⟩),
    eqAt_eq_wtN, Nat.mod_eq_of_lt hk, wtN,
    ← Fin.prod_univ_eq_prod_range (fun i => 1 + coord x i + bitAt k i)]
  refine congrArg some (Finset.prod_congr rfl fun i _ => ?_)
  simp only [coord, Fin.is_lt, dite_true, Fin.eta, bitAt]
  split_ifs
  · linear_combination (-1 : F128) * one_add_one
  · linear_combination (-x i) * one_add_one

/-- **Rust's weight of the partial word**, or nothing where Rust returns an error. When the last
word is partial, it is $\mathrm{eq}(u, q)\,\mathrm{eq}(a, s + q)$, with `eq_index` on both
points. Otherwise it is zero. Rust's conversions of $q$ to `usize` and of $s + q$ to `u64` cannot
fail on admitted regions, so the model leaves them out.
`crates/binary-jolt-verifier/src/advice/reduction.rs::finish` -/
def tailWeight (region : Region) {A : ℕ} (address : Fin A → F128)
    (point : Fin region.logWords → F128) : Option F128 :=
  if region.tailBits = 0 then some 0
  else (eqIndex point region.fullWords).bind fun low =>
    (eqIndex address (region.startWord + region.fullWords)).map fun high => low * high

/-- **Rust's partial-word weight is the modelled one.** On an admitted region whose used words end
inside the RAM, `tailWeight` returns `mleAt u (tailMask config aRam)`.

* `hAdmitted`: the checks of `AdviceRegion::new`.
* `hAddress`: the RAM point has at most 61 coordinates (`validate_points`).
* `hEnd`: the words that hold advice bytes end inside the RAM. Batch `memory.read` checks that
  the whole capacity does (`CheckedConfig.usedEnd_le`).

`crates/binary-jolt-verifier/src/advice/reduction.rs::finish` -/
theorem tailWeight_eq (capacityBytes : ℕ) (hAdmitted : config.region.Admitted capacityBytes)
    (hAddress : config.logKRam ≤ 61)
    (hEnd : config.region.startWord + (config.region.byteLength + 7) / 8 ≤ 2 ^ config.logKRam)
    (aRam : Fin config.logKRam → F128) (u : Fin config.region.logWords → F128) :
    tailWeight config.region aRam u = some (mleAt u (tailMask config aRam)) := by
  unfold tailWeight
  by_cases ht : config.region.tailBits = 0
  · simp [mleAt, tailMask, ht]
  have hUsed := hAdmitted.usedWords_le_tableWords
  have hw : config.region.logWords ≤ 22 := hAdmitted.logWords_le
  have hFull : config.region.fullWords = config.region.byteLength / 8 := rfl
  have hTail : config.region.tailBits = config.region.byteLength % 8 * 8 := rfl
  have hq : config.region.fullWords < 2 ^ config.region.logWords := by omega
  have hs : config.region.startWord + config.region.fullWords < 2 ^ config.logKRam := by omega
  rw [ite_eq_right ht, eqIndex_eq_some u (by omega) hq, eqIndex_eq_some aRam (by omega) hs]
  change some (eqAt u config.region.fullWords *
    eqAt aRam (config.region.startWord + config.region.fullWords)) = _
  refine congrArg some ?_
  rw [mleAt, Finset.sum_eq_single ⟨config.region.fullWords, hq⟩]
  · simp [tailMask, ht, eqAt, Nat.mod_eq_of_lt hq]
  · intro j _ hj
    rw [tailMask, ite_eq_right (fun h => hj (Fin.ext h.2)), mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-! ## The weights of a checked configuration -/

/-- **The full-word weight of a checked configuration is Rust's.** Every premise of
`fullWeight_eq` is a field of `CheckedConfig`.
`crates/binary-jolt-verifier/src/advice/reduction.rs::full_weight` -/
theorem CheckedConfig.fullWeight_eq (checked : CheckedConfig)
    (aRam : Fin checked.toConfig.logKRam → F128)
    (u : Fin checked.toConfig.region.logWords → F128) :
    fullWeight checked.toConfig.region checked.shape.capacityBytes.toNat aRam u =
      some (mleAt u (fullMask checked.toConfig aRam)) :=
  _root_.BinaryJoltQed.Piop.Memory.Advice.fullWeight_eq checked.toConfig _ checked.admitted
    checked.logWords_le checked.address_le checked.startWord_lt aRam u

/-- **The partial-word weight of a checked configuration is Rust's.** Every premise of
`tailWeight_eq` is a field of `CheckedConfig`.
`crates/binary-jolt-verifier/src/advice/reduction.rs::finish` -/
theorem CheckedConfig.tailWeight_eq (checked : CheckedConfig)
    (aRam : Fin checked.toConfig.logKRam → F128)
    (u : Fin checked.toConfig.region.logWords → F128) :
    tailWeight checked.toConfig.region aRam u =
      some (mleAt u (tailMask checked.toConfig aRam)) :=
  _root_.BinaryJoltQed.Piop.Memory.Advice.tailWeight_eq checked.toConfig _ checked.admitted
    checked.address_le checked.usedEnd_le aRam u

end BinaryJoltQed.Piop.Memory.Advice
