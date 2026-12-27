import BinaryJoltQed.Spec.Full.Epoch1.Planner.PrimeChoice

/-!
# Rust's binary search for the bad-prime count

A nonzero residual below `2^D` has at most `k` prime factors of size at least `L`, where `k` is
the largest exponent with `L^k < 2^D`. The model names that exponent `primeFactorCap L D`. Rust
finds it by a binary search, in `bad_prime_count`. This module models the search and proves that
it returns `primeFactorCap`.

The low end of a sampled interval is `L = e · 2^s`. Here `e` is the interval's eighths and
`s = 125 - r_max`. The search starts between two bounds. With `f = s + ⌊log₂ e⌋` we have
`2^f ≤ L < 2^(f+1)`. So `⌊D / (f+1)⌋` passes the test and every exponent above `⌊(D-1)/f⌋`
fails it.

## Main definitions

* `belowDefect`: Rust's test `L^k < 2^D`, through bit widths.
* `badPrimeSearch`: the search loop.
* `badPrimeCount`: Rust's `bad_prime_count`, with its error cases.

## Main results

* `belowDefect_iff`: the test decides `L^k < 2^D`.
* `badPrimeCount_eq`: the search returns `primeFactorCap L D`.
* `badPrimeCount_interval`: the same at every sampled interval of the published table.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open BinaryJoltQed.Piop.Integer (primeFactorCap modulusLowAt modulusHighAt intervalEighths)

/-! ### The test -/

/-- **Rust's test that `(e · 2^s)^k < 2^D`.** The test first takes the room `D - k s`. It fails
when that subtraction underflows. Otherwise it compares the bit width of `e^k` with the room.

Rust computes the bit width of `e^k` in `u128` when the power fits. When it overflows, Rust
bounds the bit width by `(w-1)k + 1` and `w k`, with `w` the bit width of `e`. It then computes
the power exactly. Every branch returns the same comparison, so the model keeps that comparison.

`crates/binary-jolt-verifier/src/bitz/plan/prime.rs::below_defect` -/
def belowDefect (defectBits lowShift eighths k : ℕ) : Bool :=
  if defectBits < k * lowShift then false
  else decide (_root_.BinaryJoltQed.Full.bitWidth (eighths ^ k) ≤ defectBits - k * lowShift)

/-- **The bit width of `n` is at most `r` exactly when `n < 2^r`.** -/
theorem bitWidth_le_iff (n r : ℕ) :
    _root_.BinaryJoltQed.Full.bitWidth n ≤ r ↔ n < 2 ^ r := by
  unfold _root_.BinaryJoltQed.Full.bitWidth
  split_ifs with h
  · subst h; exact ⟨fun _ => Nat.pow_pos (by norm_num), fun _ => Nat.zero_le _⟩
  · rw [Nat.add_one_le_iff, Nat.log2_lt h]

/-- **The test decides `(e · 2^s)^k < 2^D`.** It needs `e` positive. -/
theorem belowDefect_iff {defectBits lowShift eighths k : ℕ} (he : 0 < eighths) :
    belowDefect defectBits lowShift eighths k = true ↔
      (eighths * 2 ^ lowShift) ^ k < 2 ^ defectBits := by
  have hek : 0 < eighths ^ k := Nat.pow_pos he
  rw [mul_pow, ← pow_mul, Nat.mul_comm lowShift k]
  unfold belowDefect
  split_ifs with h
  · simp only [false_iff, not_lt]
    calc 2 ^ defectBits ≤ 2 ^ (k * lowShift) := Nat.pow_le_pow_right (by norm_num) h.le
      _ ≤ eighths ^ k * 2 ^ (k * lowShift) := Nat.le_mul_of_pos_left _ hek
  · rw [decide_eq_true_iff, bitWidth_le_iff]
    obtain ⟨room, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp h)
    rw [Nat.add_sub_cancel_left, pow_add, Nat.mul_comm (2 ^ (k * lowShift))]
    exact (Nat.mul_lt_mul_right (Nat.pow_pos (by norm_num))).symm

/-! ### The search -/

/-- **Rust's binary search loop.** While `low < high` it tests the upper middle `mid`. It moves
`low` up to `mid` when the test passes and `high` down to `mid - 1` when it fails. It returns
`low`.

Read `badPrimeSearch test low high`. `test k` is Rust's `below_defect` at exponent `k`.

`crates/binary-jolt-verifier/src/bitz/plan/prime.rs::bad_prime_count` -/
def badPrimeSearch (test : ℕ → Bool) (low high : ℕ) : ℕ :=
  if h : low < high then
    let mid := low + (high - low + 1) / 2
    if test mid then badPrimeSearch test mid high else badPrimeSearch test low (mid - 1)
  else low
termination_by high - low
decreasing_by all_goals omega

/-- **Rust's `bad_prime_count`.** The low shift is `125 - r`, and `f` is the shift plus
`⌊log₂ e⌋`. The search runs from `⌊D / (f+1)⌋` to `⌊(D-1)/f⌋`. The function is `none` where Rust
returns `PlanError::Overflow`: when `r > 125`, when `e = 0`, or when `f = 0`.

Read `badPrimeCount D r e`. `D` is the defect bound, `r` the largest row exponent and `e` the
interval's eighths.

`crates/binary-jolt-verifier/src/bitz/plan/prime.rs::bad_prime_count` -/
def badPrimeCount (defectBits r eighths : ℕ) : Option ℕ :=
  if 125 < r ∨ eighths = 0 then none
  else
    let lowShift := 125 - r
    let floor := lowShift + Nat.log2 eighths
    if floor = 0 then none
    else some (badPrimeSearch (belowDefect defectBits lowShift eighths)
      (defectBits / (floor + 1)) ((defectBits - 1) / floor))

/-- **The search returns the largest passing exponent.** Assume that the test fails above every
failure, that it passes at `low`, and that it fails above `high`. Then the result passes and the
next exponent fails.

Read `badPrimeSearch_spec hmono hlow hhigh`. `hmono` says a failure persists upward. -/
theorem badPrimeSearch_spec {test : ℕ → Bool}
    (hmono : ∀ a b, a ≤ b → test a = false → test b = false) :
    ∀ low high, test low = true → (∀ k, high < k → test k = false) →
      test (badPrimeSearch test low high) = true ∧
        ∀ k, badPrimeSearch test low high < k → test k = false := by
  intro low high
  induction low, high using badPrimeSearch.induct test with
  | case1 low high h mid hmid ih =>
    intro hlow hhigh
    rw [badPrimeSearch, dite_eq_left_of_eq_true (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true hmid)]
    exact ih hmid hhigh
  | case2 low high h mid hmid ih =>
    intro hlow hhigh
    rw [badPrimeSearch, dite_eq_left_of_eq_true (eq_true h), ite_eq_right_of_eq_false _ _ (eq_false hmid)]
    refine ih hlow fun k hk => hmono mid k (by omega) (by simpa using hmid)
  | case3 low high h =>
    intro hlow hhigh
    rw [badPrimeSearch, dite_eq_right_of_eq_false (eq_false h)]
    exact ⟨hlow, fun k hk => hhigh k (by omega)⟩

/-! ### Agreement with the prime cap -/

/-- **The low end lies between `2^f` and `2^(f+1)`.** Here `f = s + ⌊log₂ e⌋`. -/
theorem low_bounds {lowShift eighths : ℕ} (he : eighths ≠ 0) :
    2 ^ (lowShift + Nat.log2 eighths) ≤ eighths * 2 ^ lowShift ∧
      eighths * 2 ^ lowShift < 2 ^ (lowShift + Nat.log2 eighths + 1) := by
  rw [pow_add, Nat.add_assoc, pow_add, Nat.mul_comm (2 ^ lowShift), Nat.mul_comm (2 ^ lowShift)]
  exact ⟨Nat.mul_le_mul_right _ (Nat.log2_self_le he),
    Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (Nat.pow_pos (by norm_num))⟩

/-- **The prime cap is the exponent that the bounds fix.** Assume `L^m < 2^D` when `m` is
positive, and `2^D ≤ L^(m+1)`. Then `primeFactorCap L D = m`. It needs `L` positive, and `m < D`
or `m = 0`. -/
theorem primeFactorCap_eq_of {low defectBits m : ℕ} (hL : 0 < low) (hm : m = 0 ∨ m < defectBits)
    (hpass : m ≠ 0 → low ^ m < 2 ^ defectBits) (hfail : 2 ^ defectBits ≤ low ^ (m + 1)) :
    primeFactorCap low defectBits = m := by
  unfold primeFactorCap
  rw [Nat.findGreatest_eq_iff]
  refine ⟨by omega, hpass, fun n hn _ hlt => ?_⟩
  have : low ^ (m + 1) ≤ low ^ n := Nat.pow_le_pow_right hL hn
  omega

/-- **A failed test stays failed at larger exponents.** -/
theorem belowDefect_mono {defectBits lowShift eighths : ℕ} (he : eighths ≠ 0) (a b : ℕ)
    (hab : a ≤ b) (ha : belowDefect defectBits lowShift eighths a = false) :
    belowDefect defectBits lowShift eighths b = false := by
  have hpos : 0 < eighths := Nat.pos_of_ne_zero he
  have hL : 0 < eighths * 2 ^ lowShift := Nat.mul_pos hpos (Nat.pow_pos (by norm_num))
  rw [← Bool.not_eq_true] at ha ⊢
  rw [belowDefect_iff hpos, not_lt] at ha ⊢
  exact ha.trans (Nat.pow_le_pow_right hL hab)

/-- **The test passes at the search's lower start.** It needs a positive defect bound. The low
end is below `2^(f+1)`, so its power at `⌊D / (f+1)⌋` is below `2^D`. -/
theorem belowDefect_lowStart {defectBits lowShift eighths : ℕ} (he : eighths ≠ 0)
    (hD : 0 < defectBits) :
    belowDefect defectBits lowShift eighths
      (defectBits / (lowShift + Nat.log2 eighths + 1)) = true := by
  rw [belowDefect_iff (Nat.pos_of_ne_zero he)]
  set f := lowShift + Nat.log2 eighths
  set k := defectBits / (f + 1)
  rcases Nat.eq_zero_or_pos k with hk | hk
  · rw [hk, pow_zero]; exact Nat.one_lt_two_pow hD.ne'
  calc (eighths * 2 ^ lowShift) ^ k < (2 ^ (f + 1)) ^ k :=
        Nat.pow_lt_pow_left (low_bounds he).2 hk.ne'
    _ = 2 ^ ((f + 1) * k) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ defectBits := Nat.pow_le_pow_right (by norm_num) (Nat.mul_div_le _ _)

/-- **The test fails above the search's upper start.** Above `⌊(D-1)/f⌋` the exponent times `f`
reaches `D`, and the low end is at least `2^f`. -/
theorem belowDefect_aboveHigh {defectBits lowShift eighths : ℕ} (he : eighths ≠ 0)
    (hf : lowShift + Nat.log2 eighths ≠ 0) (k : ℕ)
    (hk : (defectBits - 1) / (lowShift + Nat.log2 eighths) < k) :
    belowDefect defectBits lowShift eighths k = false := by
  rw [← Bool.not_eq_true, belowDefect_iff (Nat.pos_of_ne_zero he), not_lt]
  set f := lowShift + Nat.log2 eighths
  have hlt : defectBits - 1 < k * f := (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hf)).mp hk
  calc 2 ^ defectBits ≤ 2 ^ (f * k) := Nat.pow_le_pow_right (by norm_num) (by
        rw [Nat.mul_comm]; omega)
    _ = (2 ^ f) ^ k := pow_mul _ _ _
    _ ≤ (eighths * 2 ^ lowShift) ^ k := Nat.pow_le_pow_left (low_bounds he).1 k

/-- **The search returns the prime cap.** Assume `r ≤ 125`, `e` positive, and `f` positive. Then
Rust's `bad_prime_count D r e` is `primeFactorCap (e · 2^(125 - r)) D`. -/
theorem badPrimeCount_eq {defectBits r eighths : ℕ} (hr : r ≤ 125) (he : eighths ≠ 0)
    (hf : 125 - r + Nat.log2 eighths ≠ 0) :
    badPrimeCount defectBits r eighths =
      some (primeFactorCap (eighths * 2 ^ (125 - r)) defectBits) := by
  have hpos : 0 < eighths := Nat.pos_of_ne_zero he
  unfold badPrimeCount
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false hf),
    Option.some.injEq]
  set s := 125 - r
  set f := s + Nat.log2 eighths
  rcases Nat.eq_zero_or_pos defectBits with hD | hD
  · subst hD
    simp [badPrimeSearch, primeFactorCap]
  obtain ⟨hres, habove⟩ := badPrimeSearch_spec (belowDefect_mono he) _ _
    (belowDefect_lowStart (lowShift := s) he hD) (belowDefect_aboveHigh he hf)
  set res := badPrimeSearch (belowDefect defectBits s eighths) (defectBits / (f + 1))
    ((defectBits - 1) / f)
  rw [belowDefect_iff hpos] at hres
  have hnext := habove (res + 1) (Nat.lt_succ_self _)
  rw [← Bool.not_eq_true, belowDefect_iff hpos, not_lt] at hnext
  have hL2 : 2 ≤ eighths * 2 ^ s :=
    (Nat.le_self_pow hf 2).trans (low_bounds he).1
  have hres_lt : res < defectBits :=
    (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp
      ((Nat.pow_le_pow_left hL2 res).trans_lt hres)
  exact (primeFactorCap_eq_of (by omega) (Or.inr hres_lt) (fun _ => hres) hnext).symm

/-- **The search returns the prime cap at every sampled interval.** The low end of interval
`choice` at row cap `rank + 1` is `modulusLowAt rank choice`. -/
theorem badPrimeCount_interval (defectBits : ℕ) (rank : Fin 12) (choice : Fin 5) :
    badPrimeCount defectBits (rank.val + 1) (intervalEighths choice) =
      some (primeFactorCap (modulusLowAt rank choice) defectBits) := by
  have hlow : modulusLowAt rank choice = intervalEighths choice * 2 ^ (125 - (rank.val + 1)) := by
    unfold modulusLowAt modulusHighAt
    rw [Nat.mul_comm, show 128 - (rank.val + 1) = 125 - (rank.val + 1) + 3 by omega, pow_add]
    simp
  have he : ∀ c : Fin 5, intervalEighths c ≠ 0 := by decide
  rw [hlow]
  exact badPrimeCount_eq (by omega) (he choice) (by omega)

end BinaryJoltQed.Spec.Full.Epoch1
