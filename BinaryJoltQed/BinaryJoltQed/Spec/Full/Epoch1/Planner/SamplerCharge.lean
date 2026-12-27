import BinaryJoltQed.Spec.Full.Defs.Placement
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The expected charge of the prime sampler

The planner charges a sampled prime source the expected verifier work of replaying the sampler.
Rust computes this charge in `expected_charge` with fixed-point arithmetic. This module defines
that computation.

A value in Rust's `Q64` is a natural number `raw` that stands for `raw / 2^64`. Every operation
rounds down. The model keeps the raw numbers as natural numbers. Rust fails with `Overflow` when
a product leaves 192 bits or a sum leaves 128 bits. The model agrees with Rust whenever no such
overflow occurs.

The charge reads Rust's generated interval constants: the expected candidate count and the
expected squeezes per Miller-Rabin base of each interval. A fixed prime is charged nothing.

## Main definitions

* `q64One`, `q64Mul`, `q64Scale`, `q64Ceil`: Rust's `Q64` arithmetic on raw values.
* `candidatesQ64`, `baseDrawsQ64`: the generated interval constants.
* `testProducts`: the modular products of one strong test.
* `samplerChargeFrom`: the charge of an interval from its constants.
* `samplerChargeAt`: the charge of an interval, looked up by row exponent and eighths.
* `expectedCharge`: the charge of a prime source.

## Main results

* `testProducts_eq`: the products of a test, counted as Rust's comment states.
* `odd_candidates_eq`: the odd candidates of an interval are `(8 - e) 2^(124 - r)`.
* `squeezes_per_candidate`: the expected squeezes per candidate are `next2(8 - e) / (8 - e)`.
* `composite_survivors_eq`: `s k - 1` is `(k - 1) ρ` for the composite survival `ρ`.
* `samplerChargeAt_isSome`: every published interval has constants.
* `expectedCharge_fixed`: a fixed prime is charged nothing.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

/-! ### Rust's fixed-point arithmetic -/

/-- **The raw value of one.** It is `2^64`.

`crates/binary-jolt-verifier/src/bitz/plan/arith.rs::Q64::ONE` -/
def q64One : ℕ := 2 ^ 64

/-- **The product of two fixed-point values, rounded down.** It is `⌊a b / 2^64⌋`.

Rust takes the high 192 bits of the 256-bit product and fails if they do not fit in 128 bits.

`crates/binary-jolt-verifier/src/bitz/plan/arith.rs::Q64::mul` -/
def q64Mul (a b : ℕ) : ℕ := a * b / q64One

/-- **A fixed-point value times `num / den`, rounded down.** It is `⌊a num / den⌋`.

`crates/binary-jolt-verifier/src/bitz/plan/arith.rs::Q64::scale` -/
def q64Scale (a num den : ℕ) : ℕ := a * num / den

/-- **A fixed-point value rounded up to a whole number.**

`crates/binary-jolt-verifier/src/bitz/plan/arith.rs::Q64::ceil` -/
def q64Ceil (a : ℕ) : ℕ := (a + q64One - 1) / q64One

/-! ### The generated constants -/

/-- **The expected candidate count of each interval, as a raw `Q64`.** Row `r - 1` holds the row
exponent `r`, and column `i` holds the interval of eighths `2 + i`. It is `((U - L)/2) / P`, for
the certified prime-count lower bound `P` of `[L, U)`, rounded to nearest.

`crates/binary-jolt-verifier/src/bitz/plan/tables.rs::INTERVALS` (`candidates_q64`) -/
def candidatesQ64 : List (List ℕ) :=
  [[812123413223878250680, 812185100888227105462, 812277538623541925019,
      812431538608550028082, 812739583304393233533],
    [805730264225857243151, 805791953458983661693, 805884392803959814845,
      806038394979461220756, 806346444427218682533],
    [799337115314360009302, 799398806141247940608, 799491247121481460736,
      799645251522377826872, 799953305798050192689],
    [792943966491512848381, 793005658937747661576, 793098101579449842807,
      793252108241483569345, 793560167422909436182],
    [786550817759512306811, 786612511851300243759, 786704956181317513955,
      786858965141098962497, 787167029308014620372],
    [780157669120628103345, 780219364884816523867, 780311810930651126292,
      780465822225686948829, 780773891459788571899],
    [773764520577206201631, 773826218041304660367, 773918665831136183836,
      774072679499858816832, 774380753884867223132],
    [767371372131672038901, 767433071323874235148, 767525520886582034760,
      767679536968380416330, 767987616590108524511],
    [760978223786533920136, 761039924735740564384, 761132376100927117411,
      761286394636178688962, 761594479582601807933],
    [754585075544386587683, 754646778280229231166, 754739231478244475266,
      754893252508348532588, 755201342869677628044],
    [748191927407914976993, 748253631960780853309, 748346087022747557059,
      748500110590160019717, 748808206458918110121],
    [741798779379898169908, 741860485780956100707, 741952942738796319432,
      742106968887065991452, 742415070358167835260]]

/-- **The expected squeezes per Miller-Rabin base of each interval, as a raw `Q64`.** Column `i`
holds the interval of eighths `2 + i`. Rust's table repeats the same five values for every row
exponent, so the model keeps one row.

`crates/binary-jolt-verifier/src/bitz/plan/tables.rs::INTERVALS` (`base_draws_q64`) -/
def baseDrawsQ64 : List ℕ :=
  [25572617290405311320, 24703531884414146400, 25572617290405311320, 23120097766428676319,
    21227190260449486724]

/-- **The interval eighths, ascending.**

`crates/binary-jolt-verifier/src/bitz/plan/tables.rs::INTERVAL_EIGHTHS` -/
def samplerEighths : List ℕ := [2, 3, 4, 5, 6]

/-- **The odd primes of trial division.** There are 54, the odd primes at most 257.

`crates/binary-jolt-verifier/src/bitz/plan/tables.rs::TRIAL_DIVISION_PRIMES` -/
def trialDivisionPrimes : ℕ := 54

/-- **The probability that an odd candidate survives trial division, as a raw `Q64`.**

`crates/binary-jolt-verifier/src/bitz/plan/tables.rs::TRIAL_SURVIVE_Q64` -/
def trialSurviveQ64 : ℕ := 3687976986107297216

/-- **The expected divisions of one candidate, as a raw `Q64`.**

`crates/binary-jolt-verifier/src/bitz/plan/tables.rs::TRIAL_DIVISIONS_Q64` -/
def trialDivisionsQ64 : ℕ := 278066581527320706705

/-- **The Miller-Rabin bases a prime must pass.** There are 70.

`crates/binary-jolt-verifier/src/bitz/plan/version.rs::PRIME_MR_BASES` -/
def mrBases : ℕ := 70

/-- **The inverse of the strong-liar probability bound.** It is 4.

`crates/binary-jolt-verifier/src/bitz/plan/version.rs::PRIME_LIAR_INVERSE` -/
def liarInverse : ℕ := 4

/-! ### The charge -/

/-- **The modular products of one strong test of a modulus below `2^bits`.** A 4-bit sliding
window spends one squaring and seven products on its table, `bits - 1` squarings, and
`⌈(bits - 1)/5⌉` window products in expectation.

`crates/binary-jolt-verifier/src/bitz/plan/sampler.rs::test_products` -/
def testProducts (bits : ℕ) : ℕ := 8 + (bits - 1) + ((bits - 1) + 4) / 5

/-- **The weighted work of one squeeze, as a raw `Q64`.** It is the permutation weight `153/5`
times 16 squeezed bytes over the 128-byte rate.

`crates/binary-jolt-verifier/src/bitz/plan/sampler.rs::expected_charge_for_interval` -/
def squeezeWorkQ64 : ℕ := q64Scale (q64Scale q64One 153 5) 16 128

/-- **The charge of the interval of row exponent `r` and eighths `e`, from its constants.**

Read `samplerChargeFrom r e cand base`. `cand` is the expected candidate count `k` and `base` the
expected squeezes per base, both raw. With `t` the work of one test, the charge is
`k (squeeze 2^b/m + divisions) + (s k - 1) L/(L-1) t + bases t + (primes - divisions)`, rounded
up. The `F_q` weight is `41/25`. The trial-division weight is one.

`crates/binary-jolt-verifier/src/bitz/plan/sampler.rs::expected_charge_for_interval`,
`crates/binary-jolt-verifier/src/bitz/plan/sampler.rs::composite_tests` -/
def samplerChargeFrom (r e cand base : ℕ) : ℕ :=
  let oddShare := 8 - e
  let tries := q64Scale q64One (2 ^ Nat.clog 2 oddShare) oddShare
  let test := q64Scale (testProducts (128 - r) * q64One) 41 25 + q64Mul squeezeWorkQ64 base
  let perCandidate := q64Mul squeezeWorkQ64 tries + q64Scale trialDivisionsQ64 1 1
  let compositeTests :=
    q64Scale (q64Mul trialSurviveQ64 cand - q64One) liarInverse (liarInverse - 1)
  let primeDivisions := trialDivisionPrimes * q64One - trialDivisionsQ64
  q64Ceil (q64Mul cand perCandidate + q64Mul compositeTests test +
    q64Scale test mrBases 1 + q64Scale primeDivisions 1 1)

/-- **The constants of an interval, or `none` outside the table.** It gives the candidate count
and the squeezes per base.

`crates/binary-jolt-verifier/src/bitz/plan/sampler.rs::interval_constants` -/
def intervalConstants (r e : ℕ) : Option (ℕ × ℕ) := do
  let row ← candidatesQ64[r - 1]?
  guard (1 ≤ r)
  let column ← samplerEighths.findIdx? (· == e)
  let cand ← row[column]?
  let base ← baseDrawsQ64[column]?
  some (cand, base)

/-- **The charge of the interval of row exponent `r` and eighths `e`.** `none` is Rust's
`Overflow` for an interval outside the table.

`crates/binary-jolt-verifier/src/bitz/plan/sampler.rs::expected_charge_for_interval` -/
def samplerChargeAt (r e : ℕ) : Option ℕ :=
  (intervalConstants r e).map fun c => samplerChargeFrom r e c.1 c.2

/-- **The expected sampler charge of a prime source.** A fixed prime is charged nothing.

`crates/binary-jolt-verifier/src/bitz/plan/sampler.rs::expected_charge` -/
def expectedCharge : _root_.BinaryJoltQed.Full.PrimeSource → Option ℕ
  | .fixed .. => some 0
  | .sampled rMax eighths .. => samplerChargeAt rMax eighths

/-! ### The closed forms of Rust's comments -/

/-- **The products of a test, as Rust's comment counts them.** Eight products build the window
table, `bits - 1` squarings follow, and `⌈(bits - 1)/5⌉` window products. -/
theorem testProducts_eq (bits : ℕ) :
    testProducts bits = 8 + (bits - 1) + (bits - 1) ⌈/⌉ 5 := by
  show _ = _ + ((bits - 1) + 5 - 1) / 5
  unfold testProducts
  omega

/-- **The odd candidates of an interval.** For `U = 2^(128 - r)` and `L = (U/8) e`, there are
`m = (U - L)/2 = (8 - e) 2^(124 - r)` odd integers in `[L, U)`.

Read `odd_candidates_eq hr`. The premise `r ≤ 124` makes `U/8` a power of two. -/
theorem odd_candidates_eq {r e : ℕ} (hr : r ≤ 124) :
    (2 ^ (128 - r) - 2 ^ (128 - r) / 8 * e) / 2 = (8 - e) * 2 ^ (124 - r) := by
  have h128 : 2 ^ (128 - r) = 2 ^ (124 - r) * 8 * 2 := by
    rw [mul_assoc, show (8 : ℕ) * 2 = 2 ^ 4 by norm_num, ← pow_add]
    congr 1
    omega
  have h8 : 2 ^ (128 - r) / 8 = 2 ^ (124 - r) * 2 := by
    rw [h128, Nat.mul_assoc, Nat.mul_comm 8 2, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by norm_num)]
  rw [h8, h128, show 2 ^ (124 - r) * 8 * 2 - 2 ^ (124 - r) * 2 * e =
      (8 - e) * 2 ^ (124 - r) * 2 by
    rw [Nat.sub_mul, Nat.sub_mul]
    ring_nf]
  exact Nat.mul_div_cancel _ (by norm_num)

private theorem clog_mul_two_pow {a : ℕ} (ha : 1 ≤ a) (k : ℕ) :
    Nat.clog 2 (a * 2 ^ k) = Nat.clog 2 a + k := by
  apply le_antisymm
  · apply (Nat.clog_le_iff_le_pow (by norm_num)).2
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (Nat.le_pow_clog (by norm_num) a)
  · have hk : k ≤ Nat.clog 2 (a * 2 ^ k) := by
      calc k = Nat.clog 2 (2 ^ k) := (Nat.clog_pow 2 k (by norm_num)).symm
        _ ≤ Nat.clog 2 (a * 2 ^ k) := Nat.clog_mono_right 2 (by
          calc 2 ^ k = 1 * 2 ^ k := (one_mul _).symm
            _ ≤ a * 2 ^ k := Nat.mul_le_mul_right _ ha)
    have ha' : Nat.clog 2 a ≤ Nat.clog 2 (a * 2 ^ k) - k := by
      apply (Nat.clog_le_iff_le_pow (by norm_num)).2
      have h := Nat.le_pow_clog (b := 2) (by norm_num) (a * 2 ^ k)
      rw [show Nat.clog 2 (a * 2 ^ k) = (Nat.clog 2 (a * 2 ^ k) - k) + k by omega,
        pow_add] at h
      exact Nat.le_of_mul_le_mul_right h (by positivity)
    omega

/-- **The expected squeezes per candidate.** A candidate draw keeps `⌈log₂ m⌉` bits and retries
above `m`, so it takes `2^⌈log₂ m⌉ / m` squeezes in expectation. For `m = (8 - e) 2^k` this is
`next2(8 - e) / (8 - e)`, the factor `tries` of `samplerChargeFrom`.

Read `squeezes_per_candidate he k`. The premise `e < 8` keeps the interval nonempty. -/
theorem squeezes_per_candidate {e : ℕ} (he : e < 8) (k : ℕ) :
    ((2 ^ Nat.clog 2 ((8 - e) * 2 ^ k) : ℕ) : ℚ) / (((8 - e) * 2 ^ k : ℕ) : ℚ) =
      ((2 ^ Nat.clog 2 (8 - e) : ℕ) : ℚ) / ((8 - e : ℕ) : ℚ) := by
  rw [clog_mul_two_pow (by omega), pow_add]
  have h : ((8 - e : ℕ) : ℚ) ≠ 0 := by
    have : 0 < 8 - e := by omega
    exact_mod_cast this.ne'
  push_cast
  field_simp

/-- **The composite tests, in Rust's comment's terms.** With `k` the expected candidates and `s`
the trial-division survival, `ρ = (s - 1/k)/(1 - 1/k)` is the probability that a composite
survives. Then `s k - 1 = (k - 1) ρ`, the composites that reach a test.

Read `composite_survivors_eq hk0 hk`. The premises `k ≠ 0` and `k ≠ 1` keep `ρ` defined. -/
theorem composite_survivors_eq {s k : ℚ} (hk0 : k ≠ 0) (hk : k ≠ 1) :
    s * k - 1 = (k - 1) * ((s - 1 / k) / (1 - 1 / k)) := by
  have hk1 : k - 1 ≠ 0 := sub_ne_zero.2 hk
  field_simp

/-- **Every published interval has constants.** Row exponents 1 to 12 and eighths 2 to 6 lie
in the table, so Rust's lookup does not fail. -/
theorem samplerChargeAt_isSome {r e : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ 12) (he : e ∈ samplerEighths) :
    (samplerChargeAt r e).isSome := by
  simp only [samplerEighths, List.mem_cons, List.not_mem_nil, or_false] at he
  interval_cases r <;> rcases he with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- **A fixed prime is charged nothing.** -/
theorem expectedCharge_fixed (rMax q0 witness : ℕ) :
    expectedCharge (.fixed rMax q0 witness) = some 0 := rfl

end BinaryJoltQed.Spec.Full.Epoch1
