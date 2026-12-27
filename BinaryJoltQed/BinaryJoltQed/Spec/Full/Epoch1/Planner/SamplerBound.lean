import BinaryJoltQed.Spec.Full.Epoch1.Planner.SamplerCharge

/-!
# The fixed-point sampler charge against its exact value

Rust computes the sampler charge with fixed-point values that round down at every step, and
rounds the result up. This module states the charge's exact rational value and compares the two.

The exact value reads the generated constants exactly: the raw candidate count `cand` stands for
`k = cand / 2^64`, and likewise for the squeezes per base, the trial survival and the trial
divisions. Every weight and ratio is exact.

## Main definitions

* `exactSamplerCharge`: the rational charge of `plan/sampler.rs::expected_charge`, with no
  rounding.
* `RawWithin`: a raw value approximates a rational from below within a few raw units.

## Main results

* `samplerChargeFrom_le_ceil`: the charge is at most the exact value rounded up.
* `samplerChargeFrom_ge`: the charge is at least the exact value minus `2^-48`.
* `samplerChargeAt_bounds`: both bounds for every interval of the table.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

/-- **The value of one raw unit's denominator, `2^64`, as a rational.** -/
def q64Denominator : ℚ := 2 ^ 64

/-- **The raw unit `2^64` is `q64Denominator` as a rational.** -/
theorem q64One_cast : ((q64One : ℕ) : ℚ) = q64Denominator := by
  unfold q64One q64Denominator; norm_num

/-- **The raw denominator is positive.** -/
theorem q64Denominator_pos : (0 : ℚ) < q64Denominator := by
  unfold q64Denominator; positivity

/-- **Rust's sampler charge as an exact rational.** With `k` candidates, `β` squeezes per base,
survival `s`, `δ` divisions per candidate and `t` the work of one test, it is
`k (squeeze · 2^b/m + δ) + (s k - 1) · 4/3 · t + 70 t + (54 - δ)`. One squeeze costs `153/40`.
One test costs `41/25` per product and `β` squeezes.

Read `exactSamplerCharge r e cand base`. `r` is the row exponent, `e` the eighths, and `cand`
and `base` the raw constants.

`crates/binary-jolt-verifier/src/bitz/plan/sampler.rs::expected_charge_for_interval`,
`crates/binary-jolt-verifier/src/bitz/plan/sampler.rs::composite_tests` -/
def exactSamplerCharge (r e cand base : ℕ) : ℚ :=
  let k : ℚ := cand / q64Denominator
  let survive : ℚ := trialSurviveQ64 / q64Denominator
  let divisions : ℚ := trialDivisionsQ64 / q64Denominator
  let squeeze : ℚ := 153 / 5 * 16 / 128
  let tries : ℚ := (2 ^ Nat.clog 2 (8 - e) : ℕ) / ((8 - e : ℕ) : ℚ)
  let test : ℚ := (testProducts (128 - r) : ℚ) * 41 / 25 + squeeze * (base / q64Denominator)
  let perCandidate : ℚ := squeeze * tries + divisions
  let compositeTests : ℚ := (survive * k - 1) * liarInverse / (liarInverse - 1 : ℕ)
  k * perCandidate + compositeTests * test + test * mrBases + (trialDivisionPrimes - divisions)

/-! ### Rounding down stays below the exact value -/

/-- **A rounded product stays below the exact product.** Raw values below `2^64 x` and
`2^64 y` give a rounded product below `2^64 x y`. -/
theorem q64Mul_le {a b : ℕ} {x y : ℚ} (ha : (a : ℚ) ≤ q64Denominator * x)
    (hb : (b : ℚ) ≤ q64Denominator * y) :
    ((q64Mul a b : ℕ) : ℚ) ≤ q64Denominator * (x * y) := by
  have hQ := q64Denominator_pos
  unfold q64Mul
  calc ((a * b / q64One : ℕ) : ℚ) ≤ ((a * b : ℕ) : ℚ) / (q64One : ℕ) := Nat.cast_div_le
    _ = (a : ℚ) * b / q64Denominator := by rw [q64One_cast, Nat.cast_mul]
    _ ≤ (q64Denominator * x) * (q64Denominator * y) / q64Denominator := by
        gcongr
        exact (Nat.cast_nonneg a).trans ha
    _ = q64Denominator * (x * y) := by field_simp

/-- **A rounded scaling stays below the exact scaling.** -/
theorem q64Scale_le {a num den : ℕ} {x : ℚ} (ha : (a : ℚ) ≤ q64Denominator * x) :
    ((q64Scale a num den : ℕ) : ℚ) ≤ q64Denominator * (x * num / den) := by
  unfold q64Scale
  calc ((a * num / den : ℕ) : ℚ) ≤ ((a * num : ℕ) : ℚ) / (den : ℕ) := Nat.cast_div_le
    _ = (a : ℚ) * num / den := by push_cast; ring
    _ ≤ (q64Denominator * x) * num / den := by gcongr
    _ = q64Denominator * (x * num / den) := by ring

/-- **A raw constant is `2^64` times the value it stands for.** -/
theorem raw_eq (a : ℕ) : (a : ℚ) = q64Denominator * (a / q64Denominator) := by
  unfold q64Denominator; field_simp

/-- **Rounding up a raw value below `2^64 x` gives at most `⌈x⌉`.** -/
theorem q64Ceil_le {a : ℕ} {x : ℚ} (ha : (a : ℚ) ≤ q64Denominator * x) :
    ((q64Ceil a : ℕ) : ℤ) ≤ ⌈x⌉ := by
  have hQ := q64Denominator_pos
  have hx : (0 : ℚ) ≤ x := by
    have := (Nat.cast_nonneg a).trans ha
    exact nonneg_of_mul_nonneg_right (by linarith) hQ
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = ⌈x⌉ := ⟨⌈x⌉.toNat, Int.toNat_of_nonneg (Int.ceil_nonneg hx)⟩
  rw [← hn, Nat.cast_le]
  have hxn : x ≤ n := by
    have h := Int.le_ceil x
    rw [← hn] at h
    exact_mod_cast h
  have hle : (a : ℚ) ≤ ((q64One * n : ℕ) : ℚ) := by
    rw [Nat.cast_mul, q64One_cast]
    exact ha.trans (mul_le_mul_of_nonneg_left hxn hQ.le)
  have hle' : a ≤ q64One * n := by exact_mod_cast hle
  have hpos : 0 < q64One := by unfold q64One; positivity
  unfold q64Ceil
  rw [Nat.div_le_iff_le_mul_add_pred hpos]
  generalize q64One * n = m at hle'
  omega

/-! ### The upper bound -/

/-- **The fixed-point parts stay below their exact values.** These are the squeeze, the tries,
the test, the per-candidate work and the composite tests. The composite subtraction must not
truncate. -/
theorem samplerParts_le {e cand : ℕ}
    (hsurvive : q64One ≤ q64Mul trialSurviveQ64 cand) :
    ((squeezeWorkQ64 : ℕ) : ℚ) ≤ q64Denominator * (153 / 5 * 16 / 128) ∧
    ((q64Scale q64One (2 ^ Nat.clog 2 (8 - e)) (8 - e) : ℕ) : ℚ) ≤
      q64Denominator * ((2 ^ Nat.clog 2 (8 - e) : ℕ) / ((8 - e : ℕ) : ℚ)) ∧
    ((q64Scale (q64Mul trialSurviveQ64 cand - q64One) liarInverse (liarInverse - 1) : ℕ) : ℚ) ≤
      q64Denominator * ((trialSurviveQ64 / q64Denominator * (cand / q64Denominator) - 1) *
        liarInverse / (liarInverse - 1 : ℕ)) := by
  have hone : ((q64One : ℕ) : ℚ) ≤ q64Denominator * 1 := by rw [q64One_cast, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · have := q64Scale_le (num := 16) (den := 128) (q64Scale_le (num := 153) (den := 5) hone)
    simpa [squeezeWorkQ64] using this
  · simpa using q64Scale_le (num := 2 ^ Nat.clog 2 (8 - e)) (den := 8 - e) hone
  · refine q64Scale_le
      (x := trialSurviveQ64 / q64Denominator * (cand / q64Denominator) - 1) ?_
    have := q64Mul_le (raw_eq trialSurviveQ64).le (raw_eq cand).le
    rw [Nat.cast_sub hsurvive, q64One_cast, mul_sub, mul_one]
    linarith

/-- **The trial divisions of the prime are exact.** Rust's subtraction `54 - divisions` and its
unit weight lose nothing. -/
theorem primeDivisions_cast :
    ((q64Scale (trialDivisionPrimes * q64One - trialDivisionsQ64) 1 1 : ℕ) : ℚ) =
      q64Denominator * (trialDivisionPrimes - trialDivisionsQ64 / q64Denominator) := by
  have hsub : trialDivisionsQ64 ≤ trialDivisionPrimes * q64One := by
    norm_num [trialDivisionPrimes, q64One, trialDivisionsQ64]
  unfold q64Scale
  rw [mul_one, Nat.div_one, Nat.cast_sub hsub, Nat.cast_mul, q64One_cast, mul_sub, ← raw_eq]
  ring

/-- **The charge is at most the exact value rounded up.** The composite subtraction
`s k - 1` must not truncate, which holds when at least one candidate survives trial division in
expectation. -/
theorem samplerChargeFrom_le_ceil {r e cand base : ℕ}
    (hsurvive : q64One ≤ q64Mul trialSurviveQ64 cand) :
    (samplerChargeFrom r e cand base : ℤ) ≤ ⌈exactSamplerCharge r e cand base⌉ := by
  obtain ⟨hsq, htries, hct⟩ := samplerParts_le (e := e) hsurvive
  have htest : ((q64Scale (testProducts (128 - r) * q64One) 41 25 +
      q64Mul squeezeWorkQ64 base : ℕ) : ℚ) ≤ q64Denominator *
        ((testProducts (128 - r) : ℚ) * 41 / 25 + 153 / 5 * 16 / 128 * (base / q64Denominator)) := by
    have h1 := q64Scale_le (num := 41) (den := 25)
      (a := testProducts (128 - r) * q64One) (x := (testProducts (128 - r) : ℚ))
      (by rw [Nat.cast_mul, q64One_cast]; exact (mul_comm _ _).le)
    have h2 := q64Mul_le hsq (raw_eq base).le
    push_cast at h1 h2 ⊢
    linarith
  have hper := q64Mul_le hsq htries
  have hdiv : ((q64Scale trialDivisionsQ64 1 1 : ℕ) : ℚ) =
      q64Denominator * (trialDivisionsQ64 / q64Denominator) := by
    unfold q64Scale
    rw [mul_one, Nat.div_one, ← raw_eq]
  have hprime := primeDivisions_cast
  have hperRaw : ((q64Mul squeezeWorkQ64 (q64Scale q64One (2 ^ Nat.clog 2 (8 - e)) (8 - e)) +
      q64Scale trialDivisionsQ64 1 1 : ℕ) : ℚ) ≤ q64Denominator *
        (153 / 5 * 16 / 128 * (((2 ^ Nat.clog 2 (8 - e) : ℕ) : ℚ) / ((8 - e : ℕ) : ℚ)) +
          trialDivisionsQ64 / q64Denominator) := by
    rw [Nat.cast_add, hdiv, mul_add]
    exact add_le_add hper le_rfl
  have t1 := q64Mul_le (raw_eq cand).le hperRaw
  have t2 := q64Mul_le hct htest
  have t3 := q64Scale_le (num := mrBases) (den := 1) htest
  unfold samplerChargeFrom exactSamplerCharge
  apply q64Ceil_le
  push_cast at t1 t2 t3 hprime ⊢
  simp only [div_one] at t3
  linarith

/-- **An interval's charge is at most its exact value rounded up.** -/
theorem samplerChargeAt_le_ceil {r e c : ℕ} (h : samplerChargeAt r e = some c) :
    ∃ cand base, intervalConstants r e = some (cand, base) ∧
      (q64One ≤ q64Mul trialSurviveQ64 cand → (c : ℤ) ≤ ⌈exactSamplerCharge r e cand base⌉) := by
  unfold samplerChargeAt at h
  obtain ⟨⟨cand, base⟩, hc, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨cand, base, hc, samplerChargeFrom_le_ceil⟩


/-! ### Rounding down loses little -/

/-- **A natural division loses less than one.** -/
theorem natDiv_ge (n d : ℕ) : (n : ℚ) / d - 1 ≤ ((n / d : ℕ) : ℚ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · norm_num
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  have h : (n : ℚ) = d * (n / d : ℕ) + (n % d : ℕ) := by
    exact_mod_cast (Nat.div_add_mod n d).symm
  have hm : ((n % d : ℕ) : ℚ) < d := by exact_mod_cast Nat.mod_lt n hd
  rw [sub_le_iff_le_add, div_le_iff₀ hd']
  linarith

/-- **A raw value approximates `x` from below within `ε` raw units.** It reads
`2^64 x - ε ≤ a ≤ 2^64 x`. -/
structure RawWithin (a : ℕ) (x ε : ℚ) : Prop where
  lower : q64Denominator * x - ε ≤ a
  upper : (a : ℚ) ≤ q64Denominator * x

namespace RawWithin

variable {a b : ℕ} {x y ε δ : ℚ}

/-- **The error of an approximation is not negative.** -/
theorem err_nonneg (h : RawWithin a x ε) : 0 ≤ ε := by linarith [h.lower, h.upper]

/-- **An approximated value is not negative.** -/
theorem val_nonneg (h : RawWithin a x ε) : 0 ≤ x :=
  nonneg_of_mul_nonneg_right ((Nat.cast_nonneg a).trans h.upper) q64Denominator_pos

/-- **A raw constant approximates its own value exactly.** -/
theorem exact (a : ℕ) : RawWithin a (a / q64Denominator) 0 :=
  ⟨le_of_eq (by rw [sub_zero, ← raw_eq]), (raw_eq a).le⟩

/-- **An approximation survives a rewrite of its value and a larger error.** -/
theorem congr {x' ε' : ℚ} (h : RawWithin a x ε) (hx : x = x') (hε : ε ≤ ε') :
    RawWithin a x' ε' := by
  subst hx
  exact ⟨by linarith [h.lower], h.upper⟩

/-- **Sums add their errors.** -/
theorem add (ha : RawWithin a x ε) (hb : RawWithin b y δ) :
    RawWithin (a + b) (x + y) (ε + δ) :=
  ⟨by push_cast; linarith [ha.lower, hb.lower], by push_cast; linarith [ha.upper, hb.upper]⟩

/-- **Subtracting an exact raw value keeps the error.** The premise `b ≤ a` rules out a
truncated subtraction. -/
theorem sub_exact (ha : RawWithin a x ε) (hb : (b : ℚ) = q64Denominator * y) (hba : b ≤ a) :
    RawWithin (a - b) (x - y) ε :=
  ⟨by rw [Nat.cast_sub hba, hb]; linarith [ha.lower],
    by rw [Nat.cast_sub hba, hb]; linarith [ha.upper]⟩

/-- **A rounded scaling by `num/den` scales the error and adds one unit.** -/
theorem scale {num den : ℕ} (h : RawWithin a x ε) :
    RawWithin (q64Scale a num den) (x * num / den) (ε * num / den + 1) := by
  refine ⟨?_, q64Scale_le h.upper⟩
  have hfl := natDiv_ge (a * num) den
  have hle : (q64Denominator * x - ε) * num / den ≤ (a : ℚ) * num / den := by
    gcongr
    exact h.lower
  rw [Nat.cast_mul] at hfl
  have heq : q64Denominator * (x * num / den) - (ε * num / den + 1) =
      (q64Denominator * x - ε) * num / den - 1 := by ring
  unfold q64Scale
  rw [heq]
  linarith

/-- **A rounded product.** With `x ≤ X` and `y ≤ Y`, the error is `ε Y + X δ + 1` units. -/
theorem mul {X Y : ℚ} (ha : RawWithin a x ε) (hb : RawWithin b y δ) (hX : x ≤ X) (hY : y ≤ Y) :
    RawWithin (q64Mul a b) (x * y) (ε * Y + X * δ + 1) := by
  have hQ := q64Denominator_pos
  have hε := ha.err_nonneg
  have hδ := hb.err_nonneg
  have hx := ha.val_nonneg
  refine ⟨?_, q64Mul_le ha.upper hb.upper⟩
  have hfl := natDiv_ge (a * b) q64One
  rw [Nat.cast_mul, q64One_cast] at hfl
  have h1 : (q64Denominator * x - ε) * b ≤ a * b :=
    mul_le_mul_of_nonneg_right ha.lower (Nat.cast_nonneg b)
  have h2 : q64Denominator * x * (q64Denominator * y - δ) ≤ q64Denominator * x * b :=
    mul_le_mul_of_nonneg_left hb.lower (mul_nonneg hQ.le hx)
  have h3 : ε * b ≤ ε * (q64Denominator * Y) :=
    mul_le_mul_of_nonneg_left (hb.upper.trans (mul_le_mul_of_nonneg_left hY hQ.le)) hε
  have h4 : q64Denominator * x * δ ≤ q64Denominator * X * δ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX hQ.le) hδ
  have hab : (q64Denominator * (x * y) - (ε * Y + X * δ)) * q64Denominator ≤ a * b := by
    linarith
  have hdiv := (le_div_iff₀ hQ).mpr hab
  unfold q64Mul
  linarith

/-- **Rounding up loses nothing.** The ceiling is at least `x - ε / 2^64`. -/
theorem ceil_ge (h : RawWithin a x ε) : x - ε / q64Denominator ≤ (q64Ceil a : ℚ) := by
  have hQ := q64Denominator_pos
  have hpos : 0 < q64One := by unfold q64One; positivity
  have hnat : a ≤ q64One * q64Ceil a := by
    unfold q64Ceil
    have h1 := Nat.div_add_mod (a + q64One - 1) q64One
    have h2 := Nat.mod_lt (a + q64One - 1) hpos
    generalize (a + q64One - 1) % q64One = R at h1 h2
    generalize q64One * ((a + q64One - 1) / q64One) = M at h1 ⊢
    omega
  have hq : (a : ℚ) ≤ q64Denominator * q64Ceil a := by
    rw [← q64One_cast]; exact_mod_cast hnat
  have hε : q64Denominator * (ε / q64Denominator) = ε := by unfold q64Denominator; field_simp
  have key : q64Denominator * (x - ε / q64Denominator) ≤ q64Denominator * q64Ceil a := by
    rw [mul_sub, hε]; linarith [h.lower]
  exact le_of_mul_le_mul_left key hQ

end RawWithin

/-! ### The lower bound -/

/-- **A raw value below `n` units is a value below `n`.** -/
theorem div_le_of_raw_le {a n : ℕ} (h : a ≤ n * q64One) : (a : ℚ) / q64Denominator ≤ n := by
  rw [div_le_iff₀ q64Denominator_pos, ← q64One_cast]
  exact_mod_cast h

/-- **The expected tries per candidate are at most 8.** -/
theorem tries_le (e : ℕ) : ((2 ^ Nat.clog 2 (8 - e) : ℕ) : ℚ) / ((8 - e : ℕ) : ℚ) ≤ 8 := by
  have hc : Nat.clog 2 (8 - e) ≤ 3 :=
    (Nat.clog_le_iff_le_pow (by norm_num)).2 ((Nat.sub_le 8 e).trans (by norm_num))
  have hp : 2 ^ Nat.clog 2 (8 - e) ≤ 8 := (Nat.pow_le_pow_right two_pos hc).trans (by norm_num)
  rcases Nat.eq_zero_or_pos (8 - e) with h0 | hm
  · rw [h0, Nat.cast_zero, div_zero]; norm_num
  · calc ((2 ^ Nat.clog 2 (8 - e) : ℕ) : ℚ) / ((8 - e : ℕ) : ℚ)
          ≤ ((2 ^ Nat.clog 2 (8 - e) : ℕ) : ℚ) := div_le_self (by positivity) (by exact_mod_cast hm)
      _ ≤ 8 := by exact_mod_cast hp

/-- **At least one candidate survives trial division in expectation.** Forty candidates suffice,
so Rust's subtraction `s k - 1` does not fail. -/
theorem survive_of_cand {cand : ℕ} (h : 40 * q64One ≤ cand) :
    q64One ≤ q64Mul trialSurviveQ64 cand := by
  have hpos : 0 < q64One := by unfold q64One; positivity
  unfold q64Mul
  rw [Nat.le_div_iff_mul_le hpos]
  calc q64One * q64One ≤ 40 * trialSurviveQ64 * q64One :=
        Nat.mul_le_mul_right _ (by unfold q64One trialSurviveQ64; norm_num)
    _ = trialSurviveQ64 * (40 * q64One) := by ring
    _ ≤ trialSurviveQ64 * cand := Nat.mul_le_mul_left _ h

/-- **The charge is at least the exact value minus `2^-48`.** Each round-down loses less than one
raw unit. The later products multiply that loss by at most a few hundred, so the total loss is
below `2^12` units. The premises bound the candidates by 40 to 45 and the squeezes per base by 2,
as the table does. -/
theorem samplerChargeFrom_ge {r e cand base : ℕ}
    (hcand : 40 * q64One ≤ cand ∧ cand ≤ 45 * q64One) (hbase : base ≤ 2 * q64One) :
    exactSamplerCharge r e cand base - 1 / 2 ^ 48 ≤ samplerChargeFrom r e cand base := by
  have hone : RawWithin q64One 1 0 :=
    ⟨le_of_eq (by rw [q64One_cast, mul_one, sub_zero]), le_of_eq (by rw [q64One_cast, mul_one])⟩
  have hsq : RawWithin squeezeWorkQ64 (153 / 40) 2 :=
    (RawWithin.scale (num := 16) (den := 128) (RawWithin.scale (num := 153) (den := 5) hone)).congr
      (by norm_num) (by norm_num)
  have htr : RawWithin (q64Scale q64One (2 ^ Nat.clog 2 (8 - e)) (8 - e))
      (((2 ^ Nat.clog 2 (8 - e) : ℕ) : ℚ) / ((8 - e : ℕ) : ℚ)) 1 :=
    (RawWithin.scale hone).congr (by rw [one_mul]) (by norm_num)
  have hdv : RawWithin (q64Scale trialDivisionsQ64 1 1)
      (trialDivisionsQ64 / q64Denominator) 1 :=
    (RawWithin.scale (RawWithin.exact _)).congr (by simp) (by norm_num)
  have hdX : (trialDivisionsQ64 : ℚ) / q64Denominator ≤ 16 := by
    unfold trialDivisionsQ64 q64Denominator; norm_num
  have hsX : (trialSurviveQ64 : ℚ) / q64Denominator ≤ 1 := by
    unfold trialSurviveQ64 q64Denominator; norm_num
  have hkX : (cand : ℚ) / q64Denominator ≤ 45 := by exact_mod_cast div_le_of_raw_le hcand.2
  have hbX : (base : ℚ) / q64Denominator ≤ 2 := by exact_mod_cast div_le_of_raw_le hbase
  have htrX := tries_le e
  have hper := (hsq.mul htr (X := 4) (Y := 8) (by norm_num) htrX).add hdv
  have hk := RawWithin.exact cand
  have hkper := hk.mul hper (X := 45) (Y := 48) hkX (by linarith)
  have hS := (RawWithin.exact trialSurviveQ64).mul hk (X := 1) (Y := 45) hsX hkX
  have hct := (hS.sub_exact (b := q64One) (y := 1) (by rw [q64One_cast, mul_one])
    (survive_of_cand hcand.1)).scale (num := liarInverse) (den := liarInverse - 1)
  have hctX : ((trialSurviveQ64 : ℚ) / q64Denominator * (cand / q64Denominator) - 1) *
      liarInverse / ((liarInverse - 1 : ℕ) : ℚ) ≤ 60 := by
    have h45 := mul_le_mul hsX hkX hk.val_nonneg zero_le_one
    unfold liarInverse
    push_cast
    linarith
  have htp : RawWithin (testProducts (128 - r) * q64One) (testProducts (128 - r)) 0 :=
    ⟨le_of_eq (by rw [Nat.cast_mul, q64One_cast]; ring),
      le_of_eq (by rw [Nat.cast_mul, q64One_cast]; ring)⟩
  have htpX : (testProducts (128 - r) : ℚ) ≤ 161 := by
    have : testProducts (128 - r) ≤ 161 := by unfold testProducts; omega
    exact_mod_cast this
  have htest := (htp.scale (num := 41) (den := 25)).add
    (hsq.mul (RawWithin.exact base) (X := 4) (Y := 2) (by norm_num) hbX)
  have hcttest := hct.mul htest (X := 60) (Y := 300) hctX (by push_cast; linarith)
  have hpd : RawWithin (q64Scale (trialDivisionPrimes * q64One - trialDivisionsQ64) 1 1)
      (trialDivisionPrimes - trialDivisionsQ64 / q64Denominator) 0 :=
    ⟨le_of_eq (by rw [primeDivisions_cast, sub_zero]), primeDivisions_cast.le⟩
  have hT := (((hkper.add hcttest).add (htest.scale (num := mrBases) (den := 1))).add hpd).congr
    (x' := exactSamplerCharge r e cand base) (ε' := 4096)
    (by unfold exactSamplerCharge; push_cast; ring) (by unfold liarInverse mrBases; norm_num)
  have hE : (4096 : ℚ) / q64Denominator ≤ 1 / 2 ^ 48 := by unfold q64Denominator; norm_num
  refine le_trans ?_ hT.ceil_ge
  linarith

/-- **The candidate counts lie between 40 and 45 and the squeezes per base below 2.** -/
theorem candidates_bounds :
    ∀ row ∈ candidatesQ64, ∀ c ∈ row, 40 * q64One ≤ c ∧ c ≤ 45 * q64One := by
  decide +kernel

/-- **The squeezes per base lie below 2.** -/
theorem baseDraws_bounds : ∀ b ∈ baseDrawsQ64, b ≤ 2 * q64One := by
  decide +kernel

/-- **An interval's constants obey the table's bounds.** -/
theorem intervalConstants_bounds {r e cand base : ℕ}
    (h : intervalConstants r e = some (cand, base)) :
    (40 * q64One ≤ cand ∧ cand ≤ 45 * q64One) ∧ base ≤ 2 * q64One := by
  simp only [intervalConstants, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨row, hrow, -, -, column, -, c, hc, b, hb, rfl, rfl⟩ := h
  exact ⟨candidates_bounds row (List.mem_of_getElem? hrow) c (List.mem_of_getElem? hc),
    baseDraws_bounds b (List.mem_of_getElem? hb)⟩

/-- **An interval's charge lies within `2^-48` below its exact value and its ceiling.** Read
`samplerChargeAt_bounds h`: for the table's constants `cand` and `base`, the charge `c` satisfies
`exact - 2^-48 ≤ c ≤ ⌈exact⌉`.

`crates/binary-jolt-verifier/src/bitz/plan/sampler.rs::expected_charge_for_interval` -/
theorem samplerChargeAt_bounds {r e c : ℕ} (h : samplerChargeAt r e = some c) :
    ∃ cand base, intervalConstants r e = some (cand, base) ∧
      exactSamplerCharge r e cand base - 1 / 2 ^ 48 ≤ c ∧
      (c : ℤ) ≤ ⌈exactSamplerCharge r e cand base⌉ := by
  unfold samplerChargeAt at h
  obtain ⟨⟨cand, base⟩, hc, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hcand, hbase⟩ := intervalConstants_bounds hc
  exact ⟨cand, base, hc, samplerChargeFrom_ge hcand hbase,
    samplerChargeFrom_le_ceil (survive_of_cand hcand.1)⟩

end BinaryJoltQed.Spec.Full.Epoch1
