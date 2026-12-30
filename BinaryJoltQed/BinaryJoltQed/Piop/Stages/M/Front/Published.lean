import BinaryJoltQed.Piop.Stages.M.Front.Cert
import BinaryJoltQed.Piop.Integer.Proofs.Affordable
import BinaryJoltQed.Piop.Integer.Proofs.Bigint.PrimeAbort

/-!
# The RV64IM integer front at the planner's prime source

The certificate `Rv64imContext.integerFront_cert` holds for every prime source that fits
the exponent levels (the context's `fits`, which bounds every prime of the source from above)
and that satisfies `Rv64imContext.PrimePremise` (a fixed prime is at least `2 ^ logBound`); its
errors are those of that source. This file specializes it to the source that Rust's planner
gives a plan (`crates/binary-jolt-verifier/src/bitz/plan/prime.rs:274-299`,
`PrimeSource::choose_by`): the published fixed prime when `D < ⌊log₂ q₀⌋`, and otherwise a search
in the published interval of the plan's choice, priced with the published prime-count floor and
metered by the plan's work meter. The search draws uniform odd candidates from the interval and
returns the first that passes the metered primality tests, or aborts
(`crates/binary-jolt-verifier/src/bitz/prime/sampler.rs::sample`).

At that source `PlannedSource.primePremise` supplies `PrimePremise`, so the certificate needs no
premise on the fixed prime. Its soundness error charges at most `1/P + 2^(-128)` for the prime,
where `P` is the published floor of the interval, and `1/P + 2^(-128) < 1`. When the plan's
reservation leaves room for one sampler attempt, the completeness error is at most `0.2555`.

## Main definitions

* `publishedPrimeShare`: the prime's share `1/P + 2^(-128)` at a published interval.
* `Rv64imContext.PlannedSource`: the source is the one Rust's planner gives a stored plan.
* `Rv64imContext.PlannedSource.Affordable`: a sampled plan leaves room for one sampler attempt.

## Main statements

* `primeShare_published_full`: at a full-width class (`D = 128`) the prime's share is exactly
  `publishedPrimeShare`.
* `publishedPrimeShare_lt_one`: that share is below one.
* `Rv64imContext.integerFront_cert_planned`: the front is certified at the planner's source.
* `Rv64imContext.prefixErrorBound_le_planned`: its prime share is at most `publishedPrimeShare`.
* `Rv64imContext.integerFront_cErrBound_le_planned`,
  `Rv64imContext.integerFront_cErrBound_lt_one_planned`: its completeness error is at most
  `0.2555` for an affordable plan, so below one.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open BinaryJoltQed.Piop.Integer
open BinaryJoltQed.Piop.Composition (sampledSchedule sampledWork)
open scoped ENNReal

/-- **A nonzero residual below `2^128` has at most one prime factor of at least `2^64`**:
for `L ≥ 2^64` and `D ≤ 128`, the largest `k` with `L^k < 2^D` is at most one. -/
theorem primeFactorCap_le_one {low logBound : ℕ} (low_ge : 2 ^ 64 ≤ low)
    (bound : logBound ≤ 128) : primeFactorCap low logBound ≤ 1 := by
  by_contra more
  have holds : low ^ primeFactorCap low logBound < 2 ^ logBound :=
    Nat.findGreatest_of_ne_zero (P := fun k => low ^ k < 2 ^ logBound) (n := logBound) rfl
      (by omega)
  have pos : 0 < low := lt_of_lt_of_le (Nat.two_pow_pos 64) low_ge
  have large : 2 ^ logBound ≤ low ^ primeFactorCap low logBound :=
    calc 2 ^ logBound ≤ 2 ^ (64 * 2) := Nat.pow_le_pow_right (by omega) bound
      _ = (2 ^ 64) ^ 2 := pow_mul 2 64 2
      _ ≤ low ^ 2 := Nat.pow_le_pow_left low_ge 2
      _ ≤ low ^ primeFactorCap low logBound := Nat.pow_le_pow_right pos (by omega)
  omega

/-- **At `D = 128` exactly one prime factor counts**: for `2^64 ≤ L < 2^128` the largest
`k` with `L^k < 2^128` is one. -/
theorem primeFactorCap_full {low : ℕ} (low_ge : 2 ^ 64 ≤ low) (low_lt : low < 2 ^ 128) :
    primeFactorCap low 128 = 1 :=
  le_antisymm (primeFactorCap_le_one low_ge le_rfl)
    (Nat.le_findGreatest (by omega) (by rw [pow_one]; exact low_lt))

/-- **The prime's share at a sampling interval, up to 128 bits**: for a defect bound `D ≤ 128`,
a sampled prime charges at most `1/P_lower + 2^(-128)`, since every interval starts at
`2^64` or above. -/
theorem primeShare_sampled_le (interval : SamplingInterval) (work : SamplerWork) {logBound : ℕ}
    (bound : logBound ≤ 128) :
    primeShare (.sampled interval work) logBound ≤
      (interval.primeCountLower : ℝ≥0∞)⁻¹ + ((2 : ℝ≥0∞) ^ 128)⁻¹ := by
  have cap : (primeFactorCap interval.low logBound : ℝ≥0∞) ≤ 1 := by
    exact_mod_cast primeFactorCap_le_one interval.low_ge bound
  show (primeFactorCap interval.low logBound : ℝ≥0∞) / interval.primeCountLower +
    ((2 : ℝ≥0∞) ^ 128)⁻¹ ≤ _
  refine add_le_add ?_ le_rfl
  rw [ENNReal.div_eq_inv_mul]
  calc (interval.primeCountLower : ℝ≥0∞)⁻¹ * (primeFactorCap interval.low logBound : ℝ≥0∞)
      ≤ (interval.primeCountLower : ℝ≥0∞)⁻¹ * 1 := by gcongr
    _ = _ := mul_one _

/-- **The prime's share at the published interval** of row exponent `rank + 1` and choice
`choice`: `1/P + 2^(-128)` with the published floor `P` of its prime count. Rust prices the sampled
branch with this floor (`prime_count_floor`,
`crates/binary-jolt-verifier/src/bitz/plan/prime.rs:293-299`). -/
def publishedPrimeShare (rank : Fin 12) (choice : Fin 5) : ℝ≥0∞ :=
  (publishedPrimeCountFloor rank choice : ℝ≥0∞)⁻¹ + ((2 : ℝ≥0∞) ^ 128)⁻¹

/-- **At a full-width class the prime's share is exactly the published one**: with `D = 128`, a
prime drawn from a published interval has `k = 1`, so it charges `1/P + 2^(-128)`. -/
theorem primeShare_published_full (hCount : PublishedPrimeCountBound) (rank : Fin 12)
    (choice : Fin 5) (work : SamplerWork) :
    primeShare (.sampled (publishedInterval hCount rank choice) work) 128 =
      publishedPrimeShare rank choice := by
  have cap := primeFactorCap_full (publishedInterval hCount rank choice).low_ge
    (lt_trans (publishedInterval hCount rank choice).low_lt_high
      (publishedInterval hCount rank choice).high_lt)
  show (primeFactorCap (publishedInterval hCount rank choice).low 128 : ℝ≥0∞) /
      (publishedInterval hCount rank choice).primeCountLower + ((2 : ℝ≥0∞) ^ 128)⁻¹ = _
  rw [cap, Nat.cast_one, one_div]
  rfl

/-- **The published prime share is below one**: every published floor is at least two, so
`1/P + 2^(-128) ≤ 1/2 + 2^(-128) < 1`. -/
theorem publishedPrimeShare_lt_one (rank : Fin 12) (choice : Fin 5) :
    publishedPrimeShare rank choice < 1 := by
  have floor : 2 ≤ publishedPrimeCountFloor rank choice := by revert rank choice; decide
  have half : (publishedPrimeCountFloor rank choice : ℝ≥0∞)⁻¹ ≤ 2⁻¹ :=
    ENNReal.inv_le_inv.mpr (by exact_mod_cast floor)
  have small : ((2 : ℝ≥0∞) ^ 128)⁻¹ < 2⁻¹ :=
    ENNReal.inv_lt_inv.mpr (by exact_mod_cast (show (2 : ℕ) < 2 ^ 128 by norm_num))
  unfold publishedPrimeShare
  rw [← ENNReal.inv_two_add_inv_two]
  exact ENNReal.add_lt_add_of_le_of_lt (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (by omega)))
    half small

/-- **Every M class has a defect bound of at most 128 bits**: `D_c = 2w` with `w ≤ 64`.
`crates/binary-jolt-verifier/src/bitz/plan/catalog.rs::ClassDescriptor` (`defect_bits`) -/
theorem layout_logBound_le (layout : Records.MLayout) : layout.logBound ≤ 128 := by
  have width : ∀ op : Records.MOpcode, Records.defectBits op ≤ 128 := by
    rintro (_ | _)
    · exact (by decide : 2 * 64 ≤ 128)
    · exact (by decide : 2 * 32 ≤ 128)
  unfold Records.MLayout.logBound
  induction layout.blocks with
  | nil => exact Nat.zero_le _
  | cons block blocks ih =>
    rw [List.map_cons, List.foldr_cons]
    exact max_le (width block.opcode) ih

namespace Rv64imContext

variable (ctx : Rv64imContext)

/-- **The prime source is the one Rust's planner gives a plan.** `plan` is any M plan and
`cursor` the transcript lane cursor when the prime phase starts; this structure does not say that
the planner selected `plan` (`SelectedSource` adds that evidence). The source is that of the
plan's prime schedule (`Composition.sampledSchedule`), as `source_eq` states: the published fixed
prime when `D < ⌊log₂ q₀⌋`, and otherwise the published interval of the plan's choice, with
its published prime-count floor, metered by the plan's work meter (`Composition.sampledWork`).
`crates/binary-jolt-verifier/src/bitz/plan/prime.rs:274-299` (`PrimeSource::choose_by`),
`crates/binary-jolt-verifier/src/bitz/prime/meter.rs::Meter::new` -/
structure PlannedSource (hProth : ProthPrimesPrime) (hCount : PublishedPrimeCountBound) where
  /-- The plan. -/
  plan : Spec.BitzPlan
  /-- The transcript lane cursor when the prime phase starts. -/
  cursor : LaneCursor
  /-- The source is the one Rust chooses for the plan's schedule. -/
  source_eq :
    ctx.source = (sampledSchedule plan ctx.front.plan.system cursor).source hProth hCount

namespace PlannedSource

variable {ctx} {hProth : ProthPrimesPrime} {hCount : PublishedPrimeCountBound}
  (planned : ctx.PlannedSource hProth hCount)

/-- The prime schedule of the plan, at the front's integer system and the cursor. -/
abbrev schedule : PrimeSchedule := sampledSchedule planned.plan ctx.front.plan.system planned.cursor

/-- **A sampled plan leaves room for one sampler attempt**: when the schedule samples its prime,
the plan's reservation leaves 34,674 units of the work budget (`Integer.AllowanceCovers`), so
the meter has 34,612 units after the projection grind. Rust does not check this: the planner
requires only that the reservation plus the expected sampler charge fit the budget
(`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::ScheduleRequest::select`). For a
selected plan over admitted capacities it is proved above this layer
(`Integer.admittedSelectedPlanAllowanceCovers`, for a plan whose `prime` is sampled). -/
def Affordable : Prop :=
  ¬ planned.schedule.UsesFixedPrime → AllowanceCovers planned.plan

/-- **The planner's fixed prime is above the residual bound**: Rust takes `q₀` only when
`D < ⌊log₂ q₀⌋`, so `2^D < q₀` (`Integer.primeSchedule_fixed_lifts`). -/
theorem primePremise (planned : ctx.PlannedSource hProth hCount) : ctx.PrimePremise :=
  fun prime hPrime hLarge hFits fixed =>
    (primeSchedule_fixed_lifts planned.schedule hProth hCount prime hPrime hLarge hFits
      (planned.source_eq ▸ fixed)).le

/-- **The planner's source charges at most the published share for the prime.** -/
theorem primeShare_le :
    primeShare ctx.source ctx.front.plan.system.logBound ≤
      publishedPrimeShare planned.schedule.rank planned.schedule.choice := by
  rw [planned.source_eq]
  unfold PrimeSchedule.source
  split
  · exact zero_le
  · exact primeShare_sampled_le _ _ (layout_logBound_le ctx.front.plan.layout)

/-- **An affordable plan aborts with probability at most `0.2555`**
(`Integer.primeSchedule_abort_le_at`). A fixed prime never aborts. -/
theorem abort_le (affordable : planned.Affordable) :
    primeAbortProbability ctx.source ≤ 2555 / 10000 := by
  rw [planned.source_eq]
  by_cases fixed : planned.schedule.UsesFixedPrime
  · unfold PrimeSchedule.source
    split
    · exact zero_le
    · contradiction
  · exact primeSchedule_abort_le_at .default planned.schedule hProth hCount
      (sampledWork_affordable (affordable fixed) ctx.front.plan.system planned.cursor)

end PlannedSource

/-- **The integer front is certified at the planner's source**, with no premise on the prime:
the planner's fixed prime is above the residual bound (`PlannedSource.primePremise`). -/
theorem integerFront_cert_planned {hProth : ProthPrimesPrime}
    {hCount : PublishedPrimeCountBound} (planned : ctx.PlannedSource hProth hCount) :
    ctx.integerFront.Cert :=
  ctx.integerFront_cert planned.primePremise

/-- **The prefix's soundness error at the planner's source** is at most the published prime share
`1/P + 2^(-128)` (below one, `publishedPrimeShare_lt_one`) plus the draws of the PIOP over
`𝔽_q`: `(3m + [k > 1] + 1 + 2b) · wideDrawAtom(q_low)`, with `m`
the record dimension (`logRecords`), `k` the equation count, `b` the bit dimension (`logBits`)
and `q_low` the source's lower prime bound. The prime share alone is not a bound on the
prefix error. -/
theorem prefixErrorBound_le_planned {hProth : ProthPrimesPrime}
    {hCount : PublishedPrimeCountBound} (planned : ctx.PlannedSource hProth hCount) :
    ctx.prefixErrorBound ≤
      publishedPrimeShare planned.schedule.rank planned.schedule.choice +
        ((ctx.front.plan.system.logRecords +
            (if 1 < ctx.front.plan.system.equationCount then 1 else 0) +
            2 * ctx.front.plan.system.logRecords + 1 + 2 * ctx.front.plan.system.logBits : ℕ) :
          ℝ≥0∞) * wideDrawAtom ctx.source.primeLow :=
  add_le_add planned.primeShare_le le_rfl

/-- **The completeness error of the integer front for an affordable plan** is at most `0.2555`,
so below one. -/
theorem integerFront_cErrBound_le_planned {hProth : ProthPrimesPrime}
    {hCount : PublishedPrimeCountBound} (planned : ctx.PlannedSource hProth hCount)
    (affordable : planned.Affordable) : ctx.integerFront.cErrBound ≤ 2555 / 10000 := by
  rw [integerFront_cErrBound]
  exact planned.abort_le affordable

/-- **The integer front of an affordable plan is complete with error below one.** -/
theorem integerFront_cErrBound_lt_one_planned {hProth : ProthPrimesPrime}
    {hCount : PublishedPrimeCountBound} (planned : ctx.PlannedSource hProth hCount)
    (affordable : planned.Affordable) : ctx.integerFront.cErrBound < 1 := by
  refine lt_of_le_of_lt (ctx.integerFront_cErrBound_le_planned planned affordable) ?_
  rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num)), one_mul]
  exact_mod_cast (show (2555 : ℕ) < 10000 by norm_num)

end Rv64imContext

end BinaryJoltQed.Piop.Stages
