import BinaryJoltQed.Piop.Integer.Proofs.PrimePlan

/-!
# The prime sampler's abort at every version

The front's completeness error is `primeAbortProbability`, the chance that the prime sampler
aborts. `ClassLayout.classFront_complete` charges it for every class layout, so also for layouts
with Xbigint classes. Both bounds below assume the published prime-count bound and at least
34,612 weight units left for sampling. Under them, the default version bounds the abort by
$0.2555$ (`PrimeScheduleAbortLe`). With a positive projection grind, the honest prover searches
nonces. Over independent uniform draws per nonce, that search fails below $2^{-137}$
(`HonestNonceSearchFailureLt`). Without a positive grind, Rust runs one trial and no search.
`PrimeScheduleAbortLe` and `HonestNonceSearchFailureLt` state the two bounds for schedules of
the default version.
`crates/binary-jolt-verifier/src/bitz/prime/retry.rs:106` (`prove_with_search`)

This file states both bounds at every version, as `PrimeScheduleAbortLeAt` and
`HonestNonceSearchFailureLtAt`, and proves them. The sampler reads only the
interval, the meter and the cursor. A schedule of another version has the same sampler as a
default-version schedule with a larger reservation. That works because the Xbigint work budget
is below the default one.

Rust's grinding table does not charge the abort. Its prime row, present for a sampled prime,
charges the projection grind, which covers bad primes and composite acceptance. An abort is a
completeness failure. With a positive grind, the honest prover retries over nonces.
`crates/binary-jolt-verifier/src/grinding/coverage/bitz.rs:284-301`

## Main definitions

* `PrimeSchedule.toDefault`: the default-version schedule with the same sampler.
* `PrimeScheduleAbortLeAt`, `HonestNonceSearchFailureLtAt`: the two bounds at one version.

## Main statements

* `primeSchedule_abort_le_at`, `honestNonceSearch_failure_lt_at`: both bounds hold at every
  version.
-/

namespace BinaryJoltQed.Piop.Integer

open OracleComp
open scoped ENNReal

/-- **No version has a larger work budget than the default version.** The Xbigint budget is half
the default one.
`crates/binary-jolt-verifier/src/bitz/plan/version.rs:87-96` (`BitzConfiguration::parameters`) -/
theorem BitzVersion.workBudget_le_default (version : BitzVersion) :
    version.workBudget ≤ BitzVersion.default.workBudget := by
  cases version <;> decide

namespace PrimeSchedule

variable {version : BitzVersion} (schedule : PrimeSchedule version)

/-- **The default-version schedule with the same sampler.** It keeps the system, the interval and
the entry cursor. Its reservation leaves the same work: the default budget minus the work that
`schedule` leaves. -/
def toDefault : PrimeSchedule where
  system := schedule.system
  rank := schedule.rank
  choice := schedule.choice
  reservation := BitzVersion.default.workBudget - (version.workBudget - schedule.reservation)
  reservation_le := Nat.sub_le _ _
  entryCursor := schedule.entryCursor
  entry_bounded := schedule.entry_bounded

/-- The default-version schedule starts the meter with the same work. -/
theorem toDefault_initialWork : schedule.toDefault.initialWork = schedule.initialWork := by
  unfold initialWork toDefault
  rw [Nat.sub_sub_self ((Nat.sub_le _ _).trans (BitzVersion.workBudget_le_default version))]

/-- The default-version schedule has the same sampler work. -/
theorem toDefault_samplerWork : schedule.toDefault.samplerWork = schedule.samplerWork := by
  unfold samplerWork
  rw [toDefault_initialWork]
  rfl

/-- The default-version schedule has the same prime source. -/
theorem toDefault_source (hProth : ProthPrimesPrime) (hCount : PublishedPrimeCountBound) :
    schedule.toDefault.source hProth hCount = schedule.source hProth hCount := by
  unfold source
  rw [toDefault_samplerWork]
  rfl

end PrimeSchedule

/-- **The prime source aborts with probability at most $0.2555$, at version `version`.** This is
`PrimeScheduleAbortLe` for schedules of any version. The premise asks for at least 34,612
weight units left for sampling, as at the default version.
`crates/binary-jolt-verifier/src/bitz/plan/prime.rs::PrimeSource::choose` -/
def PrimeScheduleAbortLeAt (version : BitzVersion) : Prop :=
  ∀ (schedule : PrimeSchedule version) (hProth : ProthPrimesPrime)
    (hCount : PublishedPrimeCountBound),
    34612 * meterScale ≤ schedule.samplerWork.allowance →
      primeAbortProbability (schedule.source hProth hCount) ≤ 2555 / 10000

/-- **The honest prover's nonce search fails below $2^{-137}$, at version `version`.** This is
`HonestNonceSearchFailureLt` for schedules of any version. It needs a positive projection grind
and 34,612 weight units left for sampling.
`crates/binary-jolt-verifier/src/bitz/plan/prime.rs::projection_grind` -/
def HonestNonceSearchFailureLtAt (version : BitzVersion) : Prop :=
  ∀ (schedule : PrimeSchedule version) (hCount : PublishedPrimeCountBound),
    0 < schedule.projectionGrindBits →
    34612 * meterScale ≤ schedule.samplerWork.allowance →
      Pr{let draws ← $ᵗ (Fin (2 ^ (schedule.projectionGrindBits + 7)) → RawDraws)
          let checks ← $ᵗ (Fin (2 ^ (schedule.projectionGrindBits + 7)) →
            Fin (2 ^ schedule.projectionGrindBits))}[∀ nonce, ¬ (checks nonce = 0 ∧
          AffordableGenuineReturn (publishedInterval hCount schedule.rank schedule.choice)
            schedule.samplerWork (draws nonce))] <
        ((2 : ℝ≥0∞) ^ 137)⁻¹

/-- The abort bound holds at every version. -/
theorem primeSchedule_abort_le_at (version : BitzVersion) : PrimeScheduleAbortLeAt version := by
  intro schedule hProth hCount hwork
  rw [← schedule.toDefault_source hProth hCount]
  exact primeSchedule_abort_le schedule.toDefault hProth hCount
    (by rwa [PrimeSchedule.toDefault_samplerWork])

/-- The nonce-search bound holds at every version. -/
theorem honestNonceSearch_failure_lt_at (version : BitzVersion) :
    HonestNonceSearchFailureLtAt version := by
  intro schedule hCount hgrind hwork
  have bound := honestNonceSearch_failure_lt schedule.toDefault hCount hgrind
    (by rwa [PrimeSchedule.toDefault_samplerWork])
  rw [PrimeSchedule.toDefault_samplerWork] at bound
  exact bound

end BinaryJoltQed.Piop.Integer
