import BinaryJoltQed.Piop.Integer.Defs.Records
import BinaryJoltQed.Piop.Integer.Proofs.PrimePlan
import BinaryJoltQed.Spec.Defs.Plan

/-!
# The prime source of a plan with Rust's sampler

A plan with a sampled prime draws it with Rust's sampler, whose work meter depends on the plan's
rank, interval and reservation, on the defect bound of the integer system and on the transcript
cursor when the prime phase starts. A plan with the fixed prime draws nothing.

## Main definitions

* `idealInterval`: the published interval of a rank and choice, with only a nonemptiness bound.
* `fixedSource`: the source of a fixed plan, the Proth prime of its rank.
* `sampledSchedule`: the prime schedule a plan publishes at a cursor.
* `sampledWork`: the sampler's work meter for that schedule.
* `sampledSource`: the plan's prime source, with Rust's sampler for a sampled prime.

## Main results

`sampledWork_eq_samplerWork` in `Piop/Composition/Proofs/SampledArithmetic.lean` identifies the
meter with the one of the schedule the plan selects; no proof of the composition uses it.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition

open Integer

/-- A uniform draw among all primes in the selected interval. The lower bound stored
here witnesses nonemptiness: the fixed Proth prime of the rank lies in every interval of that
rank. The soundness statement separately requires the published prime counts to justify the
ledger price.
`crates/binary-jolt-verifier/src/bitz/plan/prime.rs::PrimeSource::choose` -/
def idealInterval (rank : Fin 12) (choice : Fin 5) : SamplingInterval where
  low := modulusLowAt rank choice
  high := modulusHighAt rank
  primeCountLower := 1
  low_ge := by revert rank choice; decide
  low_lt_high := by revert rank choice; decide
  high_lt := by revert rank; decide
  low_even := by revert rank choice; decide
  high_even := by revert rank; decide
  primeCountLower_pos := Nat.one_pos
  prime_count_lower_le := by
    refine Finset.card_pos.mpr ⟨fixedPrimeAt rank, Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ?_, prothPrimes_prime rank⟩⟩
    revert rank choice
    decide

/-- A fixed plan makes no prime draw. Its prime fits the residue carrier and exceeds every
unsigned register word.
`crates/binary-jolt-verifier/src/bitz/plan/prime.rs::ProthPrime::q0` -/
def fixedSource (rank : Fin 12) : Integer.PrimeSource :=
  .fixed (fixedPrimeAt rank) (prothPrimes_prime rank) (by revert rank; decide)
    (by revert rank; decide)

/-- **The prime schedule a plan publishes at a cursor**: the plan's rank, interval choice and
work reservation, the defect bound of `system`, and `cursor` as the transcript cursor when the
prime phase starts. A fixed plan has no interval choice and takes the first; its meter is never
read. The reservation is capped at the work budget and each cursor position at the lane rate.
Rust rejects a larger reservation (`PrimeError::WorkReservation`), the capped reservation gives
the same meter, and Rust's cursor never passes the rate.
`crates/binary-jolt-verifier/src/bitz/prime/meter.rs::Meter::new` -/
def sampledSchedule (plan : Spec.BitzPlan) (system : IntegerSystem) (cursor : LaneCursor) :
    PrimeSchedule where
  system := system
  rank := plan.rank
  choice := match plan.prime with
    | .fixed => 0
    | .sampled choice => choice
  reservation := min plan.reservation workBudget
  reservation_le := min_le_right _ _
  entryCursor := ⟨min cursor.absorbed laneRate, min cursor.squeezed laneRate⟩
  entry_bounded := ⟨min_le_right _ _, min_le_right _ _⟩

/-- **The sampler's work meter for a plan**: the allowance left after the plan's reservation and
the projection grind, and the charge of each raw draw from the lane cursor at the prime phase.
`crates/binary-jolt-verifier/src/bitz/prime/meter.rs::Meter::new`, called by
`crates/binary-jolt-verifier/src/bitz/prime/mod.rs::verify_branch` with the transcript's
lane cursor. -/
def sampledWork (plan : Spec.BitzPlan) (system : IntegerSystem) (cursor : LaneCursor) :
    SamplerWork :=
  (sampledSchedule plan system cursor).samplerWork

/-- **The prime source of a plan with Rust's sampler**: the published fixed prime for a fixed
plan, and for a sampled plan the published interval of its choice with the meter `sampledWork`.
The interval carries only a nonemptiness bound, as in `idealInterval`; the sampler reads only
its endpoints.
`crates/binary-jolt-verifier/src/bitz/plan/prime.rs::PrimeSource::choose` -/
def sampledSource (plan : Spec.BitzPlan) (system : IntegerSystem) (cursor : LaneCursor) :
    PrimeSource :=
  match plan.prime with
  | .fixed => fixedSource plan.rank
  | .sampled choice => .sampled (idealInterval plan.rank choice) (sampledWork plan system cursor)

end BinaryJoltQed.Piop.Composition
