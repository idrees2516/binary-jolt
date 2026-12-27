import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Configured.Proofs.Integer.PrimePrice
import BinaryJoltQed.Piop.Composition.Defs.Epoch1.Error
import BinaryJoltQed.Piop.Integer.Proofs.Affordable
import BinaryJoltQed.Piop.Integer.Proofs.PrimePlan
import BinaryJoltQed.Piop.Integer.Proofs.PrimaryProducts

/-!
# The completeness error of the epoch-1 PIOP when the work allowance covers one attempt

The completeness error `binaryJoltAbortError s cursor` is the largest probability over the
instances of the shape that one run of Rust's prime sampler aborts. The integer library bounds
that probability by $0.2555$ when the meter has 34,612 weight units after the projection grind
(`Integer.primeSchedule_affordable_return_gt`), and `Integer.sampledWork_affordable` gives that
allowance at every lane cursor when the plan's reservation leaves room for one attempt
(`Integer.AllowanceCovers`). The sampler reads only the endpoints of its interval, so the bound
proved at the published interval holds at the interval of the protocol. Every instance of a shape
passes admission, which bounds the sum of its M capacities by $2^{27}$, so the plan of an instance
leaves room for one attempt (`Integer.admittedSelectedPlanAllowanceCovers` with
`Integer.primaryProductsWithin`).

## Main results

* `sampledSource_abort_le`: the abort bound for the prime source of one plan.
* `binaryJoltAbortError_le`: the abort bound for the completeness error of a shape.
* `binaryJoltAbortError_le_of_primeCount`: the same bound under the published prime counts
  alone.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1

open scoped ENNReal
open Integer
open Spec.Epoch1 (Shape)
open private abort_of_return from BinaryJoltQed.Piop.Integer.Proofs.PrimePlan
open private search_eq from BinaryJoltQed.Piop.Composition.Configured.Proofs.Integer.PrimePrice

-- CHECK: crates/binary-jolt-verifier/src/bitz/prime/meter.rs::Meter::new
/-- **One run of Rust's sampler for a plan aborts with probability at most $0.2555$** when the
plan, if it samples a prime, leaves room for one attempt. This holds for every integer system and
every lane cursor at the prime phase. A fixed plan draws no prime and has abort probability zero.
`crates/binary-jolt-verifier/src/bitz/prime/meter.rs::Meter::new`,
`crates/binary-jolt-verifier/src/bitz/prime/sampler.rs::sample` -/
theorem sampledSource_abort_le (primeCount : PublishedPrimeCountBound) {plan : Spec.BitzPlan}
    (covers : ∀ choice, plan.prime = .sampled choice → AllowanceCovers plan)
    (system : IntegerSystem) (cursor : LaneCursor) :
    primeAbortProbability (sampledSource plan system cursor) ≤ 2555 / 10000 := by
  cases prime : plan.prime with
  | fixed =>
    simp only [sampledSource, prime, fixedSource, primeAbortProbability]
    exact zero_le
  | sampled choice =>
    simp only [sampledSource, prime]
    let work := sampledWork plan system cursor
    have draw : drawPrime (idealInterval plan.rank choice) work =
        drawPrime (publishedInterval primeCount plan.rank choice) work := by
      funext draws
      simp only [drawPrime, runSampler, search_eq (i := idealInterval plan.rank choice)
        (j := publishedInterval primeCount plan.rank choice) work draws rfl rfl]
    have choice_eq : (sampledSchedule plan system cursor).choice = choice := by
      simp only [sampledSchedule, prime]
    have gt := primeSchedule_affordable_return_gt (sampledSchedule plan system cursor) primeCount
      (sampledWork_affordable (covers choice prime) system cursor)
    rw [choice_eq] at gt
    have le : primeAbortProbability (.sampled (publishedInterval primeCount plan.rank choice) work)
        ≤ 2555 / 10000 := abort_of_return _ _ gt
    simp only [primeAbortProbability] at le ⊢
    rw [draw]
    exact le

-- CHECK: crates/binary-jolt-verifier/src/bitz/prime/meter.rs::Meter::new
/-- **The completeness error is at most $0.2555$ when the work allowance covers one attempt.**
If the selected plan of the shape, when it samples a prime, leaves room for one sampler attempt,
then `binaryJoltAbortError s cursor` is at most $0.2555$ at every lane cursor. The premise
`primeCount` is the published lower bound on the number of primes in each sampling interval.
`crates/binary-jolt-verifier/src/bitz/prime/meter.rs::Meter::new`,
`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::ScheduleRequest::select` -/
theorem binaryJoltAbortError_le (primeCount : PublishedPrimeCountBound) {s : Shape}
    (covers : ∀ (plan : Spec.BitzPlan) (choice : Fin 5), s.bitzPlan = some plan →
      plan.prime = .sampled choice → AllowanceCovers plan)
    (cursor : LaneCursor) : binaryJoltAbortError s cursor ≤ 2555 / 10000 := by
  rw [binaryJoltAbortError]
  split_ifs with off
  · exact zero_le
  · exact iSup_le fun i => sampledSource_abort_le primeCount
      (fun choice prime => covers _ choice (PublicVerifier.input off i cursor).plan prime) _ cursor

-- CHECK: crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_selected
/-- **The completeness error is at most $0.2555$ under the published prime counts alone.** Every
instance of the shape passes admission, which bounds the sum of the thirteen M capacities by
$2^{27}$. The shape's plan is the planner's selection for those capacities, so it leaves room for
one sampler attempt by `admittedSelectedPlanAllowanceCovers` and `primaryProductsWithin`.
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_selected`,
`crates/binary-jolt-verifier/src/bitz/prime/meter.rs::Meter::new` -/
theorem binaryJoltAbortError_le_of_primeCount (primeCount : PublishedPrimeCountBound)
    (s : Shape) (cursor : LaneCursor) :
    binaryJoltAbortError s cursor ≤ 2555 / 10000 := by
  rw [binaryJoltAbortError]
  split_ifs with off
  · exact zero_le
  · refine iSup_le fun i => sampledSource_abort_le primeCount (fun choice prime => ?_) _ cursor
    have total := Full.Epoch1.mCapacity_le_of_admitted (Bool.and_eq_true_iff.mp i.placed.1).2
    rw [i.placed.reservation] at total
    exact admittedSelectedPlanAllowanceCovers primaryProductsWithin _ _ choice total
      (PublicVerifier.input off i cursor).plan prime

end BinaryJoltQed.Piop.Composition.Epoch1
