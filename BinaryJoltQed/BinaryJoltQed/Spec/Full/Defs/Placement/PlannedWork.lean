import BinaryJoltQed.Spec.Full.Defs.Placement.SamplerWork
import BinaryJoltQed.Spec.Full.Epoch1.Planner.PricedPlanner

/-!
# The work figures that the planner records for a joint plan

The planner records two work figures with the selected schedule: the expected sampler charge of
the chosen prime source, and the total work of the selected candidate. The prime phase's meter
reads both (`Placement/SamplerWork.lean`).

The sampler charge depends on the prime source alone, so the joint plan fixes it
(`JointPlan.plannedSamplerWork`). The total work adds to it the work of the chain of exponent
levels, the request's fixed work and the transcript's permutations. The chain is the plan's,
but the fixed work prices the integer verifier's `F_q` multiplications and the late batch of
sparse checks, which come from the capacity header, not from the plan. So the total work is a
function of the plan, the schedule request (the header) and the frontend facts
(`JointPlan.plannedWork`). The planner model computes the frontend facts from the header,
except the per-class multiplication count of a header with an Xbigint class
(`Spec/Full/Epoch1/Planner/PerClassProducts.lean`).

Neither figure depends on the proof: the planner runs before the transcript.

## Main definitions

* `JointPlan.plannedWork`: the total work of a joint plan under a request and frontend facts.

## Main results

* `requestSampler_eq_plannedSamplerWork`: the sampler charge that the search prices for the
  chosen source is the plan's.
* `price_work_eq_plannedWork`: the work of a priced candidate whose chain and source are the
  plan's is `JointPlan.plannedWork`.
-/

namespace BinaryJoltQed.Full

open Spec.Full.Epoch1 (FrontendFacts ScheduleRequest requestPrime requestSampler scaledWorkOf
  tailCosts workUnits)

/-- **The total work of a joint plan**, in weight units, under the schedule request `req` and
the frontend facts `facts`: the scaled work of the plan's chain, the request's fixed work, the
plan's sampler charge and the transcript's permutations, rounded up.
`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::ScheduleRequest::select`,
`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::finish_schedule` (`work`) -/
def JointPlan.plannedWork (plan : JointPlan) (facts : FrontendFacts) (xbigint : Bool)
    (req : ScheduleRequest) : ℕ :=
  workUnits (scaledWorkOf plan.levels.length (facts.priceInputs.request xbigint req)
    plan.plannedSamplerWork (tailCosts req.logN (plan.levels.map (·.r))))

/-- **The search prices the plan's sampler charge.** When the prime part of a request at row
cap `rMax` chooses the plan's source, the sampler charge that the search adds is the plan's.
`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::ScheduleRequest::select` -/
theorem requestSampler_eq_plannedSamplerWork {req : ScheduleRequest} {rMax : ℕ}
    {plan : JointPlan} (h : requestPrime req rMax = some (some plan.prime)) :
    requestSampler req rMax = plan.plannedSamplerWork := by
  unfold requestPrime Spec.Full.Epoch1.primeChoice at h
  unfold requestSampler Spec.Full.Epoch1.requestSource JointPlan.plannedSamplerWork
  revert h
  cases Spec.Full.Epoch1.chooseSource (Spec.Full.Epoch1.requestDefectBits req.entries) rMax
    (req.logRecords + if Spec.Full.Epoch1.requestGuards req.entries then 1 else 0) req.logRecords
    req.logN with
  | none => simp
  | some choice =>
    simp only [Option.map_some, Option.some.injEq, Option.bind_some]
    split <;> simp_all

/-- **The total work of a priced candidate is the plan's.** Let the price of a candidate at row
cap `rMax` with chain `plan.levels` be `score`, under a request whose prime part chooses the
plan's source. Then the work that Rust records with the schedule is `JointPlan.plannedWork`.
`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::ScheduleRequest::select`,
`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::finish_schedule` -/
theorem price_work_eq_plannedWork {facts : FrontendFacts} {xbigint : Bool}
    {req : ScheduleRequest} {rMax : ℕ} {plan : JointPlan} {score : Spec.Full.Epoch1.Score}
    (hPrime : requestPrime req rMax = some (some plan.prime))
    (hPrice : facts.priceInputs.price xbigint req rMax (plan.levels.map (·.r)) = some score) :
    score.work = plan.plannedWork facts xbigint req := by
  unfold Spec.Full.Epoch1.PriceInputs.price Spec.Full.Epoch1.scoreOfCosts at hPrice
  split at hPrice
  · simp at hPrice
  · simp only [Option.ite_none_left_eq_some, Option.some.injEq] at hPrice
    obtain ⟨-, rfl⟩ := hPrice
    simp only [JointPlan.plannedWork, List.length_map]
    rw [← requestSampler_eq_plannedSamplerWork hPrime]
    rfl

end BinaryJoltQed.Full
