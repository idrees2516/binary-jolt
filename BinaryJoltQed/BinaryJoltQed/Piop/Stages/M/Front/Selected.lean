import BinaryJoltQed.Piop.Stages.M.Front.Published

/-!
# The RV64IM integer front at a plan the planner selected

`Rv64imContext.PlannedSource` fixes the prime source to the one Rust's planner gives the plan it
stores, which may be any plan. This file adds the evidence that the planner selected that plan
for admitted capacities (`Rv64imContext.SelectedSource`): M record counts that sum to at most
`2^27`, the bound that admission enforces, with `Spec.selectedPlan` returning the plan
(`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_selected`).

Every such plan with a sampled prime leaves room in the work budget for one sampler attempt. So
the planner's source is affordable, and the completeness error of the front is at most `0.2555`
with no premise on the plan's reservation.

The proof of that room, `Integer.admittedSelectedPlanAllowanceCovers` applied to
`Integer.primaryProductsWithin`, prices the planner's published chains through modules that a
stage module does not import. This file takes it as the named premise `SelectedPlansAffordable`;
`Piop/Integer/Proofs/SelectedFront.lean` discharges it and states the front's bound without it.
That bound still takes the selected source `SelectedSource hProth hCount`, and with it the
hypotheses `ProthPrimesPrime` and `PublishedPrimeCountBound`.

## Main definitions

* `SelectedPlansAffordable`: every selected plan over admitted capacities with a sampled prime
  leaves room for one sampler attempt.
* `Rv64imContext.SelectedSource`: the context's source is the planner's for a plan it selected
  over admitted capacities, and the front's fixed-prime test agrees with the plan's.

## Main statements

* `Rv64imContext.SelectedSource.affordable`: such a source is affordable.
* `Rv64imContext.integerFront_cErrBound_lt_one_of_covers`: the front's completeness error is
  at most `0.2555`, so below one.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open BinaryJoltQed.Piop.Integer
open BinaryJoltQed.Piop.Composition (sampledSchedule)
open scoped ENNReal

/-- **Every plan the planner selects for admitted capacities leaves room for one sampler
attempt**: for M record counts that sum to at most `2^27`, a plan that `Spec.selectedPlan`
returns with a sampled prime has a reservation at most the work budget minus 34,674 units
(`Integer.AllowanceCovers`). Rust does not check this
(`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::ScheduleRequest::select`). It is
`Integer.AdmittedSelectedPlanAllowanceCovers` word for word, and
`Integer.admittedSelectedPlanAllowanceCovers Integer.primaryProductsWithin` proves it; this layer
takes it as a premise because that proof reads the planner's price tables through modules a
stage module does not import. -/
def SelectedPlansAffordable : Prop :=
  ∀ (counts : Fin Verifier.mClassCount → ℕ) (plan : Spec.BitzPlan) (choice : Fin 5),
    ∑ i, counts i ≤ 2 ^ 27 → Spec.selectedPlan counts = some plan →
      plan.prime = .sampled choice → AllowanceCovers plan

namespace Rv64imContext

variable (ctx : Rv64imContext)

/-- **The prime source is the planner's for a plan it selected over admitted capacities.**
Besides the plan and cursor of `PlannedSource`, the M record counts `counts` sum to at most
`2^27` (`Full.Epoch1.mCapacity_le_of_admitted`) and the planner selects `plan` for them
(`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_selected`). The front's fixed-prime
test `D < ⌊log₂ q₀⌋` holds exactly when the plan's prime is fixed: Rust's
planner makes the same test on the same defect bound
(`crates/binary-jolt-verifier/src/bitz/plan/prime.rs:285-292`). Without this field the front
could sample while the plan's prime is fixed, and the reservation of a fixed plan is bounded
only by the budget. -/
structure SelectedSource (hProth : ProthPrimesPrime) (hCount : PublishedPrimeCountBound)
    extends PlannedSource ctx hProth hCount where
  /-- The M record counts of the plan. -/
  counts : Fin Verifier.mClassCount → ℕ
  /-- The counts sum to at most `2^27`, as admission requires. -/
  counts_le : ∑ i, counts i ≤ 2 ^ 27
  /-- The planner selects the plan for the counts. -/
  selected : Spec.selectedPlan counts = some plan
  /-- The front's fixed-prime test agrees with the plan's prime. -/
  fixed_iff : (sampledSchedule plan ctx.front.plan.system cursor).UsesFixedPrime ↔
    plan.prime = .fixed

namespace SelectedSource

variable {ctx} {hProth : ProthPrimesPrime} {hCount : PublishedPrimeCountBound}

/-- **A selected plan leaves room for one sampler attempt**: when the front samples its prime,
the plan's prime is sampled (`fixed_iff`), so the plan leaves room for one attempt
(`SelectedPlansAffordable`). -/
theorem affordable (covers : SelectedPlansAffordable)
    (selected : ctx.SelectedSource hProth hCount) : selected.Affordable := by
  intro sampling
  cases prime : selected.plan.prime with
  | fixed => exact absurd (selected.fixed_iff.mpr prime) sampling
  | sampled choice =>
    exact covers selected.counts selected.plan choice selected.counts_le selected.selected prime

end SelectedSource

/-- **The integer front at a selected plan is complete with error at most `0.2555`**, so below
one, given that selected plans leave room for one sampler attempt
(`SelectedPlansAffordable`). -/
theorem integerFront_cErrBound_lt_one_of_covers {hProth : ProthPrimesPrime}
    {hCount : PublishedPrimeCountBound} (covers : SelectedPlansAffordable)
    (selected : ctx.SelectedSource hProth hCount) :
    ctx.integerFront.cErrBound ≤ 2555 / 10000 ∧ ctx.integerFront.cErrBound < 1 :=
  ⟨ctx.integerFront_cErrBound_le_planned selected.toPlannedSource
      (selected.affordable covers),
    ctx.integerFront_cErrBound_lt_one_planned selected.toPlannedSource
      (selected.affordable covers)⟩

end Rv64imContext

end BinaryJoltQed.Piop.Stages
