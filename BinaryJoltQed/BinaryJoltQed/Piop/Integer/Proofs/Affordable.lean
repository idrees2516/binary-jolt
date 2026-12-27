import BinaryJoltQed.Piop.Integer.Defs.SampledArithmetic

/-!
# When the sampler's work allowance covers one attempt

The abort bounds of Rust's prime sampler (`PrimeScheduleAffordableReturnGt`,
`PrimeScheduleAbortLe`) assume that the meter's allowance after the projection grind is at least
34,612 weight units. The meter starts from the budget minus the schedule's reservation, and the
projection grind costs at most two sponge permutations, 61.2 units. So the allowance covers
one attempt at every lane cursor exactly when the reservation leaves 34,674 units of the budget.

The planner does not check this. It only requires that the reservation plus the expected sampler
charge fit the budget, and the expected charge is at most 22,482 units.

## Main definitions

* `AllowanceCovers`: the plan's reservation leaves 34,674 units of the work budget.
* `SelectedPlanAllowanceCovers`: every selected plan with a sampled prime satisfies it
  (refuted for the capacities `wideCounts` by an evaluation that the kernel does not check:
  `Piop/Integer/Proofs/SelectedCovers.lean`).

## Main results

* `PrimeSchedule.affordable_of_reservation` and `sampledWork_affordable`: the condition gives the
  allowance premise at every cursor.
* `covers_of_affordable`: with a positive projection grind and a full absorb block at entry, the
  allowance premise gives the condition back, so no weaker condition works for every cursor.
* `PrimeSchedule.allowance_lt_of_reservation`: a reservation within 34,612 units of the budget
  leaves too little, whatever the cursor.
-/

open BinaryJoltQed.Piop.Composition (sampledSchedule sampledWork)

namespace BinaryJoltQed.Piop.Integer

namespace PrimeSchedule

variable (s : PrimeSchedule)

/-- The projection grind charges a nonempty absorb and a nonempty squeeze. -/
private theorem grindBytes_ne : grindBytes ≠ 0 := by decide

/-- **The projection grind costs at most two sponge permutations**: one for the absorbed nonce
and one for the squeezed check, at any bounded entry cursor.
`crates/binary-jolt-verifier/src/bitz/prime/meter.rs::Meter::grind` -/
theorem preSampling_le : s.preSampling.1 ≤ 2 * permutationCharge := by
  have bounded := s.entry_bounded
  unfold preSampling
  split
  · exact Nat.zero_le _
  · simp only [LaneCursor.absorb, LaneCursor.squeeze, grindBytes_ne, ↓reduceIte]
    unfold grindBytes laneRate permutationCharge at *
    omega

/-- **A full absorb block makes the projection grind cost exactly two permutations**: with a
positive projection grind and an entry cursor whose absorb position is at the lane rate, the
nonce opens a new block and so does the check.
`crates/binary-jolt-verifier/src/bitz/prime/meter.rs::Meter::grind` -/
theorem preSampling_full (grind : s.projectionGrindBits ≠ 0)
    (full : s.entryCursor.absorbed = laneRate) :
    s.preSampling.1 = 2 * permutationCharge := by
  unfold preSampling
  simp only [grind, LaneCursor.absorb, LaneCursor.squeeze, grindBytes_ne, ↓reduceIte, full]
  unfold grindBytes laneRate permutationCharge
  omega

/-- **A reservation that leaves 34,674 units of the budget covers one sampler attempt**: the
allowance after the projection grind is at least 34,612 weight units, at any entry cursor.
`crates/binary-jolt-verifier/src/bitz/prime/meter.rs::Meter::new` -/
theorem affordable_of_reservation (covers : s.reservation + 34674 ≤ workBudget) :
    34612 * meterScale ≤ s.samplerWork.allowance := by
  have pre := s.preSampling_le
  show 34612 * meterScale ≤ s.initialWork - s.preSampling.1
  unfold initialWork
  unfold meterScale permutationCharge workBudget at *
  omega

/-- **The bound is tight**: with a positive projection grind and an entry cursor at the end of
an absorb block, an allowance of 34,612 weight units requires the reservation to leave 34,674
units of the budget.
`crates/binary-jolt-verifier/src/bitz/prime/meter.rs::Meter::new` -/
theorem reservation_of_affordable (grind : s.projectionGrindBits ≠ 0)
    (full : s.entryCursor.absorbed = laneRate)
    (affordable : 34612 * meterScale ≤ s.samplerWork.allowance) :
    s.reservation + 34674 ≤ workBudget := by
  have pre := s.preSampling_full grind full
  have le := s.reservation_le
  change 34612 * meterScale ≤ s.initialWork - s.preSampling.1 at affordable
  unfold initialWork at affordable
  unfold meterScale permutationCharge workBudget at *
  omega

/-- **The planner's work check does not cover an attempt**: a reservation within 34,612 units of
the budget leaves an allowance below 34,612 weight units at every cursor. The planner accepts
any reservation up to the budget minus the expected sampler charge, which is at most 22,482
units. `crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::ScheduleRequest::select` -/
theorem allowance_lt_of_reservation (short : workBudget < s.reservation + 34612) :
    s.samplerWork.allowance < 34612 * meterScale := by
  change s.initialWork - s.preSampling.1 < 34612 * meterScale
  unfold initialWork
  unfold meterScale workBudget at *
  omega

end PrimeSchedule

/-- **The plan's reservation leaves room for one sampler attempt**: the verifier work other than
the sampler is at most the budget minus 34,674 units, the 34,612 units of one attempt plus at
most 61.2 units of the projection grind. No Rust check enforces it: the planner requires only
that the reservation plus the expected sampler charge fit the budget
(`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::ScheduleRequest::select`), and the
meter rejects only a reservation above the budget
(`crates/binary-jolt-verifier/src/bitz/prime/meter.rs::Meter::new`). -/
def AllowanceCovers (plan : Spec.BitzPlan) : Prop :=
  plan.reservation + 34674 ≤ workBudget

/-- **A plan that leaves room for one attempt gives the allowance premise of the abort bounds**:
the meter `sampledWork` of the plan has at least 34,612 weight units after the projection grind,
for every integer system and every lane cursor at the prime phase.
`crates/binary-jolt-verifier/src/bitz/prime/meter.rs::Meter::new`, called by
`crates/binary-jolt-verifier/src/bitz/prime/mod.rs::verify_branch` -/
theorem sampledWork_affordable {plan : Spec.BitzPlan} (covers : AllowanceCovers plan)
    (system : IntegerSystem) (cursor : LaneCursor) :
    34612 * meterScale ≤ (sampledWork plan system cursor).allowance :=
  (sampledSchedule plan system cursor).affordable_of_reservation
    ((Nat.add_le_add_right (min_le_left plan.reservation workBudget) 34674).trans covers)

/-- **No weaker condition on the plan works for every cursor**: if the plan's projection grind
is positive and its meter has 34,612 weight units at an entry cursor whose absorb position is at
the lane rate, the plan leaves room for one attempt. -/
theorem covers_of_affordable {plan : Spec.BitzPlan} {system : IntegerSystem}
    (grind : (sampledSchedule plan system ⟨laneRate, 0⟩).projectionGrindBits ≠ 0)
    (affordable : 34612 * meterScale ≤ (sampledWork plan system ⟨laneRate, 0⟩).allowance) :
    AllowanceCovers plan := by
  have covered := (sampledSchedule plan system ⟨laneRate, 0⟩).reservation_of_affordable grind
    (min_self laneRate) affordable
  change min plan.reservation workBudget + 34674 ≤ workBudget at covered
  unfold AllowanceCovers
  omega

/-- **Every selected plan with a sampled prime leaves room for one sampler attempt.** Refuted
by Lean's compiled evaluation of the planner, which the kernel does not check. The planner's work
check gives only a reservation up to the budget minus the expected sampler charge
(`PrimeSchedule.allowance_lt_of_reservation` shows that this is not enough). For the capacities
`wideCounts` the evaluation selects a plan with a reservation of 227,716 units; if that selection
holds (`WideCountsSelected`), `not_selectedPlanAllowanceCovers` gives the negation. Those capacities
exceed the bound that admission puts on the M records; `AdmittedSelectedPlanAllowanceCovers`
states the condition under that bound, and `admittedSelectedPlanAllowanceCovers` proves it from
the bound `PrimaryProductsWithin` on the products of the P1 layout, which `primaryProductsWithin`
proves.
`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::ScheduleRequest::select` -/
def SelectedPlanAllowanceCovers : Prop :=
  ∀ (counts : Fin Verifier.mClassCount → ℕ) (plan : Spec.BitzPlan) (choice : Fin 5),
    Spec.selectedPlan counts = some plan → plan.prime = .sampled choice → AllowanceCovers plan

end BinaryJoltQed.Piop.Integer
