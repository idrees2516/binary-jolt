import BinaryJoltQed.Piop.Composition.Defs.SampledArithmetic
import BinaryJoltQed.Piop.Integer.Bridge.Proofs.Arithmetic.Prime

/-!
# The meter of a sampled plan is the meter of its selected schedule

## Main results

* `sampledSchedule_eq`: a schedule that agrees with a sampled plan at a cursor is the schedule
  the plan publishes at that cursor.
* `sampledWork_eq_samplerWork`: the two have the same sampler meter.

These two results record the correspondence with the integer library's schedule. No proof of
the composition uses them.
-/

namespace BinaryJoltQed.Piop.Composition

open Integer Integer.Bridge

variable {stage : IntegerStage} {plan : Spec.BitzPlan} {cursor : LaneCursor}
  {schedule : PrimeSchedule} {choice : Fin 5}

/-- A prime schedule that agrees with a plan with a sampled prime, at the cursor where the prime
phase starts, is the schedule the plan publishes at that cursor.
`crates/binary-jolt-verifier/src/bitz/prime/mod.rs::verify_planned` -/
theorem sampledSchedule_eq (agree : PrimeAgreement stage plan cursor schedule)
    (sampled : plan.prime = .sampled choice) :
    sampledSchedule plan stage.plan.system cursor = schedule := by
  obtain ⟨system, -, rank, reservation, entry, prime⟩ := agree
  obtain ⟨_, _, chosen, _, budget, _, bounded⟩ := schedule
  rw [sampled] at prime
  split at prime
  · exact absurd prime (by simp)
  obtain rfl := Spec.BitzPrime.sampled.inj prime
  subst system rank reservation entry
  simp only [sampledSchedule, sampled, workBudget, Nat.min_eq_left budget,
    Nat.min_eq_left bounded.1, Nat.min_eq_left bounded.2]

/-- **The meter of a sampled plan is the meter of its selected schedule.** Under
`PrimeAgreement`, the meter `sampledWork` computed from the plan, the system and the cursor is
the meter `PrimeSchedule.samplerWork` of the agreeing schedule.
`crates/binary-jolt-verifier/src/bitz/prime/meter.rs::Meter::new` -/
theorem sampledWork_eq_samplerWork (agree : PrimeAgreement stage plan cursor schedule)
    (sampled : plan.prime = .sampled choice) :
    sampledWork plan stage.plan.system cursor = schedule.samplerWork :=
  congrArg PrimeSchedule.samplerWork (sampledSchedule_eq agree sampled)

end BinaryJoltQed.Piop.Composition
