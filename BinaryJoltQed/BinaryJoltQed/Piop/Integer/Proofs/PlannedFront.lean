import BinaryJoltQed.Piop.Integer.Proofs.CompleteBind
import BinaryJoltQed.Piop.Integer.Proofs.Stage
import BinaryJoltQed.Piop.Integer.Statements

/-!
# Security of the scheduled integer front

The modular prefix is the only stage with a completeness error. The auxiliary send
and exponent checks preserve its success probability. For soundness the intermediate
language allows arbitrary auxiliary data.

## Main results

* `plannedFront_complete`: the suffix keeps the completeness bound of the modular prefix.
* `bitzFront_sound_of_large_prime`: the front is round-by-round sound when a fixed prime is large.
* `plannedFront_round_by_round_sound` and `plannedFront_knowledge_sound`: the scheduled front is
  round-by-round sound and knowledge sound.
-/

namespace BinaryJoltQed.Piop.Integer

open Interactive Interaction OracleComp
open scoped ENNReal

/-- The planner's rank gives the exact modulus threshold of the scheduled exponent levels. -/
private theorem planned_admits_source (hFits : PrimeScheduleModulusFits)
    {stage : IntegerStage} {schedule : PrimeSchedule}
    (rank : stage.levels.maxRowLog = schedule.rowExponent) (hProth : ProthPrimesPrime)
    (hCount : PublishedPrimeCountBound) :
    stage.levels.AdmitsSource (schedule.source hProth hCount) := by
  cases source : schedule.source hProth hCount with
  | fixed q hPrime hLarge hBound =>
    have output : q ∈ (schedule.source hProth hCount).Outputs := by
      rw [source]
      exact Set.mem_singleton q
    have bound := (hFits schedule hProth hCount q output).2.2
    rw [← rank] at bound
    exact bound
  | sampled interval work =>
    have high : interval.high = modulusHighAt schedule.rank := by
      unfold PrimeSchedule.source at source
      split at source <;> cases source
      rfl
    change interval.high ≤ 2 ^ (128 - stage.levels.maxRowLog)
    rw [high, rank]
    exact le_rfl

/-- The suffix preserves the scheduled modular prefix's completeness bound. -/
theorem plannedFront_complete (hFits : PrimeScheduleModulusFits) : PrimeScheduleFrontComplete := by
  intro stage schedule hProth hCount rank
  have prefixSuccess := prefix_complete stage (schedule.source hProth hCount)
    (planned_admits_source hFits (stage := stage) (schedule := schedule) rank hProth hCount)
  have suffixSuccess := (partials_complete stage).bind (exponentChecks_complete stage)
  exact complete_bind_perfect prefixSuccess suffixSuccess

/-- The scheduled integer front is round-by-round sound when a fixed prime is large. The front
chains the modular prefix, the partial sends and the exponent checks. Its error is the configured
price of that chain. The premise `large` asks that a fixed prime is at least two to the row bound.
Without it a row sum could wrap modulo the prime. A sampled prime needs no premise. -/
theorem bitzFront_sound_of_large_prime (stage : IntegerStage) (source : PrimeSource)
    (large : ∀ prime hPrime hLarge hFits, source = .fixed prime hPrime hLarge hFits →
      2 ^ stage.plan.system.logBound ≤ prime) :
    (Choreo.oracleVerifier (stage.bitzFront source)).rbrSoundness
      stage.inputLanguage stage.outputLanguage
      (configuredError stage.levels stage.sources (bitzFrontProtocolSpec source stage.plan.system)
        (bitzFrontRoundError source stage.plan.system)) := by
  refine (Choreo.rbrSoundness_iff_uniformDraw _ _ _ _).2 ?_
  have suffixSound := sound_bind_uniform stage.sendPartials stage.openPartials
    (partials_round_by_round_sound stage) (exponentChecks_round_by_round_sound stage)
  exact sound_bind_uniform (stage.modularPrefix source) stage.finishFront
    (prefix_round_by_round_sound stage source large) suffixSound

/-- The fixed-prime bound lets the three soundness proofs compose at the two claim languages. -/
theorem plannedFront_round_by_round_sound (hLift : PrimeScheduleFixedLifts) :
    PrimeScheduleFrontRoundByRoundSound := by
  intro stage schedule hProth hCount sameSystem
  let source := schedule.source hProth hCount
  have large : ∀ prime hPrime hLarge hFits, source = .fixed prime hPrime hLarge hFits →
      2 ^ stage.plan.system.logBound ≤ prime := by
    intro prime hPrime hLarge hFits fixed
    rw [← sameSystem]
    exact (hLift schedule hProth hCount prime hPrime hLarge hFits fixed).le
  exact bitzFront_sound_of_large_prime stage source large

/-- The oracles already contain the witness, leaving a unit auxiliary witness. -/
theorem plannedFront_knowledge_sound (hLift : PrimeScheduleFixedLifts) :
    PrimeScheduleFrontKnowledgeSound := by
  intro stage schedule hProth hCount sameSystem
  exact Choreo.rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing
    (plannedFront_round_by_round_sound hLift stage schedule hProth hCount sameSystem)

end BinaryJoltQed.Piop.Integer
