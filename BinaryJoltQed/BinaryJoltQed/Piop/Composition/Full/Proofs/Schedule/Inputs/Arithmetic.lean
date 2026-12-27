import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Inputs.Arithmetic
import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.Inputs.Assembly

/-!
# The front premise at the BitZ front from the joint plan

The stage table's facts at the ledger's inputs need the premise `FrontMatches`. It asks two
things of the Xbigint front: its exponent forest has the joint plan's layers, and it has an
auxiliary commitment exactly when the joint plan has several levels. This file proves both for
`Shape.arithmeticInput`.

The auxiliary fact holds outright. The layer fact needs `MFormRecovers`: the joint plan's
levels pass the M version's level check, and its largest row exponent lies in the prime tables'
range. `MFormSchedule.lean` proves it from admission
(`JointPlan.mFormRecovers_of_levelsAdmitted`).

## Main results

* `Full.JointPlan.auxiliary_toFrontShape`: the auxiliary fact for every joint plan.
* `Full.JointPlan.forestLayers_toFrontShape`: the layer fact under `MFormRecovers`.
* `Shape.frontMatches_arithmeticInput`: the premise at the ledger's inputs.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open Piop.Ledger.Epoch1 (FrontShape)
open Piop.Integer (ExponentSchedule)

/-- A plan whose exponent schedule is recovered has the levels and the largest row exponent
that it stores. -/
theorem toExponentSchedule_eq_some {plan : Spec.BitzPlan} {schedule : ExponentSchedule plan.logBits}
    (h : plan.toExponentSchedule = some schedule) :
    Spec.exponentLevels schedule = plan.levels ∧ schedule.maxRowLog = plan.maxRows := by
  unfold Spec.BitzPlan.toExponentSchedule at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨recovered, _, h⟩ := h
  by_cases g : Spec.exponentLevels recovered = plan.levels ∧ recovered.maxRowLog = plan.maxRows
  · have same : recovered = schedule := by simpa [guard, g] using h
    subst same
    exact g
  · simp [guard, g] at h

/-- **The M-form plan of a joint plan has an exponent schedule.** The joint plan's levels pass
the M version's level check, and its largest row exponent lies in 1 to 12.

Admission checks the chain rule on the joint plan (`JointPlan.levelsAdmitted`), and the M
version checks it again in `toExponentSchedule`. `JointPlan.mFormRecovers_of_levelsAdmitted`
proves that the first check gives this fact.

`crates/binary-jolt-verifier/src/bitz/plan/geometry.rs::Level` -/
structure _root_.BinaryJoltQed.Full.JointPlan.MFormRecovers
    (plan : _root_.BinaryJoltQed.Full.JointPlan) : Prop where
  /-- The M version's level check accepts the levels. -/
  schedule : plan.toBitzPlan.toExponentSchedule.isSome
  /-- The largest row exponent indexes a row of the prime tables. -/
  rowRange : 1 ≤ plan.rMax ∧ plan.rMax ≤ 12

/-- **The front of a joint plan has an auxiliary commitment exactly when the joint plan has
several levels.** -/
theorem _root_.BinaryJoltQed.Full.JointPlan.auxiliary_toFrontShape
    (plan : _root_.BinaryJoltQed.Full.JointPlan) (capacities : Fin Verifier.mClassCount → ℕ) :
    (plan.toFrontShape capacities).auxiliary = plan.multilevel := by
  simp only [FrontShape.auxiliary, Full.JointPlan.toFrontShape, Full.JointPlan.toBitzPlan,
    Piop.Ledger.auxiliaryVariables, Full.JointPlan.multilevel]
  rcases plan with ⟨_, _, _, _, _, _, _, _ | ⟨_, _ | ⟨_, _⟩⟩, _, _, _, _⟩ <;> simp

/-- **The front of a joint plan has the joint plan's forest layers**, when the M-form plan has
an exponent schedule. -/
theorem _root_.BinaryJoltQed.Full.JointPlan.forestLayers_toFrontShape
    {plan : _root_.BinaryJoltQed.Full.JointPlan} (recovers : plan.MFormRecovers)
    (capacities : Fin Verifier.mClassCount → ℕ) :
    Piop.Ledger.Full.forestLayers (plan.toFrontShape capacities) = plan.forestLayers := by
  obtain ⟨schedule, hs⟩ := Option.isSome_iff_exists.mp recovers.schedule
  obtain ⟨levels, rows⟩ := toExponentSchedule_eq_some hs
  have length : schedule.nonterminalCount + 1 = plan.levels.length := by
    have := congrArg List.length levels
    simpa [Spec.exponentLevels, ExponentSchedule.levelCount, Full.JointPlan.toBitzPlan]
      using this
  have largest : schedule.maxRowLog = plan.rMax := by
    have := recovers.rowRange
    rw [rows]
    simp only [Spec.BitzPlan.maxRows, Full.JointPlan.toBitzPlan, primeRank]
    omega
  show (plan.toBitzPlan.toExponentSchedule.map fun schedule => schedule.layerCount).getD 0 = _
  rw [hs]
  simp only [Option.map_some, Option.getD_some, ExponentSchedule.layerCount,
    ExponentSchedule.rowLog, largest, Full.JointPlan.forestLayers, Full.JointPlan.multilevel]
  by_cases several : 1 < plan.levels.length
  · have : 0 < schedule.nonterminalCount := by omega
    simp [several, this]
  · have : ¬ 0 < schedule.nonterminalCount := by omega
    simp [several, this]

/-- The front with no plan has no forest layer. -/
theorem forestLayers_emptyFront (capacities : Fin Verifier.mClassCount → ℕ) :
    Piop.Ledger.Full.forestLayers (emptyFront capacities) = 0 := by
  show ((emptyFront capacities).plan.toExponentSchedule.map fun schedule =>
    schedule.layerCount).getD 0 = 0
  cases hs : (emptyFront capacities).plan.toExponentSchedule with
  | none => rfl
  | some schedule =>
    have := congrArg List.length (toExponentSchedule_eq_some hs).1
    simp [Spec.exponentLevels, ExponentSchedule.levelCount, emptyFront] at this

/-- **The front premise holds at the front from the joint plan**, when the shape's joint plan
has an M-form exponent schedule. The parameters of the inputs are free.

Read `s.frontMatches_arithmeticInput parts recovers`. It gives the premise of
`Shape.ledgerInputs_sharedTicks` and `Shape.ledgerInputs_auxiliary`. -/
theorem Shape.frontMatches_arithmeticInput (s : Shape) (parts : LedgerInputParts)
    (recovers : ∀ plan ∈ s.plan, plan.MFormRecovers) :
    FrontMatches s (s.ledgerInputs parts) := by
  rw [s.frontMatches_ledgerInputs_iff]
  refine ⟨fun _ => ?_, fun _ => ?_⟩ <;>
    cases hp : s.plan with
    | none =>
      simp only [Shape.arithmeticInput, hp, Option.map_none, Option.getD_none]
      first
        | exact forestLayers_emptyFront _
        | rfl
    | some plan =>
      simp only [Shape.arithmeticInput, hp, Option.map_some, Option.getD_some]
      first
        | exact plan.forestLayers_toFrontShape (recovers plan hp) _
        | exact plan.auxiliary_toFrontShape _

end BinaryJoltQed.Spec.Full.Epoch1
