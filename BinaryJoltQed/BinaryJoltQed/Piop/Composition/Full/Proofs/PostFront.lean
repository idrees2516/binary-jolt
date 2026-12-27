import BinaryJoltQed.Piop.Composition.Full.Defs.PostFront
import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.Inputs.Arithmetic
import BinaryJoltQed.Piop.Integer.Exponent.Defs.ProtocolSpec
import BinaryJoltQed.Piop.Integer.Proofs.Front.Cube
import BinaryJoltQed.Piop.Integer.Proofs.Payload

/-!
# The post-front payload is the pinned schedule's payload

The post-front oracles of a shape take the payload's dimension from the ledger
(`Shape.auxiliaryLog`). The front's script commits the payload of the exponent schedule that Rust
pins from the plan. This file shows that the two agree, so the stages after the front read the
payload that the front commits.

* On a plan whose schedule is recovered, the ledger's `auxiliaryVariables` is the schedule's
  `payloadLog` when the schedule has a nonterminal level, and absent otherwise
  (`Spec.BitzPlan.auxiliaryVariables_of_schedule`). Rust computes the same value in
  `aux_log_capacity` (`bitz/plan/geometry.rs::aux_log_capacity`) and rounds
  it up to nine variables in `AuxSource::variables`
  (`crates/binary-jolt-verifier/src/bitz/auxiliary/mod.rs::AuxSource::variables`).
* At every shape the post-front oracles have a payload exactly when the stage table's
  `Shape.frontAuxiliary` holds (`Shape.auxiliaryLog_isSome`).
* So the pinned schedule has an auxiliary commitment exactly when `Shape.frontAuxiliary` holds
  (`Shape.hasAuxiliary_of_frontSchedule`). This needs the schedule to exist: a front plan with
  two levels whose levels form no schedule has `Shape.frontAuxiliary` but no pinned schedule.

## Main results

* `Spec.BitzPlan.auxiliaryVariables_of_schedule`: the ledger's dimension is the schedule's.
* `Shape.auxiliaryLog_of_frontSchedule`: the same at a shape's pinned schedule.
* `Shape.auxiliaryLog_isSome`: the shape has a payload exactly when `frontAuxiliary` holds.
* `Shape.hasAuxiliary_of_frontSchedule`: the pinned schedule has a payload exactly then.
* `Shape.auxBundle_of_frontSchedule`: the payload's oracles are the pinned schedule's.
* `slotTable_answer`: a query of the auxiliary slot is the payload's opening at `slotPoint`.

## Main definitions

* `payloadSlot`: the auxiliary opening's slot read from the payload's oracles.
-/

noncomputable section

namespace BinaryJoltQed.Spec.Full.Epoch1

open Interactive
open Piop.Integer (ExponentSchedule multilinearAt bitValue)
open Piop.Integer.Records (auxiliaryPartialBits boolField)
open Verifier.Transcript (F128)

/-- **The ledger's auxiliary dimension is the schedule's payload dimension.** On a plan whose
exponent schedule is recovered, the ledger's `auxiliaryVariables` is the schedule's `payloadLog`
when the schedule has a nonterminal level, and absent with one level.
`crates/binary-jolt-verifier/src/bitz/plan/geometry.rs::aux_log_capacity` -/
theorem _root_.BinaryJoltQed.Spec.BitzPlan.auxiliaryVariables_of_schedule
    {plan : Spec.BitzPlan} {schedule : ExponentSchedule plan.logBits}
    (h : plan.toExponentSchedule = some schedule) :
    Piop.Ledger.auxiliaryVariables plan =
      if schedule.hasAuxiliary then some schedule.payloadLog else none := by
  unfold Piop.Ledger.auxiliaryVariables
  rw [← (toExponentSchedule_eq_some h).1]
  unfold ExponentSchedule.payloadLog ExponentSchedule.hasAuxiliary Spec.exponentLevels
    ExponentSchedule.levelCount
  generalize schedule.nonterminalCount = m
  rcases m with _ | _ | m <;> simp [List.range_succ_eq_map]

/-- **The shape's payload dimension is its pinned schedule's.** When Rust pins the schedule
`schedule` from the shape's front plan, the shape's payload has the schedule's `payloadLog`
variables when the schedule has a nonterminal level, and there is no payload otherwise. -/
theorem Shape.auxiliaryLog_of_frontSchedule {s : Shape} {n : ℕ} {schedule : ExponentSchedule n}
    (h : s.frontSchedule = some ⟨n, schedule⟩) :
    s.auxiliaryLog = if schedule.hasAuxiliary then some schedule.payloadLog else none := by
  obtain ⟨plan, front, pinned⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨recovered, recovered_eq, same⟩ := Option.map_eq_some_iff.1 pinned
  cases same
  unfold Shape.auxiliaryLog
  rw [front]
  exact Spec.BitzPlan.auxiliaryVariables_of_schedule recovered_eq

/-- **The shape's post-front oracles have a payload exactly when the stage table says the front
commits one.** This holds at every shape: under Xbigint for the joint plan read in the M form,
and otherwise for the M plan.
`crates/binary-jolt-verifier/src/bitz/auxiliary/reduce.rs::AuxDraw::new` -/
theorem Shape.auxiliaryLog_isSome (s : Shape) : s.auxiliaryLog.isSome = s.frontAuxiliary := by
  unfold Shape.auxiliaryLog Shape.frontPlan Shape.frontAuxiliary
  cases s.configuration.xbigint
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases s.mPlan <;> rfl
  · simp only [↓reduceIte]
    cases s.plan with
    | none => rfl
    | some plan => exact Full.JointPlan.auxiliary_toFrontShape plan fun _ => 0

/-- **The pinned schedule has an auxiliary commitment exactly when `frontAuxiliary` holds.**
The premise that Rust pins a schedule is needed: a front plan whose levels form no schedule may
still have two levels. -/
theorem Shape.hasAuxiliary_of_frontSchedule {s : Shape} {n : ℕ} {schedule : ExponentSchedule n}
    (h : s.frontSchedule = some ⟨n, schedule⟩) : schedule.hasAuxiliary = s.frontAuxiliary := by
  rw [← Shape.auxiliaryLog_isSome, Shape.auxiliaryLog_of_frontSchedule h]
  cases schedule.hasAuxiliary <;> rfl

/-- **The shape's payload oracles are the pinned schedule's**, when that schedule has a
nonterminal level: the payload `schedule.AuxiliaryPayload` with the opening
`schedule.auxiliaryInterface` that the front commits. -/
theorem Shape.auxBundle_of_frontSchedule {s : Shape} {n : ℕ} {schedule : ExponentSchedule n}
    (h : s.frontSchedule = some ⟨n, schedule⟩) (aux : schedule.hasAuxiliary = true) :
    s.auxBundle = OracleBundle.of schedule.AuxiliaryPayload schedule.auxiliaryInterface := by
  show auxiliaryBundle s.auxiliaryLog = _
  rw [Shape.auxiliaryLog_of_frontSchedule h, ite_eq_left aux]
  rfl

/-- **A query of the auxiliary slot is the payload's opening at the matching point.** At low
index `b` and high point `u`, the slot's partial $\sum_z \mathrm{eq}(u, z) A(b + 128 z)$ of the
payload `A` of $2^n$ bits, $7 \le n$, is the multilinear extension of `A` at `slotPoint (b, u)`:
the bits of `b` fix the low seven coordinates, and interpolation over the low half at a cube
point keeps one partial.
`crates/binary-jolt-verifier/src/bitz/auxiliary/reduce.rs::AuxDraw::terminal_in` -/
theorem slotTable_answer {n : ℕ} (le : 7 ≤ n) (payload : Fin (2 ^ n) → Bool)
    (query : Fin (2 ^ auxiliaryPartialBits) × (Fin (n - 7) → F128)) :
    multilinearAt query.2 (fun high => boolField (slotTable le payload query.1 high)) =
      multilinearAt (slotPoint query) fun i => bitValue (payload i) := by
  let table : ℕ → F128 := fun i => if h : i < 2 ^ n then bitValue (payload ⟨i, h⟩) else 0
  have key := Piop.Integer.interpolate_partials (show n = 7 + (n - 7) by omega)
    (slotPoint query) table
  let lowIdx : Fin (2 ^ 7) := ⟨query.1.val, query.1.isLt⟩
  have low : Piop.Integer.Records.subPoint (slotPoint query) 0 7 =
      Piop.Integer.Front.vertex lowIdx := by
    funext j
    have hj : j.val < n := by omega
    simp only [Piop.Integer.Records.subPoint, hj, slotPoint, Nat.zero_add, j.isLt,
      Piop.Integer.Front.vertex, lowIdx, ↓reduceDIte]
  have high : Piop.Integer.Records.subPoint (slotPoint query) 7 (n - 7) = query.2 := by
    funext j
    have hj : 7 + j.val < n := by omega
    have hl : ¬ 7 + j.val < 7 := by omega
    simp only [Piop.Integer.Records.subPoint, hj, slotPoint, hl, Nat.add_sub_cancel_left,
      ↓reduceDIte]
  rw [low, high, Piop.Integer.Front.at_vertex] at key
  refine (congrArg (multilinearAt query.2) (funext fun z => ?_)).trans
    (key.trans (congrArg (multilinearAt (slotPoint query)) (funext fun i => ?_)))
  · have fits := slotIndex_lt le query.1 z
    have val : lowIdx.val = query.1.val := rfl
    simp only [table, show (2 : ℕ) ^ 7 = 128 from rfl, val, fits, slotTable, ↓reduceDIte]
    cases payload ⟨query.1.val + 128 * z.val, fits⟩ <;> rfl
  · simp only [table, i.isLt, ↓reduceDIte]

/-- **The auxiliary opening's slot, read from the payload's oracles.** For a payload of $2^n$
bits with $7 \le n$, the slot's data is the payload as a table of partials (`slotTable`), and a
slot query `(b, u)` is answered by one opening query of the payload at `slotPoint (b, u)`. The
law is `slotTable_answer`. This is the map that `Openings.openingWithAuxiliary` takes as its
auxiliary access.
`crates/binary-jolt-verifier/src/bitz/auxiliary/reduce.rs::AuxCommitted::into_pending` -/
def payloadSlot (n : ℕ) (le : 7 ≤ n) :
    OracleMap (payloadBundle n) (Piop.Openings.auxiliarySlot (n - 7)).bundle where
  f := slotTable le
  impl := ⟨fun query => liftM ((payloadInterface n).spec.query (slotPoint query))⟩
  law x query := (slotTable_answer le x query).symm

end BinaryJoltQed.Spec.Full.Epoch1
