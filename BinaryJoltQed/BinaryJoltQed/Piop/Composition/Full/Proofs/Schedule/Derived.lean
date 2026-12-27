import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Derived
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.AdmittedShape

/-!
# The derived facts and the ledger shape agree

This file reads the definitions of `Defs/Schedule/Derived.lean` in words and checks them against
the stage table and the ledger.

* Each derived fact has a lemma that says when it holds.
* The Keccak and advice sections are empty exactly when the stage table skips their stages.
* Xbigint's registration section is the stand-in records' registration when its stage runs, and
  empty otherwise. That list is empty exactly when the stage is skipped only if the stand-in
  records list a class whenever Xbigint has records (`registration_events_eq_nil`).
* The Xbigint front, the shared ticks and the auxiliary commitment agree. Under Xbigint they need
  the premise that ties the stand-in plan of the Xbigint front to the joint plan.
* At a plain shape the ledger shape is plain, its base reads only today's shape, and the facts of
  Keccak and Xbigint are off. With an admitted instance of today's shape its schedule is today's.

## Premises

The base of the ledger shape comes from the shape (`Shape.ledgerBase`), so its M front is the
shape's M front (`ledgerBase_front`). The stand-in plan of the Xbigint front must match the joint
plan for the shared ticks and the auxiliary commitment to agree under Xbigint (`FrontMatches`).
Without Xbigint that premise is empty (`frontMatches_of_xbigint_eq_false`). No result about the
full ledger needs an admitted instance of today's shape.

Today's ledger shape `ReplayShape.ofShape` reads an admitted instance of today's shape and falls
back to the base shape without one. Only the comparison with it (`ledgerBase_eq_ofShape`,
`ledgerShape_schedule_of_plain`) therefore takes an admitted instance, on today's domain.

## Main results

* `derivedFacts_xbigintArithmetic`, `derivedFacts_sharedTicks`, `derivedFacts_auxiliary`,
  `derivedFacts_portFamilies`, `derivedFacts_columnClosure`: each fact in words.
* `registration_events`, `registration_events_eq_nil_of_skip`, `registration_events_eq_nil`,
  `keccak_events_eq_nil`, `advice_events_eq_nil`: the add-on sections.
* `ledgerBase_front`, `xbigintArithmetic_agrees`, `sharedTicks_agrees`, `auxiliary_agrees`: the
  facts against the ledger.
* `ledgerShape_plain`, `ledgerBase_of_plain`, `derivedFacts_of_plain`: the plain case.
* `ledgerBase_eq_ofShape`, `ledgerShape_schedule_of_plain`: today's ledger, on today's domain.
-/

noncomputable section

namespace BinaryJoltQed.Spec.Full.Epoch1

open Piop.Composition.Full.Schedule (DerivedFacts familyOccupied Stage LedgerSection PlainShape
  occupied_eq_false)
open Piop.Ledger.Full (FullShape KeccakPartition KeccakShape BigintRecords lift)
open Piop.Ledger.Epoch1 (ReplayShape FrontShape WhirDraw)
open Piop.Composition.Full.Schedule.Stage (runs condition)
open Piop.Composition.Full.Schedule (Condition)
open private AdmittedShape.table AdmittedShape.selected from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.AdmittedShape

variable (s : Shape) (inputs : LedgerInputs)

/-! ### The facts in words -/

/-- **Xbigint has an arithmetic front** exactly when Xbigint is on and the shape has a joint
plan. -/
theorem derivedFacts_xbigintArithmetic :
    s.derivedFacts.xbigintArithmetic = true ↔
      s.configuration.xbigint = true ∧ s.plan.isSome = true := by
  simp [Shape.derivedFacts]

/-- **The Keccak chain shares ticks with the front** exactly when Keccak is occupied and the
front's exponent forest has a layer. -/
theorem derivedFacts_sharedTicks :
    s.derivedFacts.sharedTicks = true ↔ familyOccupied s .keccak = true ∧ 0 < s.frontLayers := by
  simp [Shape.derivedFacts]

/-- **The front has an auxiliary commitment** exactly when its plan has more than one level.
Under Xbigint the plan is the joint plan. Otherwise it is the M plan, whose auxiliary variables
exist. -/
theorem derivedFacts_auxiliary :
    s.derivedFacts.auxiliary = true ↔
      (s.configuration.xbigint = true ∧ ∃ plan ∈ s.plan, plan.multilevel = true) ∨
        (s.configuration.xbigint = false ∧
          ∃ plan ∈ s.mPlan, (Piop.Ledger.auxiliaryVariables plan).isSome = true) := by
  unfold Shape.derivedFacts Shape.frontAuxiliary
  cases hx : s.configuration.xbigint
  · cases hm : s.mPlan <;> simp
  · cases hp : s.plan <;> simp

/-- **The port parameters are drawn** exactly when a Keccak, Xbigint or crossing family has
records. -/
theorem derivedFacts_portFamilies :
    s.derivedFacts.portFamilies = true ↔
      ∃ k ∈ ([.keccak, .bigint, .straddleLoad, .straddleStore] : List _root_.BinaryJoltQed.Full.FamilyKind),
        familyOccupied s k = true := by
  simp [Shape.derivedFacts]

/-- **The cycle reduction closes through the column opening** exactly when some family has
records and the committed sheets exceed the native trace sheets. -/
theorem derivedFacts_columnClosure :
    s.derivedFacts.columnClosure = true ↔
      s.familyRecords = true ∧
        s.core.placement.nativeLogSheets s.logKBytecode s.logKRam.toNat < s.placement.logSheets := by
  unfold Shape.derivedFacts Shape.sheetsGrow
  simp only [Bool.and_eq_true, decide_eq_true_eq]

/-! ### The add-on sections -/

/-- **Xbigint's registration section** lists the registration of the stand-in records when the
stage table runs Xbigint's registration, and nothing otherwise. -/
theorem registration_events :
    LedgerSection.registration.events (s.ledgerShape inputs) =
      if Stage.bigintRegistration.runs s.derivedFacts s then inputs.bigint.registrationEvents
      else [] := by
  simp only [LedgerSection.events, FullShape.registrationEvents, Shape.ledgerShape, Stage.runs,
    Stage.condition, Condition.holds]
  cases familyOccupied s .bigint <;> rfl

/-- **Xbigint's registration section is empty when the stage table skips it.** -/
theorem registration_events_eq_nil_of_skip
    (skip : Stage.bigintRegistration.runs s.derivedFacts s = false) :
    LedgerSection.registration.events (s.ledgerShape inputs) = [] := by
  simp [registration_events, skip]

/-- **Xbigint's registration section is empty exactly when the stage table skips it**, when the
stand-in records list a class whenever Xbigint has records.

The premise holds in Rust: the classes are the present Xbigint classes, and a listed Xbigint
record type is a present class. A registration with a class draws its gather coefficients, so
the section is not empty.
`crates/binary-jolt-verifier/src/statement/bigint.rs::FamilyDescriptor::with_bigint_counts` -/
theorem registration_events_eq_nil
    (classes : familyOccupied s .bigint = true → inputs.bigint.classes ≠ []) :
    LedgerSection.registration.events (s.ledgerShape inputs) = [] ↔
      Stage.bigintRegistration.runs s.derivedFacts s = false := by
  have runs : Stage.bigintRegistration.runs s.derivedFacts s = familyOccupied s .bigint := rfl
  rw [registration_events, runs]
  rcases Bool.eq_false_or_eq_true (familyOccupied s .bigint) with h | h
  · have nonempty := classes h
    simp only [h, ite_true, BigintRecords.registrationEvents, List.append_eq_nil_iff,
      Bool.true_eq_false, iff_false, not_and]
    intro _
    cases hc : inputs.bigint.classes with
    | nil => exact absurd hc nonempty
    | cons c cs =>
      simp [Piop.Ledger.Full.plainLinear, Piop.Ledger.Full.draw, Piop.Ledger.group,
        Piop.Ledger.GroupKind.len, Piop.Ledger.Epoch1.coordinates]
  · simp [h]

/-- **The Keccak section is empty** exactly when the stage table skips the Keccak RAM gathers,
that is, when Keccak is not occupied. -/
theorem keccak_events_eq_nil :
    LedgerSection.keccak.events (s.ledgerShape inputs) = [] ↔
      Stage.keccakRam.runs s.derivedFacts s = false := by
  simp only [LedgerSection.events, FullShape.keccakEvents, Shape.ledgerShape, Stage.runs,
    Stage.condition, Condition.holds]
  rcases Bool.eq_false_or_eq_true (familyOccupied s .keccak) with h | h <;>
    simp [h, KeccakShape.ramEvents, Piop.Ledger.Full.plainLinear, Piop.Ledger.Full.draw,
      Piop.Ledger.group, Piop.Ledger.GroupKind.len, Piop.Ledger.Epoch1.coordinates]

/-- **The advice section is empty** exactly when the stage table skips the advice reduction,
that is, when the shape has no advice. -/
theorem advice_events_eq_nil :
    LedgerSection.advice.events (s.ledgerShape inputs) = [] ↔
      Stage.adviceReduction.runs s.derivedFacts s = false := by
  simp only [LedgerSection.events, FullShape.adviceEvents, Shape.ledgerShape, Stage.runs,
    Stage.condition, Condition.holds]
  cases s.advice <;> simp [Piop.Ledger.Full.AdviceShape.reductionEvents]

/-! ### The facts against the ledger -/

/-- **The ledger has an Xbigint front** exactly when the fact `xbigintArithmetic` holds. -/
theorem xbigintArithmetic_agrees :
    ((s.ledgerShape inputs).xbigint && (s.ledgerShape inputs).arithmetic.isSome) =
      s.derivedFacts.xbigintArithmetic := by
  simp only [Shape.ledgerShape, Shape.arithmeticFront, Shape.derivedFacts]
  rcases Bool.eq_false_or_eq_true s.configuration.xbigint with hx | hx <;>
    rcases Bool.eq_false_or_eq_true s.plan.isSome with hp | hp <;> simp [hx, hp]

/-- **The base's front is the shape's M front.** It carries the M plan and the declared M
capacities. Its sampler run and auxiliary opening are zero, as in `ReplayShape.ofShape`. -/
theorem ledgerBase_front :
    s.ledgerBase.front =
      s.mPlan.map fun plan => ⟨plan, s.core.integerCapacity, ⟨0, 0⟩, 0, []⟩ := by
  simp only [Shape.ledgerBase, ReplayShape.front, Shape.mTable, Shape.mPlan]
  cases hp : s.core.placement.integer <;> cases hb : s.core.bitzPlan <;>
    simp [Piop.Composition.Epoch1.CrossingRegistration.AdmittedShape.frontOf] <;>
    cases s.configuration.m <;> rfl

/-- **The premises that tie the ledger's Xbigint front to the shape.** Under Xbigint the stand-in
front has the joint plan's forest layers and auxiliary commitment. Without Xbigint the premises
are empty, since the base's M front comes from the shape (`frontMatches_of_xbigint_eq_false`). -/
structure FrontMatches : Prop where
  /-- Under Xbigint the stand-in front has the joint plan's forest layers. -/
  layers : s.configuration.xbigint = true →
    Piop.Ledger.Full.forestLayers inputs.arithmetic = (s.plan.map (·.forestLayers)).getD 0
  /-- Under Xbigint the stand-in front has an auxiliary commitment exactly with several levels. -/
  auxiliary : s.configuration.xbigint = true →
    inputs.arithmetic.auxiliary = (s.plan.map (·.multilevel)).getD false

/-- **Without Xbigint the ledger's front matches the shape** for any stand-in inputs. -/
theorem frontMatches_of_xbigint_eq_false (off : s.configuration.xbigint = false) :
    FrontMatches s inputs :=
  ⟨fun on => absurd (off.symm.trans on) Bool.false_ne_true,
    fun on => absurd (off.symm.trans on) Bool.false_ne_true⟩

/-- **The ledger's shared ticks are the fact `sharedTicks`**, when the ledger's front matches the
shape. -/
theorem sharedTicks_agrees (front : FrontMatches s inputs) :
    (s.ledgerShape inputs).sharedTicks = s.derivedFacts.sharedTicks := by
  unfold FullShape.sharedTicks FullShape.front
  simp only [Shape.ledgerShape, Shape.derivedFacts, Shape.frontLayers]
  rcases Bool.eq_false_or_eq_true (familyOccupied s .keccak) with hk | hk
  swap
  · simp [hk]
  rcases Bool.eq_false_or_eq_true s.configuration.xbigint with hx | hx
  swap
  · simp only [hk, hx]
    rw [ledgerBase_front s]
    cases s.mPlan <;> simp [mForestLayers, Piop.Ledger.Full.forestLayers]
    exact decide_eq_decide.mpr Iff.rfl
  · -- The forest layers read only the plan, which the shape's capacities leave alone.
    have layers : Piop.Ledger.Full.forestLayers
        { inputs.arithmetic with capacities := s.core.integerCapacity } =
          (s.plan.map (·.forestLayers)).getD 0 := front.layers hx
    simp only [hk, hx, Shape.arithmeticFront, Shape.derivedFacts]
    cases hp : s.plan <;> simp_all

/-- **The ledger's front has an auxiliary commitment** exactly when the fact `auxiliary` holds,
when the ledger's front matches the shape. -/
theorem auxiliary_agrees (front : FrontMatches s inputs) :
    ((s.ledgerShape inputs).front.map FrontShape.auxiliary).getD false =
      s.derivedFacts.auxiliary := by
  unfold FullShape.front
  simp only [Shape.ledgerShape, Shape.derivedFacts, Shape.frontAuxiliary]
  rcases Bool.eq_false_or_eq_true s.configuration.xbigint with hx | hx
  swap
  · simp only [hx]
    rw [ledgerBase_front s]
    cases s.mPlan <;> simp [FrontShape.auxiliary]
  · -- The auxiliary flag reads only the plan, which the shape's capacities leave alone.
    have auxiliary : FrontShape.auxiliary
        { inputs.arithmetic with capacities := s.core.integerCapacity } =
          (s.plan.map (·.multilevel)).getD false := front.auxiliary hx
    simp only [Shape.arithmeticFront, Shape.derivedFacts, hx]
    cases hp : s.plan <;> simp_all

/-! ### The plain case -/

section Plain

variable {core : Spec.Epoch1.Shape} {placement : _root_.BinaryJoltQed.Full.Placement}
  {plan : Option _root_.BinaryJoltQed.Full.JointPlan}

/-- **At a plain shape the ledger shape is plain**: Keccak, Xbigint, the advice and the binary
products are off. The products are off because Zbc and Xgf128 are. -/
theorem ledgerShape_plain (plain : PlainShape (shapeOf core placement plan)) :
    ((shapeOf core placement plan).ledgerShape inputs).Plain := by
  have keccak := occupied_eq_false (k := .keccak) plain.enabled plain.xkeccak
  have bigint := occupied_eq_false (k := .bigint) plain.enabled plain.xbigint
  have gf := occupied_eq_false (k := .gfMultiply) plain.enabled plain.xgf128
  have cl := occupied_eq_false (k := .carrylessMultiply) plain.enabled plain.zbc
  exact ⟨plain.xkeccak, plain.xbigint, by simp [Shape.ledgerShape, keccak],
    by simp [Shape.ledgerShape, bigint], by simp [Shape.ledgerShape],
    by simp [Shape.ledgerShape, Shape.ledgerBase, Shape.product, gf],
    by simp [Shape.ledgerShape, Shape.ledgerBase, Shape.product, cl]⟩

/-- **At a plain shape the base reads only today's shape.** Two full placements that project to
today's placement give the same base, whatever the plans. No admitted instance is needed. The
binary products are absent and the program is public, so the base never reads the binary pointer
or a key. -/
theorem ledgerBase_of_plain {placement' : _root_.BinaryJoltQed.Full.Placement}
    {plan' : Option _root_.BinaryJoltQed.Full.JointPlan}
    (plain : PlainShape (shapeOf core placement plan))
    (projects : basePlacement placement = core.placement)
    (projects' : basePlacement placement' = core.placement) :
    (shapeOf core placement plan).ledgerBase = (shapeOf core placement' plan').ledgerBase := by
  have plain' : PlainShape (shapeOf core placement' plan') :=
    ⟨plain.zbc, plain.xgf128, plain.xkeccak, plain.xbigint, plain.enabled, plain.publicProgram,
      plain.noAdvice⟩
  have gf := occupied_eq_false (k := .gfMultiply) plain.enabled plain.xgf128
  have cl := occupied_eq_false (k := .carrylessMultiply) plain.enabled plain.zbc
  have gf' := occupied_eq_false (k := .gfMultiply) plain'.enabled plain'.xgf128
  have cl' := occupied_eq_false (k := .carrylessMultiply) plain'.enabled plain'.zbc
  have logSheets : placement.logSheets = placement'.logSheets :=
    congrArg Spec.Placement.logSheets (projects.trans projects'.symm)
  simp only [Shape.ledgerBase, Shape.mTable, Shape.mFamilyClaims, Shape.mWindows, Shape.mLayout,
    Shape.crossingDimension, Shape.crossingRanks, Shape.crossingDeferred, Shape.crossingGeometry,
    Shape.product, Shape.committedImage, gf, cl, gf', cl', shapeOf_core projects,
    shapeOf_core projects', shapeOf_placement, shapeOf_program, logSheets]
  -- The remaining fields read `shapeOf` projections, which reduce to `core` on both sides.
  rfl

/-- **At a plain shape with an admitted instance, the base is today's ledger shape** with no
image words. Today's ledger shape reads the image words of an arbitrary instance. A public
program has no image, so the schedule never reads them (`schedule_logImageWords`). -/
theorem ledgerBase_eq_ofShape {s : Shape} (plain : PlainShape s)
    (admitted : Nonempty (Spec.Epoch1.Instance s.core)) :
    s.ledgerBase = { ReplayShape.ofShape s.core with logImageWords := 0 } := by
  have gf := occupied_eq_false (k := .gfMultiply) plain.enabled plain.xgf128
  have cl := occupied_eq_false (k := .carrylessMultiply) plain.enabled plain.zbc
  have image : s.committedImage = none := by
    have mode := plain.publicProgram
    unfold Shape.committedImage
    cases hp : s.program with
    | publicProgram => rfl
    | committed key => rw [hp] at mode; cases mode
  rw [ReplayShape.ofShape, dite_eq_left_of_eq_true (eq_true admitted)]
  generalize Classical.choice admitted = i
  simp only [Shape.ledgerBase, Piop.Composition.Epoch1.CrossingRegistration.AdmittedShape.replay,
    Shape.product, gf, cl, image, Option.getD_none, Option.isSome_none]
  congr 1
  · simp only [Shape.mTable, AdmittedShape.table, AdmittedShape.selected]
    cases s.core.placement.integer <;> cases s.core.bitzPlan <;> rfl
  · simp only [Shape.mFamilyClaims, AdmittedShape.selected]
    cases s.core.placement.integer <;> cases s.core.bitzPlan <;> rfl

/-- **The schedule of an uncommitted shape does not read its image words.** -/
theorem schedule_logImageWords (shape : ReplayShape) (uncommitted : shape.committed = false)
    (n : ℕ) : { shape with logImageWords := n }.schedule = shape.schedule := by
  cases shape
  subst uncommitted
  rfl

/-- **Today's ledger shape is uncommitted.** -/
theorem ofShape_committed (core : Spec.Epoch1.Shape) :
    (ReplayShape.ofShape core).committed = false := by
  unfold ReplayShape.ofShape
  split <;> rfl

/-- **At a plain shape the full ledger is today's ledger**, once the full placement projects to
today's placement and today's shape has an admitted instance.

The instance is a premise of the comparison only. Without one, today's ledger shape falls back to
the base shape with no M table and no crossing, while the full ledger reads them from the shape.
The full ledger itself needs no instance (`ledgerBase_of_plain`). -/
theorem ledgerShape_schedule_of_plain (plain : PlainShape (shapeOf core placement plan))
    (projects : basePlacement placement = core.placement)
    (admitted : Nonempty (Spec.Epoch1.Instance core)) :
    ((shapeOf core placement plan).ledgerShape inputs).schedule =
      lift (ReplayShape.ofShape core).schedule := by
  rw [FullShape.schedule_eq_of_plain (ledgerShape_plain inputs plain)]
  show lift (shapeOf core placement plan).ledgerBase.schedule = _
  have admitted' : Nonempty (Spec.Epoch1.Instance (shapeOf core placement plan).core) := by
    rwa [shapeOf_core projects]
  rw [ledgerBase_eq_ofShape plain admitted', schedule_logImageWords _ (ofShape_committed _),
    shapeOf_core projects]

/-- **At a plain shape the facts of Keccak and Xbigint are off.** Only the crossings can place a
port family. -/
theorem derivedFacts_of_plain (plain : PlainShape (shapeOf core placement plan)) :
    let facts := (shapeOf core placement plan).derivedFacts
    facts.xbigintArithmetic = false ∧ facts.sharedTicks = false ∧
      facts.portFamilies = (familyOccupied (shapeOf core placement plan) .straddleLoad ||
        familyOccupied (shapeOf core placement plan) .straddleStore) := by
  have keccak := occupied_eq_false (k := .keccak) plain.enabled plain.xkeccak
  have bigint := occupied_eq_false (k := .bigint) plain.enabled plain.xbigint
  have xbigint : core.configuration.xbigint = false := plain.xbigint
  simp [Shape.derivedFacts, xbigint, keccak, bigint]

end Plain

end BinaryJoltQed.Spec.Full.Epoch1
