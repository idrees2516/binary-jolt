import BinaryJoltQed.Spec.Full.Epoch1.BaseAdmission

/-!
# The levels of the selected plan

Header admission equates the plan to the planner's result, rebound to the M pointer. It says
nothing about the plan's own levels. Rust rejects a plan whose first level is missing or does not
start at the bit cube, and a shared-record plan alongside Xbigint records. This module states
those two checks as a predicate on the shape and proves them for today's instance, given one
planner law. Rust also compares the plan's dimensions with the integer layout that it builds
from the plan. That comparison relates the plan to the layout, so it is a separate predicate,
`Shape.PlanLayoutChecked` in `Spec/Full/Epoch1/PlanLayout.lean`.

## Main definitions

* `Shape.PlanShaped`: two checks on the plan alone. The levels form an admitted chain, and a
  shared-record plan has no Xbigint records.
* `Shape.PlanHeaderAdmitted`: header admission together with `Shape.PlanShaped`.
* `PlannerLevelsLaw`: the planner selects only plans whose levels form an admitted chain.

## Main results

* `firstLevel_of_levelsAdmitted`: an admitted chain has a first level at the bit cube.
* `levelsAdmitted_rebindPlan`: rebinding to the M pointer keeps the levels admitted.
* `levelsAdmitted_of_jointPlanOf`: the verifier's plan has admitted levels under the planner law.
* `shapeOf_planShaped_of_instance`: today's instance gives a shape with a shaped plan.
* `shapeOf_planHeaderAdmitted_of_instance`: today's instance passes both checks.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open Bytecode

/-- **The plan passes two of Rust's checks that read the plan alone.** The levels form an
admitted chain from the bit cube, so there is a first level and it starts at `logN` bits. A
shared-record plan comes with no Xbigint records.

Read `s.PlanShaped`. Each clause holds for every plan in `s.plan`, so a shape without a plan
satisfies it. The predicate does not tie `logRecords`, `logN` or the shared width to the layout.
Rust's comparison with the layout is `Shape.PlanLayoutChecked`.

`crates/binary-jolt-verifier/src/bitz/prepared.rs::PinnedArithmetic::from_layout` -/
structure Shape.PlanShaped (s : Shape) : Prop where
  /-- The levels form an admitted chain from the bit cube. -/
  levels : ∀ plan ∈ s.plan, plan.levelsAdmitted s.configuration.xbigint = true
  /-- A shared-record plan has no Xbigint records. -/
  shared : ∀ plan ∈ s.plan, plan.sharedWidth.isSome → Full.Epoch1.bigintReserved s.records = 0

/-- **Header admission with the plan's two own checks.** The shape passes header admission. Its
plan's levels form an admitted chain, and a shared-record plan has no Xbigint records.

Read `s.PlanHeaderAdmitted mirrors`. The comparison with the layout is not part of it:
`Shape.PlanLayoutAdmitted` adds it.

`crates/binary-jolt-verifier/src/bitz/prepared.rs::PinnedArithmetic::from_layout` -/
structure Shape.PlanHeaderAdmitted (mirrors : Full.Epoch1.Mirrors) (s : Shape) : Prop
    extends s.HeaderAdmitted mirrors, s.PlanShaped

/-- **An admitted chain has a first level at the bit cube.** This is the level check of Rust:
the first level exists and has `logN` bits.

Read `firstLevel_of_levelsAdmitted admitted`.

`crates/binary-jolt-verifier/src/bitz/prepared.rs::PinnedArithmetic::from_layout` -/
theorem firstLevel_of_levelsAdmitted {plan : _root_.BinaryJoltQed.Full.JointPlan} {xbigint : Bool}
    (admitted : plan.levelsAdmitted xbigint = true) :
    plan.levels.head?.map (·.n) = some plan.logN := by
  unfold _root_.BinaryJoltQed.Full.JointPlan.levelsAdmitted at admitted
  simp only [Bool.and_eq_true] at admitted
  obtain ⟨⟨⟨⟨⟨_, nonempty⟩, _⟩, chain⟩, _⟩, _⟩ := admitted
  match levels : plan.levels, nonempty, chain with
  | [], nonempty, _ => simp [levels] at nonempty
  | [level], _, chain =>
    simp only [_root_.BinaryJoltQed.Full.levelChain, Bool.and_eq_true, beq_iff_eq] at chain
    simp [chain.1.1]
  | level :: next :: rest, _, chain =>
    simp only [_root_.BinaryJoltQed.Full.levelChain, Bool.and_eq_true, beq_iff_eq] at chain
    simp [chain.1.1.1]

/-- **Rebinding to the M pointer keeps the levels admitted.** Rebinding changes only the pointer
chunk count and the committed bits. -/
theorem levelsAdmitted_rebindPlan {mirrors : Full.Epoch1.Mirrors} {logT : ℕ}
    {entries : Full.Epoch1.RecordEntries} {widths : List ℕ}
    {plan : _root_.BinaryJoltQed.Full.JointPlan} {xbigint : Bool} :
    (rebindPlan mirrors logT entries widths plan).levelsAdmitted xbigint =
      plan.levelsAdmitted xbigint := rfl

/-- **The planner selects only plans whose levels form an admitted chain.** This is a law of the
planner mirror, not a field of `Full.Epoch1.Mirrors`.

Read `PlannerLevelsLaw mirrors`. For each configuration, trace exponent and capacity header, a
selected plan has admitted levels.

`crates/binary-jolt-verifier/src/bitz/plan/geometry.rs::checked_levels`,
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::check_schedule_exponent` -/
def PlannerLevelsLaw (mirrors : Full.Epoch1.Mirrors) : Prop :=
  ∀ cfg logT entries plan, mirrors.plan cfg logT entries = some (some plan) →
    plan.levelsAdmitted cfg.xbigint = true

/-- **The plan of the planner law has admitted levels.** The verifier's plan is the planner's
plan, possibly rebound to the M pointer, and rebinding keeps the levels.

Read `levelsAdmitted_of_jointPlanOf law mem`. `mem` says `plan` is the verifier's plan. -/
theorem levelsAdmitted_of_jointPlanOf {mirrors : Full.Epoch1.Mirrors}
    (law : PlannerLevelsLaw mirrors)
    {cfg : Configuration} {logT : ℕ} {entries : Full.Epoch1.RecordEntries}
    {placement : _root_.BinaryJoltQed.Full.Placement} {plan : _root_.BinaryJoltQed.Full.JointPlan}
    (mem : plan ∈ (jointPlanOf mirrors cfg logT entries placement).getD none) :
    plan.levelsAdmitted cfg.xbigint = true := by
  unfold jointPlanOf at mem
  split at mem
  · simp at mem
  · split at mem
    · rename_i selected chosen
      have admitted := law _ _ _ _ chosen
      split at mem <;> simp only [Option.getD_some, Option.mem_def, Option.some.injEq] at mem
        <;> subst mem
      · exact levelsAdmitted_rebindPlan.trans admitted
      · exact admitted
    · simp at mem

/-- Today's instance has no Xbigint records. -/
theorem bigintReserved_of_instance {core : Spec.Epoch1.Shape} (i : Spec.Epoch1.Instance core) :
    Full.Epoch1.bigintReserved core.records = 0 := by
  simp [Full.Epoch1.bigintReserved, bigintCapacity_eq_zero i.scope (enabled_of_instance i)]

/-- **Today's instance gives a shape with a shaped plan.** The shape carries the plan of
`fullPlan`. Its levels are admitted by the planner law, and today's instance has no Xbigint
records.

Read `shapeOf_planShaped_of_instance law i`. `law` is the planner law on the mirrors. -/
theorem shapeOf_planShaped_of_instance {mirrors : Full.Epoch1.Mirrors}
    {core : Spec.Epoch1.Shape} (law : PlannerLevelsLaw mirrors) (i : Spec.Epoch1.Instance core) :
    (shapeOf core (fullPlacement core) (fullPlan mirrors core)).PlanShaped where
  levels plan mem := by
    have plain : (shapeOf core (fullPlacement core) (fullPlan mirrors core)).plan =
        fullPlan mirrors core := rfl
    rw [plain, fullPlan] at mem
    exact levelsAdmitted_of_jointPlanOf (placement := fullPlacement core) law mem
  shared _ _ _ := bigintReserved_of_instance i

/-- **Today's instance passes header admission with a shaped plan.** This adds the planner law
to the premises of `shapeOf_headerAdmitted_of_instance`.

Read `shapeOf_planHeaderAdmitted_of_instance law i integerRects placementChosen present`. The
last three premises are those of `shapeOf_headerAdmitted_of_instance`. -/
theorem shapeOf_planHeaderAdmitted_of_instance {mirrors : Full.Epoch1.Mirrors}
    {core : Spec.Epoch1.Shape} (law : PlannerLevelsLaw mirrors) (i : Spec.Epoch1.Instance core)
    (integerRects : (fullPlacement core).integerRects.map Full.Rect.logCells =
      (fullPlacement core).integerSegments)
    (placementChosen : mirrors.choosePlacement core.configuration core.logT core.logKRam.toNat
      core.logKBytecode core.records.reserved = some (fullPlacement core))
    (present : (jointPlanOf mirrors core.configuration core.logT core.records.reserved
      (fullPlacement core)).isSome = true) :
    (shapeOf core (fullPlacement core) (fullPlan mirrors core)).PlanHeaderAdmitted mirrors :=
  { shapeOf_headerAdmitted_of_instance i integerRects placementChosen present,
    shapeOf_planShaped_of_instance law i with }

end BinaryJoltQed.Spec.Full.Epoch1
