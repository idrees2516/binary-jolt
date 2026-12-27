import BinaryJoltQed.Spec.Full.Epoch1.PlacementAdmitted

/-!
# Header admission of today's instances as full shapes

Today's epoch-1 instance is a full shape with a public program and no advice. Its full placement
is `fullPlacement core` (`Spec.Full.Epoch1.BaseGeometry`). This module builds the plan of today's
shape and reads the full admission checks off what today's instance already checks.

Today's instance checks the record entries, the layout exponents and the compiled geometry, so
`Shape.Admitted` needs no premise. Today's placement check gives every clause of the full placement
check except the M rectangle sizes (`placementValid_of_instance`). The final statement takes that
clause, the mirror's choice of placement and the presence of a plan as named premises.

## Main definitions

* `fullPlan`: the plan that Rust selects for today's shape, `none` on a rejection.

## Main results

* `layout_of_instance`: today's instance passes the layout exponent checks.
* `jointPlanOf_eq_of_reserved_eq_zero`: without M and Xbigint capacities the plan needs no mirror.
* `shapeOf_admitted_of_instance`: today's instance gives an admitted full shape.
* `shapeOf_headerAdmitted_of_instance`: the same shape passes header admission, given the M
  rectangle clause, the mirror's choice of placement and the presence of the plan.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open Bytecode Verifier

/-! ### The plan of today's shape -/

/-- The joint plan that Rust selects for today's shape, rebound to `fullPlacement core`. It is
`none` when Rust rejects the header or selects no plan.

Read `fullPlan mirrors core`. Without M and Xbigint capacities it is `none` for every mirror.

`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_present_with` -/
def fullPlan (mirrors : Full.Epoch1.Mirrors) (core : Spec.Epoch1.Shape) :
    Option _root_.BinaryJoltQed.Full.JointPlan :=
  (jointPlanOf mirrors core.configuration core.logT core.records.reserved
    (fullPlacement core)).getD none

/-- The plan clause holds as soon as Rust's planner does not reject the header. -/
theorem jointPlanOf_eq_fullPlan {mirrors : Full.Epoch1.Mirrors} {core : Spec.Epoch1.Shape}
    (present : (jointPlanOf mirrors core.configuration core.logT core.records.reserved
      (fullPlacement core)).isSome = true) :
    jointPlanOf mirrors core.configuration core.logT core.records.reserved (fullPlacement core) =
      some (fullPlan mirrors core) := by
  obtain ⟨plan, h⟩ := Option.isSome_iff_exists.mp present
  simp [fullPlan, h]

/-- **Without M and Xbigint capacities the planner accepts every header.** It selects no plan,
and no mirror is consulted.

Read `jointPlanOf_eq_of_reserved_eq_zero zero`. `zero` says the capacity header reserves no M and
no Xbigint record.

`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_present_with` -/
theorem jointPlanOf_eq_of_reserved_eq_zero {mirrors : Full.Epoch1.Mirrors} {cfg : Configuration}
    {logT : ℕ} {entries : Full.Epoch1.RecordEntries}
    {placement : _root_.BinaryJoltQed.Full.Placement}
    (zero : Full.Epoch1.integerReserved entries + Full.Epoch1.bigintReserved entries = 0) :
    jointPlanOf mirrors cfg logT entries placement = some none := by
  simp [jointPlanOf, zero]

/-! ### Checks that today's instance already makes -/

/-- A successful `admitLayout` passed the exponent checks. The RAM exponent is in `[5, 32]`, and
the program-table exponent is in `[1, 28]`. -/
private theorem admitLayout_exponents {logT logKBytecode logKRam lowestAddress : ℕ}
    {result}
    (accepted : admitLayout logT logKBytecode logKRam lowestAddress = .ok result) :
    5 ≤ logKRam ∧ 0 < logKBytecode ∧ logKBytecode ≤ 28 ∧ logKRam ≤ 32 := by
  unfold admitLayout at accepted
  have ram : ¬logKRam < 5 := fun h => by
    simp [h, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at accepted
  have bytecode : ¬(logKBytecode = 0 ∨ 28 < logKBytecode) := fun h => by
    simp [ram, h, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at accepted
  have large : ¬32 < logKRam := fun h => by
    simp only [not_or] at bytecode
    simp [ram, bytecode, h, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at accepted
  omega

/-- A successful `admitBase` passed the layout exponent checks. The RAM exponent is at least
`minLogRam`, and both exponents are in the range of `Layout::check_domain`.

`crates/binary-jolt-verifier/src/statement.rs::check_layout`,
`crates/binary-jolt-arith/src/layout.rs::Layout::check_domain` -/
theorem layout_of_admitBase {configuration : Configuration}
    {statement : ConfiguredStatement configuration} {logT logKRam : ℕ} {finalPc : UInt64}
    {base : BaseAdmitted configuration}
    (accepted : admitBase statement logT logKRam finalPc = .ok base) :
    Full.minLogRam ≤ logKRam ∧
      Full.layoutExponentsAdmitted statement.program.logKBytecode logKRam = true := by
  unfold admitBase at accepted
  cases layout : admitLayout logT statement.program.logKBytecode logKRam
      statement.program.lowestAddress.toNat <;>
    simp only [layout, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at accepted
  case error => repeat' first | contradiction | split at accepted
  case ok widths =>
    obtain ⟨ram, positive, bytecode, large⟩ := admitLayout_exponents layout
    refine ⟨ram, ?_⟩
    simp only [Full.layoutExponentsAdmitted]
    simp [Full.maxLogBytecode, Full.maxLogKRam, positive, bytecode, large]
    omega

/-- Today's instance passes the layout exponent checks of the full shape.

Read `layout_of_instance i`. Base admission checks the exponents of today's statement. Its
program-table exponent is the shape's.

`crates/binary-jolt-verifier/src/statement.rs::check_layout`,
`crates/binary-jolt-arith/src/layout.rs::Layout::check_domain` -/
theorem layout_of_instance {core : Spec.Epoch1.Shape} (i : Spec.Epoch1.Instance core) :
    Full.minLogRam ≤ core.logKRam.toNat ∧
      Full.layoutExponentsAdmitted core.logKBytecode core.logKRam.toNat = true := by
  have layout := layout_of_admitBase i.checked
  rw [i.bytecode] at layout
  exact layout

/-! ### Today's instances as full shapes -/

/-- **Today's instance gives an admitted full shape.** The shape is `shapeOf core` at the full
placement of today's placement and any plan.

Read `shapeOf_admitted_of_instance i`. Today's instance makes every check of `Shape.Admitted`.
The compiled geometry of `fullPlacement core` follows from `geometry_of_instance`.

`descriptor/domain.rs::RegistrationDescriptor::check_compiled_geometry` -/
theorem shapeOf_admitted_of_instance {core : Spec.Epoch1.Shape}
    {plan : Option _root_.BinaryJoltQed.Full.JointPlan} (i : Spec.Epoch1.Instance core) :
    (shapeOf core (fullPlacement core) plan).Admitted :=
  shapeOf_admitted i.domain.valid i.domain.mode i.domain.capacities i.domain.ram i.domain.bytecode
    i.records (enabled_of_instance i) (layout_of_instance i) (geometry_of_instance i)

/-- **Today's instance gives a full shape that passes header admission.** The shape is
`shapeOf core` at `fullPlacement core` and `fullPlan mirrors core`.

Read `shapeOf_headerAdmitted_of_instance i integerRects placementChosen present`.

* `integerRects` says each M rectangle of today's placement has the size of its full M segment.
  The other clauses of the placement check follow from `placementValid_of_instance`.
* `placementChosen` says Rust's placement mirror selects the full placement.
* `present` says Rust's planner accepts the header. Without M capacities it holds for every
  mirror, by `jointPlanOf_eq_of_reserved_eq_zero`.

The first needs today's advice segments to match the full reservation's. The last two need
laws that tie the mirrors to today's search and planner. `Full.Epoch1.Mirrors` has no laws yet.

`crates/binary-jolt-verifier/src/statement.rs::FamilyDescriptor::with_retained_layout`,
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_present_with` -/
theorem shapeOf_headerAdmitted_of_instance {mirrors : Full.Epoch1.Mirrors}
    {core : Spec.Epoch1.Shape} (i : Spec.Epoch1.Instance core)
    (integerRects : (fullPlacement core).integerRects.map Full.Rect.logCells =
      (fullPlacement core).integerSegments)
    (placementChosen : mirrors.choosePlacement core.configuration core.logT core.logKRam.toNat
      core.logKBytecode core.records.reserved = some (fullPlacement core))
    (present : (jointPlanOf mirrors core.configuration core.logT core.records.reserved
      (fullPlacement core)).isSome = true) :
    (shapeOf core (fullPlacement core) (fullPlan mirrors core)).HeaderAdmitted mirrors :=
  shapeOf_headerAdmitted (shapeOf_admitted_of_instance i)
    (placementValid_of_instance mirrors i integerRects) placementChosen
    (jointPlanOf_eq_fullPlan present)

end BinaryJoltQed.Spec.Full.Epoch1
