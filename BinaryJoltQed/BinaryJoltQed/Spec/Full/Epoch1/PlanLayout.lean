import BinaryJoltQed.Spec.Full.Epoch1.MirrorChoice

/-!
# The plan agrees with the integer layout that Rust builds from it

After the planner selects a plan, Rust builds the integer layout from the plan and the
capacities, in `selected_layout`. `PinnedArithmetic::from_layout` then compares the layout with
the plan. It checks the shared width, the bit dimension, the slot dimension and the first level.
It also rejects a shared layout with Xbigint records. `Shape.PlanShaped` holds only the level
chain and the shared-record check. This module states the full comparison and proves it for
today's instance from two planner laws.

The layout keeps only the four dimensions that the comparison reads. A shared layout takes them
from the plan. A per-class layout counts its slots from the capacities. Its bit dimension comes
from the slot spans and their widening, which stay abstract here: `spanLogBits` stands for
Rust's `SlotSpans::log_bits`.

## Main definitions

* `IntegerLayoutDims`: the dimensions of Rust's integer layout.
* `IntegerLayoutDims.fitsPlan`: the comparison of `PinnedArithmetic::from_layout`.
* `planLayoutOf`: the dimensions of the layout that Rust builds from a plan.
* `PlannerLayoutLaw`: the planner's dimensions agree with the layout's.
* `Shape.PlanLayoutChecked`: the shape's plan passes the comparison.
* `Shape.PlanLayoutAdmitted`: header admission, the plan's levels and the comparison.

## Main results

* `fitsPlan_of_laws`: a planner plan passes the comparison under the two planner laws.
* `shapeOf_planLayoutChecked_of_instance`: today's instance passes the comparison.
* `planLayoutAdmitted_of_laws`: today's instance passes all three, given the mirror laws.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open Bytecode

/-- **The dimensions of Rust's integer layout.** These are the values that the plan comparison
reads.

Read a value `layout`. `layout.logSlots` is the record exponent `m` of the zerocheck.
`layout.logBits` is the bit exponent `n` of the bit query. `layout.sharedWidth` is the row width
exponent of a shared layout, `none` for a per-class layout. `layout.bigint` says a block holds an
Xbigint class.

`crates/binary-jolt-verifier/src/bitz/piop/layout.rs::IntegerLayout::is_bigint`,
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs::IntegerLayout::shared_width`,
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs::IntegerLayout::log_slots`,
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs::IntegerLayout::log_bits` -/
structure IntegerLayoutDims where
  /-- The record exponent of the layout. -/
  logSlots : ℕ
  /-- The bit exponent of the layout. -/
  logBits : ℕ
  /-- The row width exponent of a shared layout. -/
  sharedWidth : Option ℕ
  /-- Some block holds an Xbigint class. -/
  bigint : Bool
  deriving DecidableEq, Repr

/-- **The layout and the plan agree, as Rust checks before it derives the wire shapes.** Rust
rejects the proof shape when one clause fails.

Read `layout.fitsPlan plan`. It is true when all five clauses hold.

* A shared layout holds no Xbigint class.
* The layout and the plan have the same shared width.
* The layout's bit exponent is the plan's `logN`.
* The layout's record exponent is the plan's `logRecords`.
* The plan's first level exists and has the layout's bit exponent.

`crates/binary-jolt-verifier/src/bitz/prepared.rs::PinnedArithmetic::from_layout` -/
def IntegerLayoutDims.fitsPlan (layout : IntegerLayoutDims)
    (plan : _root_.BinaryJoltQed.Full.JointPlan) : Bool :=
  !(layout.sharedWidth.isSome && layout.bigint) &&
    layout.sharedWidth == plan.sharedWidth &&
    layout.logBits == plan.logN &&
    layout.logSlots == plan.logRecords &&
    plan.levels.head?.map (·.n) == some layout.logBits

/-- **The dimensions of the layout that Rust builds from a plan.** A plan with a shared width
gives a shared layout. Its slots are the plan's record exponent, and its bits add the width.
It holds only M classes. A plan without one gives a per-class layout. Its slots cover the
reserved records, and its bits are those of the slot spans.

Read `planLayoutOf entries spanLogBits plan`. `entries` is the capacity header. `spanLogBits` is
the bit exponent of the slot spans of the present classes, which Rust computes with
`SlotSpans::new`.

`crates/binary-jolt-verifier/src/bitz/prepared.rs::selected_layout`,
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs::IntegerLayout::from_shared`,
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs::IntegerLayout::from_bigint_plan`,
`crates/binary-jolt-arith/src/family/capacity/slots.rs::SlotSpans::log_slots` -/
def planLayoutOf (entries : Full.Epoch1.RecordEntries) (spanLogBits : ℕ)
    (plan : _root_.BinaryJoltQed.Full.JointPlan) : IntegerLayoutDims :=
  match plan.sharedWidth with
  | some width =>
    { logSlots := plan.logRecords
      logBits := plan.logRecords + width
      sharedWidth := some width
      bigint := false }
  | none =>
    { logSlots :=
        Full.clog2 (Full.Epoch1.integerReserved entries + Full.Epoch1.bigintReserved entries)
      logBits := spanLogBits
      sharedWidth := none
      bigint := Full.Epoch1.bigintReserved entries != 0 }

/-- **The planner's dimensions agree with the layout that Rust builds from its plan.** This is a
law of the planner mirror, not a field of `Full.Epoch1.Mirrors`.

Read `PlannerLayoutLaw mirrors spanLogBits`. For each plan that the planner selects:

* with a shared width `w`, the bit exponent is the record exponent plus `w`;
* without one, the bit exponent is that of the slot spans, and the record exponent covers the
  reserved M and Xbigint records.

`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_shared`,
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_bigint_with_frontier` -/
def PlannerLayoutLaw (mirrors : Full.Epoch1.Mirrors)
    (spanLogBits : Full.Epoch1.RecordEntries → ℕ) : Prop :=
  ∀ cfg logT entries plan, mirrors.plan cfg logT entries = some (some plan) →
    match plan.sharedWidth with
    | some width => plan.logN = plan.logRecords + width
    | none => plan.logN = spanLogBits entries ∧
        plan.logRecords =
          Full.clog2 (Full.Epoch1.integerReserved entries + Full.Epoch1.bigintReserved entries)

/-- **A planner plan agrees with the layout that Rust builds from it.** The shared width and the
Xbigint clause hold by the form of the layout. The dimensions come from the layout law. The
first level comes from the levels law.

Read `fitsPlan_of_laws layout levels chosen`. `chosen` says the planner selected `plan`. -/
theorem fitsPlan_of_laws {mirrors : Full.Epoch1.Mirrors}
    {spanLogBits : Full.Epoch1.RecordEntries → ℕ} (layout : PlannerLayoutLaw mirrors spanLogBits)
    (levels : PlannerLevelsLaw mirrors) {cfg : Configuration} {logT : ℕ}
    {entries : Full.Epoch1.RecordEntries} {plan : _root_.BinaryJoltQed.Full.JointPlan}
    (chosen : mirrors.plan cfg logT entries = some (some plan)) :
    (planLayoutOf entries (spanLogBits entries) plan).fitsPlan plan = true := by
  have first := firstLevel_of_levelsAdmitted (levels _ _ _ _ chosen)
  have dims := layout _ _ _ _ chosen
  unfold planLayoutOf IntegerLayoutDims.fitsPlan
  rw [first]
  cases shared : plan.sharedWidth with
  | some width =>
    simp only [shared] at dims
    simp [dims]
  | none =>
    simp only [shared] at dims
    simp [dims.1, dims.2]

/-- **Rebinding to the M pointer keeps the layout comparison.** Rebinding changes only the
pointer chunk count and the committed bits, which the comparison does not read. -/
theorem fitsPlan_rebindPlan {mirrors : Full.Epoch1.Mirrors} {logT : ℕ}
    {entries : Full.Epoch1.RecordEntries} {widths : List ℕ}
    {layoutEntries : Full.Epoch1.RecordEntries} {spanLogBits : ℕ}
    {plan : _root_.BinaryJoltQed.Full.JointPlan} :
    (planLayoutOf layoutEntries spanLogBits (rebindPlan mirrors logT entries widths plan)).fitsPlan
        (rebindPlan mirrors logT entries widths plan) =
      (planLayoutOf layoutEntries spanLogBits plan).fitsPlan plan := rfl

/-- **The shape's plan agrees with the layout that Rust builds from it.**

Read `s.PlanLayoutChecked spanLogBits`. Every plan in `s.plan` passes `fitsPlan` against the
layout of the capacity header. A shape without a plan satisfies it.

`crates/binary-jolt-verifier/src/bitz/prepared.rs::ArithmeticShape::new`,
`crates/binary-jolt-verifier/src/bitz/prepared.rs::PinnedArithmetic::from_layout` -/
structure Shape.PlanLayoutChecked (spanLogBits : Full.Epoch1.RecordEntries → ℕ) (s : Shape) :
    Prop where
  /-- The plan passes the layout comparison. -/
  planLayout : ∀ plan ∈ s.plan,
    (planLayoutOf s.records.reserved (spanLogBits s.records.reserved) plan).fitsPlan plan = true

/-- **The verifier's plan passes the layout comparison under the planner laws.** The verifier's
plan is the planner's plan, possibly rebound, and rebinding keeps the comparison.

Read `fitsPlan_of_jointPlanOf layout levels mem`. `mem` says `plan` is the verifier's plan. -/
theorem fitsPlan_of_jointPlanOf {mirrors : Full.Epoch1.Mirrors}
    {spanLogBits : Full.Epoch1.RecordEntries → ℕ} (layout : PlannerLayoutLaw mirrors spanLogBits)
    (levels : PlannerLevelsLaw mirrors) {cfg : Configuration} {logT : ℕ}
    {entries : Full.Epoch1.RecordEntries} {placement : _root_.BinaryJoltQed.Full.Placement}
    {plan : _root_.BinaryJoltQed.Full.JointPlan}
    (mem : plan ∈ (jointPlanOf mirrors cfg logT entries placement).getD none) :
    (planLayoutOf entries (spanLogBits entries) plan).fitsPlan plan = true := by
  unfold jointPlanOf at mem
  split at mem
  · simp at mem
  · split at mem
    · rename_i selected chosen
      have fits := fitsPlan_of_laws layout levels chosen
      split at mem <;> simp only [Option.getD_some, Option.mem_def, Option.some.injEq] at mem
        <;> subst mem
      · exact fitsPlan_rebindPlan.trans fits
      · exact fits
    · simp at mem

/-- **Today's instance gives a shape whose plan passes the layout comparison.**

Read `shapeOf_planLayoutChecked_of_instance layout levels`. The two premises are the planner
laws. -/
theorem shapeOf_planLayoutChecked_of_instance {mirrors : Full.Epoch1.Mirrors}
    {spanLogBits : Full.Epoch1.RecordEntries → ℕ} {core : Spec.Epoch1.Shape}
    (layout : PlannerLayoutLaw mirrors spanLogBits) (levels : PlannerLevelsLaw mirrors) :
    (shapeOf core (fullPlacement core) (fullPlan mirrors core)).PlanLayoutChecked spanLogBits where
  planLayout plan mem := by
    have plain : (shapeOf core (fullPlacement core) (fullPlan mirrors core)).plan =
        fullPlan mirrors core := rfl
    rw [plain, fullPlan] at mem
    exact fitsPlan_of_jointPlanOf (placement := fullPlacement core) layout levels mem

/-- **Header admission, the plan's levels and the layout comparison.**

Read `s.PlanLayoutAdmitted mirrors spanLogBits`. The shape passes `Shape.PlanHeaderAdmitted`, and
its plan agrees with the layout that Rust builds from it.

`crates/binary-jolt-verifier/src/bitz/prepared.rs::PinnedArithmetic::from_layout` -/
structure Shape.PlanLayoutAdmitted (mirrors : Full.Epoch1.Mirrors)
    (spanLogBits : Full.Epoch1.RecordEntries → ℕ) (s : Shape) : Prop
    extends s.PlanHeaderAdmitted mirrors, s.PlanLayoutChecked spanLogBits

/-- **Today's instance passes header admission and the layout comparison, given the mirror
laws.**

Read `planLayoutAdmitted_of_laws levels layout retained integer presence i`. The premises other
than `layout` are those of `planHeaderAdmitted_of_laws`. `layout` says the planner's dimensions
agree with the layout's. -/
theorem planLayoutAdmitted_of_laws {mirrors : Full.Epoch1.Mirrors}
    {spanLogBits : Full.Epoch1.RecordEntries → ℕ} {core : Spec.Epoch1.Shape}
    (levels : PlannerLevelsLaw mirrors) (layout : PlannerLayoutLaw mirrors spanLogBits)
    (retained : RetainedPlacementLaw mirrors) (integer : IntegerPlacementLaw mirrors)
    (presence : PlannerPresenceLaw mirrors) (i : Spec.Epoch1.Instance core) :
    (shapeOf core (fullPlacement core) (fullPlan mirrors core)).PlanLayoutAdmitted mirrors
      spanLogBits :=
  { planHeaderAdmitted_of_laws levels retained integer presence i,
    shapeOf_planLayoutChecked_of_instance layout levels with }

end BinaryJoltQed.Spec.Full.Epoch1
