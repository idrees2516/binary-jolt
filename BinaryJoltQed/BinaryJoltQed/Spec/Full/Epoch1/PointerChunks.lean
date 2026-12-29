import BinaryJoltQed.Spec.Full.Epoch1.BaseAdmission
import BinaryJoltQed.Spec.Full.Epoch1.Shape

/-!
# The pointer chunk check of the joint plan

The verifier compares the pointer chunk count of the joint plan with the digit count of the M
pointer of the placement. A mismatch rejects the proof.

This module states the check only where the placement has an M pointer. Without one, Rust
rejects every plan on the M route. There it compares a plan with the absent pointer, then
rejects any plan in the presence test that follows (`bitz/prepared.rs:374-376`). On the Xbigint
route, every comparison is guarded by the M pointer.

What the comparison reads depends on how the plan arrives.
* A plan that the verifier computes or selects is rebound to the placement first
  (`with_admitted_pointer`). On the Xbigint route this happens only with an M pointer. The
  rebound plan counts the digits of that pointer, so the comparison holds by computation.
  `pointerChunksMatch_of_jointPlanOf` proves this case only.
* A generated or pinned image is compared as supplied, with no rebinding (`prepared.rs:420`,
  `prepared.rs:433`, `statement/bigint.rs:646`). That comparison is a real check, not proved
  here.

Without an M pointer, an Xbigint plan with no M class can still carry the Xbigint pointer's
chunk count (`plan/mod.rs:565`). Its comparison would fail, but Rust does not run it there.

## Main definitions

* `pointerChunksMatch`: Rust's comparison.
* `Shape.PointerChunksChecked`: the comparison holds wherever the placement has an M pointer.

## Main results

* `pointerChunksMatch_of_jointPlanOf`: the rebound plan passes the comparison.
* `shapeOf_pointerChunksChecked`: today's shape passes the check.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open Bytecode

/-- **Rust's pointer chunk comparison.** The pointer chunk count of the plan equals the digit count
of the M pointer of the placement. The right side is `none` when there is no M pointer. The
plan's side need not be: an Xbigint plan with no M class carries the Xbigint pointer's count.

Read `pointerChunksMatch placement plan`.

`crates/binary-jolt-verifier/src/bitz/prepared.rs::ArithmeticShape::check_pointer_chunks` -/
def pointerChunksMatch (placement : _root_.BinaryJoltQed.Full.Placement)
    (plan : _root_.BinaryJoltQed.Full.JointPlan) : Bool :=
  plan.pointerChunks == placement.integerPointer.map List.length

/-- **The pointer chunk check holds wherever the placement has an M pointer.** For the plan of
the shape, when the placement has an M pointer, the comparison holds.

Read `s.PointerChunksChecked`. The premise on the M pointer is where the check matters. Without
an M pointer, the M route rejects any plan, at the comparison or at the presence test after it.
The Xbigint route guards each comparison by the M pointer.

`crates/binary-jolt-verifier/src/bitz/prepared.rs::ArithmeticShape::new`,
`crates/binary-jolt-verifier/src/bitz/prepared.rs::PreparedInteger::prepare`,
`crates/binary-jolt-verifier/src/statement/bigint.rs::FamilyDescriptor::bigint_shape`,
`crates/binary-jolt-verifier/src/statement/bigint.rs::CheckedInputs::prepare_bigint_shape` -/
def Shape.PointerChunksChecked (s : Shape) : Prop :=
  ∀ plan ∈ s.plan, s.placement.integerPointer.isSome →
    pointerChunksMatch s.placement plan = true

/-- **The rebound plan passes the pointer chunk check.** The verifier rebinds a selected plan to
the M pointer of the placement. The rebound plan counts the digits of that pointer.

Read `pointerChunksMatch_of_jointPlanOf pointer mem`. `pointer` names the M pointer of the
placement. `mem` says `plan` is the plan that `jointPlanOf` selects.

`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::BitzPlan::with_admitted_pointer` -/
theorem pointerChunksMatch_of_jointPlanOf {mirrors : Full.Epoch1.Mirrors} {cfg : Configuration}
    {logT : ℕ} {entries : Full.Epoch1.RecordEntries}
    {placement : _root_.BinaryJoltQed.Full.Placement} {widths : List ℕ}
    {plan : _root_.BinaryJoltQed.Full.JointPlan}
    (pointer : placement.integerPointer = some widths)
    (mem : plan ∈ (jointPlanOf mirrors cfg logT entries placement).getD none) :
    pointerChunksMatch placement plan = true := by
  unfold jointPlanOf at mem
  split at mem
  · simp at mem
  · split at mem
    · simp [pointer] at mem
      subst mem
      simp [pointerChunksMatch, rebindPlan, pointer]
    · simp at mem

/-- **Today's shape passes the pointer chunk check.** Its plan is the selected plan rebound to the
M pointer of its placement. No law on the mirrors is needed.

Read `shapeOf_pointerChunksChecked mirrors core`. `core` is the base shape. -/
theorem shapeOf_pointerChunksChecked (mirrors : Full.Epoch1.Mirrors) (core : Spec.Epoch1.Shape) :
    (shapeOf core (fullPlacement core) (fullPlan mirrors core)).PointerChunksChecked := by
  unfold Shape.PointerChunksChecked
  have planEq : (shapeOf core (fullPlacement core) (fullPlan mirrors core)).plan =
      fullPlan mirrors core := rfl
  have placementEq : (shapeOf core (fullPlacement core) (fullPlan mirrors core)).placement =
      fullPlacement core := rfl
  rw [planEq, placementEq]
  intro plan mem present
  rw [fullPlan] at mem
  obtain ⟨widths, pointer⟩ := Option.isSome_iff_exists.mp present
  exact pointerChunksMatch_of_jointPlanOf pointer mem

end BinaryJoltQed.Spec.Full.Epoch1
