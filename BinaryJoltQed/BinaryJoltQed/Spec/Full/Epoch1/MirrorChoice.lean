import BinaryJoltQed.Spec.Full.Epoch1.DefaultLayout
import BinaryJoltQed.Spec.Full.Epoch1.IntegerRects
import BinaryJoltQed.Spec.Full.Epoch1.MirrorLaws

/-!
# The placement mirror chooses today's full placement

`Full.Epoch1.Mirrors` holds the allocator, the integer placement and the planner as free
functions that stand for Rust code. The fields `allocate`, `placeIntegers` and `plan` stay
abstract, so their laws are named premises. `Mirrors.choosePlacement` first runs the retained
step, then the integer step when the configuration has M. This module states one law per step
and proves from them that the mirrors choose the full placement of today's instance.

The retained step is `Mirrors.placeRetained`. It is the retained search when a crossing family
is present, and the empty placement otherwise. Rust makes the same split: a crossing family with
a nonzero exponent sends `with_retained_layout` to `with_binary`.

## Main definitions

* `RetainedPlacementLaw`: the retained step succeeds, and without M it gives the full placement.
* `IntegerPlacementLaw`: with M, the integer step over the retained result gives the full
  placement.

## Main results

* `placementChosen_of_laws`: the two laws choose the full placement of today's instance.
* `planHeaderAdmitted_of_laws`: today's instance passes header admission with a shaped plan,
  given the mirror laws.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open Bytecode

/-- **The retained step succeeds on today's instance.** Without M it already returns the full
placement.

Read `RetainedPlacementLaw mirrors`. For each admitted instance, `placeRetained` returns some
base. When the configuration has no M, the base is `fullPlacement core`. The step runs the
allocator mirror, through the retained search or the empty placement.

`crates/binary-jolt-verifier/src/statement.rs::FamilyDescriptor::with_retained_layout`,
`crates/binary-jolt-verifier/src/statement.rs::FamilyDescriptor::with_binary` -/
def RetainedPlacementLaw (mirrors : Full.Epoch1.Mirrors) : Prop :=
  ∀ core : Spec.Epoch1.Shape, Spec.Epoch1.Instance core →
    ∃ base, mirrors.placeRetained core.configuration core.logT core.logKRam.toNat
        core.logKBytecode core.records.reserved = some base ∧
      (core.configuration.m = false → base = fullPlacement core)

/-- **With M, the integer step gives the full placement.** It places the M segments over the
result of the retained step.

Read `IntegerPlacementLaw mirrors`. For each admitted instance whose configuration has M, and
the base that `placeRetained` returns, `placeIntegers` returns `fullPlacement core`.

`statement/integer.rs::FamilyDescriptor::with_integer_capacities` -/
def IntegerPlacementLaw (mirrors : Full.Epoch1.Mirrors) : Prop :=
  ∀ core : Spec.Epoch1.Shape, Spec.Epoch1.Instance core → core.configuration.m = true →
    ∀ base, mirrors.placeRetained core.configuration core.logT core.logKRam.toNat
        core.logKBytecode core.records.reserved = some base →
      mirrors.placeIntegers core.configuration core.logT core.logKRam.toNat core.logKBytecode
        core.records.reserved base = some (fullPlacement core)

/-- A configuration in scope has no Xbigint. -/
private theorem xbigint_of_instance {core : Spec.Epoch1.Shape} (i : Spec.Epoch1.Instance core) :
    core.configuration.xbigint = false := by
  have scope := i.scope
  simp only [Configuration.InScope, Bool.and_eq_true, Bool.not_eq_true'] at scope
  exact scope.2

/-- **The mirror laws choose today's full placement.** The default native layout exists by
`defaultLayout_of_instance`. The retained step returns a base. Without M the base is the full
placement. With M the integer step turns it into the full placement.

Read `placementChosen_of_laws retained integer i`.

`crates/binary-jolt-verifier/src/statement.rs::FamilyDescriptor::with_retained_layout`,
`statement/integer.rs::FamilyDescriptor::with_integer_capacities` -/
theorem placementChosen_of_laws {mirrors : Full.Epoch1.Mirrors} {core : Spec.Epoch1.Shape}
    (retained : RetainedPlacementLaw mirrors) (integer : IntegerPlacementLaw mirrors)
    (i : Spec.Epoch1.Instance core) :
    mirrors.choosePlacement core.configuration core.logT core.logKRam.toNat core.logKBytecode
      core.records.reserved = some (fullPlacement core) := by
  have default := defaultLayout_of_instance i
  obtain ⟨base, placed, plain⟩ := retained core i
  cases m : core.configuration.m with
  | true =>
    have step := integer core i m base placed
    simp [Full.Epoch1.Mirrors.choosePlacement, default, placed, m, step]
  | false =>
    have same := plain m
    have none := xbigint_of_instance i
    simp [Full.Epoch1.Mirrors.choosePlacement, default, placed, m, none, same]

/-- **Today's instance passes header admission with a shaped plan, given the mirror laws.**

Read `planHeaderAdmitted_of_laws levels retained integer presence i`.

* `levels` says the planner selects only plans whose levels form an admitted chain.
* `retained` and `integer` say the placement mirror chooses the full placement.
* `presence` says the planner returns a plan when an M record is reserved.

`crates/binary-jolt-verifier/src/statement.rs::FamilyDescriptor::with_retained_layout`,
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_present_with` -/
theorem planHeaderAdmitted_of_laws {mirrors : Full.Epoch1.Mirrors} {core : Spec.Epoch1.Shape}
    (levels : PlannerLevelsLaw mirrors) (retained : RetainedPlacementLaw mirrors)
    (integer : IntegerPlacementLaw mirrors) (presence : PlannerPresenceLaw mirrors)
    (i : Spec.Epoch1.Instance core) :
    (shapeOf core (fullPlacement core) (fullPlan mirrors core)).PlanHeaderAdmitted mirrors :=
  planHeaderAdmitted_of_instance levels i (placementChosen_of_laws retained integer i)
    (present_of_plannerPresenceLaw presence i)

end BinaryJoltQed.Spec.Full.Epoch1
