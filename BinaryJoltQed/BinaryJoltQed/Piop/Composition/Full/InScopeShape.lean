import BinaryJoltQed.Piop.Composition.Full.Headline
import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Embedding
import BinaryJoltQed.Piop.Composition.Full.Embedding.Relation
import BinaryJoltQed.Spec.Full.Epoch1.IntegerRects
import BinaryJoltQed.Spec.Full.Epoch1.ProjectedPlacement

/-!
# Today's shapes as supported full shapes

The epoch-1 statements range over today's shapes whose configuration is in scope. The full
statements range over full shapes that are supported and whose header Rust selects. This file
maps the first to the second. An in-scope epoch-1 shape with an admitted instance becomes the
full shape `shapeOf core (fullPlacement core) (fullPlan mirrors core)`. That shape is supported,
passes header admission, is plain, and projects back to the epoch-1 shape.

## Main definitions

* `todayFullShape`: the full shape of today's shape, with Rust's placement and plan.

## Main results

* `todayFullShape_spec`: the full shape is supported, admitted, plain, and projects to today's.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Spec.Full.Epoch1 (Shape shapeOf fullPlacement fullPlan jointPlanOf)

/-- **The full shape of today's shape.** It is today's shape `core` with a public program and no
advice. The full placement is `fullPlacement core`, built from today's placement. The plan is
`fullPlan mirrors core`, the plan that Rust's planner selects for the capacity header.
`crates/binary-jolt-verifier/src/statement.rs::FamilyDescriptor::with_retained_layout` -/
abbrev todayFullShape (mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors)
    (core : Spec.Epoch1.Shape) : Shape :=
  shapeOf core (fullPlacement core) (fullPlan mirrors core)

/-- **Today's shape is a supported full shape with Rust's header.** Take an epoch-1 shape `core`
whose configuration is in scope, and an admitted instance `i` of it. Suppose Rust's placement
mirror selects the full placement, and its planner accepts the capacity header. Then the full
shape `todayFullShape mirrors core`:

* is supported with every flag on;
* passes header admission at `mirrors`. The top statements also ask the plan checks
  (`Shape.PlanLayoutAdmitted`), which follow from the planner laws (`planLayoutAdmitted_of_laws`);
* is plain: masks 0 to 3, a public program and no advice;
* projects back to `core`.

Why the instance: the full placement projects to today's placement only for an admitted header
(`basePlacement_fullPlacement`). Why `placementChosen` and `present`: `Full.Epoch1.Mirrors` has
no laws that tie it to today's search and planner. They are those laws at this header.
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_present_with` -/
theorem todayFullShape_spec {mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors}
    {core : Spec.Epoch1.Shape} (scope : core.configuration.InScope = true)
    (i : Spec.Epoch1.Instance core)
    (placementChosen : mirrors.choosePlacement core.configuration core.logT core.logKRam.toNat
      core.logKBytecode core.records.reserved = some (fullPlacement core))
    (present : (jointPlanOf mirrors core.configuration core.logT core.records.reserved
      (fullPlacement core)).isSome = true) :
    SupportedShape SupportFlags.all (todayFullShape mirrors core) ∧
      (todayFullShape mirrors core).HeaderAdmitted mirrors ∧
      Schedule.PlainShape (todayFullShape mirrors core) ∧
      (todayFullShape mirrors core).core = core :=
  have header := Spec.Full.Epoch1.headerAdmitted_of_instance i placementChosen present
  ⟨supportedShape_all _, header,
    Schedule.plainShape_shapeOf (Spec.Full.Epoch1.baseConfiguration_of_inScope scope)
      header.toIndexCompatible,
    Spec.Full.Epoch1.shapeOf_core (Spec.Full.Epoch1.basePlacement_fullPlacement i)⟩

end BinaryJoltQed.Piop.Composition.Full
