import BinaryJoltQed.Piop.Composition.Full.Instances.Plain.Sound
import BinaryJoltQed.Piop.Composition.Full.Embedding.AdmittedLayout
import BinaryJoltQed.Piop.Composition.Full.Embedding.AdmittedPlacement
import BinaryJoltQed.Piop.Composition.Full.Embedding.Mirror.Release
import BinaryJoltQed.Piop.Composition.Full.Embedding.ProjectionRelation

/-!
# Today's protocol as full protocol parts at the projected statement

The plain parts `plainParts` read each full public statement at its epoch-1 instance along a
statement map. This file fixes that map to the projection `Instance.toEpoch1`.

A plain shape is `shapeOf` of its projection, placement and plan (`PlainShape.eq_shapeOf`), so a
full statement at a plain shape is a statement at a `shapeOf` shape (`shapeOfStatement`), where
the projection is defined on the statements that pass `Instance.Projects`. The map is the
projection at a shape all of whose statements project (`ShapeProjects`), and `none` elsewhere.
It cannot be total with a default: outside today's scope the epoch-1 instances form an empty type.

Which statements project: at a plain shape that passes header admission and whose registration
follows the size law of the release rows (`ReleaseSizes`), every full statement, when the
placement mirror selects today's placement (`TodaySelectionLaw`). The three layout fields of
`Instance.Projects` come from the admitted frame, and the rest from header admission
(`ShapeProjects.of_headerAdmitted`). At the concrete mirror `placementMirrors` the selection law
holds with no premise (`selectionLaw_placementMirrors`).

The top statements quantify over release-admitted shapes, and release admission gives the size
law (`releaseSizes_of_releaseAdmitted`). Over the plan-admitted shapes alone the size law fails
(`exists_planLayoutAdmitted_not_releaseSizes`).

## Main definitions

* `shapeOfStatement`: a statement at a plain shape, read at the `shapeOf` shape.
* `ShapeProjects`: a plain shape all of whose statements project.
* `projectedMap`: the projection where the shape projects, `none` elsewhere.

## Main results

* `ShapeProjects.of_headerAdmitted`, `ShapeProjects.of_planLayoutAdmitted`: admitted plain shapes
  within the size law project under `TodaySelectionLaw`.
* `ShapeProjects.fullRelation`: a halting run of the projection is a witness of the full relation.
* `projectedParts_rbrKnowledgeSoundAt`: knowledge soundness at one admitted shape within the size
  law.
* `projectedParts_fullRbrKnowledgeSound`: knowledge soundness of the plain parts at the projection.
* `placementMirrors_fullRbrKnowledgeSound`: the same at the concrete placement mirror, under the
  published prime count bound alone.
* `projectedParts_fullPathErrorLe`: the path bound at the projection, with no premise.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open scoped ENNReal
open Spec.Full.Epoch1 (Shape shapeOf slotSpanLogBits TodaySelectionLaw ReleaseSizes
  OutsidePlacement TabledParts placementMirrors)
open Spec.Epoch1 (HaltingSailRun)
open Schedule (PlainShape)

variable {s : Shape}

/-- **A full statement at a plain shape, read at the `shapeOf` shape.** A plain shape equals
`shapeOf s.core s.placement s.plan` (`PlainShape.eq_shapeOf`), and the statement is carried
along that equality. -/
def shapeOfStatement (plain : PlainShape s) (x : PublicStatement s) :
    PublicStatement (shapeOf s.core s.placement s.plan) :=
  cast (congrArg PublicStatement plain.eq_shapeOf) x

/-- **A plain shape all of whose full statements have an epoch-1 instance.** Every statement at
the shape passes `Instance.Projects`. At such a shape the projection `Instance.toEpoch1` is a map
from full statements to epoch-1 instances.
`crates/binary-jolt-verifier/src/statement.rs::check_layout`,
`crates/binary-jolt-verifier/src/statement.rs::FamilyDescriptor::with_retained_layout` -/
structure ShapeProjects (s : Shape) : Prop where
  /-- The shape is plain. -/
  plain : PlainShape s
  /-- Every statement at the shape projects. -/
  projects : ∀ x : PublicStatement s, (shapeOfStatement plain x).Projects

open Classical in
/-- **The statement map at the projection.** At a shape all of whose statements project, it
sends a full statement to its epoch-1 instance `Instance.toEpoch1`; at every other shape it is
`none`. The case split decides `ShapeProjects s` classically: the predicate quantifies over every
statement of the shape.

No total map with a fixed default exists: outside today's scope (Zbc, Xgf128, Xkeccak or Xbigint
on) the epoch-1 instances of the shape's projection form an empty type, since an instance records
`InScope`.
`crates/binary-jolt-verifier/src/verifier/entry.rs::verify` -/
def projectedMap (s : Shape) : Option (PublicStatement s → Spec.Epoch1.Instance s.core) :=
  if h : ShapeProjects s then
    some fun x => (shapeOfStatement h.plain x).toEpoch1 (h.projects x)
  else none

/-- At a shape all of whose statements project, the map is the projection. -/
theorem projectedMap_eq (h : ShapeProjects s) :
    projectedMap s = some fun x => (shapeOfStatement h.plain x).toEpoch1 (h.projects x) :=
  dite_eq_left h

/-- **Every statement of an admitted plain shape within the size law projects, under the
selection law.** At a plain shape that passes header admission and whose registration follows the
size law of the release rows, every full statement passes `Instance.Projects` when the placement
mirror selects today's placement (`TodaySelectionLaw`). The plain flags give the scope, the
admitted frame gives the native widths and the layout facts, the size law bounds the trace and
RAM exponents, and header admission gives the budgets and, through the selection law, the
placement (`Instance.projects_of_headerAdmitted`).
`crates/binary-jolt-verifier/src/statement.rs::check_layout`,
`crates/binary-jolt-verifier/src/statement.rs::FamilyDescriptor::with_retained_layout` -/
theorem ShapeProjects.of_headerAdmitted {mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors}
    (plain : PlainShape s) (header : s.HeaderAdmitted mirrors)
    (selection : TodaySelectionLaw mirrors) (release : ReleaseSizes s.core.registration) :
    ShapeProjects s where
  plain := plain
  projects x :=
    have header' : (shapeOf s.core s.placement s.plan).HeaderAdmitted mirrors := by
      rw [← plain.eq_shapeOf]
      exact header
    let y := shapeOfStatement plain x
    y.projects_of_headerAdmitted header' selection
      (Spec.Full.Epoch1.Instance.projects_scope
        ⟨plain.zbc, plain.xgf128, plain.xkeccak, plain.xbigint⟩)
      y.projects_widths y.projects_layout release

/-- **Every shape that the headlines read projects, under the selection law and within the size
law.** A supported shape at the plain flags that passes the plan checks is plain and passes
header admission. -/
theorem ShapeProjects.of_planLayoutAdmitted {mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors}
    (selection : TodaySelectionLaw mirrors) (supported : SupportedShape SupportFlags.plain s)
    (checked : s.PlanLayoutAdmitted mirrors slotSpanLogBits)
    (release : ReleaseSizes s.core.registration) : ShapeProjects s :=
  .of_headerAdmitted (plainShape_of_planLayoutAdmitted supported checked)
    checked.toPlanHeaderAdmitted.toHeaderAdmitted selection release

/-- **A halting run of the projection is a witness of the full relation.** At a shape all of
whose statements project, a halting Sail run of the epoch-1 instance of `x` with step count
`w.1` makes `w` a witness of `FullRelation fullTyping` at `x`, for any input oracle data
(`fullRelation_of_toEpoch1`).
`crates/binary-jolt-verifier/src/verifier/entry.rs::verify` -/
theorem ShapeProjects.fullRelation (h : ShapeProjects s) (x : PublicStatement s)
    (data : (programBundle s).Data) (w : Spec.Full.Epoch1.Witness s)
    (run : HaltingSailRun ((shapeOfStatement h.plain x).toEpoch1 (h.projects x)) w.1) :
    FullRelation fullTyping s (x, data) w := by
  obtain ⟨core, placement, plan, rfl⟩ : ∃ core placement plan, s = shapeOf core placement plan :=
    ⟨_, _, _, h.plain.eq_shapeOf⟩
  obtain ⟨n, ⟨⟩⟩ := w
  exact fullRelation_of_toEpoch1 (shapeOfStatement h.plain x) (h.projects x) data n run

/-- **Knowledge soundness of today's protocol at one admitted shape within the size law.** Take a
supported shape at the plain flags that passes the plan checks and whose registration follows
the size law of the release rows. Under the published prime count bound and the selection law,
the plain parts at the projection map are round-by-round knowledge sound at the shape: the shape
projects (`ShapeProjects.of_planLayoutAdmitted`), so the map is the projection, and a halting run
of the projection is a witness of the full relation (`ShapeProjects.fullRelation`).
`crates/binary-jolt-verifier/src/verifier/entry.rs::verify` -/
theorem projectedParts_rbrKnowledgeSoundAt {mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors}
    (primeCount : Integer.PublishedPrimeCountBound) (selection : TodaySelectionLaw mirrors)
    (supported : SupportedShape SupportFlags.plain s)
    (checked : s.PlanLayoutAdmitted mirrors slotSpanLogBits)
    (release : ReleaseSizes s.core.registration) (cursor : Integer.LaneCursor) :
    (plainParts projectedMap cursor).RbrKnowledgeSoundAt s :=
  have h := ShapeProjects.of_planLayoutAdmitted selection supported checked release
  plainParts_rbrKnowledgeSoundAt projectedMap cursor h.plain (projectedMap_eq h)
    (Epoch1.Soundness.rbrKnowledgeSound primeCount s.core)
    fun x w run => h.fullRelation x.1 x.2 w run

/-- **Knowledge soundness of today's protocol at the projected statement.** Under the published
prime count bound and the selection law, the plain parts at the projection map satisfy
`FullRbrKnowledgeSound` at `SupportFlags.plain`: at every shape that the headline reads,
release admission gives the size law of the release rows (`releaseSizes_of_releaseAdmitted`),
so `projectedParts_rbrKnowledgeSoundAt` applies.
`crates/binary-jolt-verifier/src/verifier/entry.rs::verify`,
`crates/binary-jolt-verifier/src/admission/descriptor/soundness.rs::Certificate::covers` -/
theorem projectedParts_fullRbrKnowledgeSound (mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors)
    (primeCount : Integer.PublishedPrimeCountBound) (selection : TodaySelectionLaw mirrors)
    (cursor : Integer.LaneCursor) :
    FullRbrKnowledgeSound (plainParts projectedMap cursor) mirrors SupportFlags.plain :=
  fun _ supported checked released =>
    projectedParts_rbrKnowledgeSoundAt primeCount selection supported checked
      (Spec.Full.Epoch1.releaseSizes_of_releaseAdmitted released.release) cursor

/-- **Knowledge soundness of today's protocol at the placement mirror.** The plain parts at the
projection map are round-by-round knowledge sound at every supported shape at the plain flags
that passes the plan checks and release admission at the concrete mirror
`placementMirrors outside parts`, for every `outside` and `parts` and every lane cursor.

The one premise is `primeCount` (`Integer.PublishedPrimeCountBound`): each published prime count
floor is at most the number of primes in its interval, an explicit prime-counting bound that
Lean does not prove. The mirror selects today's placement (`selectionLaw_placementMirrors`), and
release admission gives the size law of the release rows. Release admission is needed: over the
shapes that pass only the plan checks the size law fails
(`exists_planLayoutAdmitted_not_releaseSizes`).
`crates/binary-jolt-verifier/src/verifier/entry.rs::verify`,
`crates/binary-jolt-verifier/src/admission/descriptor/soundness.rs::Certificate::covers` -/
theorem placementMirrors_fullRbrKnowledgeSound (outside : OutsidePlacement) (parts : TabledParts)
    (primeCount : Integer.PublishedPrimeCountBound) (cursor : Integer.LaneCursor) :
    FullRbrKnowledgeSound (plainParts projectedMap cursor) (placementMirrors outside parts)
      SupportFlags.plain :=
  projectedParts_fullRbrKnowledgeSound _ primeCount
    Spec.Full.Epoch1.selectionLaw_placementMirrors cursor

/-- **The path bound of today's protocol at the projected statement.** The plain parts satisfy
`FullPathErrorLe` at `SupportFlags.plain` along every statement map (`plainParts_fullPathErrorLe`),
so along the projection with no premise.
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
theorem projectedParts_fullPathErrorLe (mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors)
    (cursor : Integer.LaneCursor) :
    FullPathErrorLe (plainParts projectedMap cursor) mirrors SupportFlags.plain :=
  plainParts_fullPathErrorLe projectedMap cursor mirrors

end BinaryJoltQed.Piop.Composition.Full
