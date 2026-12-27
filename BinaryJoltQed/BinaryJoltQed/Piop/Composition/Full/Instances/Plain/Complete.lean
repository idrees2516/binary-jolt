import BinaryJoltQed.Piop.Composition.Full.Instances.Plain.Projected
import BinaryJoltQed.Piop.Composition.Full.HonestSheets
import BinaryJoltQed.Spec.Proofs.Instance.Declaration

/-!
# Completeness inputs of today's protocol at the projected statement

Completeness of the plain parts `plainParts projectedMap` starts from the full honest input
`HonestRun`, and completeness of the epoch-1 protocol starts from `HonestProverInput`. This file
proves the two links that do not depend on how the epoch-1 completeness error is stated.

* The sheets. At a `shapeOf` shape with an epoch-1 instance, every full statement projects, with
  no placement law: today's placement check reads the header's records and RAM exponent, never
  its final PC, so the instance's placement check holds at every final PC. So the map is the
  projection there, the projection of today's statement is the instance, and the parts' sheets
  are `encodeSheets` of the instance: today's honest sheets.
* The run. At a statement that projects, the full honest input gives a halting Sail run of the
  projection, the converse direction of `fullRelation_iff_toEpoch1`.

## Main results

* `ShapeProjects.of_instance`: a `shapeOf` shape with an admission and an epoch-1 instance
  projects.
* `projectedParts_sheetsAreTodays`: the sheets of the plain parts at the projection are today's.
* `haltingSailRun_of_honestRun`: the full honest input gives a halting run of the projection.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Spec.Full.Epoch1 (Shape shapeOf)
open Spec.Epoch1 (HaltingSailRun)
open Schedule (PlainShape plainShape_shapeOf)

variable {core : Spec.Epoch1.Shape} {placement : _root_.BinaryJoltQed.Full.Placement}
  {plan : Option _root_.BinaryJoltQed.Full.JointPlan}

/-- Where the statement map is `some f`, the parts' honest sheets encode the run at `f x`. -/
theorem plainParts_sheets
    (toEpoch1 : ∀ s : Shape, Option (PublicStatement s → Spec.Epoch1.Instance s.core))
    (cursor : Integer.LaneCursor)
    {s : Shape} {f : PublicStatement s → Spec.Epoch1.Instance s.core} (hs : toEpoch1 s = some f)
    (x : PublicStatement s × (programBundle s).Data) (w : Spec.Full.Epoch1.Witness s) :
    (plainParts toEpoch1 cursor).sheets s x w = Epoch1.encodeSheets (f x.1) w.1 := by
  simp only [plainParts, hs]

/-- **A `shapeOf` shape with an epoch-1 instance projects.** Take an admission of the shape and
one epoch-1 instance `i`. Then every full statement at the shape passes `Instance.Projects`, with
no placement law. The scope and the native budgets are the instance's. The layout and codec
fields hold of every full statement. Today's placement check reads the header's records and RAM
exponent and not its final PC, so the instance's check holds at every statement's final PC.
`crates/binary-jolt-verifier/src/statement.rs::FamilyDescriptor::with_retained_layout`,
`crates/binary-jolt-arith/src/family/segments.rs::Placement::from_admitted_rects` -/
theorem ShapeProjects.of_instance (admitted : (shapeOf core placement plan).Admitted)
    (i : Spec.Epoch1.Instance (shapeOf core placement plan).core) :
    ShapeProjects (shapeOf core placement plan) where
  plain := plainShape_shapeOf (Spec.Full.Epoch1.baseConfiguration_of_inScope i.scope) admitted
  projects x :=
    let y := shapeOfStatement
      (plainShape_shapeOf (Spec.Full.Epoch1.baseConfiguration_of_inScope i.scope) admitted) x
    ⟨i.scope, y.projects_widths, y.projects_layout, y.projects_trace, i.domain.nativeSheets,
      i.domain.digits, i.domain.committed, i.domain.tiles, i.domain.coefficients, i.domain.reads,
      i.placement, y.rowsEncoded,
      y.configuredSourceRows (Spec.Full.Epoch1.baseConfiguration_of_inScope i.scope)⟩

/-- **The sheets of the plain parts at the projection are today's.** At an admitted `shapeOf`
shape, on a halting Sail run of an epoch-1 instance `i`, the honest sheets of
`plainParts projectedMap` at today's statement of `i` have the trace exponent of the shape and
encode the run as `HonestTable` asks. The shape projects (`ShapeProjects.of_instance`), so the
map is the projection, the projection of today's statement is `i`
(`Instance.toEpoch1_ofEpoch1`), and the sheets are `encodeSheets i n`.
`crates/binary-jolt-prover/src/plane.rs::BinaryJoltWitness::prepare_with_ram` -/
theorem projectedParts_sheetsAreTodays (admitted : (shapeOf core placement plan).Admitted)
    (cursor : Integer.LaneCursor) :
    (plainParts projectedMap cursor).SheetsAreTodays admitted := by
  intro i data n run _
  have h := ShapeProjects.of_instance admitted i
  have same : (shapeOfStatement h.plain (todayStatement admitted i)).toEpoch1
      (h.projects (todayStatement admitted i)) = i :=
    Spec.Full.Epoch1.Instance.toEpoch1_ofEpoch1 i admitted _
  have sheets : (plainParts projectedMap cursor).sheets (shapeOf core placement plan)
      (todayStatement admitted i, data) ((n, ()) : ℕ × Unit) = Epoch1.encodeSheets i n :=
    (plainParts_sheets projectedMap cursor (projectedMap_eq h) _ _).trans
      (congrArg (Epoch1.encodeSheets · n) same)
  dsimp only
  rw [sheets]
  exact ⟨Spec.Epoch1.IndexedHonest.trace i _, Epoch1.honestTable_of_run i n run⟩

/-- **The full honest input gives a halting run of the projection.** Take a full statement `x`
at a `shapeOf` shape that projects, any input oracle data and a full witness `w`. If the full
honest input `HonestRun` holds of `w` at `x`, then `w.1` steps give a halting Sail run of the
epoch-1 instance `x.toEpoch1 h`. The honest run is a run of the relation, which at a projecting
statement is the epoch-1 relation (`fullRelation_iff_toEpoch1`).
`crates/binary-jolt-verifier/src/verifier/entry.rs::verify` -/
theorem haltingSailRun_of_honestRun (x : PublicStatement (shapeOf core placement plan))
    (h : x.Projects) (data : (programBundle (shapeOf core placement plan)).Data)
    (w : Spec.Full.Epoch1.Witness (shapeOf core placement plan))
    (honest : HonestRun (Program.committedSupplement fullTyping) (semanticInstance x data) w) :
    HaltingSailRun (x.toEpoch1 h) w.1 :=
  (fullRelation_iff_toEpoch1 x h data w).1 (runsTo_of_honestProgramRun_publicProgram honest)

end BinaryJoltQed.Piop.Composition.Full
