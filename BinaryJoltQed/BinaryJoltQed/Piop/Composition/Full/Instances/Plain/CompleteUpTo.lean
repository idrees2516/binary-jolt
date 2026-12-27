import BinaryJoltQed.Piop.Composition.Full.Instances.Plain.Header
import BinaryJoltQed.Piop.Composition.Full.CompleteWithAbort
import BinaryJoltQed.Piop.Composition.Epoch1.Proofs.Complete
import BinaryJoltQed.Piop.Composition.Full.Sound.PlainComplete

/-!
# Completeness of today's protocol at the projected statement, up to an abort error

The prime sampler of the integer argument can abort, so the epoch-1 protocol is complete up to
the sampler's abort probability. This file carries that error to the plain parts
`plainParts projectedMap`: completeness of the epoch-1 reduction gives completeness of the plain
parts at the same error and lane cursor (`plainParts_complete`), on the honest input of the
shape's capacity profile read along the statement map.

## Main definitions

* `ProjectedPartsCompleteUpTo`: `FullCompleteUpTo` for `plainParts projectedMap` at the epoch-1
  error of the projected shape.

## Main results

* `policyInput_of_honestRun`: the full honest input gives the epoch-1 input at the shape's
  capacity profile, with today's honest sheets.
* `ShapeProjects.policyInput`: the same at every projecting shape, at the projection map.
* `projectedPartsCompleteUpTo`: the selection law gives `ProjectedPartsCompleteUpTo` at every
  error at least the sampler's abort error.
* `placementMirrors_completeUpTo`: the same at the concrete placement mirror, with no premise.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open scoped ENNReal
open Interactive Interaction
open Spec.Full.Epoch1 (Shape shapeOf TodaySelectionLaw OutsidePlacement TabledParts
  placementMirrors)

/-- **Completeness of today's protocol at the projected statement, up to the epoch-1 error.**
The plain parts at the projection satisfy `FullCompleteUpTo` at `SupportFlags.plain`,
with the error `abort s.core cursor` at every lane cursor `cursor` of the prime phase: on every
honest full input `HonestRun` of every shape that the headline reads, the honest prover convinces
the verifier except with probability at most the epoch-1 error of the projected shape.

`projectedPartsCompleteUpTo` proves it from the selection law, when `abort` is at least the
sampler's abort error: the epoch-1 reduction at `cursor` is complete with error
`Epoch1.binaryJoltAbortError s.core cursor` at every capacity policy
(`Epoch1.Completeness.policyComplete`), the plain parts are complete at the same error
(`plainParts_complete`), and the full honest input is an epoch-1 input at the shape's capacity
profile (`ShapeProjects.policyInput`).
`crates/binary-jolt-prover/src/prover.rs::prove`,
`crates/binary-jolt-verifier/src/bitz/prime/mod.rs::verify_branch` -/
def ProjectedPartsCompleteUpTo (mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors)
    (abort : Spec.Epoch1.Shape → Integer.LaneCursor → ℝ≥0∞) : Prop :=
  FullCompleteUpTo (plainParts projectedMap) mirrors SupportFlags.plain
    fun s cursor => abort s.core cursor

/-- **The full honest input is an epoch-1 input at the shape's capacity profile.** Take a full
statement `x` at `shapeOf core placement plan` that projects, any input oracle data and a full
witness `w` with the full honest input `HonestRun`. Then today's honest sheets of the projection
after `w.1` steps are an input of the profile policy of the shape's capacities: the run halts
(`haltingSailRun_of_honestRun`), the profile declares the projection's header
(`profileHeader_of_honestRun`), and the sheets encode the run (`Epoch1.honestTable_of_run`).
`crates/binary-jolt-prover/src/prover.rs::prove` -/
theorem policyInput_of_honestRun {core : Spec.Epoch1.Shape}
    {placement : _root_.BinaryJoltQed.Full.Placement}
    {plan : Option _root_.BinaryJoltQed.Full.JointPlan}
    (x : PublicStatement (shapeOf core placement plan)) (h : x.Projects)
    (data : (programBundle (shapeOf core placement plan)).Data)
    (w : Spec.Full.Epoch1.Witness (shapeOf core placement plan))
    (honest : HonestRun (Program.committedSupplement fullTyping) (semanticInstance x data) w) :
    Epoch1.Policy.Input (.profile (shapeOf core placement plan).core.records.capacityOf)
      (x.toEpoch1 h) (Epoch1.encodeSheets (x.toEpoch1 h) w.1) := by
  have run : Spec.Epoch1.HaltingSailRun (x.toEpoch1 h) w.1 :=
    haltingSailRun_of_honestRun x h data w honest
  exact ⟨w.1, run, profileHeader_of_honestRun x h data w honest,
    Epoch1.honestTable_of_run (x.toEpoch1 h) w.1 run⟩

/-- **At a projecting shape the full honest input is an epoch-1 input of the projection** at the
shape's capacity profile, with today's honest sheets (`policyInput_of_honestRun`). -/
theorem ShapeProjects.policyInput {s : Shape} (h : ShapeProjects s) (x : PublicStatement s)
    (data : (programBundle s).Data) (w : Spec.Full.Epoch1.Witness s)
    (honest : HonestRun (Program.committedSupplement fullTyping) (semanticInstance x data) w) :
    Epoch1.Policy.Input (.profile s.core.records.capacityOf)
      ((shapeOfStatement h.plain x).toEpoch1 (h.projects x))
      (Epoch1.encodeSheets ((shapeOfStatement h.plain x).toEpoch1 (h.projects x)) w.1) := by
  obtain ⟨core, placement, plan, rfl⟩ : ∃ core placement plan, s = shapeOf core placement plan :=
    ⟨_, _, _, h.plain.eq_shapeOf⟩
  exact policyInput_of_honestRun (shapeOfStatement h.plain x) (h.projects x) data w honest

/-- **Completeness on a set of inputs gives completeness on every smaller set**, at the same
oracle, output relation and error. -/
theorem oracleCompleteness_of_subset {p : OracleProtocolSpec} {StmtIn StmtOut WitIn WitOut : Type}
    {In Out : OracleBundle} {R : OracleReduction p StmtIn In WitIn StmtOut Out WitOut}
    {oracle : StatefulOracle unifSpec (challengeSpec oracleRoles p)}
    {small large : Set ((StmtIn × In.Data) × WitIn)}
    {rel : Set (OracleVerifier.Output StmtOut Out × WitOut)} {ε : ℝ≥0∞}
    (h : R.completeness oracle large rel ε) (sub : small ⊆ large) :
    R.completeness oracle small rel ε :=
  fun stmt wit mem => h stmt wit (sub mem)

/-- **At a projecting shape the plain parts' honest sheets are an epoch-1 input of the
projection** at the shape's capacity profile, on every full honest input
(`ShapeProjects.policyInput`, with the sheets of `plainParts_sheets` at the projection map). -/
theorem ShapeProjects.policyInput_sheets {s : Shape} (h : ShapeProjects s)
    (cursor : Integer.LaneCursor) (x : PublicStatement s) (data : (programBundle s).Data)
    (w : Spec.Full.Epoch1.Witness s)
    (honest : HonestRun (Program.committedSupplement fullTyping) (semanticInstance x data) w) :
    Epoch1.Policy.Input (.profile s.core.records.capacityOf)
      ((shapeOfStatement h.plain x).toEpoch1 (h.projects x))
      ((plainParts projectedMap cursor).sheets s (x, data) w) := by
  rw [plainParts_sheets projectedMap cursor (projectedMap_eq h)]
  exact h.policyInput x data w honest

/-- **Completeness of today's protocol at the projected statement.** Take an error for each
epoch-1 shape and lane cursor that is at least the sampler's abort error
`Epoch1.binaryJoltAbortError` (`dominates`). Under the selection law, the plain parts at the
projection satisfy `ProjectedPartsCompleteUpTo` at that error.

At every shape that the headline reads, release admission gives the size law of the release rows
(`releaseSizes_of_releaseAdmitted`), so the map is the projection
(`ShapeProjects.of_planLayoutAdmitted`). At the lane cursor `cursor` the epoch-1 reduction is
complete with error `Epoch1.binaryJoltAbortError s.core cursor` on the inputs of every capacity
policy under its uniform draws (`Epoch1.Completeness.policyComplete`), so with error
`abort s.core cursor`. `plainParts_complete` carries that to the parts under any uniform draws,
on the full inputs whose honest sheets are an epoch-1 input at the shape's capacity profile, and
every full honest input is one (`ShapeProjects.policyInput_sheets`).
`crates/binary-jolt-prover/src/prover.rs::prove` -/
theorem projectedPartsCompleteUpTo
    {mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors}
    {abort : Spec.Epoch1.Shape → Integer.LaneCursor → ℝ≥0∞}
    (dominates : ∀ core cursor, Epoch1.binaryJoltAbortError core cursor ≤ abort core cursor)
    (selection : TodaySelectionLaw mirrors) : ProjectedPartsCompleteUpTo mirrors abort := by
  intro s supported checked released cursor uniform
  beta_reduce
  have h := ShapeProjects.of_planLayoutAdmitted selection supported checked
    (Spec.Full.Epoch1.releaseSizes_of_releaseAdmitted released.release)
  exact oracleCompleteness_of_subset
    (plainParts_complete _ cursor projectedMap h.plain (projectedMap_eq h)
      (Epoch1.Policy.Input (.profile s.core.records.capacityOf))
      (OracleReduction.completeness_mono
        (Epoch1.Completeness.policyComplete s.core _ cursor) (dominates s.core cursor)) uniform)
    fun input honest => h.policyInput_sheets cursor input.1.1 input.1.2 input.2 honest

/-- **Completeness of today's protocol at the placement mirror, up to the epoch-1 error.** At the
concrete mirror `placementMirrors outside parts`, for every `outside` and `parts`, at every
error at least the sampler's abort error (`dominates`), with no other premise. The mirror selects
today's placement (`selectionLaw_placementMirrors`, from the retained agreement
`retainedSelection_placementMirrors`), and release admission gives the size law of the release
rows (`releaseSizes_of_releaseAdmitted`).
`crates/binary-jolt-prover/src/prover.rs::prove`,
`crates/binary-jolt-verifier/src/admission/descriptor/soundness.rs::Certificate::covers` -/
theorem placementMirrors_completeUpTo (outside : OutsidePlacement) (parts : TabledParts)
    {abort : Spec.Epoch1.Shape → Integer.LaneCursor → ℝ≥0∞}
    (dominates : ∀ core cursor, Epoch1.binaryJoltAbortError core cursor ≤ abort core cursor) :
    ProjectedPartsCompleteUpTo (placementMirrors outside parts) abort :=
  projectedPartsCompleteUpTo dominates Spec.Full.Epoch1.selectionLaw_placementMirrors

end BinaryJoltQed.Piop.Composition.Full
