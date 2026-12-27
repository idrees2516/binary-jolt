import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.AlignedSupport
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Arithmetic
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Front

/-!
# The honest reserved prefix

The commitment fixes the input of the selected reader. The BitZ front succeeds except when the
prime sampler aborts. After it, every supported play of the continuation accepts: at each wire
alignment the supported return and verdict are unchanged, and the continuation receives the
split, the auxiliary data and the actual supported report of the joint batch. The honest run of
the reserved verifier therefore succeeds except with the sampler's abort probability.
-/

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness

open Interactive Interaction OracleComp Verifier Verifier.Transcript
open Spec.Epoch1 (Shape Instance CapacityPolicy)
open Commitment (Bundle)
open CrossingRegistration CrossingRegistration.IntegerHost
open Integer Integer.Bridge
open Integer.Records (SparseOutput SparseShape SparsePlan SparseChecksHold sparseDraw sparseDrawProtocolSpec)
open UnreservedVerifier (Route)
open private WireShape.cast_support from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.AlignedSupport
open private PublicVerifier.Branch PublicVerifier.Branch.wire PublicVerifier.Branch.draws
  PublicVerifier.Branch.scripts PublicVerifier.branch_on from
  BinaryJoltQed.Piop.Composition.Defs.Epoch1.PublicVerifier

section Support

variable {B C : OracleBundle} {X : Type} {r t u : OracleProtocolSpec}

/-- Split a supported run and pass its exact return to the child. -/
private theorem pass_then (first : Script B C X r) (next : X → Script C .empty Unit t)
    (d : B.Data)
    (step : ∀ m ∈ support (first.jointRunAux () d true), m.2.2 = some m.2.1.1 ∧
      ∀ tail ∈ support ((next m.2.1.1.1).jointRunAux () m.2.1.1.2 true),
        tail.2.2 = some tail.2.1.1) :
    ∀ obs ∈ support ((first.bind next).jointRunAux () d true), obs.2.2 = some obs.2.1.1 := by
  intro obs h
  obtain ⟨mid, hm, last, hl, rfl⟩ := (Choreo.mem_support_jointRunAux_bindPath_iff
    (p₂ := fun _ => t) first (fun _ => next) () d true obs).mp h
  obtain ⟨passed, child⟩ := step mid hm
  have unit : mid.2.1.2 = () := Subsingleton.elim _ _
  rw [unit, passed, Option.isSome_some] at hl
  exact child last hl

/-- The public alignment only reindexes the first transcript. -/
private theorem align_then (eq : r = u) (first : Script B C X r)
    (next : X → Script C .empty Unit t) (d : B.Data)
    (step : ∀ m ∈ support (first.jointRunAux () d true), m.2.2 = some m.2.1.1 ∧
      ∀ tail ∈ support ((next m.2.1.1.1).jointRunAux () m.2.1.1.2 true),
        tail.2.2 = some tail.2.1.1) :
    ∀ obs ∈ support (((CoverageJoin.align eq first).bind next).jointRunAux () d true),
      obs.2.2 = some obs.2.1.1 := by
  subst u
  exact pass_then first next d step

/-- The rebound schedule can be checked on the actual coverage wire. -/
private theorem align_last (eq : r = u) (script : Script B .empty Unit r) (d : B.Data)
    (passes : ∀ obs ∈ support (script.jointRunAux () d true), obs.2.2 = some obs.2.1.1) :
    ∀ obs ∈ support ((CoverageJoin.align eq script).jointRunAux () d true),
      obs.2.2 = some obs.2.1.1 := by
  subst u
  exact passes

end Support

variable {B : OracleBundle} {front : CommittedFront} {queries : FrontOracles B front.stage}
    {plan : SparsePlan} (setup : FrontSetup front queries)
    (fit : setup.bridge.bytecode.configuration = setup.placed.frame.registration.configuration)
    (π : ℕ → ℕ) (ρ : Route) (seed : B.Data) (pinned : front.Pinned plan)

/-- The sparse draw preserves the input to the joint report. Only reports that
the prover actually returns need a proof of coverage and the suffix. -/
private theorem split_passes (earlier : front.stage.Stage) (split : front.stage.Split)
    (d : B.Data)
    (lanes : ∀ row cycle, Protocol.Tables.laneResidual Protocol.Encoding.theta
      (jointWitness setup.placed d) row cycle = 0)
    (output : ((earlier, split), queries.extend d) ∈ front.stage.outputLanguage)
    (checks : ∀ op j, j < front.stage.plan.layout.counts op →
      SparseChecksHold op (front.stage.plan.recordsOf (front.stage.witness (queries.extend d).1) op j))
    (resume : ∀ draw : SparseOutput front.stage.Stage (front.stage.sparseShape split).drawCount,
      ∀ m ∈ support ((CoverageJoin.joint setup (Prologue.ofSparse queries split draw)).jointRunAux
        () d true),
      ∀ tail ∈ support ((ReboundCoverage.afterReport setup fit π ρ seed split draw
        m.2.1.1.1).jointRunAux () d true), tail.2.2 = some tail.2.1.1) :
    ∀ obs ∈ support ((SparseReport.afterSplit setup fit π ρ seed pinned (earlier, split)).jointRunAux
      () d true), obs.2.2 = some obs.2.1.1 := by
  let n := (front.stage.sparseShape split).drawCount
  have same := congrArg (fun shape : SparseShape => sparseDrawProtocolSpec shape.drawCount)
    (pinned_shape pinned split)
  refine align_then same (sparseDraw front.stage.Stage B n earlier)
    (SparseReport.afterDraw setup fit π ρ seed pinned split) d ?_
  intro m hm
  obtain ⟨ok, draws, returned⟩ :=
    sparsePrologue_passes front.stage.Stage B n earlier d (earlier, d) () rfl m hm
  have kept : m.2.1.1.2 = d := congrArg Prod.snd returned
  refine ⟨ok, ?_⟩
  rw [kept]
  let x := m.2.1.1.1
  have windows := congrArg (fun shapes => (CoverageJoin.outerMoves setup.bridge.logT shapes).spec)
    (prologue_windows pinned queries split x)
  refine align_then windows (CoverageJoin.joint setup (Prologue.ofSparse queries split x))
    (ReboundCoverage.afterReport setup fit π ρ seed split x) d ?_
  intro report hr
  obtain ⟨passed, kept'⟩ := arithmetic_passes setup earlier split x d lanes output checks report hr
  refine ⟨passed, ?_⟩
  rw [kept']
  exact resume x report hr

section Reader

variable {u : FrontPacking} {v : u.ReaderValid} {a : u.Arithmetic}
    (host : u.Host v a (SparseReport.selected u v a).queries)

/-- The front succeeds except when the sampler aborts, and then every supported play of the
continuation on the original sheet projection and true split claims accepts. -/
private theorem reader_within (aux : (SparseReport.selected u v a).bundle.Data)
    (data : (u.front v a).stage.bundle.Data)
    (input : ((), data) ∈ (u.front v a).stage.inputLanguage)
    (resume : ∀ result d, (SparseReport.selected u v a).queries.original.f d = data →
      (result, (SparseReport.selected u v a).queries.extend d) ∈ (u.front v a).stage.outputLanguage →
      ∀ tail ∈ support ((SparseReport.afterSplit host.setup host.bytecode_configuration
        π ρ aux (u.pinned v a) result).jointRunAux () d true), tail.2.2 = some tail.2.1.1) :
    1 - primeAbortProbability
        (sampledSource a.plan (u.front v a).stage.plan.system u.cursor) ≤
      honestSuccess (SparseReport.run host π ρ aux) (SparseReport.moves host).uniform.draw ()
        data true Set.univ := by
  let reader := SparseReport.selected u v a
  let _ : Choreo.HasUniformChallenges reader.moves.spec := ⟨reader.moves.uniform⟩
  let _ : Choreo.HasUniformChallenges
      (SparseReport.splitMoves host.setup (u.sparse a.levels)).spec :=
    ⟨(SparseReport.splitMoves host.setup (u.sparse a.levels)).uniform⟩
  let mid : Set ((((u.front v a).stage.Stage × (u.front v a).stage.Split) × reader.bundle.Data) ×
      Unit) := {y | reader.queries.original.f y.1.2 = data ∧
        (y.1.1, reader.queries.extend y.1.2) ∈ (u.front v a).stage.outputLanguage}
  have first : (Choreo.oracleReduction fun _ : Unit => reader.first).completeness
      (.ofStateless ⟨Choreo.uniformDraw reader.moves.spec⟩) {x | x.1.2 = data} mid
      (primeAbortProbability (sampledSource a.plan (u.front v a).stage.plan.system u.cursor)) := by
    rw [complete_iff_honestSuccess]
    rintro ⟨⟨⟩, d⟩ ⟨⟩ same
    cases (same : d = data)
    exact front_within u v a d input
  have last : Choreo.PerfectlyComplete (SparseReport.afterSplit host.setup
      host.bytecode_configuration π ρ aux (u.pinned v a)) mid Set.univ := by
    rintro ⟨result, d⟩ ⟨⟩ ⟨original, output⟩ obs play
    exact ⟨resume result d original output obs play, Set.mem_univ _⟩
  exact ((complete_iff_honestSuccess _ _ _ _ _).mp (complete_bind_perfect first last)
    ((), data) () rfl).trans_eq (honestSuccess_uniform _ _ _ _ _ _ _)

end Reader

variable {s : Shape} (on : s.placement.integer ≠ none) (policy : CapacityPolicy)

/-- Completeness under uniform challenges does not depend on the sampler instances. -/
private theorem complete_uniform {p : OracleProtocolSpec} {In Mid : OracleBundle}
    {A P Q Y : Type} {script : A → Choreo .oracle (.base In) Mid P Q Y p}
    (u w : Choreo.UniformChallenges p) {input : Set ((A × In.Data) × P)}
    {out : Set ((Y × Mid.Data) × Q)} {err : ENNReal}
    (complete : (Choreo.oracleReduction script).completeness (.ofStateless ⟨u.draw⟩) input out
      err) :
    (Choreo.oracleReduction script).completeness (.ofStateless ⟨w.draw⟩) input out err := by
  rw [complete_iff_honestSuccess] at complete ⊢
  exact fun stmt x valid => (complete stmt x valid).trans_eq (honestSuccess_uniform _ u w _ _ _ _)

/-- The abort probability of the reader that the packed input chooses is at most the
completeness error of the shape. -/
private theorem abort_le (cursor : Integer.LaneCursor) (i : Instance s) :
    let k := PublicVerifier.input on i cursor
    primeAbortProbability (sampledSource k.a.plan (k.u.front k.v k.a).stage.plan.system k.u.cursor)
      ≤ binaryJoltAbortError s cursor := by
  intro k
  have same : k.u.cursor = cursor := PackedInput.input_cursor _ _ _
  rw [same, binaryJoltAbortError, dite_eq_right on]
  exact le_iSup (fun j => primeAbortAt on j cursor) i

/-- Attach exactly the policy sheets and pass their cycle names through the public wire. The
honest run then succeeds except with the shape's abort error. -/
private theorem attach_reserved (cursor : Integer.LaneCursor)
    (run : ∀ (i : Instance s) (w : s.Sheets), Policy.Input policy i w → NamesCycles i w π ρ →
      let k := PublicVerifier.input on i cursor
      1 - primeAbortProbability
          (sampledSource k.a.plan (k.u.front k.v k.a).stage.plan.system k.u.cursor) ≤
        honestSuccess (SparseReport.run k.host π ρ k.seed) (SparseReport.moves k.host).uniform.draw
          () (k.read w) true Set.univ) :
    (Choreo.oracleReduction (PublicVerifier.run (s := s) cursor π ρ)).completeness
      (.ofStateless ⟨Choreo.uniformDraw (PublicVerifier.spec s)⟩)
      {x | Policy.Input policy x.1.1 x.2 ∧ NamesCycles x.1.1 x.2 π ρ} Set.univ
      (binaryJoltAbortError s cursor) := by
  let L : Set ((Instance s × OracleBundle.empty.Data) × s.Sheets) :=
    {x | Policy.Input policy x.1.1 x.2 ∧ NamesCycles x.1.1 x.2 π ρ}
  let mid := {x : (Instance s × (Bundle s).Data) × Unit |
    Policy.Input policy x.1.1 x.1.2.2 ∧ NamesCycles x.1.1 x.1.2.2 π ρ}
  refine (iff_of_eq (congrArg (fun b : PublicVerifier.Branch s =>
    (Choreo.oracleReduction (SheetExtraction.withSheets
      (PublicVerifier.Branch.scripts b cursor π ρ))).completeness
      (.ofStateless ⟨(@SheetExtraction.withSheetsUniform s (PublicVerifier.Branch.wire b)
        (PublicVerifier.Branch.draws b)).uniform.draw⟩) L Set.univ (binaryJoltAbortError s cursor))
    (PublicVerifier.branch_on on))).mpr ?_
  show (Choreo.oracleReduction (SheetExtraction.withSheets
      (PublicVerifier.reservedRemaining on cursor π ρ))).completeness
    (.ofStateless ⟨(@SheetExtraction.withSheetsUniform s (CommonSchedule.reservedSpec s on)
      (CommonSchedule.reservedUniform s on)).uniform.draw⟩) L Set.univ
    (binaryJoltAbortError s cursor)
  have attach : Choreo.PerfectlyComplete
      (Choreo.attachWitness (StmtIn := Instance s) (In := .empty)
        (SheetExtraction.sheetInterface s))
      L mid :=
    Choreo.attachWitness_perfectlyComplete
      (rel := fun x bits => Policy.Input policy x.1 bits ∧ NamesCycles x.1 bits π ρ)
      (L := {y | Policy.Input policy y.1 y.2.2 ∧ NamesCycles y.1 y.2.2 π ρ}) (fun _ _ _ h => h)
  have last : (Choreo.oracleReduction (PublicVerifier.reservedRemaining on cursor π ρ)).completeness
      (.ofStateless ⟨Choreo.uniformDraw (CommonSchedule.reservedSpec s on)⟩) mid Set.univ
      (binaryJoltAbortError s cursor) := by
    rw [complete_iff_honestSuccess]
    rintro ⟨i, d⟩ ⟨⟩ ⟨input, names⟩
    let k := PublicVerifier.input on i cursor
    let _ : Choreo.HasUniformChallenges (SparseReport.moves k.host).spec :=
      ⟨(SparseReport.moves k.host).uniform⟩
    have moved := honestSuccess_cast_uniform (CommonSchedule.spec_eq on k)
      (congrArg (Script (Bundle s) .empty Unit) (CommonSchedule.spec_eq on k).symm)
      ((SparseReport.run k.host π ρ k.seed).mapBundle (c' := .base (Bundle s)) k.toStage)
      () d true Set.univ
    rw [honestSuccess_mapBundle, PackedInput.firstSheets] at moved
    exact (tsub_le_tsub_left (abort_le on cursor i) 1).trans
      ((run i d.2 input names).trans_eq moved.symm)
  exact complete_uniform _ _ (perfect_bind_complete (attach.completeness _) last)

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness
