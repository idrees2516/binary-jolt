import BinaryJoltQed.Piop.Composition.Full.Defs.WitnessOracle

/-!
# A decoded run that follows the relation's program is its run

This module proves what `DecodeRunAgrees` gives. The decoded run then has the extracted step
count. Its states witness the relation's run of every source. And each classifier that reads
the fetched instruction gives the same answer on the decoded program as on each source: the
instruction at each step, the record type of each step, the census and the owner of each step.

So an add-on claim about the decoded run, such as `AddonStepValid`, reads the same steps and the
same records as the relation's run.

## Main results

* `runsTo_iff_exists_runsAlong`: `RunsAlong` is `RunsTo` with its run given.
* `RunFollows.stepType_eq`, `RunFollows.censusCount_eq`, `RunFollows.stepOwner_eq`: the
  classifiers agree on the decoded steps.
* `SourcesFollowed.programRuns`: a followed program runs for `ProgramRuns`.
* `DecodeRunAgrees.length`: the decoded length is the extracted step count.
* `DecodeRunAgrees.fullRelation`: the decoded run makes the extracted witness a witness of the
  relation.
-/

noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 LeanRV64D LeanRV64D.Functions

namespace BinaryJoltQed.Piop.Composition.Full

open BinaryJoltQed.Bytecode (Configuration)
open BinaryJoltQed.Verifier (BytecodeRows)
open BinaryJoltQed.Full (InstructionSet fullSet fullHaltSelector)
open Spec.Full.Epoch1 (Shape Frame RecordTyping AdviceBytes ProgramIndex ProgramData RunsTo
  ProgramRuns stepType censusCount)

/-- **`RunsAlong` is `RunsTo` with its run given.** A program runs `n` steps exactly when some
states witness it. -/
theorem runsTo_iff_exists_runsAlong (I : InstructionSet) (typing : RecordTyping I)
    (halts : Full.HaltSelector I) (panic : Bool) {configuration : Configuration} {t : ℕ}
    (header : Spec.Epoch1.Header configuration t) (frame : Frame) (rows : BytecodeRows)
    (memory : ℕ → BitVec 64) (code : I.Program) (n : ℕ) :
    RunsTo I typing halts panic header frame rows memory code n ↔
      ∃ st, RunsAlong I typing halts panic header frame rows memory code n st := by
  constructor
  · rintro ⟨bound, st, rest⟩
    exact ⟨st, bound, rest⟩
  · rintro ⟨st, bound, rest⟩
    exact ⟨bound, st, rest⟩

section Follows

variable {s : Shape} {typing : RecordTyping (fullSet s.configuration)}
  {halts : Full.HaltSelector (fullSet s.configuration)} {panic : Bool} {t : ℕ}
  {header : Spec.Epoch1.Header s.configuration t} {frame : Frame} {rows : BytecodeRows}
  {memory : ℕ → BitVec 64} {code : (fullSet s.configuration).Program} {run : RunView s}

/-- The record type of a step reads the instruction that `stepInstr` fetches. -/
theorem stepType_eq_bind (typing : RecordTyping (fullSet s.configuration))
    (prog : (fullSet s.configuration).Program) (state : SailState) :
    stepType typing prog state =
      (stepInstr prog state).bind fun instr => typing.recordType instr state :=
  rfl

/-- **On a followed run, the decoded program and the source fetch the same instruction.** -/
theorem RunFollows.stepInstr_eq
    (h : RunFollows typing halts panic header frame rows memory code run)
    (m : Fin (run.length + 1)) :
    stepInstr run.code (run.states m) = stepInstr code (run.states m) :=
  h.1 m

/-- **On a followed run, each step has the same record type under both programs.** -/
theorem RunFollows.stepType_eq
    (h : RunFollows typing halts panic header frame rows memory code run)
    (typing' : RecordTyping (fullSet s.configuration)) (m : Fin (run.length + 1)) :
    stepType typing' run.code (run.states m) = stepType typing' code (run.states m) := by
  rw [stepType_eq_bind, stepType_eq_bind, h.stepInstr_eq m]

/-- **On a followed run, the census of each record type is the same under both programs.** -/
theorem RunFollows.censusCount_eq
    (h : RunFollows typing halts panic header frame rows memory code run)
    (typing' : RecordTyping (fullSet s.configuration)) (type : Full.Epoch1.RecordType) :
    censusCount typing' run.code run.states type = censusCount typing' code run.states type := by
  unfold censusCount
  congr 1
  ext step
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, h.stepType_eq typing' step.castSucc]

/-- **On a followed run, each step has the same owner under both programs.** The owner reads the
fetched instruction, which is the same. -/
theorem RunFollows.stepOwner_eq
    (h : RunFollows typing halts panic header frame rows memory code run)
    (typing' : RecordTyping (fullSet s.configuration)) (m : Fin (run.length + 1)) :
    ((stepInstr run.code (run.states m)).bind fun instr =>
        stepOwner typing' instr (run.states m)) =
      (stepInstr code (run.states m)).bind fun instr => stepOwner typing' instr (run.states m) := by
  rw [h.stepInstr_eq m]

/-- A followed run is a run of the source: `RunsTo` at the decoded length. -/
theorem RunFollows.runsTo (h : RunFollows typing halts panic header frame rows memory code run) :
    RunsTo (fullSet s.configuration) typing halts panic header frame rows memory code
      run.length :=
  (runsTo_iff_exists_runsAlong _ _ _ _ _ _ _ _ _ _).mpr ⟨run.states, h.2⟩

/-- **A followed program runs for `ProgramRuns`** at the decoded length, with the same advice
bytes. For a committed key this holds for every encoded program. -/
theorem SourcesFollowed.programRuns {bytes : AdviceBytes s.adviceRegion} :
    {index : ProgramIndex s.configuration} →
      {program : ProgramData (fullSet s.configuration)
        (Program.committedOracle (fullSet s.configuration)) s.configuration frame index} →
      SourcesFollowed typing halts panic header frame bytes run index program →
      ProgramRuns (fullSet s.configuration) (Program.committedOracle (fullSet s.configuration))
        typing halts panic header frame s.adviceRegion bytes run.length index program
  | .publicProgram, _, h => h.runsTo
  | .committed _, _, h => fun program encodes => (h program encodes).runsTo

end Follows

section Agrees

variable {typing : ∀ configuration, RecordTyping (fullSet configuration)} {s : Shape}
  {replay : Replay typing s}
  {decodeRun : BitTableInstance s → (committedBundle s).Data → RunView s}

/-- **The decoded length is the extracted step count.** This is the length equality that
`DecodeRunAgrees` keeps as a projection. -/
theorem DecodeRunAgrees.length (h : DecodeRunAgrees replay decodeRun)
    (x : PublicStatement s × (programBundle s).Data) (message : WitnessMessage s)
    (identities : replay.Identities x message) :
    (decodeRun (semanticInstance x.1 x.2) (x.2, message)).length = replay.steps x message.1 :=
  (h x message identities).1

/-- **The decoded run makes the extracted witness a witness of `FullRelation`.** Its states
witness the run of every source, with the extracted step count and advice bytes. So the
add-ons' claims about the decoded run are claims about a run of the relation. -/
theorem DecodeRunAgrees.fullRelation (h : DecodeRunAgrees replay decodeRun)
    (x : PublicStatement s × (programBundle s).Data) (message : WitnessMessage s)
    (identities : replay.Identities x message) :
    FullRelation typing s x (extractWith replay.steps x message) := by
  obtain ⟨length, follows⟩ := h x message identities
  have runs := follows.programRuns
  rw [length] at runs
  exact runs

end Agrees

end BinaryJoltQed.Piop.Composition.Full
