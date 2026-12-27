import BinaryJoltQed.Piop.Composition.Full.Interface.Run
import BinaryJoltQed.Piop.Composition.Full.Program.Relation

/-!
# The decoded run follows the program of the relation

The host decodes a run from the committed data: a program of `fullSet`, a step count and Sail
states. The add-ons make claims about that decoded run. For those claims to be claims about the
relation's run, the decoded run must be the run that the relation asks for.

This module says what that means for one program. The decoded run's states witness `RunsTo` of
that program, and at every state the decoded program lists the same instruction as the program.
A public program is one source. A committed key has one source for each program that its table
encodes, and the decoded run must follow each of them.

## Main definitions

* `RunsAlong`: `RunsTo` with its run given, so that a decoded run can be the witness.
* `RunFollows`: the decoded run is a run of a program, fetch for fetch.
* `SourcesFollowed`: the decoded run follows every source of the instance's program.
-/

noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 LeanRV64D LeanRV64D.Functions

namespace BinaryJoltQed.Piop.Composition.Full

open BinaryJoltQed.Bytecode (Configuration)
open BinaryJoltQed.Verifier (BytecodeRows)
open BinaryJoltQed.Full (InstructionSet fullSet)
open BinaryJoltQed.Protocol (ProtectedWord)
open Spec.Full.Epoch1 (Shape Frame RecordTyping AdviceShape AdviceBytes ProgramIndex ProgramData
  CensusFits memoryOf imageMemory noRows)

/-- **Program `code` runs `n` steps along the states `st`.** This is `RunsTo` with its
existential run given. `runsTo_iff_exists_runsAlong` proves that the two agree.

Read the conjuncts as in `RunsTo`: at most `2^t` steps, the frame's initial state first, an
admissible run of `code` that keeps the protected words, a census that fits the header, and the
header's final PC last.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::check_public_halt` -/
def RunsAlong (I : InstructionSet) (typing : RecordTyping I) (halts : Full.HaltSelector I)
    (panic : Bool) {configuration : Configuration} {t : ℕ}
    (header : Spec.Epoch1.Header configuration t) (frame : Frame) (rows : BytecodeRows)
    (memory : ℕ → BitVec 64) (code : I.Program) (n : ℕ) (st : Fin (n + 1) → SailState) : Prop :=
  n ≤ 2 ^ t ∧ st 0 = frame.initial memory ∧
    Full.AdmissibleRun I code (frame.ramImage memory) (frame.ramWindow configuration)
      (frame.pub rows memory) halts panic (ProtectedWord frame.protectedWords) n st ∧
    CensusFits header typing code st ∧
    Spec.sailPc (st (Fin.last n)) = some header.finalPc.toBitVec

/-- **The decoded run is a run of program `code` from `memory`, fetch for fetch.**

Read the two conjuncts as follows.

* At every decoded state the decoded program lists the same instruction as `code`. So each
  classifier that reads the fetched instruction, such as `stepOwner` and `stepType`, gives the
  same answer on the decoded program as on `code`.
* The decoded states witness the relation's run of `code`: `RunsAlong` at the decoded length.

The window, the protected words and the initial state come from `frame`, the instance's frame.
So the decoded run and the relation's run share them.
`crates/binary-jolt-trace/src/adapt.rs::Execution` -/
def RunFollows {s : Shape} (typing : RecordTyping (fullSet s.configuration))
    (halts : Full.HaltSelector (fullSet s.configuration)) (panic : Bool) {t : ℕ}
    (header : Spec.Epoch1.Header s.configuration t) (frame : Frame) (rows : BytecodeRows)
    (memory : ℕ → BitVec 64) (code : (fullSet s.configuration).Program) (run : RunView s) :
    Prop :=
  (∀ m : Fin (run.length + 1), stepInstr run.code (run.states m) = stepInstr code (run.states m)) ∧
    RunsAlong (fullSet s.configuration) typing halts panic header frame rows memory code
      run.length run.states

/-- **The decoded run follows every source of the instance's program.**

A public program has one source: its listed program, run from its image and the advice. A
committed key has one source for each program that its table encodes, run from that program's
image and the advice. The decoded run must follow each of them, as `ProgramRuns` asks each of
them to halt. No source is chosen by the prover.
`crates/binary-jolt-verifier/src/program.rs::Program` -/
def SourcesFollowed {s : Shape} (typing : RecordTyping (fullSet s.configuration))
    (halts : Full.HaltSelector (fullSet s.configuration)) (panic : Bool) {t : ℕ}
    (header : Spec.Epoch1.Header s.configuration t) (frame : Frame)
    (bytes : AdviceBytes s.adviceRegion) (run : RunView s) :
    (index : ProgramIndex s.configuration) →
      ProgramData (fullSet s.configuration) (Program.committedOracle (fullSet s.configuration))
        s.configuration frame index → Prop
  | .publicProgram, program =>
    RunFollows typing halts panic header frame program.rows
      (memoryOf s.adviceRegion (imageMemory program.image) bytes) program.source run
  | .committed key, table =>
    ∀ program, (Program.committedOracle (fullSet s.configuration)).Encodes key table program →
      RunFollows typing halts panic header frame noRows
        (memoryOf s.adviceRegion program.imageWord bytes) program.code run

end BinaryJoltQed.Piop.Composition.Full
