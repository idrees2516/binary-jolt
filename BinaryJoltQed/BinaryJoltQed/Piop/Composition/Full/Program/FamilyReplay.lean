import BinaryJoltQed.Piop.Composition.Full.Program.DecodedSources

/-!
# The replay of a committed source, split by instruction family

`ReplaysCommittedSourceAlong` asks that an accepting run follows each encoded source. This
module splits that premise into two kinds of parts.

* The run's frame (`RunFrameFollowed`). The decoded run fetches what the source lists, starts
  from the frame's initial state, fetches an aligned ordinary instruction at each step, halts at
  the final PC with the outputs, and fits the census. No fact here reads how an instruction
  executes.
* The steps of one family (`FamilyStepsFollowed`). Each step that fetches an instruction of a
  given member of `fullSet` retires it, stays in the window and keeps the protected words.
  Each member has its own semantics, so each member gets its own premise.

`RunFrameFollowed.runFollows` proves that the frame and every family give `RunFollows`. So
`replaysCommittedSourceAlong_of_families` gives the replay premise from one premise for the
frame and one per family.

No part is proved from the identities here. The identities of the full verifier on a committed
key are not yet stated: `Accepts` stays abstract.

## Main definitions

* `FamilyStepsFollowed`, `RunFrameFollowed`: the parts of `RunFollows`.
* `FrameReplayedOnAccept`, `FamilyReplayedOnAccept`: the same parts, from an accepting run.

## Main statements

* `RunFrameFollowed.runFollows`: the parts give `RunFollows`.
* `replaysCommittedSourceAlong_of_families`: the parts give the replay premise.
-/

noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 LeanRV64D LeanRV64D.Functions

namespace BinaryJoltQed.Piop.Composition.Full.Program

open BinaryJoltQed.Full (fullSet fullHaltSelector PresentMember)
open BinaryJoltQed.Full.InstructionSet (Retires Represents)
open BinaryJoltQed.Machine.Run (SailPcIs SailKeepsWords SailOutputsMatch)
open BinaryJoltQed.Protocol (ProtectedWord)
open BinaryJoltQed.Spec.Full.Epoch1 (ValidMetadata CommittedSource RecordTyping Frame AdviceBytes
  Shape CensusFits memoryOf noRows)

variable {s : Shape}

/-! ### The parts of a followed run -/

/-- **The decoded run executes the steps of one family of `code` correctly.** Take a present
member `member` of `fullSet`. At each step whose PC lists an instruction `i` of that member,
three facts hold.

* The step retires the fetched instruction (`Retires`).
* The instruction's data accesses stay inside the frame's RAM window.
* The step keeps every protected word.

Why per member: each member has its own reference semantics. Sail runs the base set and Zbc.
Lean clauses run Xgf128, Xkeccak and Xbigint. Their replays come from different identities.
`crates/binary-jolt-isa/src/decode.rs::decode_instruction` -/
def FamilyStepsFollowed (member : PresentMember s.configuration) (frame : Frame)
    (code : (fullSet s.configuration).Program) (run : RunView s) : Prop :=
  ∀ (m : Fin run.length) (pc : BitVec 64) (i : member.1.set.Instr),
    SailPcIs (run.states m.castSucc) pc → code pc = some ⟨member, i⟩ →
      Retires (fullSet s.configuration) (run.states m.castSucc) (run.states m.succ) ∧
        member.1.set.AccessesInWindow (frame.ramWindow s.configuration) (run.states m.castSucc) i ∧
        SailKeepsWords (frame.ramWindow s.configuration) (ProtectedWord frame.protectedWords)
          (run.states m.castSucc) (run.states m.succ)

/-- **The decoded run has the frame of a run of `code` from `memory`.** These are the facts of
`RunFollows` that do not read how an instruction executes.

Read the fields as the conditions of `RunsAlong` and `Full.AdmissibleRun`, without `steps`,
`keeps` and the window part of `fetches`. Those come per family, from `FamilyStepsFollowed`.
`crates/binary-jolt-trace/src/adapt.rs::Execution` -/
structure RunFrameFollowed (typing : RecordTyping (fullSet s.configuration)) (panic : Bool)
    {t : ℕ} (header : Spec.Epoch1.Header s.configuration t) (frame : Frame)
    (memory : ℕ → BitVec 64) (code : (fullSet s.configuration).Program) (run : RunView s) :
    Prop where
  /-- At each state the decoded program lists the same instruction as `code`. -/
  fetchAgrees : ∀ m : Fin (run.length + 1),
    stepInstr run.code (run.states m) = stepInstr code (run.states m)
  /-- The run has at most `2^t` steps. -/
  bound : run.length ≤ 2 ^ t
  /-- The first state is the frame's initial state. -/
  start : run.states 0 = frame.initial memory
  /-- The first state represents the initial machine state and holds the code image. -/
  initial : Represents code (frame.ramImage memory) (frame.ramWindow s.configuration)
    (BinaryJoltQed.Run.initialState (frame.pub noRows memory)) (run.states 0)
  /-- Each state before the last is at an aligned PC that lists an ordinary instruction. -/
  fetches : ∀ m : Fin run.length, ∃ pc i, SailPcIs (run.states m.castSucc) pc ∧
    pc.toNat % 4 = 0 ∧ code pc = some i ∧ (fullSet s.configuration).role i = .ordinary
  /-- The last state is at the declared final PC, which lists the selected halt. -/
  halts : SailPcIs (run.states (Fin.last run.length)) (frame.pub noRows memory).final ∧
    (frame.pub noRows memory).final.toNat % 4 = 0 ∧
    code (frame.pub noRows memory).final = some ((fullHaltSelector s.configuration).instr panic)
  /-- The last state holds the public outputs. -/
  outputs : SailOutputsMatch (frame.ramWindow s.configuration) (frame.pub noRows memory)
    (run.states (Fin.last run.length))
  /-- The census fits the header. -/
  census : CensusFits header typing code run.states
  /-- The last PC is the header's final PC. -/
  finalPc : Spec.sailPc (run.states (Fin.last run.length)) = some header.finalPc.toBitVec

variable {typing : RecordTyping (fullSet s.configuration)} {panic : Bool} {t : ℕ}
  {header : Spec.Epoch1.Header s.configuration t} {frame : Frame} {memory : ℕ → BitVec 64}
  {code : (fullSet s.configuration).Program} {run : RunView s}

/-- **The frame and every family give a followed run.** The fetch at each step names a member.
That member's premise gives the step's retirement, window and protection facts. -/
theorem RunFrameFollowed.runFollows
    (frameFacts : RunFrameFollowed typing panic header frame memory code run)
    (families : ∀ member, FamilyStepsFollowed member frame code run) :
    RunFollows typing (fullHaltSelector s.configuration) panic header frame noRows memory code
      run := by
  refine ⟨frameFacts.fetchAgrees, frameFacts.bound, frameFacts.start, ⟨frameFacts.initial,
    fun m => ?_, fun m => ?_, fun m => ?_, frameFacts.halts, frameFacts.outputs⟩,
    frameFacts.census, frameFacts.finalPc⟩
  · obtain ⟨pc, ⟨member, i⟩, atPc, -, listed, -⟩ := frameFacts.fetches m
    exact (families member m pc i atPc listed).1
  · obtain ⟨pc, ⟨member, i⟩, atPc, aligned, listed, ordinary⟩ := frameFacts.fetches m
    exact ⟨pc, ⟨member, i⟩, atPc, aligned, listed, ordinary,
      (families member m pc i atPc listed).2.1⟩
  · obtain ⟨pc, ⟨member, i⟩, atPc, -, listed, -⟩ := frameFacts.fetches m
    exact (families member m pc i atPc listed).2.2

/-! ### The parts from an accepting run -/

/-- **An accepting run gives the frame of each committed source's run.** Take a source that
`table` encodes under `key`. If the run accepts, the decoded run has the frame of a run of the
source from its image and the advice.
`crates/binary-jolt-verifier/src/verifier/entry.rs::verify` -/
def FrameReplayedOnAccept (typing : RecordTyping (fullSet s.configuration)) (panic : Bool)
    {t : ℕ} (header : Spec.Epoch1.Header s.configuration t) (frame : Frame)
    (bytes : AdviceBytes s.adviceRegion) (run : RunView s) (key : ValidMetadata s.configuration)
    (table : CommittedTable (StaticShape.ofKey key)) (Accepts : Prop) : Prop :=
  ∀ source : CommittedSource (fullSet s.configuration),
    EncodesSource key table source → Accepts →
    RunFrameFollowed typing panic header frame (memoryOf s.adviceRegion source.imageWord bytes)
      source.code run

/-- **An accepting run executes one family of each committed source correctly.** Take a source
that `table` encodes under `key`. If the run accepts, the decoded run executes the steps of
`member` correctly: `FamilyStepsFollowed`.

This is the premise of one instruction family. Its proof needs that family's identities.
`crates/binary-jolt-verifier/src/verifier/entry.rs::verify` -/
def FamilyReplayedOnAccept (member : PresentMember s.configuration) (frame : Frame)
    (run : RunView s) (key : ValidMetadata s.configuration)
    (table : CommittedTable (StaticShape.ofKey key)) (Accepts : Prop) : Prop :=
  ∀ source : CommittedSource (fullSet s.configuration),
    EncodesSource key table source → Accepts →
    FamilyStepsFollowed member frame source.code run

/-- **The frame and every family give the replay along the run.** This splits
`ReplaysCommittedSourceAlong` into one premise for the frame and one per present member. -/
theorem replaysCommittedSourceAlong_of_families {bytes : AdviceBytes s.adviceRegion}
    {key : ValidMetadata s.configuration} {table : CommittedTable (StaticShape.ofKey key)}
    {Accepts : Prop}
    (frameReplay : FrameReplayedOnAccept typing panic header frame bytes run key table Accepts)
    (families : ∀ member, FamilyReplayedOnAccept member frame run key table Accepts) :
    ReplaysCommittedSourceAlong typing panic header frame bytes run key table Accepts :=
  fun source enc accepts =>
    (frameReplay source enc accepts).runFollows fun member => families member source enc accepts

end BinaryJoltQed.Piop.Composition.Full.Program
