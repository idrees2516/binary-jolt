import BinaryJoltQed.Piop.Composition.Full.Program.SourceRuns
import BinaryJoltQed.Piop.Composition.Full.Proofs.DecodedRun

/-!
# The decoded run follows every committed source

`fullSet_committed_programRuns` concludes `ProgramRuns` for a committed key. That asks each
encoded source for some halting run of its own. The extraction statement asks more. Through
`DecodeRunAgrees` it asks that one run, the decoded run, follows every encoded source fetch for
fetch (`SourcesFollowed`).

`ProgramRuns` does not give that. It gives each source its own states, and it says nothing of
the instruction that the decoded program lists. So the replay premise here names the run.
`ReplaysCommittedSourceAlong` concludes `RunFollows` for the given run, not `RunsTo`. It implies
`ReplaysCommittedSource` at the run's length (`ReplaysCommittedSourceAlong.replays`).

With that premise, the premises of `fullSet_committed_programRuns` give the committed half of
`SourcesFollowed`. With the public half as a premise, they give `FullRelation` at
`semanticInstance x.1 x.2` on every message with the identities. From that the module builds the
`Replay` (`replayOfSourcePremises`), and the decoded run agrees with it (`DecodeRunAgrees`).

## What the replay receives

The replay of a committed source receives one fact: the committed table encodes the source
(`EncodesSource`). That is the hypothesis of the conditional relation `FullRelation`. It fixes
the rows that the bytecode reads (`EncodesSource.readRowsLower`) and the image words
(`EncodesSource.readsImage`). It makes the image claim true at every point
(`EncodesSource.mem_imageClaimLanguage_iff`).

The replay receives no claim at a drawn point. The scalar that the prover reports to the image
stage is a transcript value. The image batch certifies it only up to the batch's error
(`committedImageBatch_forgery_round_by_round_sound`). That error belongs to the composition of
the stages, not to the replay.

## Main definitions

* `ReplaysCommittedSourceAlong`: the replay premise, along a given run.
* `SourcePremises`: what the run needs at each program index.
* `ExtractionPremises`: the length and `SourcePremises` on each message with the identities.

## Main statements

* `fullSet_committed_sourcesFollowed`: the committed half of `SourcesFollowed`.
* `fullRelation_of_sourcePremises`: the extraction premises give the full relation, with no
  `Replay` given in advance.
* `replayOfSourcePremises`, `decodeRunAgrees_of_sourcePremises`: the replay those premises build,
  and the decoded run's agreement with it.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Program

open BinaryJoltQed.Full (fullSet fullHaltSelector)
open BinaryJoltQed.Spec.Full.Epoch1 (ValidMetadata CommittedSource RecordTyping Frame AdviceBytes
  Shape ProgramIndex ProgramData memoryOf noRows)

/-! ### The replay premise along a given run -/

variable {s : Shape}

/-- **An accepting run replays each committed source along the decoded run.** Take a source that
`table` encodes under `key`. If the run accepts, the decoded run `run` follows the source:
`RunFollows`. That is, the run's states are a halting run of the source from its image and the
advice. At each state the decoded program fetches the source's instruction.

Why the run is given: the extraction statement reads one decoded run for every source.
`ReplaysCommittedSource` lets each source pick its own states, which is weaker.

Why the encoding is the evidence, not facts derived from it: FENCE and `LUI x0, 0` lower to the
same row. Rows alone cannot fix which of the two a fetched PC lists. The encoding does. The row,
alignment, halt and image facts follow from it (`EncodesSource.sourceFacts`).
`crates/binary-jolt-trace/src/adapt.rs::Execution` -/
def ReplaysCommittedSourceAlong (typing : RecordTyping (fullSet s.configuration)) (panic : Bool)
    {t : ℕ} (header : Spec.Epoch1.Header s.configuration t) (frame : Frame)
    (bytes : AdviceBytes s.adviceRegion) (run : RunView s) (key : ValidMetadata s.configuration)
    (table : CommittedTable (StaticShape.ofKey key)) (Accepts : Prop) : Prop :=
  ∀ source : CommittedSource (fullSet s.configuration),
    EncodesSource key table source → Accepts →
    RunFollows typing (fullHaltSelector s.configuration) panic header frame noRows
      (memoryOf s.adviceRegion source.imageWord bytes) source.code run

section Along

variable {typing : RecordTyping (fullSet s.configuration)} {panic : Bool} {t : ℕ}
  {header : Spec.Epoch1.Header s.configuration t} {frame : Frame}
  {bytes : AdviceBytes s.adviceRegion} {run : RunView s} {key : ValidMetadata s.configuration}
  {table : CommittedTable (StaticShape.ofKey key)} {Accepts : Prop}

/-- **The replay along a run gives the replay premise of `fullSet_committed_programRuns`,** at
the run's length. A followed run is a halting run of the source (`RunFollows.runsTo`). -/
theorem ReplaysCommittedSourceAlong.replays
    (h : ReplaysCommittedSourceAlong typing panic header frame bytes run key table Accepts) :
    ReplaysCommittedSource typing panic header frame s.adviceRegion bytes run.length key table
      Accepts :=
  fun source enc accepts => (h source enc accepts).runsTo

/-- **The decoded run follows every source that a committed table encodes.** This is the
committed half of `SourcesFollowed`.

Why each premise is there:
* `along` replays each encoded source along the decoded run.
* `accepts` is the accepting run.

`SourcesFollowed` supplies the encoding of each source. No image claim at a drawn point enters.
`crates/binary-jolt-verifier/src/verifier/entry.rs::verify` -/
theorem fullSet_committed_sourcesFollowed
    (along : ReplaysCommittedSourceAlong typing panic header frame bytes run key table Accepts)
    (accepts : Accepts) :
    SourcesFollowed typing (fullHaltSelector s.configuration) panic header frame bytes run
      (.committed key) table :=
  fun source enc => along source enc accepts

end Along

/-! ### The link to the extraction statement -/

/-- **What the decoded run needs at each program index.**

* A public program: the decoded run follows it. This half is not this module's subject, so it
  stays as stated in `SourcesFollowed`.
* A committed key: each source that the table encodes is replayed along the run.

The committed case reads only the statement, the run and the committed table. It reads no
challenge point of the transcript.
`crates/binary-jolt-verifier/src/program.rs::Program` -/
def SourcePremises (typing : RecordTyping (fullSet s.configuration)) (panic : Bool) {t : ℕ}
    (header : Spec.Epoch1.Header s.configuration t) (frame : Frame)
    (bytes : AdviceBytes s.adviceRegion) (run : RunView s) (Accepts : Prop) :
    (index : ProgramIndex s.configuration) →
      ProgramData (fullSet s.configuration) (committedOracle (fullSet s.configuration))
        s.configuration frame index → Prop
  | .publicProgram, program =>
    SourcesFollowed typing (fullHaltSelector s.configuration) panic header frame bytes run
      .publicProgram program
  | .committed key, table =>
    ReplaysCommittedSourceAlong typing panic header frame bytes run key table Accepts

/-- **The premises at an index give `SourcesFollowed` there,** once the run accepts. The
committed case is `fullSet_committed_sourcesFollowed`. -/
theorem SourcePremises.sourcesFollowed {typing : RecordTyping (fullSet s.configuration)}
    {panic : Bool} {t : ℕ} {header : Spec.Epoch1.Header s.configuration t} {frame : Frame}
    {bytes : AdviceBytes s.adviceRegion} {run : RunView s} {Accepts : Prop} :
    {index : ProgramIndex s.configuration} →
      {program : ProgramData (fullSet s.configuration) (committedOracle (fullSet s.configuration))
        s.configuration frame index} →
      SourcePremises typing panic header frame bytes run Accepts index program →
      Accepts →
      SourcesFollowed typing (fullHaltSelector s.configuration) panic header frame bytes run
        index program
  | .publicProgram, _, h, _ => h
  | .committed _, _, along, accepts => fullSet_committed_sourcesFollowed along accepts

section Extraction

variable {typing : ∀ configuration, RecordTyping (fullSet configuration)}
  {decodeRun : BitTableInstance s → (committedBundle s).Data → RunView s}

/-- **What the decoded run needs on each message that satisfies the identities.** Take
identities `Identities` on the statement, the input oracle's data and the message, and a step
count `steps` read from the sheets. On each message that satisfies the identities, two facts
hold.

* The decoded run has the extracted length.
* The decoded run meets `SourcePremises` at the semantic instance's program, with the identities
  as acceptance.

Why the identities are acceptance here: they are what the verifier certifies on an accepting
run. No premise reads a challenge point: the identities and the committed table are
transcript-free.
`crates/binary-jolt-verifier/src/verifier/entry.rs::verify` -/
def ExtractionPremises (typing : ∀ configuration, RecordTyping (fullSet configuration))
    (decodeRun : BitTableInstance s → (committedBundle s).Data → RunView s)
    (Identities : PublicStatement s × (programBundle s).Data → WitnessMessage s → Prop)
    (steps : PublicStatement s × (programBundle s).Data → TraceSheets s → ℕ) : Prop :=
  ∀ x message, Identities x message →
    (decodeRun (semanticInstance x.1 x.2) (x.2, message)).length = steps x message.1 ∧
      SourcePremises (typing s.configuration) x.1.frame.panic (s.headerAt x.1.frame.finalPc)
        x.1.frame (adviceBytesOf s.adviceRegion message.2)
        (decodeRun (semanticInstance x.1 x.2) (x.2, message)) (Identities x message)
        s.index (semanticInstance x.1 x.2).program

variable {Identities : PublicStatement s × (programBundle s).Data → WitnessMessage s → Prop}
  {steps : PublicStatement s × (programBundle s).Data → TraceSheets s → ℕ}

/-- **The extraction premises give the full relation.** On a message that satisfies the
identities, the extracted witness `extractWith steps` is a witness of `FullRelation` at
`semanticInstance x.1 x.2`.

The proof reads no `Replay`: it uses the run's length and `SourcePremises.sourcesFollowed`. -/
theorem fullRelation_of_sourcePremises
    (premises : ExtractionPremises typing decodeRun Identities steps)
    (x : PublicStatement s × (programBundle s).Data) (message : WitnessMessage s)
    (identities : Identities x message) :
    FullRelation typing s x (extractWith steps x message) := by
  obtain ⟨length, sources⟩ := premises x message identities
  have runs := (sources.sourcesFollowed identities).programRuns
  rw [length] at runs
  exact runs

/-- **The replay that the extraction premises build.** Its identities and step count are the
given ones. Its `replays` field is `fullRelation_of_sourcePremises`. -/
def replayOfSourcePremises
    (premises : ExtractionPremises typing decodeRun Identities steps) :
    Replay typing s where
  Identities := Identities
  steps := steps
  replays := fullRelation_of_sourcePremises premises

/-- **The decoded run agrees with the replay that the premises build.** This is
`DecodeRunAgrees` for `replayOfSourcePremises`.
`crates/binary-jolt-verifier/src/verifier/entry.rs::verify` -/
theorem decodeRunAgrees_of_sourcePremises
    (premises : ExtractionPremises typing decodeRun Identities steps) :
    DecodeRunAgrees (replayOfSourcePremises premises) decodeRun := fun x message identities =>
  ⟨(premises x message identities).1,
    (premises x message identities).2.sourcesFollowed identities⟩

end Extraction

end BinaryJoltQed.Piop.Composition.Full.Program
