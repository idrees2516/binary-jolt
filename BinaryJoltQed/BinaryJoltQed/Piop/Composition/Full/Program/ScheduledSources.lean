import BinaryJoltQed.Piop.Composition.Full.Program.FamilyReplay
import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Host

/-!
# The source premises at the scheduled verifier's acceptance

`SourcePremises` and `fullSet_committed_sourcesFollowed` read acceptance as an abstract
proposition `Accepts`. This module fixes it. The run accepts when the verifier of the scheduled
host accepts the statement, the committed data and the transcript (`ScheduledAccepts`). That
verifier is the full schedule `fullRemaining`, run at the host's default route.

Acceptance has a plain form. The scheduled verifier accepts exactly when every check of its
evaluation on the data and the transcript holds (`scheduledAccepts_iff`).

How the host meets the extraction statement: the extraction statement reads a public statement
`x`, the input oracle's data `x.2` and the witness message. The host reads its own instance and
committed data. The maps `instanceOf` and `dataOf` give the host's view of `x` and the message.
For the full verifier's host they are the semantic instance and the pair `(x.2, message)`.

## Main definitions

* `HostAccepts`: a host's verifier accepts an instance, its committed data and a transcript.
* `ScheduledAccepts`: the same for the scheduled host `Host.scheduled`.
* `BaseFamilyReplayedOnScheduledAccept`: the base family's replay premise at that acceptance, at
  masks 0 to 3. `ScheduledReplay.lean` proves it from `IdentitiesOnScheduledAccept`.

## Main statements

* `hostAccepts_iff`, `scheduledAccepts_iff`: acceptance is "every check holds".
* `fullRelation_of_scheduledSourcePremises`: on a transcript that the scheduled verifier accepts,
  the source premises give the full relation.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Program

open Interactive
open BinaryJoltQed.Full (fullSet fullHaltSelector BaseConfiguration)
open BinaryJoltQed.Spec.Full.Epoch1 (Shape ValidMetadata RecordTyping Frame)
open Schedule (DerivedFacts HostBatches Extensions fullWire fullRemaining)

/-! ### Acceptance of a host's verifier -/

/-- **A host's verifier accepts.** The verifier of host `G` after the commitments, at its default
route, reads the instance `i` and the committed data `data`. On the full transcript `tr` it
returns a decision. It accepts when that decision is not a rejection.

How to read the Lean: `Choreo.oracleVerifier` turns the verifier into an oracle verifier.
`decisionOn` runs it on the statement, the data and the transcript.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
def HostAccepts (G : Host) (s : Shape) (i : G.Instance s) (data : (G.Bundle s).Data)
    (tr : OracleTranscript (G.wire s)) : Prop :=
  ((Choreo.oracleVerifier fun i => G.remaining s (G.defaultRoute s) i).decisionOn (i, data)
    tr).isSome

/-- **A host's verifier accepts exactly when every check holds.** The checks are those of the
verifier's evaluation on the committed data and the transcript.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem hostAccepts_iff (G : Host) (s : Shape) (i : G.Instance s) (data : (G.Bundle s).Data)
    (tr : OracleTranscript (G.wire s)) :
    HostAccepts G s i data tr ↔
      ((G.remaining s (G.defaultRoute s) i).eval data tr).1.all Choreo.VerifierCheck.holds := by
  unfold HostAccepts
  rw [Choreo.oracleVerifier_decisionOn_eq]
  split_ifs with h <;> simp [h]

/-! ### Acceptance of the scheduled verifier -/

section Scheduled

variable (H : Host) (σ : Shape → Type) (facts : Shape → DerivedFacts)
  (batches : ∀ s, HostBatches (H.Route s × H.Instance s) (H.Bundle s) (σ s))
  (ext : ∀ s, Extensions (H.Route s × H.Instance s) (H.Bundle s) (σ s))
  (hostFree : ∀ s, (batches s).RouteFree) (extFree : ∀ s st, (ext s st).RouteFree)

/-- **The scheduled verifier accepts.** The host `Host.scheduled` keeps the objects of `H`. Its
verifier is the full schedule. It accepts the instance `i`, the committed data `data` and the
transcript `tr` of the full wire.

Read the arguments after `H` as those of `Host.scheduled`. The scheduled host's wire is the full
wire `fullWire`, so `tr` is a transcript of it.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
def ScheduledAccepts (s : Shape) (i : H.Instance s) (data : (H.Bundle s).Data)
    (tr : OracleTranscript (fullWire (facts s) s (batches s) (ext s))) : Prop :=
  HostAccepts (H.scheduled σ facts batches ext hostFree extFree) s i data tr

/-- **The scheduled verifier accepts exactly when every check of the schedule holds.** The
checks are those of `fullRemaining` at the default route, on the data and the transcript.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem scheduledAccepts_iff (s : Shape) (i : H.Instance s) (data : (H.Bundle s).Data)
    (tr : OracleTranscript (fullWire (facts s) s (batches s) (ext s))) :
    ScheduledAccepts H σ facts batches ext hostFree extFree s i data tr ↔
      ((fullRemaining (facts s) s (batches s) (ext s) (H.defaultRoute s, i)).eval data tr).1.all
        Choreo.VerifierCheck.holds :=
  hostAccepts_iff (H.scheduled σ facts batches ext hostFree extFree) s i data tr

/-! ### The full relation from the scheduled verifier's acceptance -/

/-- **The source premises at the scheduled verifier's acceptance give the full relation.** Take a
public statement `x`, the input oracle's data `x.2`, a witness message and a transcript. Let the
scheduled verifier accept the host's view of them. Assume the decoded run has the extracted
length and `SourcePremises`, with acceptance as that verifier's acceptance. Then the extracted
witness is a witness of `FullRelation` at `semanticInstance x.1 x.2`.

Why each premise is there:
* `instanceOf` and `dataOf` give the host's view of the statement and the message. The full
  verifier's host has the table-free `PublicStatement s` as its instance (`HostObjects.Instance`).
  For it, `instanceOf x` is `x.1` and `dataOf x message` is `(x.2, message)`. The relation and
  the decoder read `semanticInstance x.1 x.2`.
* `length` ties the decoded run to the extracted step count.
* `premises` is what the run needs at the program index: the replay of each encoded source.
* `accepts` is the scheduled verifier's acceptance.

`crates/binary-jolt-verifier/src/verifier/entry.rs::verify` -/
theorem fullRelation_of_scheduledSourcePremises
    {typing : ∀ configuration, RecordTyping (fullSet configuration)} {s : Shape}
    (steps : PublicStatement s × (programBundle s).Data → TraceSheets s → ℕ)
    (decodeRun : BitTableInstance s → (committedBundle s).Data → RunView s)
    (instanceOf : PublicStatement s × (programBundle s).Data → H.Instance s)
    (dataOf : PublicStatement s × (programBundle s).Data → WitnessMessage s → (H.Bundle s).Data)
    (x : PublicStatement s × (programBundle s).Data) (message : WitnessMessage s)
    (tr : OracleTranscript (fullWire (facts s) s (batches s) (ext s)))
    (length : (decodeRun (semanticInstance x.1 x.2) (x.2, message)).length = steps x message.1)
    (premises : SourcePremises (typing s.configuration) x.1.frame.panic
      (s.headerAt x.1.frame.finalPc) x.1.frame (adviceBytesOf s.adviceRegion message.2)
      (decodeRun (semanticInstance x.1 x.2) (x.2, message))
      (ScheduledAccepts H σ facts batches ext hostFree extFree s (instanceOf x)
        (dataOf x message) tr)
      s.index (semanticInstance x.1 x.2).program)
    (accepts : ScheduledAccepts H σ facts batches ext hostFree extFree s (instanceOf x)
      (dataOf x message) tr) :
    FullRelation typing s x (extractWith steps x message) := by
  have runs := (premises.sourcesFollowed accepts).programRuns
  rw [length] at runs
  exact runs

/-! ### The base family's premise at masks 0 to 3 -/

/-- **An accepting scheduled verifier replays the base family of each committed source.** Let the
configuration be one of masks 0 to 3 (`BaseConfiguration`). Let the scheduled verifier accept the
instance `i`, the committed data `data` and the transcript `tr`. Then the decoded run executes
the base RV64IM steps of each committed source correctly: `FamilyReplayedOnAccept` at the base
member.

`baseFamilyReplayedOnScheduledAccept_of_identities` (`ScheduledReplay.lean`) proves it from
`IdentitiesOnScheduledAccept`: acceptance gives the sheet identities and the decoded run.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
def BaseFamilyReplayedOnScheduledAccept {s : Shape} (frame : Frame) (run : RunView s)
    (key : ValidMetadata s.configuration)
    (table : CommittedTable (StaticShape.ofKey key)) (i : H.Instance s)
    (data : (H.Bundle s).Data)
    (tr : OracleTranscript (fullWire (facts s) s (batches s) (ext s))) : Prop :=
  BaseConfiguration s.configuration →
    FamilyReplayedOnAccept ⟨.base, rfl⟩ frame run key table
      (ScheduledAccepts H σ facts batches ext hostFree extFree s i data tr)

end Scheduled

end BinaryJoltQed.Piop.Composition.Full.Program
