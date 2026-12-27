import BinaryJoltQed.Piop.Composition.Full.Program.DecodedReplay
import BinaryJoltQed.Piop.Composition.Full.Program.ScheduledSources

/-!
# The base family's replay at the scheduled verifier's acceptance

`BaseFamilyReplayedOnScheduledAccept` says that an accepting scheduled verifier replays the base
family of each committed source, at masks 0 to 3. `familyReplayedOnAccept_of_identities` proves
that replay for any acceptance, from `IdentitiesOnAccept`. This module takes acceptance to be
the scheduled verifier's (`ScheduledAccepts`).

So the scheduled statement holds once acceptance gives the sheet identities and the decoded run
(`IdentitiesOnAccept` at `ScheduledAccepts`). That is the one premise that reads acceptance. The
others are facts about the frame, the key and the committed table.

## Main definitions

* `IdentitiesOnScheduledAccept`: the scheduled verifier's acceptance gives the sheet identities
  and the decoded run, at each source. It is stated, not proved.

## Main statements

* `baseFamilyReplayedOnScheduledAccept_of_identities`: `IdentitiesOnScheduledAccept` gives
  `BaseFamilyReplayedOnScheduledAccept`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Program

open Interactive
open BinaryJoltQed.Full (fullSet)
open BinaryJoltQed.Full.InstructionSet (CodeAt)
open BinaryJoltQed.Spec.Full.Epoch1 (Shape ValidMetadata Frame AdviceBytes CommittedSource
  memoryOf)
open Schedule (DerivedFacts HostBatches Extensions fullWire)

variable (H : Host) (σ : Shape → Type) (facts : Shape → DerivedFacts)
  (batches : ∀ s, HostBatches (H.Route s × H.Instance s) (H.Bundle s) (σ s))
  (ext : ∀ s, Extensions (H.Route s × H.Instance s) (H.Bundle s) (σ s))
  (hostFree : ∀ s, (batches s).RouteFree) (extFree : ∀ s st, (ext s st).RouteFree)

/-- **The scheduled verifier's acceptance gives a header, the sheet identities and the decoded
run.** It is `IdentitiesOnAccept` with acceptance taken to be `ScheduledAccepts` at the instance
`i`, the committed data `data` and the transcript `tr`. The placed header and its sheets are
existential: the message fixes them.

This is a statement, not a theorem. The core stages of the scheduled host check the identities,
but no lemma yet projects their checks to them. The decoded run's facts are about the host's
decoder, which is abstract.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
def IdentitiesOnScheduledAccept {s : Shape} (frame : Frame) (bytes : AdviceBytes s.adviceRegion)
    (run : RunView s) (key : ValidMetadata s.configuration)
    (names : key.toProgramMetadata = frame.metadata)
    (table : CommittedTable (StaticShape.ofKey key)) (i : H.Instance s)
    (data : (H.Bundle s).Data)
    (tr : OracleTranscript (fullWire (facts s) s (batches s) (ext s))) : Prop :=
  IdentitiesOnAccept frame bytes run key names table
    (ScheduledAccepts H σ facts batches ext hostFree extFree s i data tr)

/-- **An accepting scheduled verifier replays the base family of each committed source**, once
acceptance gives a header, the sheet identities and the decoded run. It proves
`BaseFamilyReplayedOnScheduledAccept` from `IdentitiesOnScheduledAccept`.

Why each premise is there:
* `scope`, `admitted`, `names`, `extent`, `codeBytes`: facts about the shape, the frame, the key
  and the committed table that the replay needs (`familyReplayedOnAccept_of_identities`). None
  of them reads acceptance.
* `onAccept`: what the scheduled verifier's acceptance must give. It is the one premise about
  acceptance.

`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem baseFamilyReplayedOnScheduledAccept_of_identities {s : Shape}
    (scope : s.configuration.InScope = true) (admitted : s.Admitted) {frame : Frame}
    {bytes : AdviceBytes s.adviceRegion} {run : RunView s} {key : ValidMetadata s.configuration}
    {table : CommittedTable (StaticShape.ofKey key)} {i : H.Instance s}
    {data : (H.Bundle s).Data} {tr : OracleTranscript (fullWire (facts s) s (batches s) (ext s))}
    (names : key.toProgramMetadata = frame.metadata) (extent : key.extent.toNat = frame.extent)
    (codeBytes : ∀ source : CommittedSource (fullSet s.configuration),
      EncodesSource key table source → ∀ pc i, source.code pc = some i →
        CodeAt (frame.ramImage (memoryOf s.adviceRegion source.imageWord bytes)) pc i)
    (onAccept : IdentitiesOnScheduledAccept H σ facts batches ext hostFree extFree frame
      bytes run key names table i data tr) :
    BaseFamilyReplayedOnScheduledAccept H σ facts batches ext hostFree extFree frame run
      key table i data tr :=
  fun base => familyReplayedOnAccept_of_identities base scope admitted names extent codeBytes
    onAccept

end BinaryJoltQed.Piop.Composition.Full.Program
