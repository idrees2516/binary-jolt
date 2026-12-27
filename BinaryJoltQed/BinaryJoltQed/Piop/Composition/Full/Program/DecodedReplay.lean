import BinaryJoltQed.Piop.Composition.Full.Program.BaseReplay
import BinaryJoltQed.Piop.Composition.Full.Program.HeaderAtFrame
import BinaryJoltQed.Piop.Composition.Full.Program.LoweredRows
import BinaryJoltQed.Piop.Composition.Full.Program.RowSourceReplay

/-!
# The decoded run is the run that the sheets replay

`replayOfBaseSource` gives some Sail states that replay a committed base source. The add-ons
read a different object: the run `RunView s` that the host decodes from the committed data. This
module ties the two together and proves the base family's replay premise.

The tie is one identity. Sail is deterministic. If the decoded run starts at the frame's initial
state, follows the Sail run (`RunView.FollowsSail`), and has the step count of the sheets, then
its states are the replayed states (`ReplayedRun.onRun`). So the decoded run is an admissible
Sail run of the base part of the source.

Under a base configuration (masks 0 to 3) that run is an admissible run of `fullSet`
(`Full.admissibleRun_iff_admissibleSailRun_of_base`). Each step of it then follows its family
(`familyStepsFollowed_of_admissibleRun`).

## What acceptance must still give

Two facts are not yet read off the scheduled verifier's acceptance. `IdentitiesOnAccept` names
them at the normalized rows that the bytecode batch reads, at some placed header at the frame
(`HeaderAtFrame`). No statement here takes the projection's placement check `s.core.Placed`.
The transcript checks give the identities only up to the stages' errors. So acceptance here must
be an event that also excludes the stages' bad challenges.

* The sheet identities `CommittedIdentities` at the frame's rows and window. The core stages of
  the scheduled host check them: the bytecode batch, the RAM checks and the BitZ bridge. The
  schedule's `HostBatches` hold those stages, but no lemma yet projects their checks to these
  identities.
* The decoded run follows Sail from the frame's initial state, with the sheets' step count. The
  host's `HostObjects.decodeRun` is abstract, so this is a fact about the chosen decoder.

## Main definitions

* `RunView.FollowsSail`: the decoded run's states are the Sail run from a start state.
* `IdentitiesOnAccept`: acceptance gives the identities and the decoded run, at each source.

## Main statements

* `ReplayedRun.onRun`: the replayed states are the decoded run's states.
* `familyStepsFollowed_of_admissibleRun`: an admissible run of `fullSet` follows every family.
* `baseStepsFollowed_of_identities`: the identities give the base family's steps on the decoded
  run, under a base configuration.
* `familyReplayedOnAccept_of_identities`: `IdentitiesOnAccept` gives the base family's premise.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Program

open Interactive
open BinaryJoltQed.Full (fullSet baseProgram fullHaltSelector BaseConfiguration AdmissibleRun
  PresentMember admissibleRun_iff_admissibleSailRun_of_base)
open BinaryJoltQed.Full.InstructionSet (CodeAt)
open BinaryJoltQed.Constraints.Run.Epoch1 (stepsOfSheets)
open BinaryJoltQed.Machine.Run (AdmissibleSailRun SailPcIs)
open BinaryJoltQed.Protocol (ProtectedWord)
open BinaryJoltQed.Protocol.Tables (PublicRows logKBytecode logKRam)
open BinaryJoltQed.Rv64i (Program Window)
open BinaryJoltQed.Spec (sailPc selectedPlan)
open BinaryJoltQed.Spec.Epoch1 (FitsCapacity PlacedHeader)
open BinaryJoltQed.Spec.Full.Epoch1 (Frame ValidMetadata Shape CommittedSource AdviceBytes
  memoryOf)

variable {s : Shape}

/-! ### The decoded run and the replayed states -/

/-- **The decoded run is the Sail run from `init`.** For each `j` up to the run's length, `j`
Sail steps from `init` succeed and reach the run's state `j`.

Why it matters: Sail is deterministic, so this fixes every state of the run from `init`.
`crates/binary-jolt-trace/src/adapt.rs::adapt` -/
def _root_.BinaryJoltQed.Piop.Composition.Full.RunView.FollowsSail (run : RunView s)
    (init : SailState) : Prop :=
  ∀ j : Fin (run.length + 1), WholeRun.sailRun j.val init = .ok () (run.states j)

/-- **The replayed states are the decoded run's states.** Let the sheets replay a run from
`init` (`ReplayedRun`). Let the decoded run follow Sail from `init`, with the sheets' step
count. Then the decoded run itself is the admissible run. It fits the capacities and ends at
the header's final PC.

Why `length` and `follows`: the replay gives some states. Only Sail's determinism and the equal
length make them the decoded run's states.
`crates/binary-jolt-trace/src/adapt.rs::adapt` -/
theorem ReplayedRun.onRun {f : PlacedHeader} {src : Program} {image : ℕ → Option (BitVec 8)}
    {init : SailState} {W : Window (2 ^ logKRam f.widths)}
    {P : PublicRows (logKRam f.widths) (logKBytecode f.widths)} {panic : Bool}
    {protectedWords : List (ℕ × ℕ)} {sheets : f.Sheets}
    (replayed : ReplayedRun f src image init W P panic protectedWords sheets) (run : RunView s)
    (length : run.length = stepsOfSheets f src P sheets) (follows : run.FollowsSail init) :
    run.length ≤ 2 ^ f.logT ∧
      AdmissibleSailRun src image W P panic (ProtectedWord protectedWords) run.length
        run.states ∧
      FitsCapacity f.header (selectedPlan f.header.integerCapacity) src run.states ∧
      sailPc (run.states (Fin.last run.length)) = some f.header.finalPc.toBitVec := by
  obtain ⟨code, n, states⟩ := run
  dsimp only at length follows ⊢
  subst length
  obtain ⟨bound, replayStates, -, admitted, fits, sail, final⟩ := replayed
  have same : replayStates = states := funext fun j => by
    have h := (sail j).symm.trans (follows j)
    injection h with _ h
  subst same
  exact ⟨bound, admitted, fits, final⟩

/-- **An admissible run of `fullSet` follows every family.** Let the decoded run be an
admissible run of `code` in the frame's window, moved to an equal exponent `a`. Then each step
of each present member retires, stays in the window and keeps the protected words.

Why the exponent `a`: the replay works at the selected widths. The frame's window is at the
frame's own exponent, which admission makes equal.
`crates/binary-jolt-trace/src/adapt.rs::adapt` -/
theorem familyStepsFollowed_of_admissibleRun {frame : Frame}
    {code : (fullSet s.configuration).Program} {run : RunView s}
    {image : ℕ → Option (BitVec 8)} {a b : ℕ} (ram : frame.logKRam = a) {P : PublicRows a b}
    {panic : Bool}
    (admitted : AdmissibleRun (fullSet s.configuration) code image
      ((frame.ramWindow s.configuration).reindex ram) P (fullHaltSelector s.configuration) panic
      (ProtectedWord frame.protectedWords) run.length run.states)
    (member : PresentMember s.configuration) : FamilyStepsFollowed member frame code run := by
  subst ram
  intro m pc i atPc listed
  obtain ⟨pc', i', atPc', -, listed', -, access⟩ := admitted.fetches m
  unfold SailPcIs at atPc atPc'
  obtain rfl : pc' = pc := Option.some.inj (atPc'.symm.trans atPc)
  obtain rfl : i' = ⟨member, i⟩ := Option.some.inj (listed'.symm.trans listed)
  exact ⟨admitted.steps m, access, admitted.keeps m⟩

/-! ### The base family from the identities -/

/-- **The identities give the base family's steps on the decoded run.** Take a base
configuration, a placed header `f` at the frame, and a source that `table` encodes. Let `pub`
be rows the bytecode batch reads for it. Let the sheet identities hold at the frame's rows and
window. Let the decoded run follow Sail from the frame's initial state, with the sheets' step
count. Then every step of every present member follows its family.

Why each premise is there:
* `base`: a run of `fullSet` is then a Sail run of the base part. With an add-on on, other
  words decode.
* `atFrame`: the header has the shape's registration and the frame's final PC.
* `encodes`: the base part is aligned (`EncodesSource.baseProgram_aligned`).
* `names`, `extent`, `ram`, `bytecode`, `reads`, `rows`, `dims`, `scope`: the premises of
  `replayOfBaseSource`. The header's own admission gives its width checks.
* `length`, `follows`: they make the replayed states the decoded run's (`ReplayedRun.onRun`).
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::batch_from_points`,
`stages/memory/bytecode/bytecode_read.rs::BytecodeReadAddress::with_halt_check`, `adapt.rs::adapt`
-/
theorem baseStepsFollowed_of_identities (base : BaseConfiguration s.configuration)
    (scope : s.configuration.InScope = true) {f : PlacedHeader} {frame : Frame}
    (atFrame : HeaderAtFrame s frame f)
    {key : ValidMetadata s.configuration} {table : CommittedTable (StaticShape.ofKey key)}
    {source : CommittedSource (fullSet s.configuration)} {pub : PublicRows 0 key.logKBytecode}
    (memory : ℕ → BitVec 64) (names : key.toProgramMetadata = frame.metadata)
    (extent : key.extent.toNat = frame.extent)
    (ram : frame.logKRam = logKRam f.widths)
    (bytecode : frame.logKBytecode = logKBytecode f.widths)
    (encodes : EncodesSource key table source)
    (reads : ReadsCommittedRows key table source.code pub)
    (rows : ReadRowsLower (fullSet s.configuration) s.configuration key.lowestAddress pub
      (frame.ramImage memory) source.code)
    (dims : Protocol.ExponentRange f.logT f.widths) (sheets : f.Sheets)
    (holds : CommittedIdentities f (selectedFrameRows frame names ram bytecode pub memory)
      (selectedFrameWindow frame s.configuration ram) frame.panic frame.protectedWords sheets)
    (run : RunView s)
    (length : run.length = stepsOfSheets f (baseProgram source.code)
      (selectedFrameRows frame names ram bytecode pub memory) sheets)
    (follows : run.FollowsSail (frame.initial memory)) (member : PresentMember s.configuration) :
    FamilyStepsFollowed member frame source.code run := by
  obtain ⟨registration, logT, logKBytecode, header, placement, records, admitted⟩ := f
  obtain ⟨same, -, -, -, finalPc⟩ := atFrame
  subst same
  have only : BaseInstructionsOnly source.code := fun _ i _ => (base.present_iff i.1.1).mp i.1.2
  have replayed := replayOfBaseSource _ frame memory names extent ram bytecode finalPc.symm
    reads rows only dims admitted.2.1.1 admitted.2.1.2.1 scope sheets holds
  obtain ⟨-, sailRun, -, -⟩ := replayed.onRun run length follows
  obtain ⟨-, kept⟩ := selectedFrameRows_start (names := names) (ram := ram)
    (bytecode := bytecode) (memory := memory) extent reads rows only
  have full := (admissibleRun_iff_admissibleSailRun_of_base base encodes.baseProgram_aligned
    kept).mpr sailRun
  exact familyStepsFollowed_of_admissibleRun ram full member

/-! ### What acceptance must give -/

/-- **Acceptance gives a header, the sheet identities and the decoded run.** If the run accepts,
there is a placed header `f` at the frame, with the frame's exponents as the sums of its widths,
and sheets for it. Then three facts hold at each source that `table` encodes. They hold at the
normalized rows `pub` that the bytecode batch reads for it, at the source's initial memory.

* The sheet identities hold at the frame's rows and window (`CommittedIdentities`).
* The decoded run has the sheets' step count for the base part of the source.
* The decoded run follows Sail from the frame's initial state.

This is a statement, not a theorem. The core stages of the scheduled host check the identities.
No lemma yet projects their checks to them. The last two facts are about the host's decoder,
which is abstract.

Why the rows are normalized (`Protocol.Configured.RowsEncoded`): `ReadsCommittedRows` reads
only the packed sheet, which is zero on a row without an instruction. So it leaves that row's
fields free, for example a nonzero immediate. The M clause of `CommittedIdentities` compares the
rows with a native table, whose empty rows are zero. Without the normalization the statement
would fail at every accepting M-enabled run with a padding row. The rows of
`EncodesSource.readRowsLower` are normalized (`ReadRowsLower.encoded`).

Why the header and the sheets are existential: the conclusion of the replay does not mention
them. So any header and sheets with these facts serve. The intended ones are the message's. The
projection's placement check `s.core.Placed` can fail for an admitted shape (`HeaderAtFrame`),
so the statement does not take it.

What `Accepts` must be: the transcript checks give these identities only up to the stages'
errors. A cheating prover can pass the checks with false identities after a bad challenge. So at
the scheduled verifier's raw acceptance this statement cannot be proved. It is meant for an
acceptance event that also excludes the stages' bad challenges, whose probability the stages'
certificates bound.

Use the certificate form instead. `IdentityCertificates` states one stage certificate per group of
the identities. `SourceIdentityCertificates.identities` composes them at the sum of the stage
errors. This form needs no acceptance event. It stays only while its users remain. They are
`familyReplayedOnAccept_of_identities` here, `IdentitiesOnScheduledAccept` in `ScheduledReplay`,
and the replay of `Proofs/InstanceReplay`.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::batch_from_points`,
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
def IdentitiesOnAccept (frame : Frame) (bytes : AdviceBytes s.adviceRegion) (run : RunView s)
    (key : ValidMetadata s.configuration) (names : key.toProgramMetadata = frame.metadata)
    (table : CommittedTable (StaticShape.ofKey key)) (Accepts : Prop) : Prop :=
  Accepts → ∃ (f : PlacedHeader) (_ : HeaderAtFrame s frame f)
    (ram : frame.logKRam = logKRam f.widths)
    (bytecode : frame.logKBytecode = logKBytecode f.widths) (sheets : f.Sheets),
  ∀ (source : CommittedSource (fullSet s.configuration)) (pub : PublicRows 0 key.logKBytecode),
    EncodesSource key table source → ReadsCommittedRows key table source.code pub →
    Protocol.Configured.RowsEncoded s.configuration key.lowestAddress.toBitVec pub →
    CommittedIdentities f
        (selectedFrameRows frame names ram bytecode pub
          (memoryOf s.adviceRegion source.imageWord bytes))
        (selectedFrameWindow frame s.configuration ram) frame.panic frame.protectedWords
        sheets ∧
      run.length = stepsOfSheets f (baseProgram source.code)
        (selectedFrameRows frame names ram bytecode pub
          (memoryOf s.adviceRegion source.imageWord bytes)) sheets ∧
      run.FollowsSail (frame.initial (memoryOf s.adviceRegion source.imageWord bytes))

/-- **What acceptance must give yields the base family's premise.** Under a base configuration,
`IdentitiesOnAccept` gives `FamilyReplayedOnAccept` at the base member.

Why each premise is there:
* `admitted`: the shape's admission bounds the trace and RAM exponents
  (`HeaderAtFrame.exponentRange`).
* `codeBytes`: the bytes of each encoded source decode at the frame's initial RAM. It gives the
  rows of `EncodesSource.readRowsLower`.
* The others are those of `baseStepsFollowed_of_identities`.
`crates/binary-jolt-verifier/src/verifier/entry.rs::verify` -/
theorem familyReplayedOnAccept_of_identities (base : BaseConfiguration s.configuration)
    (scope : s.configuration.InScope = true) (admitted : s.Admitted) {frame : Frame}
    {bytes : AdviceBytes s.adviceRegion} {run : RunView s} {key : ValidMetadata s.configuration}
    {table : CommittedTable (StaticShape.ofKey key)} {Accepts : Prop}
    (names : key.toProgramMetadata = frame.metadata) (extent : key.extent.toNat = frame.extent)
    (codeBytes : ∀ source : CommittedSource (fullSet s.configuration),
      EncodesSource key table source → ∀ pc i, source.code pc = some i →
        CodeAt (frame.ramImage (memoryOf s.adviceRegion source.imageWord bytes)) pc i)
    (onAccept : IdentitiesOnAccept frame bytes run key names table Accepts) :
    FamilyReplayedOnAccept ⟨.base, rfl⟩ frame run key table Accepts := by
  intro source enc accepts
  obtain ⟨pub, reads, rows⟩ := enc.readRowsLower (codeBytes source enc)
  obtain ⟨f, atFrame, ram, bytecode, sheets, identities⟩ := onAccept accepts
  obtain ⟨holds, length, follows⟩ := identities source pub enc reads rows.encoded
  exact baseStepsFollowed_of_identities base scope atFrame _ names extent ram bytecode enc
    reads rows (atFrame.exponentRange admitted) sheets holds run length follows _

end BinaryJoltQed.Piop.Composition.Full.Program
