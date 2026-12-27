import BinaryJoltQed.Spec.Full.Epoch1.Relation

/-!
# The honest input of completeness

Soundness proves the conditional relation `HaltingRun`. For a committed key it says that every
program the table encodes halts. If the table encodes no program, that holds with any witness.
No execution then exists from which an honest prover could commit records. So the conditional
relation cannot be the input of completeness.

This file states the honest input. For a public program, it is a halting run of that program.
For a committed key, it is a source program, a proof that the table encodes it, and a halting
run of that program. Soundness keeps the conditional relation.

The honest run is also exact. The relation lets a run use fewer records than the header
declares (`CensusFits`). The honest prover declares each live count as the run's count. The
verifier's coverage check reads those counts, and an unused live record makes it fail. So the
honest input asks the run's census to equal each declared live count (`CensusExact`).

## Main definitions

* `CensusExact`: the run fits the header, and each declared live count is the run's count.
* `HonestRunsTo`: a halting run whose census is exact.
* `CommittedExecution`: a program that a committed table encodes, with a halting run of it.
* `HonestProgramRun`: the honest run of a public program or of a committed table.
* `HonestRun`: the honest input of a full instance and witness.

## Main results

* `HonestRunsTo.runsTo`: an honest run is a run of the relation.
* `runsTo_of_honestProgramRun_publicProgram`: for a public program, the honest run is a run of
  the relation.
* `programRuns_of_committedExecution`: if the table encodes only one program, an honest
  execution satisfies the conditional relation.
-/

open Sail Sail.ConcurrencyInterfaceV1 LeanRV64D LeanRV64D.Functions

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Bytecode
open BinaryJoltQed.Protocol (ProtectedWord)
open BinaryJoltQed.Full (InstructionSet fullSet fullHaltSelector)
open BinaryJoltQed.Spec.Full.Epoch1

/-- **The run's census fits the header, and each declared live count is the run's count.**

Read `CensusExact header typing prog states` as `CensusFits` with equality on the counted types.
A type with a count, such as an M class, an Xbigint flavour or a crossing class, must have
exactly as many steps as its declared live count. A Keccak partition carries no count. It keeps
the bound of `CensusFits`, its capacity.

Why equality: the honest prover writes the live count of each type from the run's census. The
verifier's coverage check sums the live records by parity, so an unused live record does not
cancel and the check fails. A run that declares more than it uses is not honest.
`crates/binary-jolt-prover/src/family/counts.rs::FamilyCallCounts::declarations`,
`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs::check_coverage` -/
structure CensusExact {I : InstructionSet} {n : ℕ} {configuration : Configuration} {logT : ℕ}
    (header : BinaryJoltQed.Spec.Epoch1.Header configuration logT) (typing : RecordTyping I)
    (prog : I.Program) (states : Fin (n + 1) → SailState) : Prop
    extends CensusFits header typing prog states where
  /-- Each type with a count has as many steps as its declared live count. -/
  exact : ∀ type, type.hasCount = true →
    censusCount typing prog states type = header.records.liveCount type

/-- **An honest halting run**: `RunsTo` with an exact census.

Program `code` runs `n` steps from `memory` and halts as the header says, as in `RunsTo`. In
addition, each declared live count of the header is the run's count (`CensusExact`). This is the
run from which the honest prover writes its header.
`crates/binary-jolt-prover/src/family/counts.rs::FamilyCallCounts::declarations` -/
def HonestRunsTo (I : InstructionSet) (typing : RecordTyping I)
    (halts : BinaryJoltQed.Full.HaltSelector I) (panic : Bool) {configuration : Configuration}
    {t : ℕ} (header : BinaryJoltQed.Spec.Epoch1.Header configuration t) (frame : Frame)
    (rows : BinaryJoltQed.Verifier.BytecodeRows) (memory : ℕ → BitVec 64) (code : I.Program)
    (n : ℕ) : Prop :=
  n ≤ 2 ^ t ∧ ∃ st : Fin (n + 1) → SailState,
    st 0 = frame.initial memory ∧
    _root_.BinaryJoltQed.Full.AdmissibleRun I code (frame.ramImage memory)
      (frame.ramWindow configuration) (frame.pub rows memory) halts panic
      (ProtectedWord frame.protectedWords) n st ∧
    CensusExact header typing code st ∧
    BinaryJoltQed.Spec.sailPc (st (Fin.last n)) = some header.finalPc.toBitVec

/-- An honest run is a run of the relation: an exact census fits. -/
theorem HonestRunsTo.runsTo {I : InstructionSet} {typing : RecordTyping I}
    {halts : BinaryJoltQed.Full.HaltSelector I} {panic : Bool} {configuration : Configuration}
    {t : ℕ} {header : BinaryJoltQed.Spec.Epoch1.Header configuration t} {frame : Frame}
    {rows : BinaryJoltQed.Verifier.BytecodeRows} {memory : ℕ → BitVec 64} {code : I.Program}
    {n : ℕ}
    (h : HonestRunsTo I typing halts panic header frame rows memory code n) :
    RunsTo I typing halts panic header frame rows memory code n :=
  let ⟨le, st, start, run, census, pc⟩ := h
  ⟨le, st, start, run, census.toCensusFits, pc⟩

/-- **A program that the committed table encodes, with a halting run of it.** This is the
honest input for a committed key. The prover knows the source program behind the key.

* `program` is the source program.
* `encodes` says that the committed table encodes it.
* `runs` is its halting run of `n` steps from its own image and the advice bytes.

The arguments are those of `ProgramRuns` in the committed case.
`crates/binary-jolt-verifier/src/key.rs::ProgramKey` -/
structure CommittedExecution (I : InstructionSet) (oracle : CommittedOracle I)
    (typing : RecordTyping I) (halts : BinaryJoltQed.Full.HaltSelector I) (panic : Bool)
    {configuration : Configuration} {t : ℕ} (header : BinaryJoltQed.Spec.Epoch1.Header configuration t)
    (frame : Frame) (advice : Option AdviceShape) (bytes : AdviceBytes advice) (n : ℕ)
    {key : _} (table : oracle.Table (configuration := configuration) key) where
  /-- The source program behind the key. -/
  program : CommittedSource I
  /-- The committed table encodes it. -/
  encodes : oracle.Encodes key table program
  /-- It runs `n` steps from its image and the advice, and halts as the header says. Its census
  is exact. -/
  runs : HonestRunsTo I typing halts panic header frame noRows
    (memoryOf advice program.imageWord bytes) program.code n

/-- **The honest run of a program.** For a public program, it is the honest halting run of the
source program (`HonestRunsTo`). For a committed table, it is a `CommittedExecution`: a program the
table encodes, with its halting run.

The committed case differs from `ProgramRuns` on purpose. `ProgramRuns` asks every encoded
program to halt, which holds when none is encoded. This asks for one encoded program that does.
`crates/binary-jolt-verifier/src/program.rs::Program` -/
def HonestProgramRun (I : InstructionSet) (oracle : CommittedOracle I) (typing : RecordTyping I)
    (halts : BinaryJoltQed.Full.HaltSelector I) (panic : Bool) {configuration : Configuration}
    {t : ℕ} (header : BinaryJoltQed.Spec.Epoch1.Header configuration t) (frame : Frame)
    (advice : Option AdviceShape) (bytes : AdviceBytes advice) (n : ℕ) :
    (index : ProgramIndex configuration) → ProgramData I oracle configuration frame index → Prop
  | .publicProgram, program =>
    HonestRunsTo I typing halts panic header frame program.rows
      (memoryOf advice (imageMemory program.image) bytes) program.source n
  | .committed _, table =>
    Nonempty (CommittedExecution I oracle typing halts panic header frame advice bytes n table)

/-- **The honest input of completeness** for the instance `i` and the witness `w`. It is the
honest run of the instance's program, with the arguments that `HaltingRun` uses.

Completeness and honest commitment take this input. Soundness keeps `HaltingRun`.
`crates/binary-jolt-verifier/src/verifier/entry.rs::verify` -/
def HonestRun (sup : Supplement) {s : Shape}
    (i : Instance (fullSet s.configuration) (sup.oracle s.configuration) s) (w : Witness s) :
    Prop :=
  HonestProgramRun (fullSet s.configuration) (sup.oracle s.configuration)
    (sup.typing s.configuration) (fullHaltSelector s.configuration) i.frame.panic
    (s.headerAt i.frame.finalPc) i.frame s.adviceRegion w.2 w.1 s.index i.program

section Agreement

variable {I : InstructionSet} {oracle : CommittedOracle I} {typing : RecordTyping I}
  {halts : BinaryJoltQed.Full.HaltSelector I} {panic : Bool} {configuration : Configuration}
  {t : ℕ} {header : BinaryJoltQed.Spec.Epoch1.Header configuration t} {frame : Frame}
  {advice : Option AdviceShape} {bytes : AdviceBytes advice} {n : ℕ}

/-- **For a public program, the honest run is a run of the relation.** Both are halting runs
of the source program. The honest one also has an exact census. -/
theorem runsTo_of_honestProgramRun_publicProgram
    {program : ProgramData I oracle configuration frame .publicProgram}
    (h : HonestProgramRun I oracle typing halts panic header frame advice bytes n .publicProgram
      program) :
    ProgramRuns I oracle typing halts panic header frame advice bytes n .publicProgram
      program :=
  HonestRunsTo.runsTo h

/-- **One encoded program gives the conditional relation.** Suppose the table encodes no other
program. Then the honest execution satisfies `ProgramRuns`, since every encoded program is the
honest one. -/
theorem programRuns_of_committedExecution {key : _}
    {table : oracle.Table (configuration := configuration) key}
    (x : CommittedExecution I oracle typing halts panic header frame advice bytes n table)
    (unique : ∀ other, oracle.Encodes key table other → other = x.program) :
    ProgramRuns I oracle typing halts panic header frame advice bytes n (.committed key)
      table := by
  intro other encodes
  rw [unique other encodes]
  exact x.runs.runsTo

end Agreement

end BinaryJoltQed.Piop.Composition.Full
