import BinaryJoltQed.InstructionSet.Full.BaseRun
import BinaryJoltQed.Spec.Full.Epoch1.Census
import BinaryJoltQed.Spec.Full.Epoch1.Instance

/-!
# The halting relation of a full shape

The relation says that a program halts at the declared output. The witness is the step count
`n` and, when the shape has an advice region, the advice bytes. The relation holds when the
program has an admissible run of `n` steps that satisfies four conditions.

* The run starts from the initial RAM, with the advice written into the advice region.
* It stays inside the window, keeps the protected words and halts at the final PC.
* Its census fits the header's record counts.
* It has at most `2^log_T` steps.

For a public program the run is of the public source program. For a committed program the
verifier never sees the program, and nothing proves that key generation was honest. So the
relation is conditional: every program that the committed table encodes has such a run.

The instruction set of a configuration is `fullSet`: RV64IM and each add-on whose flag is on.
Rust decodes the words of every add-on and then rejects a program whose configuration lacks it.
`fullSet` instead leaves the word of an absent add-on undecoded, so Sail treats it as an
illegal instruction. Either way no run executes that word as the add-on instruction.

Today's relation also asks that Sail's own step function reproduce the run. Sail has no
semantics for add-on instructions, so the full relation drops that conjunct. At the base set
the conjunct follows from the run (`Embedding/Relation.lean`).

## Main definitions

* `Supplement`: the record typing and the committed tables per configuration.
* `Witness`: the step count and the advice bytes.
* `RunsTo`: an admissible run of one program from one initial memory.
* `ProgramRuns`, `HaltingRun`: the relation for a public or a committed program.
-/

open Sail Sail.ConcurrencyInterfaceV1 LeanRV64D LeanRV64D.Functions

noncomputable section

namespace BinaryJoltQed.Spec.Full.Epoch1

open Bytecode Verifier Rv64i
open BinaryJoltQed.Full (InstructionSet fullSet fullHaltSelector)
open Protocol (ProtectedWord)

/-- What the full relation needs beyond `fullSet`, per configuration: the record type of each
step and the committed tables. `InstructionSet` has neither, so this bundle carries them.
`crates/binary-jolt-arith/src/configuration.rs::Configuration` -/
structure Supplement where
  /-- The record type of each step of the configuration's set. -/
  typing : (configuration : Configuration) → RecordTyping (fullSet configuration)
  /-- The committed tables and their encoding predicate. -/
  oracle : (configuration : Configuration) → CommittedOracle (fullSet configuration)

/-- The witness of a full shape: the step count and the advice bytes. A shape without an
advice region has `Unit` in place of the bytes. -/
def Witness (s : Shape) : Type :=
  ℕ × AdviceBytes s.adviceRegion

/-- The rows given to the run of a committed program. The verifier holds no rows for it. The
run reads only the entry PC, final PC and RAM columns of its public rows, which the frame sets. -/
def noRows : BytecodeRows :=
  ⟨#[], #[], #[], #[], #[], #[], #[], #[], #[], #[]⟩

/-- Program `code` runs `n` steps from initial memory `memory` and halts as the header says.

Read the conjuncts in order. The run has at most `2^t` steps. Its first state is the frame's
initial state. It is an admissible run of `code` that keeps the protected words. At the final
PC the code holds the halt that `halts` selects for `panic`. Its census fits the header's usable
records, which also bounds the slots of the BitZ plan (`CensusFits.jointSteps_le`). Its last PC
is the header's final PC.
`crates/binary-jolt-verifier/src/proof/execution_header.rs::RegisteredHeaderLayout::read`,
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::check_public_halt` -/
def RunsTo (I : InstructionSet) (typing : RecordTyping I) (halts : Full.HaltSelector I)
    (panic : Bool)
    {configuration : Configuration} {t : ℕ} (header : Spec.Epoch1.Header configuration t)
    (frame : Frame) (rows : BytecodeRows) (memory : ℕ → BitVec 64) (code : I.Program)
    (n : ℕ) : Prop :=
  n ≤ 2 ^ t ∧ ∃ st : Fin (n + 1) → SailState,
    st 0 = frame.initial memory ∧
    Full.AdmissibleRun I code (frame.ramImage memory) (frame.ramWindow configuration)
      (frame.pub rows memory) halts panic (ProtectedWord frame.protectedWords) n st ∧
    CensusFits header typing code st ∧
    sailPc (st (Fin.last n)) = some header.finalPc.toBitVec

/-- The program of the instance runs `n` steps with the given advice.

For a public program, the source program runs from its image and the advice. For a committed
key, every program that the table encodes runs from its own image and the advice. No premise
says that the key was generated honestly.
`crates/binary-jolt-verifier/src/program.rs::Program` -/
def ProgramRuns (I : InstructionSet) (oracle : CommittedOracle I) (typing : RecordTyping I)
    (halts : Full.HaltSelector I) (panic : Bool) {configuration : Configuration} {t : ℕ}
    (header : Spec.Epoch1.Header configuration t) (frame : Frame) (advice : Option AdviceShape)
    (bytes : AdviceBytes advice) (n : ℕ) :
    (index : ProgramIndex configuration) → ProgramData I oracle configuration frame index → Prop
  | .publicProgram, program =>
    RunsTo I typing halts panic header frame program.rows
      (memoryOf advice (imageMemory program.image) bytes) program.source n
  | .committed key, table =>
    ∀ program : CommittedSource I, oracle.Encodes key table program →
      RunsTo I typing halts panic header frame noRows (memoryOf advice program.imageWord bytes)
        program.code n

/-- The halting relation of a full shape. The witness `w` is the step count `w.1` and the
advice bytes `w.2`.

The instruction set is `fullSet` of the shape's configuration. The halt is the one that
`fullHaltSelector` gives for the public panic bit: `EBREAK` on panic, the success marker
otherwise. The configuration and the panic bit fix it. Neither the prover nor a quantifier
chooses it. The typing and tables come from `sup`.
`crates/binary-jolt-verifier/src/verifier/entry.rs::verify`,
`crates/binary-jolt-verifier/src/public/bytecode/halt.rs::HaltSuccessor::variant` -/
def HaltingRun (sup : Supplement) {s : Shape}
    (i : Instance (fullSet s.configuration) (sup.oracle s.configuration) s)
    (w : Witness s) : Prop :=
  ProgramRuns (fullSet s.configuration) (sup.oracle s.configuration)
    (sup.typing s.configuration) (fullHaltSelector s.configuration) i.frame.panic
    (s.headerAt i.frame.finalPc) i.frame s.adviceRegion w.2 w.1 s.index i.program

end BinaryJoltQed.Spec.Full.Epoch1
