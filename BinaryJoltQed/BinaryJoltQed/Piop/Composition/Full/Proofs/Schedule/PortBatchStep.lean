import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.BytecodePorts
import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Compose

/-!
# A schedule whose `memory.bytecode` stage is the port batch

The full schedule takes the `memory.bytecode` stage from the host's `bytecode` field
(`HostBatches.hostStep`, `Schedule/Compose.lean`). That field is the port batch or a plain step.
This file names the case where the stage is the scheduled port batch, `portBatchScript`.

The hosted output of that batch is stated here as a named proposition,
`PortBatchHostedOutput`. `portBatchHostedOutput` (`Schedule/HostedPortBatch.lean`) proves it
from the batch's laws `PortBatchLaws`, through `ScheduledBytecodeOutput.toHostedOutput`.

A host built with `BytecodeStage.ports` runs the port batch by construction
(`Schedule/PortBatchStage.lean`). Its `memory.bytecode` stage is the bytecode step of the
stage's binary host (`HostBatches.stageStep_eq_binaryBytecode`, `Schedule/BinaryPortBatch.lean`).

## Main definitions

* `RunsPortBatch`: the schedule's `memory.bytecode` step is the port batch.
* `PortBatchHostedOutput`: the port batch has the hosted output language.
* `RunsPortBatchHosted`: a schedule that runs the port batch has its hosted output.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Schedule

open Interactive Verifier.Transcript
open BinaryJoltQed.Piop.Binary (BinaryView DigitPointer BinaryHost)
open BinaryJoltQed.Piop.Hosted (NativeShape NativePart)
open BinaryJoltQed.Piop.Reduce.Ports.General (PortFamilyContract)
open BinaryJoltQed.Piop.Ports (PortId)

variable {O : OracleBundle} {view : BinaryView O} {outerSpec joinSpec spec : OracleProtocolSpec}
  {digits : DigitPointer O view.logT} {writes : Bool}
  {cfg : Bytecode.Configuration}
  {host : BinaryHost view (view.recordDrawCount digits writes) outerSpec joinSpec spec}
  (A : AddonClaims (O := O) cfg (BytecodeStatement host))
  {r : RecordSlot (O := O) cfg (BytecodeStatement host)}
  (contracts : PortId → PortFamilyContract O (BytecodeStatement host)) (ids : List PortId)
  {shape : NativeShape} (native : BytecodeStatement host → NativePart O shape)
  (nativeTargets : BytecodeStatement host → Fin shape.claimCount → F128)

/-- **The schedule's `memory.bytecode` step is the port batch.** At the instance `i` and the
value `v` of the earlier stages, the step runs `portBatchScript` at the statement `stmtOf i v`,
then, for a committed program (`committed`), the column draw. It merges the batch's output, with
the column point of a committed program, into the value with `merge`.

How to read it: `hb` is the host's choice of steps for the full schedule. `Step.ofScript` makes
a script that keeps the oracles into a stage.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (the
`prepare_ports_stream` call),
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/pipeline.rs::prepare_ports_stream`,
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::verify` -/
def RunsPortBatch (committed : Bool) {I σ : Type} (hb : HostBatches I O σ)
    (stmtOf : I → σ → BytecodeStatement host)
    (merge : σ → ScheduledPortBatchOutput A contracts ids committed (shape := shape) → σ) :
    Prop :=
  hb.hostStep .memoryBytecode =
    Step.ofScript (scheduledPortBatchSpec A contracts ids committed (shape := shape))
      (fun i v => scheduledPortBatchScript A contracts ids committed native nativeTargets
        (stmtOf i v)) merge

/-- **The port batch has the hosted output language.** The batch's output language is the
hosted output language of the scheduled members, with the record member's reads as its outputs.

`portBatchHostedOutput` (`Schedule/HostedPortBatch.lean`) proves it from the premise
`PortBatchLaws`, as `ScheduledBytecodeOutput.toHostedOutput (portBatchScheduled ...)`. -/
def PortBatchHostedOutput (hr : A.record = some r)
    {err : Router.Slots.Errors (portBatchSpec A contracts ids (shape := shape))}
    (laws : PortBatchLaws A contracts ids native nativeTargets err) : Prop :=
  Nonempty ((portBytecodeBatch A contracts ids native nativeTargets hr laws).HostedOutput
    (fun w => w.1.sigma) (fun w => w.1.lambdas) (fun w => w.1.draws))

/-- **A schedule that runs the port batch has its hosted output.** If the schedule's
`memory.bytecode` step is the port batch, the batch has the hosted output language.

The premise is not used by `PortBatchHostedOutput`, which is a fact about the batch alone. A
host built with `BytecodeStage.ports` meets the premise by construction. -/
def RunsPortBatchHosted (hr : A.record = some r)
    {err : Router.Slots.Errors (portBatchSpec A contracts ids (shape := shape))}
    (laws : PortBatchLaws A contracts ids native nativeTargets err) : Prop :=
  ∀ {I σ : Type} (committed : Bool) (hb : HostBatches I O σ)
    (stmtOf : I → σ → BytecodeStatement host)
    (merge : σ → ScheduledPortBatchOutput A contracts ids committed (shape := shape) → σ),
    RunsPortBatch A contracts ids native nativeTargets committed hb stmtOf merge →
      PortBatchHostedOutput A contracts ids native nativeTargets hr laws

end BinaryJoltQed.Piop.Composition.Full.Schedule
