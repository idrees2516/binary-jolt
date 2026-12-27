import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.BytecodeBatch
import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.PortBatchStep

/-!
# The scheduled port batch has the hosted output language

`PortBatchStep.lean` states two propositions about the scheduled port batch. The batch has the
hosted output language (`PortBatchHostedOutput`). A schedule that runs the batch has it
(`RunsPortBatchHosted`). This file proves both from the batch's `ScheduledBytecodeOutput`
(`portBatchScheduled`) through `ScheduledBytecodeOutput.toHostedOutput`.

The proofs use only the batch's laws (`PortBatchLaws`). The schedule's step plays no part.
`Schedule/BinaryPortBatch.lean` ties the schedule's `memory.bytecode` stage to the binary host's
bytecode step.

## Main statements

* `portBatchHostedOutput`: the port batch has the hosted output language.
* `runsPortBatchHosted`: a schedule that runs the port batch has its hosted output.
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

/-- **The port batch has the hosted output language.** Its output language is the hosted output
language of the scheduled members. The record member's outputs are its reads.

Why the premise `laws` is there: it makes the port batch a bytecode batch
(`portBytecodeBatch`). The hosted output is that of its scheduled output `portBatchScheduled`.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::Shape` -/
theorem portBatchHostedOutput (hr : A.record = some r)
    {err : Router.Slots.Errors (portBatchSpec A contracts ids (shape := shape))}
    (laws : PortBatchLaws A contracts ids native nativeTargets err) :
    PortBatchHostedOutput A contracts ids native nativeTargets hr laws :=
  ⟨(portBatchScheduled A contracts ids native nativeTargets hr laws).toHostedOutput⟩

/-- **A schedule that runs the port batch has its hosted output.** If the schedule's
`memory.bytecode` step is the port batch, the batch has the hosted output language.

Why the premise `laws` is there: `portBatchHostedOutput` needs it. The premise `RunsPortBatch`
inside the statement is not used: the hosted output is a fact about the batch alone.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (`prepare_ports_stream`) -/
theorem runsPortBatchHosted (hr : A.record = some r)
    {err : Router.Slots.Errors (portBatchSpec A contracts ids (shape := shape))}
    (laws : PortBatchLaws A contracts ids native nativeTargets err) :
    RunsPortBatchHosted A contracts ids native nativeTargets hr laws :=
  fun _ _ _ _ _ => portBatchHostedOutput A contracts ids native nativeTargets hr laws

end BinaryJoltQed.Piop.Composition.Full.Schedule
