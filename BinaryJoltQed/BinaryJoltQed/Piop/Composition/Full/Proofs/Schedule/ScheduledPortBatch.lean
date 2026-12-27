import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.PortBatchLaws
import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.PortBatchStep

/-!
# A schedule that runs the port batch at `memory.bytecode`

The full schedule reads the `memory.bytecode` stage from the host's `bytecode` field through
`stageStep`. That field is the port batch (`BytecodeStage.ports`) or a plain step.
`RunsPortBatch` says that the stage is the scheduled port batch, for a given statement map and
merge. A host built with the port batch has it by construction (`runsPortBatch_of_ports`).

This file names the property without fixing those two maps: `HostBatches.RunsPortBatchAt`. A
host with it runs the port batch at `memory.bytecode` in the schedule itself (`stageStep`). Its
batch satisfies the laws `portBatchLaws` when the families are lawful and the host terms agree.

## Main definitions

* `HostBatches.RunsPortBatchAt`: the host's `memory.bytecode` step is the port batch.

## Main results

* `HostBatches.runsPortBatchAt_of_runs`: `RunsPortBatch` at any two maps gives the property.
* `HostBatches.runsPortBatch_of_ports`, `HostBatches.runsPortBatchAt_of_ports`: a host built
  with the port batch runs it.
* `HostBatches.stageStep_eq_of_ports`: the schedule of such a host runs the port batch at
  `memory.bytecode`, with no premise on its steps.
* `HostBatches.RunsPortBatchAt.stageStep_eq`: the schedule runs the port batch at
  `memory.bytecode`, whatever the extensions are.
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
  (contracts : PortId → PortFamilyContract O (BytecodeStatement host)) (ids : List PortId)
  {shape : NativeShape} (native : BytecodeStatement host → NativePart O shape)
  (nativeTargets : BytecodeStatement host → Fin shape.claimCount → F128)
  {I σ : Type}

/-- **The host's `memory.bytecode` step is the port batch.** Some statement map `stmtOf` and
some merge `merge` make the step `portBatchScript` at the statement `stmtOf i v`, followed by the
column draw when the program is committed (`committed`), with its output merged by `merge`.

How to read it: this is `RunsPortBatch` with its two maps hidden. They are the host's choice:
how the earlier stages' value gives the batch its statement, and how the batch's output joins
that value.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`
(the `prepare_ports_stream` call) -/
def HostBatches.RunsPortBatchAt (committed : Bool) (hb : HostBatches I O σ) : Prop :=
  ∃ (stmtOf : I → σ → BytecodeStatement host)
    (merge : σ → ScheduledPortBatchOutput A contracts ids committed (shape := shape) → σ),
    RunsPortBatch A contracts ids native nativeTargets committed hb stmtOf merge

/-- `RunsPortBatch` at any two maps gives `RunsPortBatchAt`. -/
theorem HostBatches.runsPortBatchAt_of_runs {committed : Bool} {hb : HostBatches I O σ}
    {stmtOf : I → σ → BytecodeStatement host}
    {merge : σ → ScheduledPortBatchOutput A contracts ids committed (shape := shape) → σ}
    (h : RunsPortBatch A contracts ids native nativeTargets committed hb stmtOf merge) :
    hb.RunsPortBatchAt A contracts ids native nativeTargets committed :=
  ⟨stmtOf, merge, h⟩

/-- **The schedule runs the port batch at `memory.bytecode`.** The stage is not an extension,
so `stageStep` reads the host's step there. For a host with `RunsPortBatchAt`, that step is the
port batch at some statement map and merge, whatever the extensions `ext` are.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem HostBatches.RunsPortBatchAt.stageStep_eq {committed : Bool} {hb : HostBatches I O σ}
    (h : hb.RunsPortBatchAt A contracts ids native nativeTargets committed)
    (ext : Extensions I O σ) :
    ∃ (stmtOf : I → σ → BytecodeStatement host)
      (merge : σ → ScheduledPortBatchOutput A contracts ids committed (shape := shape) → σ),
      stageStep hb ext .memoryBytecode =
        Step.ofScript (scheduledPortBatchSpec A contracts ids committed (shape := shape))
          (fun i v => scheduledPortBatchScript A contracts ids committed native nativeTargets
            (stmtOf i v)) merge := by
  obtain ⟨stmtOf, merge, step⟩ := h
  refine ⟨stmtOf, merge, ?_⟩
  simp only [stageStep, show Stage.memoryBytecode.isExtension = false from rfl,
    Bool.false_eq_true, ↓reduceIte]
  exact step

/-- **A host built with the port batch runs it at `memory.bytecode`.** If the host's `bytecode`
field is `BytecodeStage.ports d`, its stage there is the port batch of `d`, at the statement map
and merge of `d`. This holds by construction.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (the
`prepare_ports_stream` call) -/
theorem HostBatches.runsPortBatch_of_ports {hb : HostBatches I O σ} {d : PortBatchStage I O σ}
    (h : hb.bytecode = .ports d) :
    RunsPortBatch d.addons d.contracts d.ids d.native d.nativeTargets d.committed hb d.stmtOf
      d.merge := by
  show hb.bytecode.toStep = _
  rw [h]
  rfl

/-- **A host built with the port batch has `RunsPortBatchAt`** for the batch of its data. -/
theorem HostBatches.runsPortBatchAt_of_ports {hb : HostBatches I O σ} {d : PortBatchStage I O σ}
    (h : hb.bytecode = .ports d) :
    hb.RunsPortBatchAt d.addons d.contracts d.ids d.native d.nativeTargets d.committed :=
  runsPortBatchAt_of_runs _ _ _ _ _ (runsPortBatch_of_ports h)

/-- **The schedule of a host built with the port batch runs it at `memory.bytecode`.** The
stage is `portBatchScript` at the statement `d.stmtOf i v`, then the column draw of a committed
program, merged by `d.merge`, whatever the extensions `ext` are. No premise on the host's steps
is needed.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem HostBatches.stageStep_eq_of_ports {hb : HostBatches I O σ} {d : PortBatchStage I O σ}
    (h : hb.bytecode = .ports d) (ext : Extensions I O σ) :
    stageStep hb ext .memoryBytecode =
      Step.ofScript (scheduledPortBatchSpec d.addons d.contracts d.ids d.committed
          (shape := d.shape))
        (fun i v => scheduledPortBatchScript d.addons d.contracts d.ids d.committed d.native
          d.nativeTargets (d.stmtOf i v)) d.merge := by
  rw [stageStep_memoryBytecode, h]
  rfl

end BinaryJoltQed.Piop.Composition.Full.Schedule
