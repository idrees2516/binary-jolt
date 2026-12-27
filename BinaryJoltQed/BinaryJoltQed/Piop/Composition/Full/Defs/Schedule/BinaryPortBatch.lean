import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Compose

/-!
# The scheduled port batch is the binary host's bytecode batch

The binary segment ends with its own `memory.bytecode` batch, the field `BinaryHost.bytecode`.
The full schedule runs `memory.bytecode` from the host's field `HostBatches.bytecode`. This file
makes the two the same object when the host gives the port batch.

The binary host that hands the batch its statement cannot already carry the port batch as its
own bytecode step. The batch's statement type `BytecodeStatement host` is read from that host,
so the batch's wire would depend on itself. So the file starts from any binary host and replaces
its bytecode step by the port batch (`portBatchHost`). Every other part is kept: the
outer batch, the join and the points they report.

## Main definitions

* `portBatchHost`: a binary host whose bytecode batch is the port batch.
* `PortBatchStage.binaryHost`: that host for the port batch of a schedule stage.

## Main results

* `portBatchHost_bytecode`: its bytecode step is `portBatchScript` at the statement
  made from the segment's values.
* `PortBatchStage.toStep_eq_binaryBytecode`: the stage runs that host's bytecode step, then the
  column draw of a committed program.
* `HostBatches.stageStep_eq_binaryBytecode`: the schedule of a host built with the port batch
  runs, at `memory.bytecode`, the bytecode step of that binary host.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Schedule

open Interactive Verifier.Transcript
open BinaryJoltQed.Piop.Binary (BinaryView DigitPointer BinaryHost)
open BinaryJoltQed.Piop.Hosted (NativeShape NativePart)
open BinaryJoltQed.Piop.Reduce.Ports.General (PortFamilyContract)
open BinaryJoltQed.Piop.Ports (PortId)

section Host

variable {O : OracleBundle} {view : BinaryView O} {outerSpec joinSpec spec : OracleProtocolSpec}
  {digits : DigitPointer O view.logT} {writes : Bool} {cfg : Bytecode.Configuration}
  (host : BinaryHost view (view.recordDrawCount digits writes) outerSpec joinSpec spec)
  (A : AddonClaims (O := O) cfg (BytecodeStatement host))
  (contracts : PortId → PortFamilyContract O (BytecodeStatement host)) (ids : List PortId)
  {shape : NativeShape} (native : BytecodeStatement host → NativePart O shape)
  (nativeTargets : BytecodeStatement host → Fin shape.claimCount → F128)

/-- **A binary host whose bytecode batch is the port batch.** It is `host` with its bytecode
step replaced. At the outer output `y`, the gather draw $(\sigma, \lambda)$, the join's output
`z` and the record draw, the new step runs `portBatchScript` at the statement made of these
values. The outer batch, the join and every point they report are those of `host`.

How to read it: `host` supplies the statement type `BytecodeStatement host` of the batch. The
batch's claims `A`, `contracts`, `ids`, `native` and `nativeTargets` are read at that type.
The new host's bytecode wire is `portBatchSpec` and its output is `PortBatchOutput`.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (the call of
`prepare_ports_stream`, which hosts the bytecode batch) -/
def portBatchHost :
    BinaryHost view (view.recordDrawCount digits writes) outerSpec joinSpec
      (portBatchSpec A contracts ids (shape := shape)) where
  Input := host.Input
  Outer := host.Outer
  Joined := host.Joined
  Output := PortBatchOutput A contracts ids (shape := shape)
  outer := host.outer
  endpoint := host.endpoint
  values := host.values
  prior := host.prior
  join := host.join
  bitPoint := host.bitPoint
  cyclePoint := host.cyclePoint
  writePoint := host.writePoint
  recordInput := host.recordInput
  bytecode y sigma lambdas z draws :=
    portBatchScript A contracts ids native nativeTargets ⟨y, sigma, lambdas, z, draws⟩
  outer_keeps := host.outer_keeps
  join_keeps := host.join_keeps

/-- **The new host's bytecode step is the port batch** at the statement made of the outer
output, the gather draw, the join's output and the record draw. -/
theorem portBatchHost_bytecode (y : host.Outer) (sigma : Fin view.logRecords → F128)
    (lambdas : Fin 5 → F128) (z : host.Joined)
    (draws : Fin (view.recordDrawCount digits writes) → F128) :
    (portBatchHost host A contracts ids native nativeTargets).bytecode y sigma lambdas z draws =
      portBatchScript A contracts ids native nativeTargets ⟨y, sigma, lambdas, z, draws⟩ :=
  rfl

end Host

variable {I : Type} {B : OracleBundle} {σ : Type}

/-- **The binary host of a scheduled port batch.** It is the stage's binary segment `binary`
with the stage's port batch as its bytecode step (`portBatchHost`). -/
abbrev PortBatchStage.binaryHost (d : PortBatchStage I B σ) :
    BinaryHost d.view (d.view.recordDrawCount d.digits d.writes) d.outerSpec d.joinSpec
      (portBatchSpec d.addons d.contracts d.ids (shape := d.shape)) :=
  portBatchHost d.binary d.addons d.contracts d.ids d.native d.nativeTargets

/-- **The scheduled port batch runs its binary host's bytecode step.** At the instance `i` and
the earlier value `v`, the step runs `BinaryHost.bytecode` of `d.binaryHost` at the values of
the statement `d.stmtOf i v`, then the column draw of a committed program. It merges the output
with `d.merge`.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (the call of
`prepare_ports_stream`),
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::verify` -/
theorem PortBatchStage.toStep_eq_binaryBytecode (d : PortBatchStage I B σ) :
    d.toStep = Step.ofScript
      (scheduledPortBatchSpec d.addons d.contracts d.ids d.committed (shape := d.shape))
      (fun i v => withColumnDraw d.committed (d.binaryHost.bytecode (d.stmtOf i v).outer
        (d.stmtOf i v).sigma (d.stmtOf i v).lambdas (d.stmtOf i v).joined (d.stmtOf i v).draws))
      d.merge :=
  rfl

/-- **The schedule runs the binary host's bytecode step at `memory.bytecode`.** If the host's
`bytecode` field is `BytecodeStage.ports d`, the stage there is the bytecode step of
`d.binaryHost`, at the statement `d.stmtOf i v`, followed by the column draw of a committed
program and merged by `d.merge`. This holds for any extensions `ext`.

Why the premise is there: a host with a plain step at `memory.bytecode` runs no binary batch.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body`,
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (the call of
`prepare_ports_stream`) -/
theorem HostBatches.stageStep_eq_binaryBytecode {hb : HostBatches I B σ}
    {d : PortBatchStage I B σ} (h : hb.bytecode = .ports d) (ext : Extensions I B σ) :
    stageStep hb ext .memoryBytecode =
      Step.ofScript
        (scheduledPortBatchSpec d.addons d.contracts d.ids d.committed (shape := d.shape))
        (fun i v => withColumnDraw d.committed (d.binaryHost.bytecode (d.stmtOf i v).outer
          (d.stmtOf i v).sigma (d.stmtOf i v).lambdas (d.stmtOf i v).joined
          (d.stmtOf i v).draws))
        d.merge := by
  rw [stageStep_memoryBytecode, h]
  exact d.toStep_eq_binaryBytecode

end BinaryJoltQed.Piop.Composition.Full.Schedule
