import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.BytecodePorts
import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Step

/-!
# The `memory.bytecode` stage of the schedule

Rust runs `memory.bytecode` inside the port reduction (`portBatchScript`). This file gives the
schedule's host two ways to fill that stage.

* `BytecodeStage.ports` holds the port batch with the two maps that place it in the schedule:
  how the earlier stages' value gives the batch its statement, and how the batch's output joins
  that value. The stage is then the port batch by construction.
* `BytecodeStage.plain` holds any step. Today's epoch-1 hosts use it with the empty step. They
  run the bytecode batch inside their closing script instead.

## Why today's hosts do not use the port batch with no ports

The port batch with no port families (`ids = []`) is not the empty step. It still runs the
native bytecode claim and the add-ons' claims. A configuration with no binary product records
gives add-on claims with no record member (`AddonClaims.record = none`). Today's hosts have no
binary view of their committed oracles, which names the batch's statement. So they keep a plain
step.

## The column point of a committed program

With a committed program the verifier holds the program's key, not its rows. After the host batch
it draws the column point of the static opening on the bytecode face, eight coordinates, which the
column opening later uses to bind the batch's 256 column claims to the committed table. With a
public program it draws nothing there. The scheduled step ends with that draw (`withColumnDraw`)
and passes the point on with the batch output (`WithColumnPoint`). For a public program the
step's wire and script are the port batch's own (`scheduledPortBatchSpec_false`,
`scheduledPortBatchScript_false`).
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::verify` (after the batch
absorbs its output values: `static_columns(evidence.transcript(), Face::Bytecode)` when the
program has a key, `:1116-1118`), which the port batch's `run` closure calls
(`crates/binary-jolt-verifier/src/verifier/memory/stream.rs:208`).

## Main definitions

* `bytecodeColumnSpec`: the column draw, eight coordinates for a committed program, none for a
  public one.
* `withColumnDrawSpec`, `WithColumnPoint`, `withColumnDraw`: a script followed by the column draw,
  its wire and its output.
* `scheduledPortBatchSpec`, `scheduledPortBatchScript`: the port batch, then the column draw.
* `PortBatchStage`: the port batch with its statement map and merge.
* `PortBatchStage.toStep`: the batch as a step of the schedule.
* `BytecodeStage`, `BytecodeStage.toStep`: the host's choice at `memory.bytecode`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Verifier.Transcript

/-- **The column draw after the bytecode batch.** For a committed program (`true`) the verifier
draws the column point of the static opening, eight coordinates as one challenge. For a public
program it draws nothing.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs:1116-1118` (`static_columns`) -/
def bytecodeColumnSpec : Bool → OracleProtocolSpec
  | true => OracleProtocolSpec.challenge (Fin 8 → F128) OracleProtocolSpec.done
  | false => OracleProtocolSpec.done

end BinaryJoltQed.Piop.Composition.Full

namespace BinaryJoltQed.Piop.Composition.Full.Schedule

open scoped Interactive.Choreo.ProtocolNotation
open Interactive Interaction PFunctor Verifier.Transcript
open BinaryJoltQed.Piop.Binary (BinaryView DigitPointer BinaryHost)
open BinaryJoltQed.Piop.Hosted (NativeShape NativePart)
open BinaryJoltQed.Piop.Reduce.Ports.General (PortFamilyContract)
open BinaryJoltQed.Piop.Ports (PortId)

/-! ### The column draw after a batch -/

section Columns

variable {O : OracleBundle}

/-- **The wire of a batch `p` followed by the column draw.** For a committed program (`true`) the
column draw follows `p`. For a public program the wire is `p` itself. -/
def withColumnDrawSpec (p : OracleProtocolSpec) : Bool → OracleProtocolSpec
  | true => FreeM.append p fun _ => bytecodeColumnSpec true
  | false => p

/-- **The output of a batch with output `Y`, followed by the column draw.** For a committed
program it is the batch output and the column point $\rho \in \mathbb{F}^8$, the point the column
opening of the bytecode face takes (`Program.columnQuery`). For a public program it is `Y`. -/
def WithColumnPoint (Y : Type) : Bool → Type
  | true => Y × (Fin 8 → F128)
  | false => Y

/-- **The column draw as a script**: the verifier draws the column point and outputs it with its
input. The oracles pass through unchanged. -/
def columnDraw {Y : Type} :
    Choreo.OracleScript Y O (Y × (Fin 8 → F128)) O
      (OracleProtocolSpec.challenge (Fin 8 → F128) OracleProtocolSpec.done) Unit Unit :=
  protocol
    input y, oracles data
    verifier sends challenge columnPoint : Fin 8 → F128
    output (y, columnPoint), oracles data

/-- **A batch script followed by the column draw.** For a committed program the verifier draws
the column point after the batch `s` and outputs it with the batch output. For a public program
the script is `s`.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::verify` -/
def withColumnDraw {Y : Type} {p : OracleProtocolSpec} :
    (committed : Bool) → Choreo .oracle (.base O) O Unit Unit Y p →
      Choreo .oracle (.base O) O Unit Unit (WithColumnPoint Y committed)
        (withColumnDrawSpec p committed)
  | true, s => show Choreo .oracle (.base O) O Unit Unit (Y × (Fin 8 → F128))
      (FreeM.append p fun _ => bytecodeColumnSpec true) from s.bind columnDraw
  | false, s => s

/-- **The column draw keeps the challenges uniform.** -/
instance withColumnDrawUniform (p : OracleProtocolSpec) [u : Choreo.HasUniformChallenges p] :
    (committed : Bool) → Choreo.HasUniformChallenges (withColumnDrawSpec p committed)
  | true => show Choreo.HasUniformChallenges (FreeM.append p fun _ => bytecodeColumnSpec true) from
      @Choreo.HasUniformChallenges.append _ _ u fun _ =>
        inferInstanceAs (Choreo.HasUniformChallenges
          (OracleProtocolSpec.challenge (Fin 8 → F128) OracleProtocolSpec.done))
  | false => u

end Columns

section Scheduled

variable {O : OracleBundle} {view : BinaryView O} {outerSpec joinSpec spec : OracleProtocolSpec}
  {digits : DigitPointer O view.logT} {writes : Bool} {cfg : Bytecode.Configuration}
  {host : BinaryHost view (view.recordDrawCount digits writes) outerSpec joinSpec spec}
  (A : AddonClaims (O := O) cfg (BytecodeStatement host))
  (contracts : PortId → PortFamilyContract O (BytecodeStatement host)) (ids : List PortId)
  {shape : NativeShape} (committed : Bool) (native : BytecodeStatement host → NativePart O shape)
  (nativeTargets : BytecodeStatement host → Fin shape.claimCount → F128)

/-- **The output of the scheduled port batch**: the port batch's output, with the column point
for a committed program. -/
abbrev ScheduledPortBatchOutput : Type :=
  WithColumnPoint (PortBatchOutput A contracts ids (shape := shape)) committed

/-- **The wire of the scheduled port batch**: the port batch, then the column draw of a committed
program. -/
abbrev scheduledPortBatchSpec : OracleProtocolSpec :=
  withColumnDrawSpec (portBatchSpec A contracts ids (shape := shape)) committed

/-- **The scheduled port batch**: `portBatchScript` at the statement, then the column draw of a
committed program. Its output is the batch output, with the column point for a committed program.
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/pipeline.rs::prepare_ports_stream`
(whose `run` closure calls `verify`),
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::verify` -/
def scheduledPortBatchScript :
    Choreo.OracleScript (BytecodeStatement host) O
      (ScheduledPortBatchOutput A contracts ids committed (shape := shape)) O
      (scheduledPortBatchSpec A contracts ids committed (shape := shape)) Unit Unit :=
  fun st => withColumnDraw committed (portBatchScript A contracts ids native nativeTargets st)

/-- For a public program the scheduled wire is the port batch's. -/
theorem scheduledPortBatchSpec_false :
    scheduledPortBatchSpec A contracts ids false (shape := shape) =
      portBatchSpec A contracts ids (shape := shape) :=
  rfl

/-- For a public program the scheduled batch is `portBatchScript`. -/
theorem scheduledPortBatchScript_false :
    scheduledPortBatchScript A contracts ids false native nativeTargets =
      portBatchScript A contracts ids native nativeTargets :=
  rfl

end Scheduled

/-- **The port batch, placed in the schedule.** The verifier serves instances of type `I`,
reads the committed oracles `B` and passes values of type `σ` between stages.

The fields are those of `portBatchScript`, then two maps.

* `view` through `binary` fix the binary segment that hands the batch its statement.
* `addons`, `contracts`, `ids`, `native` and `nativeTargets` are the batch's claims.
* `committed` says whether the program is committed: then the step ends with the column draw.
* `stmtOf i v` is the batch's statement at the instance `i`, after the earlier stages gave `v`.
* `merge v out` is the value passed on after the batch output `out`, which carries the column
  point for a committed program.

`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (the
`prepare_ports_stream` call),
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/pipeline.rs::prepare_ports_stream` -/
structure PortBatchStage (I : Type) (B : OracleBundle) (σ : Type) where
  /-- The binary view of the committed oracles. -/
  view : BinaryView B
  /-- The wire of the binary segment's outer batch. -/
  outerSpec : OracleProtocolSpec
  /-- The wire of the binary segment's join. -/
  joinSpec : OracleProtocolSpec
  /-- The wire of the binary segment. -/
  spec : OracleProtocolSpec
  /-- The digit pointer of the record draw. -/
  digits : DigitPointer B view.logT
  /-- Whether the records carry writes. -/
  writes : Bool
  /-- The bytecode configuration: which add-ons are on. -/
  cfg : Bytecode.Configuration
  /-- The binary segment that hands the batch its statement. -/
  binary : BinaryHost view (view.recordDrawCount digits writes) outerSpec joinSpec spec
  /-- The add-ons' claims, in Rust's order. -/
  addons : AddonClaims (O := B) cfg (BytecodeStatement binary)
  /-- The contract of each port family. -/
  contracts : PortId → PortFamilyContract B (BytecodeStatement binary)
  /-- The port families of the batch, in key order. -/
  ids : List PortId
  /-- The shape of the native bytecode claim. -/
  shape : NativeShape
  /-- The native bytecode claim at each statement. -/
  native : BytecodeStatement binary → NativePart B shape
  /-- The targets of the native claims at each statement. -/
  nativeTargets : BytecodeStatement binary → Fin shape.claimCount → F128
  /-- Whether the program is committed, so that the verifier draws the column point. -/
  committed : Bool
  /-- The batch's statement at an instance, from the earlier stages' value. -/
  stmtOf : I → σ → BytecodeStatement binary
  /-- The value passed on after the batch and the column point of a committed program. -/
  merge : σ → ScheduledPortBatchOutput addons contracts ids committed (shape := shape) → σ

variable {I : Type} {B : OracleBundle} {σ : Type}

/-- **The port batch as a step of the schedule.** At the instance `i` and the earlier value `v`
the step runs `portBatchScript` at the statement `stmtOf i v`, then, for a committed program, the
column draw. It merges the output with `merge`.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (the
`prepare_ports_stream` call),
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::verify` -/
def PortBatchStage.toStep (d : PortBatchStage I B σ) : Step I B σ :=
  Step.ofScript (scheduledPortBatchSpec d.addons d.contracts d.ids d.committed (shape := d.shape))
    (fun i v => scheduledPortBatchScript d.addons d.contracts d.ids d.committed d.native
      d.nativeTargets (d.stmtOf i v))
    d.merge

/-- **The host's choice at `memory.bytecode`.**

* `plain step`: the stage is `step`. Today's epoch-1 hosts give the empty step here.
* `ports batch`: the stage is the port batch `batch`, by construction.

`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
inductive BytecodeStage (I : Type) (B : OracleBundle) (σ : Type) where
  /-- Any step, for a host that runs the bytecode batch elsewhere. -/
  | plain (step : Step I B σ)
  /-- The port batch with its statement map and merge. -/
  | ports (batch : PortBatchStage I B σ)

/-- **The step that runs at `memory.bytecode`.** -/
def BytecodeStage.toStep : BytecodeStage I B σ → Step I B σ
  | .plain step => step
  | .ports batch => batch.toStep

end BinaryJoltQed.Piop.Composition.Full.Schedule
