import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Order
import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.PortBatchStage

/-!
# The full verifier as its stages in table order

This file assembles the verifier after the sheet message from the stage table of
`Schedule/Order.lean`. Every stage of `Stage.all` becomes one `Step`. A stage runs only when its
`Stage.condition` holds at the shape. Otherwise it is the empty step. The last stage, `finish`,
is the end of the verifier: it receives no rest.

## Who supplies each stage

The table is fixed. The protocols of its stages are parameters, in two groups.

* `Stage.isExtension` marks the thirteen stages that today's epoch-1 verifier never runs: those
  of Xkeccak, Xbigint and the binary products, the image of a committed program and the advice.
  Their steps form an `Extensions` value. The add-ons' `ExtensionSlots` and the image and
  advice packages supply it.
* Every other stage is a host stage. Its step comes from a `HostBatches` value, together with
  the closing script of `finish`.

## Today's batches are split only in part

Today's reader runs the host batches as one script per branch (`PublicVerifier.remaining`). It
fuses the integer front, `spartan.outer`, the slots, the cycles, memory and the openings.
`Schedule/Parity.lean` takes that script whole as the closing script, with every earlier host
step empty. `Schedule/Unreserved.lean` splits the branch without an M reservation: the empty-front
check and the outer batch are host steps, and the slot exchange with everything after it closes
the verifier. Splitting the exchange and the reserved branch further remains.

## Shared ticks

This file does not wire shared ticks. With shared ticks, the stage `keccakNative` is off and its
chain runs inside the integer front. The host step of the front then takes both chains as
parameters (`Schedule/SharedTicks.lean`).

## Main definitions

* `Stage.isExtension`: the stages that today's verifier does not run.
* `Stage.body`: every stage but `finish`, in Rust's order.
* `HostBatches`, `Extensions`: who supplies the steps.
* `fullStep`: the body stages in table order, each guarded by its condition.
* `groupStep`: the stages of one group, in table order.
* `fullWire`, `fullRemaining`: the wire and the verifier after the sheet message.

## Main results

* `all_eq_body`: the stage table is the body followed by `finish`.
* `fullStep_eq_groups`: the body is the five groups in order.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Schedule

open Interactive Interaction
open Spec.Full.Epoch1 (Shape)

namespace Stage

/-- **The stages that today's epoch-1 verifier never runs.** These are the stages of Xbigint,
Xkeccak and the binary products, the image of a committed program, and the advice. At a plain
shape none of them runs (`Stage.runs_of_plain`). -/
def isExtension : Stage → Bool
  | bigintFront | bigintRegistration | keccakNative | keccakRam | productRegistration
  | bigintRecords | productReads | memoryImage | adviceReduction | keccakRecords
  | productPreparation | keccakFinish | adviceOpening => true
  | _ => false

/-- **Every stage before `finish`, in Rust's order.** Each of these stages hands over to a
rest. `finish` ends the verifier. -/
def body : List Stage :=
  all.dropLast

/-- **The stage table is the body followed by `finish`.** -/
theorem all_eq_body : all = body ++ [finish] :=
  rfl

/-- **The extension stages are exactly those that a plain shape skips** in
`Stage.runs_of_plain`. -/
theorem isExtension_iff (st : Stage) :
    st.isExtension = true ↔ st ∈ [bigintFront, bigintRegistration, keccakNative, keccakRam,
      productRegistration, bigintRecords, productReads, memoryImage, adviceReduction,
      keccakRecords, productPreparation, keccakFinish, adviceOpening] := by
  cases st <;> decide

end Stage

/-- **The host's own stages, at the committed oracles `B`.** The verifier serves instances of
type `I` and passes values of type `σ` between stages.

* `start i` is the value before the first stage, at the instance `i`.
* `bytecode` is the stage `memory.bytecode`. A host with ported families gives the port batch
  (`BytecodeStage.ports`), so the schedule runs that batch by construction. Today's epoch-1
  hosts give the empty step (`BytecodeStage.plain`). They run the bytecode batch inside their
  closing script. The port batch with no ports is not that step: it still runs the native and
  add-on claims, and it needs an enabled binary product add-on (`Schedule/PortBatchStage.lean`).
* `step st` is the protocol of every other host stage `st`. The schedule never reads it at an
  extension stage, at `memory.bytecode` or at `finish`.
* `closeWire` and `close` are the stage `finish`: the end of the proof stream and the public
  output checks, with everything before them that the host fuses into its last script.

`crates/binary-jolt-verifier/src/verifier.rs::verify_body`,
`crates/binary-jolt-verifier/src/verifier/openings.rs::finish` -/
structure HostBatches (I : Type) (B : OracleBundle) (σ : Type) where
  /-- The value before the first stage. -/
  start : I → σ
  /-- The stage `memory.bytecode`: the port batch or a plain step. -/
  bytecode : BytecodeStage I B σ
  /-- The protocol of each other host stage. -/
  step : Stage → Step I B σ
  /-- The wire of the closing script. -/
  closeWire : OracleProtocolSpec
  /-- The closing script draws every challenge uniformly. -/
  closeUniform : Choreo.HasUniformChallenges closeWire
  /-- The closing script at an instance, given the value of the last stage. -/
  close : I → σ → Rest B closeWire

/-- **The protocols of the extension stages.** The schedule reads `Extensions st` only at an
extension stage, and only when its condition holds. The add-ons' slots and the image and advice
packages supply them.
`crates/binary-jolt-arith/src/configuration.rs::Addon` -/
abbrev Extensions (I : Type) (B : OracleBundle) (σ : Type) : Type 1 :=
  Stage → Step I B σ

variable {I : Type} {B : OracleBundle} {σ : Type}

/-- **The protocol of a host stage.** At `memory.bytecode` it is the host's `bytecode` stage,
at every other stage the host's `step`. -/
def HostBatches.hostStep (host : HostBatches I B σ) : Stage → Step I B σ
  | .memoryBytecode => host.bytecode.toStep
  | st => host.step st

/-- **The protocol of one stage**, before its condition is applied. An extension stage takes it
from the extensions, any other stage from the host. -/
def stageStep (host : HostBatches I B σ) (ext : Extensions I B σ) (st : Stage) : Step I B σ :=
  if st.isExtension then ext st else host.hostStep st

/-- **The schedule runs the host's `bytecode` stage at `memory.bytecode`**, whatever the
extensions are. For a host built with the port batch, that stage is the port batch.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem stageStep_memoryBytecode (host : HostBatches I B σ) (ext : Extensions I B σ) :
    stageStep host ext .memoryBytecode = host.bytecode.toStep :=
  rfl

/-- **One stage at the shape `s`.** It runs when its condition holds there, and is the empty
step otherwise.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
def guardedStep (facts : DerivedFacts) (s : Shape) (host : HostBatches I B σ)
    (ext : Extensions I B σ) (st : Stage) : Step I B σ :=
  Step.when (st.runs facts s) (stageStep host ext st)

/-- **The body of the verifier at the shape `s`**: every stage but `finish`, in table order, each
guarded by its condition.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
def fullStep (facts : DerivedFacts) (s : Shape) (host : HostBatches I B σ)
    (ext : Extensions I B σ) : Step I B σ :=
  Step.chain (Stage.body.map (guardedStep facts s host ext))

/-- **The stages of one group**, in table order, each guarded by its condition. -/
def groupStep (facts : DerivedFacts) (s : Shape) (host : HostBatches I B σ)
    (ext : Extensions I B σ) (g : StageGroup) : Step I B σ :=
  Step.chain ((Stage.body.filter (·.group = g)).map (guardedStep facts s host ext))

/-- **The body is the five groups in order**: the front, the slots, the cycles, memory and the
closing stages. -/
theorem fullStep_eq_groups (facts : DerivedFacts) (s : Shape) (host : HostBatches I B σ)
    (ext : Extensions I B σ) :
    fullStep facts s host ext =
      (groupStep facts s host ext .front).andThen ((groupStep facts s host ext .slots).andThen
        ((groupStep facts s host ext .cycles).andThen ((groupStep facts s host ext .memory).andThen
          (groupStep facts s host ext .closing)))) := by
  have split : Stage.body = Stage.body.filter (·.group = .front) ++
      (Stage.body.filter (·.group = .slots) ++ (Stage.body.filter (·.group = .cycles) ++
        (Stage.body.filter (·.group = .memory) ++ Stage.body.filter (·.group = .closing)))) := by
    decide
  rw [fullStep, split]
  simp only [List.map_append, Step.chain_append]
  rfl

/-- **The wire of the verifier after the sheet message** at the shape `s`. -/
def fullWire (facts : DerivedFacts) (s : Shape) (host : HostBatches I B σ)
    (ext : Extensions I B σ) : OracleProtocolSpec :=
  (fullStep facts s host ext).wire host.closeWire

/-- The verifier draws every challenge of the full wire uniformly. -/
@[reducible] instance fullWireUniform (facts : DerivedFacts) (s : Shape)
    (host : HostBatches I B σ) (ext : Extensions I B σ) :
    Choreo.HasUniformChallenges (fullWire facts s host ext) :=
  (fullStep facts s host ext).uniform _ host.closeUniform

/-- **The full verifier after the sheet message.** At the instance `i`, it runs the body from the
host's start value and then the closing script.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
def fullRemaining (facts : DerivedFacts) (s : Shape) (host : HostBatches I B σ)
    (ext : Extensions I B σ) (i : I) : Rest B (fullWire facts s host ext) :=
  (fullStep facts s host ext).run i (host.start i) host.closeWire (host.close i)

end BinaryJoltQed.Piop.Composition.Full.Schedule
