import BinaryJoltQed.Piop.Binary.Proofs.PortChecks
import BinaryJoltQed.Piop.Binary.Proofs.PortExit.Memory
import BinaryJoltQed.Piop.Composition.Full.MemoryStream.Carried

/-!
# The step after the cycle join as the memory stream

Rust runs `memory.read`, then `memory.image`, the advice reduction and the continuation requests,
then `memory.value`, right after `router.cycles`.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`, `:45`
(`memory_read::verify`), `:57` (`memory_image::verify`), `:65` (`advice::reduction`), `:71`
(`continuation::requests_with`) and `:87` (`memory_value::verify`).
This file writes the step after the join as the pair read batch followed by the memory stream
(`Composition.Full.MemoryStream.memoryStream`), and proves
`BinaryHost.CycleJoin.PortExit.ReadChecksMemory` for it.

Why the image and advice batches are certified with the value stage, not apart from it: the
value stage takes the image claim and the advice evaluation as its genesis term. A forged image
claim moves that term, so the value stage alone has no certificate at every output of the two
batches. `memoryStream_checked_carrying` certifies the three together.

The continuation requests are not a step here. The full configuration runs from genesis, and
there `continuation::requests_with` returns no request before it reads or draws anything
(`crates/binary-jolt-verifier/src/continuation.rs:307`).

## Main definitions

* `streamAfterSpec`, `streamAfterErrors`: the wire and the errors of the read batch followed by
  the memory stream.
* `MemoryTablesRight`: the committed tables that the two certificates read are well formed.
* `BinaryHost.CycleJoin.StreamAfter`: the step after the join is the pair read batch, the memory
  stream, and a step that packs both outputs into the router steps' output.
* `BinaryHost.CycleJoin.StreamAfter.Handed`: what the step hands on.

## Main results

* `BinaryHost.CycleJoin.StreamAfter.readChecksMemory`: such a step checks the memory claim.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open scoped ENNReal
open Interactive Interaction PFunctor OracleComp Verifier.Transcript
open Router.Slots (Checked Errors)
open Memory.Read (ReadConfig ReadBits PairReads PairReadInput PairReadOutput PortPlan
  pairPortProtocol pairReadProtocolSpec pairOutputLanguage pairRoundError pairUniformChallenges
  portRamVal memoryReads)
open Memory.Value (ImageEncodes UpstreamView ValueClaims)
open Composition.Full.MemoryStream (StreamConfig StreamRecord StreamAccepts StartsRight
  startingWords streamSpec streamErrors memoryStream memoryStream_keeps
  memoryStream_checked_carrying)
open Straddle (wordBits)

attribute [local instance] pairUniformChallenges

section Wire

variable (s : StreamConfig) (config : ReadConfig) (plan : PortPlan) (hasImage hasAdvice pair : Bool)

/-- **The wire of the step after the join**: the pair read batch, then the memory stream, then
an empty step that packs the outputs.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`,
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
def streamAfterSpec : OracleProtocolSpec :=
  FreeM.append (pairReadProtocolSpec plan config.logKRam config.logT) fun _ =>
    FreeM.append (streamSpec s hasImage hasAdvice pair) fun _ => OracleProtocolSpec.done

instance streamAfterSpec_uniform :
    Choreo.HasUniformChallenges (streamAfterSpec s config plan hasImage hasAdvice pair) := by
  unfold streamAfterSpec
  infer_instance

/-- **The errors of the step after the join**: the read batch's `pairRoundError`, then the
memory stream's `streamErrors`. The packing step draws nothing. -/
def streamAfterErrors : Errors (streamAfterSpec s config plan hasImage hasAdvice pair) :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles
    (pairReadProtocolSpec plan config.logKRam config.logT)
    (fun _ => FreeM.append (streamSpec s hasImage hasAdvice pair) fun _ => OracleProtocolSpec.done)
    (pairRoundError plan config.logKRam config.logT) fun _ =>
      combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (streamSpec s hasImage hasAdvice pair)
        (fun _ => OracleProtocolSpec.done) (streamErrors s hasImage hasAdvice pair) fun _ _ => 0

end Wire

/-- **The committed tables are well formed** at the router claims `claims`: the read batch's
port tables read the inventory's RAM, every reader record lies inside the trace and the RAM,
and the advice and image tables encode the advice RAM `advice` and the image `imageWords` when
their batches run.

How to read it: these are the premises of `PortInventory.memoryHolds_checked` and of
`Composition.Full.MemoryStream.MemoryStreamChecked`, on the data `d`. They are facts about the
committed data, which the openings bind. -/
def MemoryTablesRight (s : StreamConfig) (config : ReadConfig)
    (bitsOf : s.value.Oracle.Data → ReadBits config) (inventory : PortInventory s.value.Oracle)
    (hasImage hasAdvice : Bool) (claims : PortedClaims inventory.providerCount)
    (advice imageWords : ℕ → BitVec 64) (d : s.value.Oracle.Data) : Prop :=
  (∀ (k : Fin (2 ^ config.logKRam)) (bit : Fin 64) (cycle : Fin (2 ^ config.logT)),
      portRamVal config (inventory.hooks claims.router) (bitsOf d) d k bit cycle =
        wordBits (inventory.ram d cycle.val k.val) bit.val) ∧
    (∀ id ∈ inventory.readerIds, ∀ record ∈ inventory.records id d,
      record.cycle < 2 ^ config.logT) ∧
    (∀ id ∈ inventory.readerIds, ∀ record ∈ inventory.records id d,
      record.InRam (2 ^ config.logKRam)) ∧
    (hasAdvice = true → s.checked.toConfig.Encodes d advice) ∧
    (hasImage = true → ImageEncodes s.imageView d imageWords)

/-- **An empty step that outputs `x`** is checked from any state that its output test gives. -/
theorem checked_done {O : OracleBundle} {A : Type} (x : A) {d : O.Data} {state : Prop}
    {post : A → O.Data → Prop} {err : Errors OracleProtocolSpec.done} (h : post x d → state) :
    Checked (Choreo.done x (OracleMap.id (Choreo.OracleScope.base O).bundle) :
      Choreo .oracle (.base O) O Unit Unit A OracleProtocolSpec.done) d state post err := by
  by_cases holds : state
  · exact Checked.of_holds holds
  · exact Checked.impossible fun _ accepts => holds (h accepts)

variable {s : StreamConfig} {view : BinaryView s.value.Oracle}
  {digits : DigitPointer s.value.Oracle view.logT} {writes : Bool}
  {outerSpec preSpec bytecodeSpec : OracleProtocolSpec} {stage : CycleStage s.value.Oracle}
  {config : ReadConfig} {inventory : PortInventory s.value.Oracle} {hasImage hasAdvice pair : Bool}
  {host : BinaryHost view (view.recordDrawCount digits writes) outerSpec
    (stage.joinSpec preSpec
      (streamAfterSpec s config inventory.plan.toPortPlan hasImage hasAdvice pair)) bytecodeSpec}

/-- **The step after the join as the read batch and the memory stream.** The step runs the pair
read batch at the read input `input`, then the memory stream on its output, then packs both
outputs into the router steps' output with `joined`.

Why each field is there.
* `claimsOf` and `memoryHolds_iff` say that the port exit's memory claim is the inventory's
  (`PortInventory.MemoryHolds`), as in `BinaryHost.CycleJoin.portedExit`.
* `index`, `entry` and `atPoint` say that the read batch takes the memory claim as one more RAM
  read target, at the router's point: Rust's `RamReadPorts::read_memory`.
* `upstream` is how the value stage reads the read batch's output.
* `readOf`, `streamOf` and their equations read both outputs back from the router steps'
  output. `reported_joined` says the packed output reports the claims sent before the join.
* `after_eq` says what the step after the join is.

`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`, `:45`
(`memory_read::verify`) and `:87` (`memory_value::verify`),
`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamReadPorts::read_memory` -/
structure BinaryHost.CycleJoin.StreamAfter (bitsOf : s.value.Oracle.Data → ReadBits config)
    (reads : PairReads config s.value.Oracle) (link : host.CycleJoin stage)
    (ports : link.PortExit) : Type where
  /-- The port exit's claims as the inventory's ported claims. -/
  claimsOf : ports.Claims → PortedClaims inventory.providerCount
  /-- The port exit's memory claim is the inventory's. -/
  memoryHolds_iff : ∀ c d, ports.MemoryHolds c d ↔ inventory.MemoryHolds (claimsOf c) d
  /-- The read batch's input. -/
  input : link.Pre → stage.batch.Out → PairReadInput config inventory.plan.toPortPlan
  /-- The read target that carries the memory claim. -/
  index : Fin (memoryReads inventory.plan.toPortPlan)
  /-- That read target is the memory claim sent before the join. -/
  entry : ∀ u out, (input u out).1.memory inventory.plan.toPortPlan index =
    (claimsOf (ports.sent u)).memory
  /-- The read batch runs at the router's point. -/
  atPoint : ∀ u out, ((input u out).1.native inventory.plan.toPortPlan).p =
    (claimsOf (ports.sent u)).router.point
  /-- How the value stage reads the read batch's output. -/
  upstream : UpstreamView s.value (PairReadOutput config inventory.plan.toPortPlan)
  /-- The router steps' output, packed from the read batch's and the memory stream's outputs. -/
  joined : link.Pre → stage.batch.Out → PairReadOutput config inventory.plan.toPortPlan →
    StreamRecord s (PairReadOutput config inventory.plan.toPortPlan) × ValueClaims s.value →
    host.Joined
  /-- The read batch's output, read back. -/
  readOf : host.Joined → PairReadOutput config inventory.plan.toPortPlan
  /-- The memory stream's output, read back. -/
  streamOf : host.Joined →
    StreamRecord s (PairReadOutput config inventory.plan.toPortPlan) × ValueClaims s.value
  /-- `readOf` reads the read batch's output. -/
  readOf_joined : ∀ u out a z, readOf (joined u out a z) = a
  /-- `streamOf` reads the memory stream's output. -/
  streamOf_joined : ∀ u out a z, streamOf (joined u out a z) = z
  /-- The packed output reports the claims sent before the join. -/
  reported_joined : ∀ u out a z, ports.reported (joined u out a z) = ports.sent u
  /-- The step after the join is the read batch, the memory stream and the packing step. -/
  after_eq : ∀ u out, link.after u out =
    (pairPortProtocol config s.value.Oracle bitsOf inventory.plan.toPortPlan
      (inventory.hooks (claimsOf (ports.sent u)).router) reads (input u out)).bind fun a =>
        (memoryStream upstream hasImage hasAdvice pair a).bind fun z =>
          Choreo.done (joined u out a z) (OracleMap.id _)

namespace BinaryHost.CycleJoin.StreamAfter

variable {bitsOf : s.value.Oracle.Data → ReadBits config}
  {reads : PairReads config s.value.Oracle} {link : host.CycleJoin stage} {ports : link.PortExit}

/-- **What the step after the join hands on**, at the advice RAM `advice` and the image
`imageWords`: the tables are well formed (`MemoryTablesRight`), the memory stream accepts with
true outputs (`StreamAccepts`), and if the read record starts the value stage right
(`StartsRight`), the read batch's output claims are true.

How to read it: the last clause is the read batch's output test, carried through the memory
stream. The value stage checks the read claims it reads against the true starting RAM; the
other read claims are inputs of `memory.bytecode`, which checks them. -/
def Handed (sa : StreamAfter bitsOf reads link ports) (advice imageWords : ℕ → BitVec 64)
    (j : host.Joined) (d : s.value.Oracle.Data) : Prop :=
  MemoryTablesRight s config bitsOf inventory hasImage hasAdvice (sa.claimsOf (ports.reported j))
      advice imageWords d ∧
    StreamAccepts sa.upstream pair (sa.streamOf j) d ∧
    (StartsRight sa.upstream pair (startingWords s hasImage hasAdvice advice imageWords)
        (sa.readOf j) d →
      (sa.readOf j, d) ∈ pairOutputLanguage config s.value.Oracle bitsOf
        inventory.plan.toPortPlan (inventory.hooks (sa.claimsOf (ports.reported j)).router)
        reads)

/-- **The read batch and the memory stream check the memory claim.** If the memory claim sent
before the join is false, the step after the join hands on `Handed` only after a bad draw, at
the read batch's errors and then the memory stream's.

How to read it: on data whose tables are not well formed, `Handed` is false, so there is
nothing to bound. Otherwise the read batch's certificate (`PortInventory.memoryHolds_checked`)
turns a false memory claim into false read claims. The memory stream carries them
(`memoryStream_checked_carrying`). Both keep the data, so `Handed` reads the starting data.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`, `:45`
(`memory_read::verify`) and `:87` (`memory_value::verify`) -/
theorem readChecksMemory (sa : StreamAfter bitsOf reads link ports)
    (advice imageWords : ℕ → BitVec 64) :
    ports.ReadChecksMemory
      (streamAfterErrors s config inventory.plan.toPortPlan hasImage hasAdvice pair)
      (sa.Handed advice imageWords) := by
  intro u out data
  by_cases tables : MemoryTablesRight s config bitsOf inventory hasImage hasAdvice
    (sa.claimsOf (ports.sent u)) advice imageWords data
  swap
  · refine Checked.impossible fun tr handed => tables ?_
    rw [← ports.reported_after u out data tr]
    exact handed.1
  obtain ⟨opened, cycles, inRam, encodesAdvice, encodesImage⟩ := tables
  rw [sa.after_eq u out]
  refine Router.Slots.Checked.bind_of_keeps
    ((PortInventory.memoryHolds_checked config bitsOf inventory (sa.claimsOf (ports.sent u)) data
      reads opened cycles inRam (sa.input u out) sa.index (sa.entry u out)
      (sa.atPoint u out)).weaken (sa.memoryHolds_iff _ _).2 fun _ _ h => h)
    (PortInventory.pairBatch_keeps config bitsOf inventory _ data reads _) fun a => ?_
  refine Router.Slots.Checked.bind_of_keeps
    (memoryStream_checked_carrying sa.upstream hasImage hasAdvice pair advice imageWords a data _
      encodesAdvice encodesImage)
    (memoryStream_keeps sa.upstream hasImage hasAdvice pair a data) fun z => ?_
  refine checked_done _ fun handed => ?_
  dsimp only [Handed] at handed
  rw [sa.readOf_joined, sa.streamOf_joined, sa.reported_joined] at handed
  exact handed.2

end BinaryHost.CycleJoin.StreamAfter

end BinaryJoltQed.Piop.Binary
