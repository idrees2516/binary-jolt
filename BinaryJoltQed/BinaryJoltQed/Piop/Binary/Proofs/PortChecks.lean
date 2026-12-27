import BinaryJoltQed.Piop.Binary.Proofs.Component
import BinaryJoltQed.Piop.Router.Cycles.Proofs.Keeps

/-!
# The segment checks the port exit's claims

The step before the cycle join sends the memory claim $c_{\mathrm{mem}}$ and the increment
claims $c_{\Delta,P}$ (`BinaryHost.CycleJoin.PortExit`). Rust checks both inside the span of the
segment, not after it.
* `memory.read` takes $c_{\mathrm{mem}}$ as one more RAM read target. It runs right after
  `router.cycles`, so in Lean it is the first stage of the step after the cycle join.
  `crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`, `:45`
  (`memory_read::verify::verify_stream`),
  `crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamReadPorts::read_memory`.
* `reduce.ports` takes each $c_{\Delta,P}$ as the residual of its provider's family. The families
  are members of the `memory.bytecode` batch, next to the record member.
  `crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`, `:179`
  (`prepare_ports_stream`) and `:196` (the port families join the batch),
  `batch/pipeline.rs::PortBatchInputs::new`.

So a later stage cannot catch a false port exit claim: once `memory.read` has drawn, every claim
it hands on may be true. This file charges both checks to the segment, under two named premises,
and states a certificate of the segment whose final claims leave the port exit out.

## The two premises

Neither is proved for an abstract host's steps.
* `BinaryHost.CycleJoin.PortExit.ReadChecksMemory`: the step after the join checks the memory
  claim. The join itself keeps the data (`Router.Cycles.configuredProtocol_keeps`), so the
  premise covers only the step after it. `PortInventory.memoryHolds_checked_through_value`
  certifies the pair read batch followed by the pair value batch, and
  `PortInventory.holds_checked_of_committed_tables` certifies the read batch followed by the
  port reduction on the committed tables. `BinaryHost.CycleJoin.StreamAfter.readChecksMemory`
  proves the premise for a step after the join written as the pair read batch followed by
  Rust's memory stream (`BinaryHost.CycleJoin.StreamAfter`).
* `BinaryHost.BytecodeBatch.HostsPorts`: a true input of the bytecode batch makes the increment
  claims true, and the claims that the step after the join hands to the batch. Rust's batch
  hosts the port families and builds its native members from the outputs of `memory.read` and
  `memory.value`. `Composition.Full.Schedule.portBytecodeBatch_hostsPorts` proves it for the
  scheduled port batch, from a fact about the port families alone.

## Main results

* `BinaryHost.CycleJoin.PortExit.checked_read`: the join and the step after it check the memory
  claim, from `ReadChecksMemory` and the join's keeping of the data.
* `BinaryHost.CycleJoin.checked_outputs_checkingMemory`: the router steps' certificate with the
  memory claim checked inside them.
* `checked_segment_checkingPorts`: the segment's certificate whose final claims are the bytecode
  batch's output claims and `BinaryHost.CycleJoin.CheckedClaims`, which leave the port exit out.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open scoped ENNReal
open Interactive Interaction PFunctor OracleComp Verifier.Transcript Piop.Hosted
open Router.Slots (Checked Errors)

variable {O : OracleBundle} {view : BinaryView O} {digits : DigitPointer O view.logT}
  {writes : Bool} {outerSpec preSpec afterSpec bytecodeSpec : OracleProtocolSpec}
  [Choreo.HasUniformChallenges preSpec] [Choreo.HasUniformChallenges afterSpec]
  [Choreo.HasUniformChallenges bytecodeSpec] {stage : CycleStage O}
  {host : BinaryHost view (view.recordDrawCount digits writes) outerSpec
    (stage.joinSpec preSpec afterSpec) bytecodeSpec}

/-- **`memory.read` checks the memory claim** (a premise for an abstract host). Take a
step-before output `u` and any output `out` of the cycle join. Run the step after the join at
the data `data` the router steps start from. If the memory claim sent before the join is false,
this step accepts with true claims `handed` only after a bad draw, at the errors `afterErr`.

How to read it: the step after the join runs `memory.read`, `memory.image`, the advice
reduction, the continuation requests and `memory.value`, in Rust's order. `handed` is what those
stages hand on: to the bytecode batch and to the openings. `memory.read` takes $c_{\mathrm{mem}}$
as one more RAM read target, so a false $c_{\mathrm{mem}}$ makes its input false. The premise
starts at `data` because the join returns the data it starts from
(`Router.Cycles.configuredProtocol_keeps`); `PortExit.checked_read` composes the two.
Why it is a premise: the host's step after the join is abstract here.
`StreamAfter.readChecksMemory` proves it when that step is the pair read batch followed by the
memory stream (`BinaryHost.CycleJoin.StreamAfter`).
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`, `:45`
(`memory_read::verify::verify_stream`) and `:87` (`memory_value::verify::verify_stream`),
`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamReadPorts::read_memory` -/
def BinaryHost.CycleJoin.PortExit.ReadChecksMemory {link : host.CycleJoin stage}
    (ports : link.PortExit) (afterErr : Errors afterSpec)
    (handed : host.Joined → O.Data → Prop) : Prop :=
  ∀ u out (data : O.Data), Checked (link.after u out) data
    (ports.MemoryHolds (ports.sent u) data) (fun z _ => handed z data) afterErr

omit [Choreo.HasUniformChallenges preSpec] [Choreo.HasUniformChallenges bytecodeSpec] in
/-- **The join and the step after it check the memory claim.** If the memory claim sent before
the join is false, the join and the step after it accept with true claims `handed` only after a
bad draw. The join adds no error of its own here: it keeps the data
(`Router.Cycles.configuredProtocol_keeps`), so the claim stays false, and the step after it
catches it (`ReadChecksMemory`). -/
theorem BinaryHost.CycleJoin.PortExit.checked_read {link : host.CycleJoin stage}
    (ports : link.PortExit) {afterErr : Errors afterSpec} {handed : host.Joined → O.Data → Prop}
    (hRead : ports.ReadChecksMemory afterErr handed) (u : link.Pre) (data : O.Data)
    (joinErr : Errors stage.spec) :
    Checked ((stage.join (link.statement u)).bind fun out => link.after u out) data
      (ports.MemoryHolds (ports.sent u) data) (fun z _ => handed z data)
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles stage.spec (fun _ => afterSpec)
        joinErr fun _ => afterErr) := by
  refine Checked.bind_of_keeps (mid := fun _ _ => ports.MemoryHolds (ports.sent u) data) ?_
    (fun tr => Router.Cycles.configuredProtocol_keeps stage.phase stage.native stage.hosted
      (link.statement u) data tr) fun out => hRead u out data
  by_cases hMemory : ports.MemoryHolds (ports.sent u) data
  · exact checked_of_true hMemory
  · exact Checked.impossible fun _ h => hMemory h

/-- **The bytecode batch hosts the port families** (a premise; unproved for the host's steps). A
true input of the batch makes every increment claim that the router steps report true, and the
claims `hosted` that the step after the join hands to the batch.

How to read it: this is the analogue of the field `claim_of_input` for the other members of the
batch. Rust hosts each port family with its increment claim $c_{\Delta,P}$ as the family's
residual, and builds the batch's native members from the outputs of `memory.read` and
`memory.value`. `Composition.Full.Schedule.portBytecodeBatch_hostsPorts` proves it for the
full configuration's scheduled port batch, with no hosted claim, from the premise that the port
families check the increment claims (`PortFamiliesCheckIncrements`).
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`, `:179`
(`prepare_ports_stream`) and `:196` (the port families),
`batch/pipeline.rs::PortBatchInputs::new` -/
def BinaryHost.BytecodeBatch.HostsPorts (batch : host.BytecodeBatch digits writes)
    {link : host.CycleJoin stage} (ports : link.PortExit) (hosted : host.Joined → O.Data → Prop) :
    Prop :=
  ∀ y sigma lambdas z draws (data : O.Data),
    (batch.statement y sigma lambdas z draws, data) ∈ batch.inputLanguage →
      ports.IncrementsHold (ports.reported z) data ∧ hosted z data

/-- **The claims the segment hands to the openings**: the cycle join's output claims, the claims
`opened` that the step after the join hands to the openings, and the packed claim at the
product endpoint. `reduce.cycles` reduces the first and the last with every other family claim,
and the trace opening checks them. The port exit's claims are not among them: the segment
checks those itself (`checked_segment_checkingPorts`).
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles`,
`crates/binary-jolt-verifier/src/stages/link/binary/gf.rs::packed_claim`,
`crates/binary-jolt-verifier/src/verifier/openings.rs::verify_stream` -/
def BinaryHost.CycleJoin.CheckedClaims (link : host.CycleJoin stage)
    (opened : host.Joined → O.Data → Prop) (y : host.Outer) (z : host.Joined) (data : O.Data) :
    Prop :=
  stage.OutputHolds (link.cycleOutput z) data ∧ opened z data ∧
    view.PackedClaim (host.endpoint y) (host.values y) data

omit [Choreo.HasUniformChallenges bytecodeSpec] in
/-- **The router steps check the memory claim.** Take digits that encode the view's pointers,
with cycle zero at every dead record. Suppose the prior term plus the gather residual is nonzero,
or `outerOk` fails. Then the router steps accept with true join outputs, true increment claims
and true handed-on claims only after a bad draw. The error is the join's own.

How to read it: as in `BinaryHost.CycleJoin.checked_outputs`, the failed equation leaves a false
join input or a false port exit (`PreSound`). A false join input or false increment claims are
carried to the output (`checked_joinAfter`, `PortExit.checked_carried_of`). A false memory claim
is caught by `memory.read` inside the step after the join (`hRead`,
`PortExit.checked_read`). -/
theorem BinaryHost.CycleJoin.checked_outputs_checkingMemory (link : host.CycleJoin stage)
    (ports : link.PortExit) (linkError : ℝ≥0∞) (agree : stage.batch.TerminalAgrees)
    (contract : stage.native.OutputContract)
    (linkSound : Router.Cycles.LinkPhaseSound linkError stage.phase stage.native stage.hosted)
    (data : O.Data) {outerOk : host.Outer → Prop} (preErr : Errors preSpec)
    (afterErr : Errors afterSpec) (hPre : link.PreSound ports digits data outerOk preErr)
    (hosted opened : host.Joined → O.Data → Prop)
    (hRead : ports.ReadChecksMemory afterErr fun z d => hosted z d ∧ opened z d)
    (y : host.Outer) (sigma : Fin view.logRecords → F128) (lambdas : Fin 5 → F128) :
    Checked (host.join y sigma lambdas) data
      ((digits.Encodes data view.logRecords (view.pointer data) ∧
          (∀ record, view.live ≤ record → view.pointer data record = 0) →
          host.prior y sigma data +
            view.gatherResidual (host.endpoint y) sigma (host.values y) lambdas data = 0) ∧
        outerOk y)
      (fun z out => stage.OutputHolds (link.cycleOutput z) out ∧
        (ports.IncrementsHold (ports.reported z) data ∧ hosted z data ∧ opened z data))
      (stage.joinErrors linkError preErr afterErr) := by
  rw [link.join_eq]
  refine Checked.bind_of_keeps (hPre y sigma lambdas) (link.pre_keeps y sigma lambdas data)
    fun u => ?_
  exact ((ports.checked_carried_of ports.IncrementsHold u data
      (link.checked_joinAfter linkError agree contract linkSound u data afterErr)).and
    (ports.checked_read hRead u data _)).weaken
      (fun ⟨⟨hInput, hIncrements⟩, hMemory⟩ => ⟨hInput, hMemory, hIncrements⟩)
    fun _ _ ⟨hOutput, hIncrements, hHanded⟩ => ⟨⟨hOutput, hIncrements⟩, hHanded⟩

/-- **The segment certifies the relation and checks the port exit itself.** If the component's
relation or `start` is false, the segment accepts with true bytecode output claims and true
`CheckedClaims` only after a bad draw. The final claims leave out the memory and increment
claims: `memory.read` inside the router steps and the port families inside the bytecode batch
check them (`hRead`, `hHosts`).

How to read the premises: `hOuter`, `hDecoded`, `link`, `agree`, `contract` and `linkSound` are
those of `checked_segment_of`. `hPre` is `BinaryHost.CycleJoin.PreSound`.
`hosted` and `opened` split the claims that the step after the join hands on: the bytecode
batch takes the first (`hHosts`), the openings the second (`CheckedClaims`).
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
theorem checked_segment_checkingPorts [Choreo.HasUniformChallenges outerSpec]
    (link : host.CycleJoin stage) (ports : link.PortExit) (linkError : ℝ≥0∞)
    (agree : stage.batch.TerminalAgrees) (contract : stage.native.OutputContract)
    (linkSound : Router.Cycles.LinkPhaseSound linkError stage.phase stage.native stage.hosted)
    (batch : host.BytecodeBatch digits writes) (hosted opened : host.Joined → O.Data → Prop)
    (x : host.Input) (data : O.Data) (start : Prop) {outerOk : host.Outer → Prop}
    {outerErr : Errors outerSpec} (preErr : Errors preSpec) (afterErr : Errors afterSpec)
    (hOuter : host.OuterSound x data start outerOk outerErr)
    (hDecoded : view.PointerDecoded digits) (hPre : link.PreSound ports digits data outerOk preErr)
    (hRead : ports.ReadChecksMemory afterErr fun z d => hosted z d ∧ opened z d)
    (hHosts : batch.HostsPorts ports hosted) :
    Checked (segment digits writes host x) data (view.Relation digits data ∧ start)
      (batch.Done (link.CheckedClaims opened))
      (segmentErrors view.logRecords (view.recordDrawCount digits writes)
        outerErr (stage.joinErrors linkError preErr afterErr) batch.err) :=
  checked_segment_of digits writes host link linkError agree contract linkSound x data start
    preErr afterErr hOuter hDecoded
    (more := fun _ z => ports.IncrementsHold (ports.reported z) data ∧ hosted z data ∧
      opened z data)
    (fun y sigma lambdas => link.checked_outputs_checkingMemory ports linkError agree contract
      linkSound data preErr afterErr hPre hosted opened hRead y sigma lambdas)
    (batch.checked_of_input (link.CheckedClaims opened)
      (fun _ z d => ports.IncrementsHold (ports.reported z) d ∧ hosted z d)
      (fun y z d => stage.OutputHolds (link.cycleOutput z) d ∧
        (ports.IncrementsHold (ports.reported z) d ∧ hosted z d ∧ opened z d) ∧
        view.PackedClaim (host.endpoint y) (host.values y) d)
      hHosts (fun _ _ _ ⟨hIncrements, hHosted⟩ ⟨hOutput, hOpened, hPacked⟩ =>
        ⟨hOutput, ⟨hIncrements, hHosted, hOpened⟩, hPacked⟩) data)

end BinaryJoltQed.Piop.Binary
