import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.BytecodeColumns
import BinaryJoltQed.Piop.Composition.Full.Interface.WireChain

/-!
# The segments of the port parameters and the port batch

The ledger lists the port parameter draw at its own stage, `port.parameters`, just before the
bytecode batch at `memory.bytecode`. The scheduled port batch (`Schedule.PortBatchStage.toStep`)
runs at `memory.bytecode` and draws the parameters itself, before its host batch
(`portBatchSpec_eq`), as Rust does inside one call: `draw_parameters`, then `run`, which runs
the batch (`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/pipeline.rs:205`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/pipeline.rs:230`). So the parameters
must not be drawn again at `port.parameters`: a host that runs the port batch leaves its step
there empty. The schedule's `HostBatches` does not fix that step; the guarded step there is the
host's step when the port families have records and the empty step otherwise
(`guardedStep_portParameters_wireIs`).

This file gives the segments that `FullProtocolParts.fullPathErrorLe_of_segments` takes at these
two stages: none at `port.parameters`, and at `memory.bytecode` one segment that carries the rows
of both stages with the port batch's wire (`portBatchSegment`). The ledger is then the segments'
rows in stage order (`FullShape.schedule_eq_portBatchSegments`), since no row lies between the
two stages.

The segment is exactly priced for both kinds of program (`portBatchSegment_exactlyPricedBy`). For
a committed program the batch rows end with the static column point, and the scheduled port batch
ends with that draw (`Schedule.scheduledPortBatchSpec`), as Rust draws it after the host batch
(`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs:1145-1147`).

## Main definitions

* `FullShape.portBatchRows`: the stage rows, with the port parameters moved to the batch.
* `portBatchSegment`: the one segment at `memory.bytecode`.

## Main results

* `Schedule.guardedStep_portParameters_wireIs`: the guarded step at `port.parameters` has the
  empty wire when the host's step there has.
* `Schedule.guardedStep_memoryBytecode_wireIs`: at `memory.bytecode` a port host's wire is the port
  batch.
* `FullShape.schedule_eq_portBatchSegments`: the `ledger_eq` shape with the moved rows.
* `scheduledPortBatch_exactlyPricedBy`, `portBatchSegment_exactlyPricedBy`: exact pricing of the
  scheduled port batch and of the segment, for both kinds of program.
* `scheduledPortBatch_exactlyPricedBy_of_none`, `portBatchSegment_of_none`: with no record
  member the batch hosts the add-on claims in order, and its wire is exactly priced.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor
open Ledger.Full (FullShape)
open Reduce.Ports.General (drawSpec portShapes)
open Spec.Full.Epoch1 (Shape)
open Schedule (Stage HostBatches Extensions DerivedFacts guardedStep PortBatchStage)

/-! ### The wires at the two stages -/

namespace Schedule

variable {I : Type} {B : OracleBundle} {σ : Type}

/-- **The port batch draws the port parameters first**, then runs the host batch over the
add-ons' and the ports' members.
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/pipeline.rs:205` (`draw_parameters`),
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/pipeline.rs:230` (`run`) -/
theorem portBatchSpec_eq (d : PortBatchStage I B σ) :
    portBatchSpec d.addons d.contracts d.ids (shape := d.shape) =
      FreeM.append (FreeM.append (drawSpec d.contracts d.ids) fun _ =>
        FreeM.append (Hosted.hostProtocolSpec d.shape
          (d.addons.precedingShapes ++ portShapes d.contracts d.ids))
          fun _ => OracleProtocolSpec.done) fun _ => OracleProtocolSpec.done :=
  rfl

/-- **The guarded step at `port.parameters` is the host's step there**, when the port families
have records, and the empty step otherwise. So its wire is the host step's segments `ps` when the
stage runs, and empty otherwise.
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/pipeline.rs:201` -/
theorem guardedStep_portParameters_wireIs_of (facts : DerivedFacts) (s : Shape)
    (host : HostBatches I B σ) (ext : Extensions I B σ) {ps : List OracleProtocolSpec}
    (wire : (host.step .portParameters).toRawStep.WireIs ps) :
    (guardedStep facts s host ext .portParameters).toRawStep.WireIs
      (if Stage.runs facts s .portParameters then ps else []) := by
  change (Step.when (Stage.runs facts s .portParameters)
    (host.step .portParameters)).toRawStep.WireIs _
  cases Stage.runs facts s .portParameters
  · exact RawStep.wireIs_pass
  · exact wire

/-- **A host whose step at `port.parameters` is empty has the empty wire there**, whether or not
the stage runs. A host that runs the port batch at `memory.bytecode` must be of this kind, since
the port batch draws the parameters itself (`portBatchSpec_eq`). Today's epoch-1 batches give
the empty step at every host stage. -/
theorem guardedStep_portParameters_wireIs (facts : DerivedFacts) (s : Shape)
    (host : HostBatches I B σ) (ext : Extensions I B σ)
    (empty : (host.step .portParameters).toRawStep.WireIs []) :
    (guardedStep facts s host ext .portParameters).toRawStep.WireIs [] := by
  have wire := guardedStep_portParameters_wireIs_of facts s host ext empty
  rwa [ite_self] at wire

/-- **At `memory.bytecode` a host that runs the port batch `d` has the scheduled port batch's
wire**: the port batch, then the column draw of a committed program. The stage always runs.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (the `prepare_ports_stream`
call) -/
theorem guardedStep_memoryBytecode_wireIs (facts : DerivedFacts) (s : Shape)
    (host : HostBatches I B σ) (ext : Extensions I B σ) (d : PortBatchStage I B σ)
    (ports : host.bytecode = .ports d) :
    (guardedStep facts s host ext .memoryBytecode).toRawStep.WireIs
      [scheduledPortBatchSpec d.addons d.contracts d.ids d.committed (shape := d.shape)] := by
  change (host.bytecode.toStep).toRawStep.WireIs _
  rw [ports]
  exact RawStep.wireIs_ofScript _ _ _

end Schedule

/-! ### The ledger with the parameters moved to the batch -/

namespace FullShape

variable (full : FullShape)

/-- **The stage rows, with the port parameter rows moved to the bytecode batch.** The rows of
`port.parameters` come first in the rows of `memory.bytecode`, and `port.parameters` has none.
Every other stage keeps its rows. -/
def portBatchRows (st : Stage) : List Ledger.Full.Event :=
  if st = .portParameters then []
  else if st = .memoryBytecode then
    stageRows full .portParameters ++ stageRows full .memoryBytecode
  else stageRows full st

/-- Moving the parameter rows to the next stage keeps the rows of the body in order. -/
theorem body_flatMap_portBatchRows :
    Stage.body.flatMap (portBatchRows full) = Stage.body.flatMap (stageRows full) := by
  rw [body_flatMap, body_flatMap]
  simp only [portBatchRows, reduceCtorEq, ↓reduceIte, List.append_nil, List.append_assoc]

/-- **Segments that list the moved rows give the ledger, with a suffix left to the close.** This
is `schedule_eq_segments` with the port parameter rows at `memory.bytecode`: the first `k` body
stages have segments whose rows are `portBatchRows` (`rows`), the others have none (`rest`). It
gives the `ledger_eq` premise of `FullProtocolParts.fullPathErrorLe_of_segments` for a host that
runs the port batch. -/
theorem schedule_eq_portBatchSegments {α : Type*}
    (segs : Stage → List (List Ledger.Full.Event × α)) (k : ℕ)
    (rows : ∀ st ∈ Stage.body.take k, (segs st).flatMap Prod.fst = portBatchRows full st)
    (rest : ∀ st ∈ Stage.body.drop k, (segs st).flatMap Prod.fst = []) :
    full.schedule =
      (Stage.body.flatMap segs).flatMap Prod.fst ++
        (Stage.body.drop k).flatMap (portBatchRows full) := by
  have split : ∀ f : Stage → List Ledger.Full.Event,
      Stage.body.flatMap f = (Stage.body.take k).flatMap f ++ (Stage.body.drop k).flatMap f :=
    fun f => by rw [← List.flatMap_append, List.take_append_drop]
  rw [schedule_eq_stageRows, ← body_flatMap_portBatchRows, List.flatMap_assoc,
    split (portBatchRows full), split, List.flatMap_congr rows, List.flatMap_eq_nil_iff.2 rest,
    List.append_nil]

end FullShape

/-! ### The segment at `memory.bytecode` -/

section PortBatch

variable {I : Type} {B : OracleBundle} {σ : Type} (full : FullShape)
  (d : Schedule.PortBatchStage I B σ)

/-- **The one segment of the port batch**: the rows of the port parameters and the batch, with
the scheduled port batch's wire. -/
def portBatchSegment : List (List Ledger.Full.Event × OracleProtocolSpec) :=
  [(FullShape.stageRows full .portParameters ++ FullShape.stageRows full .memoryBytecode,
    Schedule.scheduledPortBatchSpec d.addons d.contracts d.ids d.committed (shape := d.shape))]

/-- The segment's rows are the moved rows of `memory.bytecode`. -/
theorem flatMap_fst_portBatchSegment :
    (portBatchSegment full d).flatMap Prod.fst = FullShape.portBatchRows full .memoryBytecode := by
  simp only [portBatchSegment, FullShape.portBatchRows, reduceCtorEq, ↓reduceIte,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- The segment's wire is the scheduled port batch. -/
theorem map_snd_portBatchSegment :
    (portBatchSegment full d).map Prod.snd =
      [Schedule.scheduledPortBatchSpec d.addons d.contracts d.ids d.committed (shape := d.shape)] :=
  rfl

/-- **The rows of the port parameters and the batch price the scheduled port batch exactly, for
both kinds of program.** For a public program the wire is the port batch. For a committed one it
is the port batch, then the column draw, which takes the ledger's static column node.
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/pipeline.rs:205` (`draw_parameters`),
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs:1145-1147` (`static_columns`) -/
theorem scheduledPortBatch_exactlyPricedBy (h : PortBatchHasShape full d) :
    ExactlyPricedBy (FullShape.stageRows full .portParameters ++
        FullShape.stageRows full .memoryBytecode)
      (Schedule.scheduledPortBatchSpec d.addons d.contracts d.ids d.committed
        (shape := d.shape)) := by
  rw [h.committed]
  cases program : full.base.committed
  · exact portBatch_exactlyPricedBy full d h program
  · have priced := portBatch_exactlyPricedBy_columns full d h
    rw [program] at priced
    exact priced

/-- **The segment is exactly priced, for both kinds of program.** -/
theorem portBatchSegment_exactlyPricedBy (h : PortBatchHasShape full d) :
    ∀ x ∈ portBatchSegment full d, ExactlyPricedBy x.1 x.2 := by
  intro x mem
  rw [portBatchSegment, List.mem_singleton] at mem
  rw [mem]
  exact scheduledPortBatch_exactlyPricedBy full d h

/-- **The wire of the scheduled port batch with no record member**: the port reduction whose
earlier members are every add-on's claims in Rust's order, then the column draw of a committed
program. Rust hosts no product member when no binary product family has records, for example in
plain RV64IM or with only Xkeccak or Xbigint on.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::Shape`,
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::rounds` -/
abbrev noRecordPortBatchSpec : OracleProtocolSpec :=
  Schedule.withColumnDrawSpec
    (FreeM.append (Reduce.Ports.General.portProtocolSpec d.contracts d.ids d.shape
      (Schedule.bytecodeAddons.flatMap d.addons.shapes)) fun _ => OracleProtocolSpec.done)
    d.committed

/-- **With no record member, the scheduled port batch hosts the add-on claims in order.** Its
wire is `noRecordPortBatchSpec`. -/
theorem scheduledPortBatchSpec_of_none (none : d.addons.record = none) :
    Schedule.scheduledPortBatchSpec d.addons d.contracts d.ids d.committed (shape := d.shape) =
      noRecordPortBatchSpec d := by
  unfold Schedule.scheduledPortBatchSpec Schedule.portBatchSpec
  rw [d.addons.precedingShapes_of_none none]

/-- **With no record member, the rows price the scheduled port batch exactly, for both kinds of
program.** It is `scheduledPortBatch_exactlyPricedBy` with the wire written over the add-ons'
own shapes. -/
theorem scheduledPortBatch_exactlyPricedBy_of_none (h : PortBatchHasShape full d)
    (none : d.addons.record = none) :
    ExactlyPricedBy (FullShape.stageRows full .portParameters ++
      FullShape.stageRows full .memoryBytecode) (noRecordPortBatchSpec d) :=
  scheduledPortBatchSpec_of_none d none ▸ scheduledPortBatch_exactlyPricedBy full d h

/-- **With no record member, the segment of the port batch** carries the rows of the port
parameters and the batch with `noRecordPortBatchSpec`. `portBatchSegment_exactlyPricedBy` prices
it exactly. -/
theorem portBatchSegment_of_none (none : d.addons.record = none) :
    portBatchSegment full d =
      [(FullShape.stageRows full .portParameters ++ FullShape.stageRows full .memoryBytecode,
        noRecordPortBatchSpec d)] := by
  rw [portBatchSegment, scheduledPortBatchSpec_of_none d none]

end PortBatch

end BinaryJoltQed.Piop.Composition.Full
