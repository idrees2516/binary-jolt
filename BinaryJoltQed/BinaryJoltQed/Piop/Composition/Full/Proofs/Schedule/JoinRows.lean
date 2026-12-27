import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.CycleJoinPricing

/-!
# The router steps priced at the rows of the stages where Rust runs them

The binary host's router steps are three: the step before the join, the configured cycle join,
and the step after it (`BinaryHost.CycleJoin`). Rust runs the three in three different stages.
This file names the ledger rows of each stage and places them in the full ledger.

## Rust's order

* **The slot batch** (the step before the join). Rust runs it as `router.slots`, the last step
  of `read_body`, before `router.cycles` starts.
  `crates/binary-jolt-verifier/src/verifier.rs:97` (`verify_body`, the call of `read_execution`, which ends in `read_body`),
  `crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` (the stage mark and
  the call of `slots::verify_stream`). Its rows are the tail of the ledger's slot section
  (`FullShape.slotEvents`): the lane and mix draws, the slot Sum-check and its exit
  (`FullShape.routerSlotsRows`). The head of that section holds the gather registrations, which
  Rust runs earlier in `read_body` (`FullShape.slotRegistrationRows`).
* **The cycle join.** Rust runs it as `router.cycles`, right after `read_body`.
  `crates/binary-jolt-verifier/src/verifier.rs:137` (the stage mark),
  `crates/binary-jolt-verifier/src/verifier.rs:138` (the call of `read_cycles`),
  `crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles` (the call of
  `cycle_batch`). Its rows are the head of the ledger's cycle section
  (`FullShape.routerCyclesRows`): the link phase, the batching, the cycle Sum-check and its exit.
* **The memory stream** (the step after the join). Rust runs it as one call,
  `memory::stream::verify`, under the stage mark `memory.read`: the read batch, the image of a
  committed program, the advice reduction, then `memory.value`.
  `crates/binary-jolt-verifier/src/verifier.rs:141` (the stage mark),
  `crates/binary-jolt-verifier/src/verifier.rs:142` (the call of `memory::stream::verify`),
  `crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`, `:45` (`memory.read`), `:57`
  (`memory.image`), `:65` (the advice reduction) and `:87` (the call of
  `memory_value::verify::verify_stream`). Its rows are the ledger's read, image, advice and value
  sections (`FullShape.memoryStreamRows`).

## Why the three parts are three schedule steps

In the ledger the slot batch's rows come right before the join's rows. The rows of the memory
stream do not follow the join's: the ledger puts the rows of `FullShape.joinGapRows` between
them. These are the rows that Rust draws in `read_cycles` after the cycle batch: the crossing
weights, the Xbigint records, the product reads, the coverage check and M's pointer certificate
(`FullShape.schedule_eq_joinParts`). With M records the gap is not empty: M's pointer
certificate draws there. The scheduled host prices the wire by the ledger, stage after stage. So
it runs the three parts as three schedule steps at the stages where Rust runs them
(`Schedule.HostBatches.withJoinSteps`).

## Main definitions

* `FullShape.slotRegistrationRows`, `FullShape.routerSlotsRows`: the two parts of the slot
  section.
* `FullShape.memoryValueRows`: the rows of `memory.value`.
* `FullShape.memoryStreamRows`: the rows of the memory stream, which end with those of
  `memory.value`.
* `FullShape.joinGapRows`: the rows between the join's and those of the memory stream.

## Main results

* `FullShape.slotEvents_eq`: the slot section is the registrations, then the slot batch.
* `FullShape.schedule_eq_joinParts`: the ledger with the three parts and the gap marked.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Ledger.Full (FullShape lift)

namespace FullShape

variable (full : FullShape)

/-- **The gather registrations of the slot section.** The M gathers, the binary product gathers
and the crossing values and gathers. Rust draws them in `read_body` before the slot batch.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` (the call of
`register_integer`) -/
def slotRegistrationRows : List Ledger.Full.Event :=
  lift (full.base.reserved.toList.flatMap (fun bridge =>
        Ledger.Epoch1.draw .membership (.phase 1) [Ledger.group (.point bridge.logRecords) 0] ++
          Ledger.Epoch1.plainLinear .gather (bridge.endpointCount + 2)) ++
      full.base.products.flatMap (fun (product, dims) =>
        Ledger.Epoch1.draw (.binaryGather product) (.phase 2)
          (Ledger.Epoch1.gatherParts (Ledger.group (.point dims.recordBits) 0) 5
            (full.base.finalProduct = some product))) ++
      full.base.crossings.flatMap (fun (family, records) =>
        Ledger.Epoch1.draw (.straddleValue family) (.phase 1)
            [Ledger.group (.point (Ledger.Epoch1.straddleValueWidth family records)) 0] ++
          [.check (.valueIdentity family), .absorb (.straddleTerms family)] ++
          Ledger.Epoch1.draw (.straddleGather family) (.phase 1)
            (Ledger.Epoch1.gatherParts [] 3 (full.base.finalCrossing = some family))))

/-- **The rows of the slot batch, `router.slots`.** Without a closing gather, the lane and mix
draws. Then the slot Sum-check of 17 rounds, with the port prefix when some port family gathers,
and its exit.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` (the call of
`slots::verify_stream`) -/
def routerSlotsRows : List Ledger.Full.Event :=
  lift ((if full.base.gathered then [] else
        Ledger.Epoch1.plainLinear .slotLanes 2 ++
          Ledger.Epoch1.plainLinear .slotMix
            (1 + (full.base.reserved.isSome || full.bigint.isSome || full.keccak.isSome).toNat)) ++
      Ledger.Epoch1.sumcheck ⟨.slots, .binary, 17, 2, [],
        if full.slotPrefix then List.replicate 6 2 else [],
        if full.slotPrefix then
          [(6, .slotExit :: if full.keccak.isNone && full.bigint.isNone &&
            full.base.crossings.isEmpty then [] else [.slotMemory])]
        else []⟩ ++
      full.base.exit .slots)

/-- **The rows of `memory.value`**: its challenges, its batching, its Sum-check and its exit.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (the call of
`memory_value::verify::verify_stream`) -/
def memoryValueRows : List Ledger.Full.Event :=
  lift full.base.valueEvents

/-- **The rows of the memory stream**: those of `memory.read`, of the image of a committed
program, of the advice reduction and of `memory.value`, in the ledger's order.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` (the call of
`memory::stream::verify`) -/
def memoryStreamRows : List Ledger.Full.Event :=
  full.readEvents ++ lift full.base.imageEvents ++ full.adviceEvents ++ memoryValueRows full

/-- **The rows between the join's and those of the memory stream.** The crossing weights, the
Xbigint record rows, the product rows, the coverage check and M's pointer certificate, all of
the cycle stage.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles` (the call of
`Straddles::bind`) -/
def joinGapRows : List Ledger.Full.Event :=
  lift (Ledger.Epoch1.plainLinear .straddleWeights full.base.crossings.length) ++
    (full.bigint.map Ledger.Full.BigintRecords.recordEvents).getD [] ++
    (full.base.products.flatMap fun (product, dims) => productReadsEvents product dims.reads) ++
    lift (cycleCoverageRows full)

/-- **The slot section is the registrations, then the slot batch.** -/
theorem slotEvents_eq :
    full.slotEvents = slotRegistrationRows full ++ routerSlotsRows full := by
  simp only [Ledger.Full.FullShape.slotEvents, slotRegistrationRows, routerSlotsRows,
    Ledger.Full.lift_append, List.append_assoc]

/-- **The ledger with the three parts of the router steps marked.** Before them come the front,
the registrations, Keccak, the outer batch and the gather registrations. Then the slot batch's
rows and the join's rows, one after the other. Then the gap rows, then the rows of the memory
stream, then the rest. -/
theorem schedule_eq_joinParts :
    full.schedule =
      (full.frontEvents ++ full.registrationEvents ++ full.keccakEvents ++ full.outerEvents ++
          slotRegistrationRows full) ++
        routerSlotsRows full ++ lift (routerCyclesRows full) ++ joinGapRows full ++
        memoryStreamRows full ++
        (full.bytecodeEvents ++ full.reductionEvents ++ full.openingEvents) := by
  rw [Ledger.Full.FullShape.schedule, slotEvents_eq, cycleEvents_eq, cycleHostRows_eq]
  simp only [joinGapRows, memoryStreamRows, memoryValueRows, Ledger.Full.lift_append,
    List.append_assoc]

end FullShape

end BinaryJoltQed.Piop.Composition.Full
