import BinaryJoltQed.Piop.Composition.Full.Spine.Draws
import BinaryJoltQed.Piop.Binary.Defs.Gather

/-!
# What the add-ons leave after `router.cycles` and after `memory.bytecode`

Two groups of add-on values reach the host late in the run. This file gives their types.

* After `router.cycles`, each binary product has its pushed weights, its column reads and its
  count. Xgf128 reads three reflected values after its column reads.
* After `memory.bytecode`, each add-on's hosted members leave endpoints. The final cycle
  reduction `reduce.cycles` reads them as family claims. A binary product leaves one endpoint
  per product, Xkeccak one per link check, and Xbigint one per record reduction.

How to read the dimensions: a product's weights and cycle reads have fixed counts. The bytecode
endpoints' outputs depend on the pointer layout and the Keccak partitions, which the full shape
does not yet give. So those outputs are lists, as in Rust.

## Main definitions

* `ProductCycleOutput`, `GfCycleOutput`, `CarrylessCycleOutput`: a product's values after
  `router.cycles`.
* `ProductCycleOutput.recordInput`: the record input that `memory.bytecode` prepares from them.
* `MemberEndpoint`: a hosted member's point and its output claims.
* `ProductReduceEnd`, `KeccakReduceEnd`, `BigintReduceEnd`: each add-on's endpoints.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Spine

open Verifier.Transcript (F128)
open BinaryJoltQed.Piop.Binary (BinaryKind RecordInput)

/-- **A binary product's values after `router.cycles`.**

* `pushed`: the pushed weight of each gather source, in wire order.
* `reads`: the column reads, then the trailing values. Xgf128 has one column read and three
  reflected values. Zbc has one column read.
* `count`: the product's count, which the host binds into the advice residual.

Why one column read: of the product sources only `RdOut` needs a read, the increment.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::cycle_batch` (weights, reads,
reflected), `verifier/lanes.rs::RouterSession::read_cycles` (the count),
`crates/binary-jolt-verifier/src/bitz/bridge/reads.rs::SourceId::reads` -/
structure ProductCycleOutput (kind : BinaryKind) : Type where
  /-- The pushed weights $P_s$, in wire order. -/
  pushed : Fin kind.sources.length → F128
  /-- The column reads, then the trailing values. -/
  reads : Fin kind.providerKind.readCount → F128
  /-- The product's count $C$. -/
  count : F128

/-- **The Xgf128 product's values after `router.cycles`**: nine pushed weights, four reads and
the count. -/
abbrev GfCycleOutput : Type :=
  ProductCycleOutput .gf128

/-- **The carry-less product's values after `router.cycles`**: five pushed weights, one read
and the count. -/
abbrev CarrylessCycleOutput : Type :=
  ProductCycleOutput .carryless

/-- Xgf128 pushes nine weights. -/
theorem gf_sources_length : BinaryKind.gf128.sources.length = 9 :=
  rfl

/-- Xgf128 reads one column and three reflected values. -/
theorem gf_readCount : BinaryKind.gf128.providerKind.readCount = 4 :=
  rfl

/-- Zbc pushes five weights. -/
theorem carryless_sources_length : BinaryKind.carryless.sources.length = 5 :=
  rfl

/-- Zbc reads one column. -/
theorem carryless_readCount : BinaryKind.carryless.providerKind.readCount = 1 :=
  rfl

/-- **The record input that `memory.bytecode` prepares** from a product's cycle values and the
high increment $I$ of `memory.value`. It keeps the pushed weights and the count.

Why the high increment is an argument: it comes from `memory.value`, not from the cycles. Only
the Xgf128 reduction reads it.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (`reg.prepare`) -/
def ProductCycleOutput.recordInput {kind : BinaryKind} (o : ProductCycleOutput kind)
    (highIncrement : F128) : RecordInput kind.sources.length where
  pushed := o.pushed
  count := o.count
  highIncrement := highIncrement

/-- **A hosted member's endpoint in `memory.bytecode`**: the member's point and the output
claims that the proof sends there.
`crates/binary-jolt-verifier/src/stages/engine.rs::Endpoint`,
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::Sender` (its method `width`
counts the fields one sender sends: a Keccak partition shares one sent vector among its members;
the Xbigint record reduction used here is a sender with one member) -/
structure MemberEndpoint : Type where
  /-- The member's point, least significant coordinate first. -/
  point : List F128
  /-- The output claims at the point. -/
  outputs : List F128

/-- **A binary product's endpoint for `reduce.cycles`**: the record member's point over the
record cube and its reported reads.

Why a list of reads: the count depends on the record pointer's digits, which the shape does not
fix in Lean yet.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`, `:207` (the batch reads
`ProductReduction::width`, that is `read_count()`, values for each product) and `:228-229`
(`product.finish`) -/
structure ProductReduceEnd (logRecords : ℕ) : Type where
  /-- The record member's point. -/
  point : Fin logRecords → F128
  /-- The record member's reads, in wire order. -/
  reads : List F128

/-- **Xkeccak's endpoints for `reduce.cycles`**: the values of each Keccak partition, then the
point of each link check.

How to read it: one partition reads one vector of link outputs. Every link check of the
partition shares it. Rust finishes the Keccak chain from these at `reduce.cycles`.
`crates/binary-jolt-verifier/src/stages/link/keccak/framework.rs::EarlyMembers::senders`,
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::Partition::terminal`,
`crates/binary-jolt-verifier/src/verifier/reduce.rs:110` (`KeccakChain::finish`) -/
structure KeccakReduceEnd : Type where
  /-- The link outputs of each partition. -/
  partitionValues : List (List F128)
  /-- The point of each link check, in member order. -/
  linkPoints : List (List F128)

/-- **Xbigint's endpoints for `reduce.cycles`**: one member endpoint per record reduction.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (`verifier_claims`) -/
structure BigintReduceEnd : Type where
  /-- The endpoint of each record reduction, in member order. -/
  records : List MemberEndpoint

end BinaryJoltQed.Piop.Composition.Full.Spine
