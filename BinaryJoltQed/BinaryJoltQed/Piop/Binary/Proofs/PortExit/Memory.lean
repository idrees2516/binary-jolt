import BinaryJoltQed.Piop.Binary.Proofs.PortedExit
import BinaryJoltQed.Piop.Memory.Read.Proofs.Epoch1.Records
import BinaryJoltQed.Piop.Memory.Read.Proofs.PairSecurity

/-!
# The memory read batch checks the port exit's memory claim

The bridge sends the memory claim $c_{\mathrm{mem}}$ and `memory.read` takes it as one more RAM
read target. This file proves that the pair read batch checks it. If the claim is false, an
accepting run of the batch with true output claims is one of the batch's priced bad events.

The read batch's input language asks that the folded reads at $p$ equal the folded target.
For an epoch-1 plan this is the virtual-read claim (`foldedReadsHold_iff_virtualReadsHold`).
With the port tables of the committed records under the router prefix, the true
$c_{\mathrm{mem}}$ meets the same claim (`virtualReadsHold_recordHooks`). So a true input claim
forces the memory claim to be true.

## Main results

* `PortInventory.memoryHolds_of_virtualReadsHold`: the virtual-read claim gives the memory
  equation.
* `PortInventory.memoryHolds_of_pairInput`: a true input claim of the pair read batch gives it.
* `PortInventory.memoryHolds_checked`: the pair read batch's segment result, a `Checked`
  certificate whose state is the memory equation.
* `PortInventory.pairBatch_keeps`: the pair read batch returns the data it starts from, so the
  port reduction after it runs on the same data.

The result has the shape of `AddonCall.SegmentChecked` in
`Piop/Composition/Full/Defs/Schedule/Addons.lean`: a `Router.Slots.Checked` certificate of one
exchange. That module is not imported, so the shape is written out here.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive BinaryJoltQed.Verifier BinaryJoltQed.Verifier.Transcript
open Memory.Read (ReadConfig ReadBits PairReads PairReadInput pairPortProtocol pairInputLanguage
  pairOutputLanguage pairRoundError pairUniformChallenges portRamVal accessorCount writerCount
  memoryReads VirtualReadsHold)
open Memory.Read.Epoch1 (virtualTarget)
open Straddle (wordBits)
open Router.Slots (Checked)

namespace PortInventory

variable {O : OracleBundle} (config : ReadConfig) (bitsOf : O.Data → ReadBits config)
  (inventory : PortInventory O) (claims : PortedClaims inventory.providerCount) (data : O.Data)

/-- **The virtual-read claim gives the memory equation.** Take the port tables of the readers'
committed records under the claims' router prefix. If a target of the read batch meets the
virtual-read claim at the router's point, and that target is the memory claim, then the memory
claim is true.

Why each premise is there.
* `opened`: the RAM history that the read batch opens is the history `inventory.ram`.
* `cycles`, `inRam`: every record of a virtual reader names a cycle of the trace and lies in RAM.
  Without them a record would fall outside the tables that the batch sums over.
* `entry`: the target at `index` is the memory claim. -/
theorem memoryHolds_of_virtualReadsHold
    (opened : ∀ (k : Fin (2 ^ config.logKRam)) (bit : Fin 64) (cycle : Fin (2 ^ config.logT)),
      portRamVal config (inventory.hooks claims.router) (bitsOf data) data k bit cycle =
        wordBits (inventory.ram data cycle.val k.val) bit.val)
    (cycles : ∀ id ∈ inventory.readerIds, ∀ record ∈ inventory.records id data,
      record.cycle < 2 ^ config.logT)
    (inRam : ∀ id ∈ inventory.readerIds, ∀ record ∈ inventory.records id data,
      record.InRam (2 ^ config.logKRam))
    (memory : Fin (memoryReads inventory.plan.toPortPlan) → F128)
    (index : Fin (memoryReads inventory.plan.toPortPlan)) (entry : memory index = claims.memory)
    (holds : VirtualReadsHold config (inventory.hooks claims.router) (bitsOf data) data
      claims.router.point memory) :
    inventory.MemoryHolds claims data := by
  have truth := Memory.Read.Epoch1.virtualReadsHold_recordHooks inventory.plan
    (inventory.reads claims.router) inventory.writes (bitsOf data) data (inventory.ram data)
    claims.router.point opened (fun reader => cycles _ (inventory.readerId_mem reader))
    (fun reader => inRam _ (inventory.readerId_mem reader))
    (fun _ => virtualTarget (inventory.ram data) claims.router.point
      (List.ofFn fun reader => inventory.reads claims.router reader data)) (fun _ => rfl)
  rw [MemoryHolds, ← entry, holds index]
  exact (truth index).symm

/-- **A true input claim of the pair read batch gives the memory equation.** The batch runs at
the inventory's memory plan, with the port tables of the committed records under the claims'
router prefix. Its input carries the memory claim at `index`, and its point $p$ is the router's
point.

Why each premise is there.
* `entry`: the bridge's $c_{\mathrm{mem}}$ is the batch's target. Rust moves the sent field
  into the read batch unchanged.
* `atPoint`: the batch's word-bit point is the router's $r_{\mathrm{bit}}$. Rust checks that
  the router output point starts with $r_{\mathrm{bit}}$.
* `opened`, `cycles`, `inRam`: as in `memoryHolds_of_virtualReadsHold`.
`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::finish`,
`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::output`,
`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamReadPorts::read_memory` -/
theorem memoryHolds_of_pairInput (reads : PairReads config O)
    (opened : ∀ (k : Fin (2 ^ config.logKRam)) (bit : Fin 64) (cycle : Fin (2 ^ config.logT)),
      portRamVal config (inventory.hooks claims.router) (bitsOf data) data k bit cycle =
        wordBits (inventory.ram data cycle.val k.val) bit.val)
    (cycles : ∀ id ∈ inventory.readerIds, ∀ record ∈ inventory.records id data,
      record.cycle < 2 ^ config.logT)
    (inRam : ∀ id ∈ inventory.readerIds, ∀ record ∈ inventory.records id data,
      record.InRam (2 ^ config.logKRam))
    (input : PairReadInput config inventory.plan.toPortPlan)
    (index : Fin (memoryReads inventory.plan.toPortPlan))
    (entry : input.1.memory inventory.plan.toPortPlan index = claims.memory)
    (atPoint : (input.1.native inventory.plan.toPortPlan).p = claims.router.point)
    (valid : (input, data) ∈ pairInputLanguage config O bitsOf inventory.plan.toPortPlan
      (inventory.hooks claims.router) reads) :
    inventory.MemoryHolds claims data := by
  obtain ⟨holds, -, -⟩ := valid
  refine memoryHolds_of_virtualReadsHold config bitsOf inventory claims data opened
    cycles inRam _ index entry ?_
  rw [← atPoint]
  exact (Memory.Read.Epoch1.foldedReadsHold_iff_virtualReadsHold inventory.plan _ (bitsOf data)
    data _ _).mp holds.portReads

/-- **The pair read batch checks the memory claim.** Run the pair read batch on an input that
carries the memory claim at the router's point. If the memory claim is false, then the batch
accepts with true output claims only on a bad draw. Each challenge is priced as in
`pairRoundError`.

How to read it: `Checked s d state post err` says that when `state` is false, the run passes
every check with `post` true with at most the error `err` at each challenge. Here `state` is the
memory equation and `post` is the batch's output language. The batch's port tables use the same
router prefix as the memory equation. The premises are those of `memoryHolds_of_pairInput`.
The output test reads the initial `data`, not the data the run returns. The two are equal, since
the batch keeps its data (`pairBatch_keeps`).
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::verify_stream`,
`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamReadPorts::read_memory` -/
theorem memoryHolds_checked (reads : PairReads config O)
    (opened : ∀ (k : Fin (2 ^ config.logKRam)) (bit : Fin 64) (cycle : Fin (2 ^ config.logT)),
      portRamVal config (inventory.hooks claims.router) (bitsOf data) data k bit cycle =
        wordBits (inventory.ram data cycle.val k.val) bit.val)
    (cycles : ∀ id ∈ inventory.readerIds, ∀ record ∈ inventory.records id data,
      record.cycle < 2 ^ config.logT)
    (inRam : ∀ id ∈ inventory.readerIds, ∀ record ∈ inventory.records id data,
      record.InRam (2 ^ config.logKRam))
    (input : PairReadInput config inventory.plan.toPortPlan)
    (index : Fin (memoryReads inventory.plan.toPortPlan))
    (entry : input.1.memory inventory.plan.toPortPlan index = claims.memory)
    (atPoint : (input.1.native inventory.plan.toPortPlan).p = claims.router.point) :
    letI := pairUniformChallenges inventory.plan.toPortPlan config.logKRam config.logT
    Checked (pairPortProtocol config O bitsOf inventory.plan.toPortPlan
        (inventory.hooks claims.router) reads input) data (inventory.MemoryHolds claims data)
      (fun output _ => (output, data) ∈ pairOutputLanguage config O bitsOf
        inventory.plan.toPortPlan (inventory.hooks claims.router) reads)
      (pairRoundError inventory.plan.toPortPlan config.logKRam config.logT) := by
  let _ := pairUniformChallenges inventory.plan.toPortPlan config.logKRam config.logT
  have cert := Memory.Read.pair_certificate config O bitsOf inventory.plan.toPortPlan
    (inventory.hooks claims.router) reads data input (fun _ => True) Memory.Read.noMirrors
  have checked : Checked (pairPortProtocol config O bitsOf inventory.plan.toPortPlan
      (inventory.hooks claims.router) reads input) data
      ((input, data) ∈ pairInputLanguage config O bitsOf inventory.plan.toPortPlan
        (inventory.hooks claims.router) reads ∧ True)
      (fun output _ => (output, data) ∈ pairOutputLanguage config O bitsOf
        inventory.plan.toPortPlan (inventory.hooks claims.router) reads ∧ True)
      (pairRoundError inventory.plan.toPortPlan config.logKRam config.logT) := cert.sound
  exact checked.weaken (fun h => memoryHolds_of_pairInput config bitsOf inventory claims
    data reads opened cycles inRam input index entry atPoint h.1) fun _ _ h => ⟨h, trivial⟩

/-- **The pair read batch keeps its oracle data.** Every run returns the data it starts from.
So the stage after it runs on the same committed data, and needs its premises there only. This
is why the output test of `memoryHolds_checked` may read the initial data.
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::verify_stream` -/
theorem pairBatch_keeps (reads : PairReads config O)
    (input : PairReadInput config inventory.plan.toPortPlan) :
    ∀ tr, ((pairPortProtocol config O bitsOf inventory.plan.toPortPlan
      (inventory.hooks claims.router) reads input).eval data tr).2.2 = data := by
  let _ := pairUniformChallenges inventory.plan.toPortPlan config.logKRam config.logT
  exact (Memory.Read.pair_certificate config O bitsOf inventory.plan.toPortPlan
    (inventory.hooks claims.router) reads data input (fun _ => True) Memory.Read.noMirrors).stable

end PortInventory

end BinaryJoltQed.Piop.Binary
