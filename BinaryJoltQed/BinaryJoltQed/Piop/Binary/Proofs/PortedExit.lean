import BinaryJoltQed.Piop.Binary.Proofs.HostSteps
import BinaryJoltQed.Piop.Memory.Read.Proofs.Epoch1.Plan
import BinaryJoltQed.Spec.Defs.PortIdFacts

/-!
# The port exit of a host with ported providers

With ported providers, the bridge sends two kinds of claim after the gather residual. The memory
claim $c_{\mathrm{mem}}$ is the old words that the virtual readers read. One increment claim
$c_{\Delta,P}$ per provider $P$ is the provider's weights on its committed increments. This file
writes each claim's truth as an equation over the committed records and the RAM history. It then
builds the port exit (`BinaryHost.CycleJoin.PortExit`) whose two truth fields are these
equations.

## What is committed, what is drawn, and when

Rust fixes the data and the challenges in this order.
1. The prover commits the records of every port family before the bridge. A record holds its
   cycle, its ports and their increments (`CommittedRecord`).
2. Each family registers RAM endpoints before the router. Each endpoint draws its own
   coefficient, and its weights are added into the gather of its source, `RamPre` or `RamPost`.
   So each family has two gathers $\Omega_{P,\mathrm{pre}}$ and $\Omega_{P,\mathrm{post}}$, by
   port lane. Each is a tensor in the record index and the word bits.
3. The router draws its mix coefficient, then one coefficient $\alpha$ shared by every gather.
   Its six prefix rounds then draw the word-bit point $r_{\mathrm{bit}}$.
4. The bridge then sends $c_{\mathrm{mem}}$ and the increments $c_{\Delta,P}$.

The weight of a lane at record $g$ is $\alpha\,\Omega(g, r_{\mathrm{bit}})$. `PortPrefix::new`
gives every lane of a gather the gather's coefficient $\alpha$. `PortWeights::evaluate_pushed`
contracts $\Omega$ at the record point and at $r_{\mathrm{bit}}$, then multiplies by $\alpha$.
The old-word view adds both gathers. The new-word view, which also weights the increments, has
only $\Omega_{P,\mathrm{post}}$. So the weights depend on $\alpha$ and $r_{\mathrm{bit}}$, drawn
after the records. Here the records are data, and the weights are a function of the router
prefix (`RouterPrefix`).

Rust: `crates/binary-jolt-verifier/src/bitz/bridge/ports.rs::register_port_gathers_with`,
`crates/binary-jolt-verifier/src/stages/engine.rs::verify`,
`crates/binary-jolt-verifier/src/stages/engine/prefix.rs::reduce`,
`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream`,
`crates/binary-jolt-verifier/src/bitz/bridge/ports.rs::PortPrefix::new`,
`crates/binary-jolt-verifier/src/bitz/bridge/ports.rs::PortWeights::evaluate_pushed`.

## The families

One inventory keyed by `PortId` (`PortInventory`) says which families are occupied and gives
their committed records. A family's RAM use is not an input: it is read from the family's ports
(`familyUse`), as Rust reads it from the family's lowering. The memory plan, the virtual
readers, the writers and the providers are all read from the inventory. A provider is an
occupied Xbigint class or Keccak partition, in Rust's provider order. A crossing family has no
output port, so it leaves no increment residual and is never a provider. Every provider writes
and reads virtually, so it is also a writer and a virtual reader, with the same records
(`writes_eq_provider`, `reads_eq_provider`).

## Main definitions

* `FamilyGathers`, `RouterPrefix`, `RouterPrefix.familyReads`: the gathers, the router's draws,
  and the endpoints they give a family's records.
* `portsUse`, `familyUse`: the RAM use of a family, read from its ports.
* `PortInventory`: the RAM history, the occupied families and their committed records.
* `PortInventory.plan`, `readerIds`, `writerIds`, `providerIds`: the views read from it.
* `PortInventory.reads`, `writes`, `provider`, `hooks`: the reader, writer and provider tables.
* `PortedClaims`: the router prefix, the memory claim and the increment claims.
* `PortInventory.MemoryHolds`: the memory claim is the readers' old words at the point.
* `PortInventory.IncrementsHold`: each increment claim is its provider's increment part.
* `BinaryHost.CycleJoin.portedExit`: the port exit with these two equations.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive Verifier.Transcript
open BinaryJoltQed.Piop.Ports (PortId Ram PortSpan keccakFlavour)
open Ports.Epoch1 (CommittedRecord)
open Memory.Read (PortHooks ReadConfig accessorCount writerCount)
open Memory.Read.Epoch1 (ReadFamily ReadPlan RamSource RecordWeights Endpoint FamilyReads
  recordHooks virtualTarget accessorCount_toPortPlan writerCount_toPortPlan)

/-! ## The router prefix -/

/-- **The two RAM gathers of one family**, as the bridge registers them before the router.

How to read it: `pre x g port lane` is $\Omega_{P,\mathrm{pre}}$ at the word-bit point `x`, on
lane `lane` of port `port` of record `g`. It already adds each `RamPre` endpoint's weight times
that endpoint's own coefficient. `post` is the same for `RamPost`. They are functions of the
point because the router draws $r_{\mathrm{bit}}$ after the gathers are fixed.
`crates/binary-jolt-verifier/src/bitz/bridge/ports.rs::register_port_gathers_with` -/
structure FamilyGathers where
  /-- $\Omega_{P,\mathrm{pre}}$ at a word-bit point, by record, port and lane. -/
  pre : (Fin 6 → F128) → RecordWeights
  /-- $\Omega_{P,\mathrm{post}}$ at a word-bit point, by record, port and lane. -/
  post : (Fin 6 → F128) → RecordWeights

/-- **The router prefix of the port exit**: the gathers of every family, then the router's two
draws that the endpoint weights use.

How to read it: `gathers` is fixed before the router. The router draws `coefficient` first,
one value $\alpha$ for every gather. Its prefix rounds then draw `point`, the word-bit point
$r_{\mathrm{bit}}$. The bridge sends the exit's claims only after both draws.
`crates/binary-jolt-verifier/src/stages/engine.rs::verify`,
`crates/binary-jolt-verifier/src/stages/engine/prefix.rs::reduce`,
`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream` -/
structure RouterPrefix where
  /-- The two gathers of each family. -/
  gathers : PortId → FamilyGathers
  /-- The coefficient $\alpha$ that the router draws for every gather. -/
  coefficient : F128
  /-- The word-bit point $r_{\mathrm{bit}}$ of the router's prefix rounds. -/
  point : Fin 6 → F128

namespace RouterPrefix

/-- **The endpoints of family `id`** under the router's draws: one `RamPre` endpoint and one
`RamPost` endpoint. Each has weight $\alpha\,\Omega(g, r_{\mathrm{bit}})$ from its gather.
`crates/binary-jolt-verifier/src/bitz/bridge/ports.rs::PortPrefix::new`,
`crates/binary-jolt-verifier/src/bitz/bridge/ports.rs::PortWeights::evaluate_pushed` -/
def endpoints (router : RouterPrefix) (id : PortId) : List Endpoint :=
  [⟨.pre, fun g port lane => router.coefficient * (router.gathers id).pre router.point g port lane⟩,
    ⟨.post, fun g port lane =>
      router.coefficient * (router.gathers id).post router.point g port lane⟩]

/-- **The reads of family `id`**: its committed records `records` with the endpoints that the
router's draws give it. The records are data. The weights come from the router prefix. -/
def familyReads (router : RouterPrefix) (id : PortId) (records : List CommittedRecord) :
    FamilyReads :=
  ⟨records, router.endpoints id⟩

/-- **The old-word weight of a family** is $\alpha$ times the sum of its two gathers.
`crates/binary-jolt-verifier/src/bitz/bridge/ports.rs::PortView::includes` -/
theorem familyReads_memoryWeight (router : RouterPrefix) (id : PortId)
    (records : List CommittedRecord) (g port lane : ℕ) :
    (router.familyReads id records).memoryWeight g port lane =
      router.coefficient * ((router.gathers id).pre router.point g port lane +
        (router.gathers id).post router.point g port lane) := by
  simp [familyReads, endpoints, FamilyReads.memoryWeight, mul_add]

/-- **The increment weight of a family** is $\alpha$ times its `RamPost` gather only.
`crates/binary-jolt-verifier/src/bitz/bridge/ports.rs::PortView::includes` -/
theorem familyReads_incrementWeight (router : RouterPrefix) (id : PortId)
    (records : List CommittedRecord) (g port lane : ℕ) :
    (router.familyReads id records).incrementWeight g port lane =
      router.coefficient * (router.gathers id).post router.point g port lane := by
  simp [familyReads, endpoints, FamilyReads.incrementWeight]

end RouterPrefix

/-! ## The RAM use of a family -/

/-- **The RAM use of a list of ports**, as Rust reads it from a family's lowering.

A port is used when it has words. Every used port has an old word: its input, or its output
less its increment. So the family reads virtually when some port is used. It writes when some
used port is written, since a written port has an increment.

How to read it: the first field is `readsVirtually`, the second is `writes`.
`read/ports.rs::RamPortFamily::reads_virtually`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/direction.rs::FamilyLowering::writes`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/direction.rs::PortLowering::old_word` -/
def portsUse (spans : List PortSpan) : ReadFamily :=
  ⟨spans.any fun span => decide (0 < span.words),
    spans.any fun span => decide (0 < span.words) && span.direction.writes⟩

/-- **The RAM use of family `id`**: the use of its ports (`PortId.spans`).
`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamPortPlan::occupied` -/
def familyUse (id : PortId) : ReadFamily :=
  portsUse id.spans

/-- A Boolean test that gives `b` on every element of a nonempty list gives `b` on the list. -/
private theorem any_eq_of_forall {α : Type} {l : List α} {g : α → Bool} {b : Bool}
    (nonempty : l ≠ []) (each : ∀ a ∈ l, g a = b) : l.any g = b := by
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil l nonempty
  cases b
  · exact List.any_eq_false.mpr fun a ha => by simp [each a ha]
  · exact List.any_eq_true.mpr ⟨c, hc, each c hc⟩

/-- **Flavours of one use give that use together.** Rust reads a family's use from the ports of
all its active flavours at once. If each active flavour alone has the use `common`, and some
flavour is active, then all of them together have the use `common`. -/
theorem portsUse_flatMap {α : Type} (calls : List α) (ports : α → List PortSpan)
    (common : ReadFamily) (nonempty : calls ≠ [])
    (each : ∀ call ∈ calls, portsUse (ports call) = common) :
    portsUse (calls.flatMap ports) = common := by
  obtain ⟨reads, writes⟩ := common
  have readsEach : ∀ call ∈ calls,
      (ports call).any (fun span => decide (0 < span.words)) = reads :=
    fun call h => congrArg ReadFamily.readsVirtually (each call h)
  have writesEach : ∀ call ∈ calls,
      (ports call).any (fun span => decide (0 < span.words) && span.direction.writes) = writes :=
    fun call h => congrArg ReadFamily.writes (each call h)
  simp only [portsUse, ReadFamily.mk.injEq, List.any_flatMap]
  exact ⟨any_eq_of_forall nonempty readsEach, any_eq_of_forall nonempty writesEach⟩

/-- **A Keccak partition has the same use whichever flavours are active.** Rust reads the use
from the partition's active flavours. The port plan decides which flavours are active. A key's
plan activates every flavour that the configuration admits. Only the port fixture's plan reads
the calls of its own bytecode. The Lean reads the use from flavour 1, which has every port. The
two agree for every nonempty set of active flags.
`crates/binary-jolt-verifier/src/stages/reduce/ports/direction.rs::FamilyLowering::new`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/direction.rs::FamilyLowering::active`,
`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamPortPlan::of_configuration`,
`crates/binary-jolt-verifier/src/statement/ports.rs::key_port_plan` -/
theorem portsUse_keccak (sponge : Bool) (flags : List (Fin 2)) (nonempty : flags ≠ []) :
    portsUse (flags.flatMap fun flag =>
        (keccakFlavour sponge flag).ports.map BinaryJoltQed.Ext.Port.span) =
      familyUse (.keccak sponge) := by
  have each : ∀ flag : Fin 2,
      portsUse ((keccakFlavour sponge flag).ports.map BinaryJoltQed.Ext.Port.span) =
        familyUse (.keccak sponge) := by
    cases sponge <;> decide
  exact portsUse_flatMap _ _ _ nonempty fun flag _ => each flag

/-- **The straddle families' use**: both read virtually, and only the store writes. An Xbigint
class has one flavour, so `familyUse` is its lowering's use by definition.
`direction/straddle.rs::FamilyLowering::straddle` -/
theorem familyUse_straddle :
    familyUse .straddleLoad = ⟨true, false⟩ ∧ familyUse .straddleStore = ⟨true, true⟩ :=
  ⟨rfl, rfl⟩

/-- **A family that is not a crossing family reads virtually and writes.** Every Keccak and
Xbigint flavour has a written port. -/
theorem familyUse_of_straddle_none (id : PortId) (notCrossing : id.straddle? = none) :
    familyUse id = ⟨true, true⟩ := by
  rcases id with _ | _ | sponge | flavour
  · simp [PortId.straddle?] at notCrossing
  · simp [PortId.straddle?] at notCrossing
  · cases sponge <;> decide
  · revert flavour
    decide

/-! ## The family inventory -/

/-- **The port families of a run, keyed by `PortId`.**

How to read it: `ram data` is the RAM word history by cycle. `present id` says that the run has
family `id`, which Rust reads from a positive exponent $e_P$. `records id data` is the family's
committed records. One table of records per family serves its reads, its writes and its
increments. The family's RAM use is not a field: `ramUse` reads it from the family's ports.
`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamPortPlan::occupied`,
`crates/binary-jolt-verifier/src/verifier/lanes.rs::CycleSession::port_prefix` -/
structure PortInventory (O : OracleBundle) where
  /-- The RAM word history: the words before each cycle. -/
  ram : O.Data → ℕ → Ram
  /-- Whether the run has each family. -/
  present : PortId → Bool
  /-- The committed records of each family, in record order. -/
  records : PortId → O.Data → List CommittedRecord

/-- **Rust's provider order**: the ten Xbigint classes in class order, then the short and the
sponge Keccak partitions. No crossing family is listed: it has no output port, so no residual.
`crates/binary-jolt-verifier/src/bitz/bridge/ports/prefix.rs::PortExit` (its `deltas` field),
`direction.rs::FamilyLowering::increment_residual` -/
def providerOrder : List PortId :=
  (List.finRange 10).map PortId.bigint ++ [.keccak false, .keccak true]

namespace PortInventory

variable {O : OracleBundle} (inventory : PortInventory O)

/-- **The RAM use of family `id`** in this run: `familyUse id` when the run has it, else
`none`. -/
def ramUse (id : PortId) : Option ReadFamily :=
  if inventory.present id then some (familyUse id) else none

/-- The occupied families with their RAM use, in the order of the memory plan. -/
def occupied : List (PortId × ReadFamily) :=
  PortId.all.filterMap fun id => (inventory.ramUse id).map (id, ·)

/-- **The memory plan** of `memory.read`: the RAM use of each occupied family in plan order.
`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamPortPlan` -/
def plan : ReadPlan :=
  inventory.occupied.map Prod.snd

/-- The virtual readers, in plan order. -/
def readerIds : List PortId :=
  (inventory.occupied.filter fun family => family.2.readsVirtually).map Prod.fst

/-- The writers, in plan order. -/
def writerIds : List PortId :=
  (inventory.occupied.filter fun family => family.2.writes).map Prod.fst

/-- **The providers**: the occupied families of `providerOrder`, in that order. Each sends one
increment claim.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::CycleSession::port_prefix` -/
def providerIds : List PortId :=
  providerOrder.filter fun id => (inventory.ramUse id).isSome

/-- The number of providers, which is the number of increment claims. -/
def providerCount : ℕ :=
  inventory.providerIds.length

/-- The virtual readers are the read-address accessors of the memory plan. -/
theorem readerIds_length :
    inventory.readerIds.length = accessorCount inventory.plan.toPortPlan := by
  rw [accessorCount_toPortPlan, readerIds, plan, List.length_map, List.filter_map,
    List.length_map]
  rfl

/-- The writers are the writers of the memory plan. -/
theorem writerIds_length :
    inventory.writerIds.length = writerCount inventory.plan.toPortPlan := by
  rw [writerCount_toPortPlan, writerIds, plan, List.length_map, List.filter_map,
    List.length_map]
  rfl

/-- The family of virtual reader `reader` of the memory plan. -/
def readerId (reader : Fin (accessorCount inventory.plan.toPortPlan)) : PortId :=
  inventory.readerIds[reader.val]'(by rw [readerIds_length]; exact reader.isLt)

/-- The family of writer `writer` of the memory plan. -/
def writerId (writer : Fin (writerCount inventory.plan.toPortPlan)) : PortId :=
  inventory.writerIds[writer.val]'(by rw [writerIds_length]; exact writer.isLt)

/-- The family of the provider at increment slot `slot`. -/
def providerId (slot : Fin inventory.providerCount) : PortId :=
  inventory.providerIds[slot.val]

/-- Each virtual reader of the memory plan is a family of `readerIds`. -/
theorem readerId_mem (reader : Fin (accessorCount inventory.plan.toPortPlan)) :
    inventory.readerId reader ∈ inventory.readerIds :=
  List.getElem_mem _

/-- **The reads of virtual reader `reader`** under the router prefix: its family's records with
the endpoints that the router's draws give that family. -/
def reads (router : RouterPrefix) (reader : Fin (accessorCount inventory.plan.toPortPlan))
    (data : O.Data) : FamilyReads :=
  router.familyReads (inventory.readerId reader)
    (inventory.records (inventory.readerId reader) data)

/-- **The writes of writer `writer`**: its family's committed records. -/
def writes (writer : Fin (writerCount inventory.plan.toPortPlan)) (data : O.Data) :
    List CommittedRecord :=
  inventory.records (inventory.writerId writer) data

/-- **The reads of the provider at slot `slot`** under the router prefix: its family's records
with the endpoints that the router's draws give that family. -/
def provider (router : RouterPrefix) (slot : Fin inventory.providerCount) (data : O.Data) :
    FamilyReads :=
  router.familyReads (inventory.providerId slot)
    (inventory.records (inventory.providerId slot) data)

/-- **The port tables of `memory.read`** under the router prefix: the readers' shares from their
weights, and the writers' shares from their records.
`batch/pipeline.rs::PortBatchInputs::new` -/
def hooks {config : ReadConfig} (router : RouterPrefix) :
    PortHooks config O inventory.plan.toPortPlan :=
  recordHooks inventory.plan (inventory.reads router) inventory.writes

/-- **A family is a provider exactly when it is occupied and is not a crossing family.** -/
theorem mem_providerIds (id : PortId) :
    id ∈ inventory.providerIds ↔ (inventory.ramUse id).isSome ∧ id.straddle? = none := by
  rcases id with _ | _ | (_ | _) | flavour <;>
    simp [providerIds, providerOrder, PortId.straddle?]

/-- **A provider is one family throughout**: its records are the family's records, and its
increment weight is $\alpha$ times the family's `RamPost` gather. -/
theorem provider_eq (router : RouterPrefix) (slot : Fin inventory.providerCount) (data : O.Data) :
    (inventory.provider router slot data).records =
        inventory.records (inventory.providerId slot) data ∧
      ∀ g port lane, (inventory.provider router slot data).incrementWeight g port lane =
        router.coefficient * (router.gathers (inventory.providerId slot)).post router.point
          g port lane :=
  ⟨rfl, RouterPrefix.familyReads_incrementWeight router _ _⟩

/-- **Every provider is a writer and a virtual reader of the memory plan.** A provider is
occupied and is not a crossing family. So its ports read virtually and write
(`familyUse_of_straddle_none`). -/
theorem mem_writerIds_readerIds_of_provider (id : PortId) (provider : id ∈ inventory.providerIds) :
    id ∈ inventory.writerIds ∧ id ∈ inventory.readerIds := by
  obtain ⟨isOccupied, notCrossing⟩ := (inventory.mem_providerIds id).mp provider
  have present : inventory.present id = true := by
    cases h : inventory.present id
    · simp [ramUse, h] at isOccupied
    · rfl
  have listed : (id, familyUse id) ∈ inventory.occupied :=
    List.mem_filterMap.mpr ⟨id, PortId.mem_all id, by simp [ramUse, present]⟩
  have flags := familyUse_of_straddle_none id notCrossing
  simp only [writerIds, readerIds]
  exact ⟨List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨listed, by simp [flags]⟩, rfl⟩,
    List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨listed, by simp [flags]⟩, rfl⟩⟩

/-- **A provider writes its own records.** The provider at `slot` is a writer of the memory
plan, and that writer's records are the provider's records. -/
theorem writes_eq_provider (router : RouterPrefix) (slot : Fin inventory.providerCount) :
    ∃ writer, inventory.writerId writer = inventory.providerId slot ∧
      ∀ data, inventory.writes writer data = (inventory.provider router slot data).records := by
  obtain ⟨i, bound, found⟩ := List.getElem_of_mem
    (inventory.mem_writerIds_readerIds_of_provider _ (List.getElem_mem slot.isLt)).1
  have same : inventory.writerId ⟨i, by rw [← writerIds_length]; exact bound⟩ =
      inventory.providerId slot := found
  exact ⟨_, same, fun data => congrArg (inventory.records · data) same⟩

/-- **A provider reads its own records virtually.** The provider at `slot` is a virtual reader
of the memory plan, and that reader's reads are the provider's reads. -/
theorem reads_eq_provider (router : RouterPrefix) (slot : Fin inventory.providerCount) :
    ∃ reader, inventory.readerId reader = inventory.providerId slot ∧
      ∀ data, inventory.reads router reader data = inventory.provider router slot data := by
  obtain ⟨i, bound, found⟩ := List.getElem_of_mem
    (inventory.mem_writerIds_readerIds_of_provider _ (List.getElem_mem slot.isLt)).2
  have same : inventory.readerId ⟨i, by rw [← readerIds_length]; exact bound⟩ =
      inventory.providerId slot := found
  exact ⟨_, same, fun data =>
    congrArg (fun id => router.familyReads id (inventory.records id data)) same⟩

end PortInventory

/-! ## The claims and their truth -/

/-- **The claims of the ported exit**: the router prefix they depend on, the memory claim and
one increment claim per provider.

How to read it: `memory` and `increments` are the fields that Rust sends after
$c_{\mathrm{native}}$. The router prefix is not sent. It holds the gathers and the router's
draws, which the verifier knows when the fields arrive. It is here because the truth of the two
claims depends on it.
`crates/binary-jolt-verifier/src/bitz/bridge/ports/prefix.rs::PortExit` -/
structure PortedClaims (providers : ℕ) where
  /-- The gathers and the router's draws $\alpha$ and $r_{\mathrm{bit}}$. -/
  router : RouterPrefix
  /-- The memory claim $c_{\mathrm{mem}}$. -/
  memory : F128
  /-- The increment claim $c_{\Delta,P}$ of each provider, in provider order. -/
  increments : Fin providers → F128

namespace PortInventory

variable {O : OracleBundle}

/-- **The memory claim is true**: it equals the old words that the virtual readers read at the
router's point, summed over the readers.

How to read it: `virtualTarget` adds each reader's memory part. A memory part weights the word
before each record's cycle with the reader's old-word weight. That weight is $\alpha$ times the
two gathers at $r_{\mathrm{bit}}$, all from `claims.router`. `memory.read` checks this value as
one more RAM read target, after the fold $f$.
`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamReadPorts::read_memory`,
`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamReadPorts::targets` -/
def MemoryHolds (inventory : PortInventory O) (claims : PortedClaims inventory.providerCount)
    (data : O.Data) : Prop :=
  claims.memory = virtualTarget (inventory.ram data) claims.router.point
    (List.ofFn fun reader => inventory.reads claims.router reader data)

/-- **Every increment claim is true**: the claim at each provider slot equals that provider's
increment part at the router's point.

How to read it: `FamilyReads.incrementPart` weights each committed increment of the provider's
records with $\alpha$ times its `RamPost` gather at $r_{\mathrm{bit}}$. `reduce.ports` takes
the claim as the residual of the provider's family. It adds $\mu'$ times the claim to the
target of the write member.
`batch/pipeline.rs::PortBatchInputs::new`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/members.rs::member_target` -/
def IncrementsHold (inventory : PortInventory O) (claims : PortedClaims inventory.providerCount)
    (data : O.Data) : Prop :=
  ∀ slot, claims.increments slot =
    (inventory.provider claims.router slot data).incrementPart claims.router.point

end PortInventory

section Join

variable {O : OracleBundle} {view : BinaryView O} {drawCount : ℕ}
  {outerSpec preSpec afterSpec bytecodeSpec : OracleProtocolSpec}
  [Choreo.HasUniformChallenges preSpec] [Choreo.HasUniformChallenges afterSpec]
  {stage : CycleStage O}
  {host : BinaryHost view drawCount outerSpec (stage.joinSpec preSpec afterSpec) bytecodeSpec}

/-- **The port exit of a host with ported providers.** Its claims are `PortedClaims`, with the
router prefix. The memory claim is true when it equals the readers' old words
(`PortInventory.MemoryHolds`). Each increment claim is true when it equals its provider's
increment part (`PortInventory.IncrementsHold`).

How to read it: `sent` reads the claims and the router prefix off the step before the join.
`reported` reads them off the router steps' output. `reported_after` says the step after the
join reports what was sent before it, the router prefix included. These depend on the host's
statements, so the caller supplies them.
`crates/binary-jolt-verifier/src/bitz/bridge/ports/prefix.rs::PortExit::trace` -/
def BinaryHost.CycleJoin.portedExit (link : host.CycleJoin stage) (inventory : PortInventory O)
    (sent : link.Pre → PortedClaims inventory.providerCount)
    (reported : host.Joined → PortedClaims inventory.providerCount)
    (reported_after : ∀ u out (data : O.Data) tr,
      reported ((link.after u out).eval data tr).2.1 = sent u) : link.PortExit where
  Claims := PortedClaims inventory.providerCount
  sent := sent
  reported := reported
  reported_after := reported_after
  MemoryHolds := inventory.MemoryHolds
  IncrementsHold := inventory.IncrementsHold

omit [Choreo.HasUniformChallenges preSpec] [Choreo.HasUniformChallenges afterSpec] in
/-- **The ported exit's claims are true** exactly when the memory equation and every increment
equation hold, both at the claims' router prefix. -/
theorem BinaryHost.CycleJoin.portedExit_holds_iff (link : host.CycleJoin stage)
    (inventory : PortInventory O) (sent : link.Pre → PortedClaims inventory.providerCount)
    (reported : host.Joined → PortedClaims inventory.providerCount)
    (reported_after : ∀ u out (data : O.Data) tr,
      reported ((link.after u out).eval data tr).2.1 = sent u)
    (claims : PortedClaims inventory.providerCount) (data : O.Data) :
    (link.portedExit inventory sent reported reported_after).Holds claims data ↔
      inventory.MemoryHolds claims data ∧ inventory.IncrementsHold claims data :=
  Iff.rfl

end Join

end BinaryJoltQed.Piop.Binary
