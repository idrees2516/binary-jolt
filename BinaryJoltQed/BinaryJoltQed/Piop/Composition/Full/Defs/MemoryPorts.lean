import BinaryJoltQed.Piop.Composition.Full.Defs.PortedTables
import BinaryJoltQed.Piop.Composition.Full.Defs.ReadHistory

/-!
# The port plan and port hooks of the memory read batch over a full run

With occupied port families, Rust's memory read batch reads and writes RAM beside the native
accesses. It takes two inputs from the families.

* The port plan: the occupied families in key order, each with whether it reads RAM virtually
  and whether it writes (`stages/memory/read/ports.rs::RamPortPlan`). The occupied families are
  public (`occupied`).
* The port tables: a read-address share for each virtual reader and a write-address share for
  each writer (`stages/memory/read/ports.rs::RamPortPlan::accessors`;
  `stages/memory/read/ports.rs::RamPortPlan::writers`). Epoch 1 has no comparison, so the old-word
  and compared-read tables are zero.

This file builds both over the committed data of a full shape, `committedBundle s`. The tables
read the run's committed records, the same records that the port exit reads.

## Main definitions

* `portPlan`: the memory plan of the families that a full shape occupies.
* `committedHooks`: the port tables of that plan, read from the run's committed records.
* `committedWriteHooks`: the write tables alone, which the RAM history reads.

## Main statements

* `recordInventory_plan`: the run's inventory has this plan, whatever its RAM history.
* `committedHooks_writeTable`: the write tables read only the committed records, not the router.
* `portRamVal_committedHooks`: so the read batch's RAM history does not depend on the router.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive
open Spec.Full.Epoch1 (Shape)
open BinaryJoltQed.Piop.Memory.Read (ReadConfig PortHooks)
open BinaryJoltQed.Piop.Memory.Read.Epoch1 (ReadPlan writeBits)
open BinaryJoltQed.Piop.Binary (PortInventory RouterPrefix)
open Ledger.Full (KeccakShape)

variable {s : Shape}

/-- **The memory plan of a full shape**: each family that the shape occupies, in key order,
with its RAM use. A crossing family reads its two words virtually, and only the store family
writes. A Keccak partition and an Xbigint class read virtually and write.

How to read it: it is the plan of an inventory whose occupied families are `occupied s`. The
plan does not depend on the records or the RAM history.
`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamPortPlan`,
`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamPortPlan::occupied` -/
def portPlan (s : Shape) : ReadPlan :=
  PortInventory.plan (O := committedBundle s) ⟨fun _ _ => 0, occupied s, fun _ _ => []⟩

variable (admitted : s.IndexCompatible) {keccak : KeccakShape}
  (hlogs : Keccak.Link.LocalLogsOf keccak s.records)
  (mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors)

/-- **The run's inventory has the shape's memory plan**, whatever its RAM history. -/
theorem recordInventory_plan (ram : (committedBundle s).Data → ℕ → Ports.Ram) :
    (recordInventory admitted hlogs mirrors ram).plan = portPlan s :=
  rfl

/-- **The port tables of the memory read batch over a full run.**

* `oldWords`, `comparedRead`: zero. Epoch 1 has no comparing family.
* `virtualRead`: for each virtual reader, the read-address share of its records under the
  router's `RamPre` weights (`Epoch1.readShare`).
* `writeTable`: for each writer, the bits of its records' port writes at each word and cycle
  (`Epoch1.writeBits`).

How to read it: `config` is the read batch's public data. `router` holds the gathers and the
router's draws, which fix the read weights before the read batch runs.

Why each argument: the inventory's RAM history does not enter the tables, so any history gives
the same hooks. Here it is zero.
`crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs::PortFamily::plan_access`,
`claims/val_evaluation.rs::RamValEvaluationSymbolic::with_port_writes` -/
def committedHooks (config : ReadConfig) (router : RouterPrefix) :
    PortHooks config (committedBundle s) (portPlan s).toPortPlan :=
  (recordInventory admitted hlogs mirrors (fun _ _ => 0)).hooks router

/-- **The write tables read only the committed records.** Writer `writer`'s table is the bits of
the port writes of its family's records, under every router prefix. -/
theorem committedHooks_writeTable (config : ReadConfig) (router : RouterPrefix) writer data k z
    j :
    (committedHooks admitted hlogs mirrors config router).writeTable writer data k z j =
      writeBits ((recordInventory admitted hlogs mirrors (fun _ _ => 0)).writes writer data)
        k.val z.val j.val :=
  rfl

/-- **The write tables of the run alone**: the hooks `committedHooks` with every read share set
to zero. The RAM history reads only the write tables, so it can be read before the router's
draws are known. -/
def committedWriteHooks (config : ReadConfig) :
    PortHooks config (committedBundle s) (portPlan s).toPortPlan :=
  Memory.Read.Epoch1.hooks (portPlan s) (fun _ _ _ _ => 0) fun writer data k z j =>
    writeBits ((recordInventory admitted hlogs mirrors (fun _ _ => 0)).writes writer data)
      k.val z.val j.val

/-- **The RAM history does not depend on the router.** The history of the read batch under
`committedHooks` is the one under `committedWriteHooks`, for every router prefix. -/
theorem portRamVal_committedHooks (config : ReadConfig) (router : RouterPrefix)
    (bits : Memory.Read.ReadBits config) data :
    Memory.Read.portRamVal config (committedHooks admitted hlogs mirrors config router) bits data =
      Memory.Read.portRamVal config (committedWriteHooks admitted hlogs mirrors config) bits
        data :=
  rfl

end BinaryJoltQed.Piop.Composition.Full
