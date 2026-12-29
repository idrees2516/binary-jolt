import BinaryJoltQed.Piop.Composition.Full.Proofs.HistoryBits

/-!
# The port exit of a full run, over the RAM history of the memory read batch

The port exit reads a run's port families through a `PortInventory`. Its records come from the
committed sheets (`recordInventory`). Its RAM history comes from the memory read batch: Rust
commits no RAM history, and the batch's output language certifies the words before each cycle,
port writes included (`portRamVal`). This file reads that history as RAM words and states the
exit's claims over the resulting inventory.

## The read batch's public data

The history is taken at a read configuration `config` whose trace exponent is the shape's. A
full run's memory stage uses `frameReadConfig s.logT frame rows memory ramBound`, whose trace
exponent is `s.logT` by definition. `frame_ramBound_of_instance` derives the RAM bound from a
full instance's admission, and `instanceReadConfig` uses it.

## Not modelled

The pinned continuation path passes live counts instead of capacities
(`crates/binary-jolt-verifier/src/proof/execution_header/stream.rs:767`). Continuations are out
of scope, so the inventory here reads the capacities of the record entries.

## Where the port exit runs

The router's slot prefix carries the port exit: the memory claim and one increment claim per
provider (`crates/binary-jolt-verifier/src/bitz/bridge/ports/prefix.rs::PortExit`). The
cycle batch of `router.cycles` uses only their sum with the gather, the residual
(`crates/binary-jolt-verifier/src/verifier/lanes.rs::PrefixContinuation::traced`, `:129`,
`PortExit::trace`). The memory read batch and the increment reductions check the claims
themselves later.

## Main definitions

* `sheetReadBits`: the read batch's trace bits, sheet zero of the committed sheets.
* `committedRam`: the RAM history read from the batch's history over the run's port writes.
* `committedInventory`: the run's inventory with that history.
* `portExitStage`, `PortExitHolds`: where the port exit runs, and what its claims must satisfy.

## Main statements

* `committedBy_committedInventory`: the inventory commits the run's tables.
* `committedInventory_plan`: the inventory has the shape's memory plan.
* `portedExit_holds_iff`: a ported exit over the inventory holds exactly when `PortExitHolds`
  does.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive
open Spec.Full.Epoch1 (Shape)
open BinaryJoltQed.Piop.Memory.Read (ReadConfig ReadBits)
open BinaryJoltQed.Piop.Binary (PortInventory PortedClaims BinaryView BinaryHost CycleStage)
open Ledger.Full (KeccakShape)

variable {s : Shape} (admitted : s.IndexCompatible) {keccak : KeccakShape}
  (hlogs : Keccak.Link.LocalLogsOf keccak s.records)
  (mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors)
  (config : ReadConfig) (sameT : config.logT = s.logT)

/-- **The read batch's trace bits**: the native columns at each cycle, sheet zero of the
committed sheets.
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::from_upstream` -/
def sheetReadBits (data : (committedBundle s).Data) : ReadBits config :=
  fun cycle column => committedSheets data ⟨0, Nat.two_pow_pos _⟩ (Fin.cast (congrArg (2 ^ ·) sameT) cycle) column

/-- **The RAM history of a run**: `committedRam data j k` is word `k` before cycle `j`, read
from the memory read batch's history over the run's port writes.

Why each premise: `sameT` puts the read batch's cycles on the trace's cycles. The history reads
only the write tables, so it needs no router prefix (`portRamVal_committedHooks`). -/
def committedRam (data : (committedBundle s).Data) : ℕ → Ports.Ram :=
  historyRam config (committedWriteHooks admitted hlogs mirrors config)
    (sheetReadBits config sameT data) data

/-- **The history words keep every history value.** Bit `i` of word `k` before cycle `j` is the
read batch's history value there, under every router prefix.

Why no premise: the history holds bits (`committedHistoryBoolean`). -/
theorem committedRam_bit (router : Binary.RouterPrefix) (data : (committedBundle s).Data)
    {j k : ℕ} (hj : j < 2 ^ config.logT) (hk : k < 2 ^ config.logKRam) (i : Fin 64) :
    (if (committedRam admitted hlogs mirrors config sameT data j k).getLsbD i.val then
        (1 : Verifier.Transcript.F128) else 0) =
      Memory.Read.portRamVal config (committedHooks admitted hlogs mirrors config router)
        (sheetReadBits config sameT data) data ⟨k, hk⟩ i ⟨j, hj⟩ :=
  historyRam_bit config _ _ data
    (committedHistoryBoolean admitted hlogs mirrors config router _ data) hj hk i

/-- **The port inventory of a run**: the committed records, the occupied families, and the RAM
history of the memory read batch.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::CycleSession::port_prefix` -/
def committedInventory : PortInventory (committedBundle s) :=
  recordInventory admitted hlogs mirrors (committedRam admitted hlogs mirrors config sameT)

/-- **The inventory of a run commits the run's tables.** This is the premise `committedBy` of the
provider laws. -/
theorem committedBy_committedInventory :
    (committedTables admitted hlogs mirrors).CommittedBy
      (committedInventory admitted hlogs mirrors config sameT) :=
  committedBy_recordInventory admitted hlogs mirrors _

/-- **The run's inventory has the shape's memory plan.** -/
theorem committedInventory_plan :
    (committedInventory admitted hlogs mirrors config sameT).plan = portPlan s :=
  rfl

/-! ## Where the port exit runs -/

/-- **The stage of the port exit**: `router.cycles`. Its cycle batch takes the router prefix and
reduces the residual, the gather plus the exit's claims.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::PrefixContinuation::traced`, `:129`
(`PortExit::trace`) -/
def portExitStage : Schedule.Stage :=
  .routerCycles

/-- The port exit's stage is a stage of the schedule. -/
theorem portExitStage_mem : portExitStage ∈ Schedule.Stage.all := by
  decide

/-- **What the port exit's claims must satisfy.** The memory claim equals the readers' old
words, and each increment claim equals its provider's increment part. Both read the run's
inventory, `committedInventory`.

How to read it: `claims` are the claims and router prefix that the prover sent before the join.
`data` is the committed data. -/
def PortExitHolds
    (claims : PortedClaims
      (committedInventory admitted hlogs mirrors config sameT).providerCount)
    (data : (committedBundle s).Data) : Prop :=
  (committedInventory admitted hlogs mirrors config sameT).MemoryHolds claims data ∧
    (committedInventory admitted hlogs mirrors config sameT).IncrementsHold claims data

section Join

variable {view : BinaryView (committedBundle s)} {drawCount : ℕ}
  {outerSpec preSpec afterSpec bytecodeSpec : OracleProtocolSpec}
  [Choreo.HasUniformChallenges preSpec] [Choreo.HasUniformChallenges afterSpec]
  {stage : CycleStage (committedBundle s)}
  {host : BinaryHost view drawCount outerSpec (stage.joinSpec preSpec afterSpec) bytecodeSpec}

omit [Choreo.HasUniformChallenges preSpec] [Choreo.HasUniformChallenges afterSpec] in
/-- **A ported exit over the run's inventory holds exactly when `PortExitHolds` does.** The two
are equal by definition: this only unfolds the exit's obligations. It does not say which later
stage checks them. -/
theorem portedExit_holds_iff (link : host.CycleJoin stage)
    (sent : link.Pre → PortedClaims
      (committedInventory admitted hlogs mirrors config sameT).providerCount)
    (reported : host.Joined → PortedClaims
      (committedInventory admitted hlogs mirrors config sameT).providerCount)
    (reported_after : ∀ u out (data : (committedBundle s).Data) tr,
      reported ((link.after u out).eval data tr).2.1 = sent u)
    (claims : PortedClaims
      (committedInventory admitted hlogs mirrors config sameT).providerCount)
    (data : (committedBundle s).Data) :
    (link.portedExit (committedInventory admitted hlogs mirrors config sameT) sent
        reported reported_after).Holds claims data ↔
      PortExitHolds admitted hlogs mirrors config sameT claims data :=
  Iff.rfl

end Join

end BinaryJoltQed.Piop.Composition.Full
