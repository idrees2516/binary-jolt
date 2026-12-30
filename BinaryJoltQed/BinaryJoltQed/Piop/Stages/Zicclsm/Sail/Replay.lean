import BinaryJoltQed.Constraints.Run.Proofs.ExtractedRegisters
import BinaryJoltQed.Cycle.Access.Sound
import BinaryJoltQed.Piop.Stages.Zicclsm.Sail.CrossingRows
import BinaryJoltQed.Piop.Stages.Zicclsm.Sail.Entries

/-!
# The Sail replay of the mask-2 rows

`ZicclsmAdmitted.SailStepsReplayRows` says that step $m$ of a Sail run is cycle $m$ of the
trace. It does not follow from the bit table alone, because the Sail states are free: a first
state whose register map has no PC entry has no Sail PC. This file proves it for a Sail run whose
states agree with the extracted machine states, that is, the PC and the general registers of
state $m$ are those of the machine state that the replay of the trace reaches before cycle $m$.

* **PC and fetch.** The extracted PC before cycle $m$ is the PC that the bytecode chunks of cycle
  $m$ select (`Constraints.Run.Epoch1.replayPc`), and the program lists there an instruction
  whose configured row is the fetched row (`Constraints.Run.Epoch1.replayFetch`).
* **Lane.** The base words are the lane base words of cycle $m$, where the lane relation holds.
* **Base register.** A load or store row reads its base register through its `rs2` field, so
  the base register that Sail reads is the extracted register named by `rs2`. That register is
  the lane's `rs2` word (`Constraints.Run.Epoch1.laneBase_rs2Value_eq_read`).

## Main definitions

* `ZicclsmAdmitted.StatesExtracted`: the Sail states carry the extracted PC and registers.

## Main statements

* `ZicclsmAdmitted.sailStepsReplayRows`: a Sail run on the extracted states replays the rows.
-/

namespace BinaryJoltQed.Piop.Stages

open BinaryJoltQed.Rv64i (Program)
open Constraints.Run.Epoch1 (laneBase laneBase_rs2Value_eq_read laneWitness replayFetch replayPc
  stateAt)

namespace ZicclsmAdmitted

variable (adm : ZicclsmAdmitted) (bits : adm.layout.BitTable) (rows : StraddleRows)

/-- **The Sail states are the extracted machine states.** Before each step $m$ the Sail state has
the PC and the general registers of the extracted state before cycle $m$, the state that the
prover's replay of the trace reaches
(`crates/binary-jolt-prover/src/plane/replay.rs:182-210`, `ReplayEffects::apply`). -/
def StatesExtracted {n : ℕ} (states : Fin (n + 1) → SailState) : Prop :=
  ∀ step : Fin n,
    Spec.sailPc (states step.castSucc) = some (stateAt bits adm.widths adm.pub
      (adm.crossingRows rows) zicclsmConfiguration step.val).pc ∧
    ∀ r, Spec.sailRegister (states step.castSucc) r = (stateAt bits adm.widths adm.pub
      (adm.crossingRows rows) zicclsmConfiguration step.val).read r

variable {adm bits rows}

/-- **A Sail run on the extracted states replays the rows of the trace.** On a valid instance
with one-hot chunks, the lane relation at every cycle and the entry PC, a Sail run whose states
carry the extracted PC and registers satisfies `SailStepsReplayRows`, with the lane base words
of each cycle as its base words. -/
theorem sailStepsReplayRows {n : ℕ} (hn : n ≤ 2 ^ adm.layout.logT) {source : Program}
    {states : Fin (n + 1) → SailState}
    (inst : Constraints.Run.ValidInstance zicclsmConfiguration adm.layout.logT adm.widths
      adm.pub adm.lowestAddress.toBitVec source)
    (hot : Machine.Run.Hot adm.widths bits)
    (lanes : ∀ j, Lane.Holds (laneWitness (adm.crossingRows rows) bits adm.widths adm.pub
      zicclsmConfiguration adm.lowestAddress.toBitVec j))
    (entry : Protocol.EntryPc adm.widths (Protocol.boolTable bits) adm.pub)
    (extracted : adm.StatesExtracted bits rows states) :
    adm.SailStepsReplayRows bits hn source states := by
  intro step
  let j : Fin (2 ^ adm.layout.logT) := ⟨step.val, step.isLt.trans_le hn⟩
  obtain ⟨i, hf, lower, -⟩ := (replayFetch inst hot lanes j).2
  rw [← replayPc zicclsmConfiguration (adm.crossingRows rows) entry j.val j.isLt.le] at hf lower
  obtain ⟨hpc, hreg⟩ := extracted step
  refine ⟨_, i, laneBase (adm.crossingRows rows) bits adm.widths adm.pub j, hpc, hf, lower,
    (Lane.holds_witness_iff _).mp (lanes j), ?_⟩
  have reg := laneBase_rs2Value_eq_read zicclsmConfiguration_lines inst hot lanes j
  cases i with
  | load op rd rs1 imm =>
    have hrow := (Option.some.inj lower).symm
    have hrs : (Constraints.Run.laneRow zicclsmConfiguration bits adm.widths adm.pub j).rs2.setWidth
        5 = rs1 := hrow ▸ Rv64i.rowOf_load_rs2 ..
    exact (hreg rs1).trans (by rw [reg, hrs])
  | store op src rs1 imm =>
    have hrow := (Option.some.inj lower).symm
    have hrs : (Constraints.Run.laneRow zicclsmConfiguration bits adm.widths adm.pub j).rs2.setWidth
        5 = rs1 := hrow ▸ Rv64i.rowOf_store_rs2 ..
    exact (hreg rs1).trans (by rw [reg, hrs])
  | _ => trivial

end ZicclsmAdmitted

end BinaryJoltQed.Piop.Stages
