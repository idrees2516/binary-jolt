import BinaryJoltQed.Piop.Stages.Zicclsm.Sail.Aligned
import BinaryJoltQed.Refinement.Relation

/-!
# The Sail run of the configured extraction carries the extracted states

The configured soundness theorem with the Zicclsm lines lifts the extracted trace to an
admissible Sail run (`Machine.Run.ConfiguredSailExtractSound`). Its states represent the states
of the configured extraction with straddle records, `Constraints.Run.extract`, which is what the
whole-run constraint entries of a mask-2 proof feed it (`zicclsmPre_constraintEquations`, at the
records `ZicclsmAdmitted.straddleRecords`). The replay of the rows (`sailStepsReplayRows`) asks
instead that the Sail states carry the PC and registers of the epoch-1 extraction with crossing
rows (`ZicclsmAdmitted.StatesExtracted`). The two extractions differ only in RAM: records and
crossing rows change RAM words, never the PC or a register
(`Constraints.Run.Epoch1.stateAt_pc_regs`). So a Sail run that represents the first carries the
PC and registers of the second.

## Main statements

* `ZicclsmAdmitted.statesExtracted_of_represents`: a Sail run whose states represent the
  configured extraction satisfies `StatesExtracted`, whatever records the extraction uses.
* `ZicclsmAdmitted.fitsCapacity_of_represents`: such a run of an admitted instance fits every
  record capacity.
-/

namespace BinaryJoltQed.Piop.Stages

open BinaryJoltQed.Rv64i (Program Represents StraddleRecord Window)
open BinaryJoltQed.Protocol.Tables (logKRam)
open ZicclsmAdmitted (CensusMatchesHeader StatesExtracted)

namespace ZicclsmAdmitted

variable {adm : ZicclsmAdmitted} {bits : adm.layout.BitTable}

/-- **A Sail run on the configured extraction carries the extracted states.** Let each state
`m` of a Sail run represent state `m` of the configured extraction of the bit table, with any
straddle records. Then before each step the Sail state has the PC and registers of the epoch-1
extracted state of the same cycle, for any crossing rows: the represented PC and registers are
those of the configured extraction, which has the PC and registers of the epoch-1 extraction.
`crates/binary-jolt-prover/src/plane/replay.rs:182-210` (`ReplayEffects::apply`) -/
theorem statesExtracted_of_represents (rows : StraddleRows) {n : ℕ}
    (hn : n ≤ 2 ^ adm.layout.logT) {prog : Program} {image : ℕ → Option (BitVec 8)}
    {w : Window (2 ^ logKRam adm.widths)} {records : List StraddleRecord}
    {states : Fin (n + 1) → SailState}
    (rep : ∀ m : Fin (n + 1), Represents prog image w
      (Constraints.Run.extract zicclsmConfiguration adm.widths (bitsField bits) records adm.pub
        (Fin.castLE (Nat.succ_le_succ hn) m)) (states m)) :
    adm.StatesExtracted bits rows states := by
  intro step
  have r := rep step.castSucc
  have e : Constraints.Run.extract zicclsmConfiguration adm.widths (bitsField bits) records
      adm.pub (Fin.castLE (Nat.succ_le_succ hn) step.castSucc) =
      Constraints.Run.stateAt zicclsmConfiguration adm.widths bits records adm.pub step.val := by
    unfold Constraints.Run.extract bitsField
    rw [Run.Sound.boolOf_embed]
    rfl
  rw [e] at r
  have agree := Constraints.Run.Epoch1.stateAt_pc_regs (B := bits) (widths := adm.widths)
    (pub := adm.pub) (cfg := zicclsmConfiguration) (rows := adm.crossingRows rows) records step.val
  refine ⟨agree.1 ▸ r.pc, fun reg => ?_⟩
  rw [← Constraints.Run.Epoch1.stateAt_read (B := bits) (widths := adm.widths) (pub := adm.pub)
    (cfg := zicclsmConfiguration) (rows := adm.crossingRows rows) records step.val]
  unfold Spec.sailRegister
  split_ifs with h
  · rw [h, Rv64i.read_zero]
  · rw [r.read reg]

/-- **A Sail run on the configured extraction of an admitted instance fits every record
capacity**: `fitsCapacity_of_replay` with the extracted states from
`statesExtracted_of_represents`. The run is the one that configured soundness lifts from the
extracted trace (`Machine.Run.ConfiguredSailExtractSound`), whose states represent the
configured extraction. The census premise `tiles` (`CensusMatchesHeader`) is open. -/
theorem fitsCapacity_of_represents (adm : ZicclsmAdmitted) (bits : adm.layout.BitTable)
    (rows : StraddleRows) {cfg : Bytecode.Configuration} {logT : ℕ}
    (header : Spec.Epoch1.Header cfg logT) (bitzPlan : Option Spec.BitzPlan) {source : Program}
    (admits : source.Admits false) {n : ℕ} (hn : n ≤ 2 ^ adm.layout.logT)
    {states : Fin (n + 1) → SailState} (link : StraddleKeyLinkHolds adm bits rows)
    (cover : StraddleCoverageHolds adm bits rows) (tiles : CensusMatchesHeader adm header)
    (inst : Constraints.Run.ValidInstance zicclsmConfiguration adm.layout.logT adm.widths
      adm.pub adm.lowestAddress.toBitVec source)
    (hot : Machine.Run.Hot adm.widths bits)
    (lanes : ∀ j, Lane.Holds (Constraints.Run.Epoch1.laneWitness (adm.crossingRows rows) bits
      adm.widths adm.pub zicclsmConfiguration adm.lowestAddress.toBitVec j))
    (entry : Protocol.EntryPc adm.widths (Protocol.boolTable bits) adm.pub)
    {image : ℕ → Option (BitVec 8)} {w : Window (2 ^ logKRam adm.widths)}
    {records : List StraddleRecord}
    (rep : ∀ m : Fin (n + 1), Represents source image w
      (Constraints.Run.extract zicclsmConfiguration adm.widths (bitsField bits) records adm.pub
        (Fin.castLE (Nat.succ_le_succ hn) m)) (states m)) :
    Spec.Epoch1.FitsCapacity header bitzPlan source states :=
  adm.fitsCapacity_of_replay bits rows header bitzPlan admits hn link cover tiles inst hot lanes
    entry (statesExtracted_of_represents rows hn rep)

end ZicclsmAdmitted

end BinaryJoltQed.Piop.Stages
