import BinaryJoltQed.Piop.Stages.Zicclsm.Sail.Replay

/-!
# Record capacity of a Sail run on the extracted states

`zicclsm_fitsCapacity_of_replay` takes the alignment of the lowest RAM address and the replay of
the rows as premises. Admission checks the alignment (`ZicclsmAdmitted.ramAligned`), and
`ZicclsmAdmitted.sailStepsReplayRows` proves the replay for a Sail run whose states carry the
extracted PC and registers. So an admitted instance needs the facts of the extracted run and the
record facts. Of these, the census premise `CensusMatchesHeader` is open: no file proves it.

## Main statements

* `ZicclsmAdmitted.fitsCapacity_of_replay`: a mask-2 Sail run on the extracted states of an
  admitted instance fits every record capacity.
-/

namespace BinaryJoltQed.Piop.Stages

open BinaryJoltQed.Rv64i (Program)
open ZicclsmAdmitted (CensusMatchesHeader StatesExtracted)

/-- **A mask-2 Sail run on the extracted states of an admitted instance fits every record
capacity**: `zicclsm_fitsCapacity_of_replay` with the alignment that admission checks
(`crates/binary-jolt-arith/src/layout.rs:471-473`) and the replay from
`ZicclsmAdmitted.sailStepsReplayRows`, for a run whose states carry the PC and the registers of
the extracted states. -/
theorem ZicclsmAdmitted.fitsCapacity_of_replay (adm : ZicclsmAdmitted)
    (bits : adm.layout.BitTable) (rows : StraddleRows) {cfg : Bytecode.Configuration} {logT : ℕ}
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
    (extracted : StatesExtracted adm bits rows states) :
    Spec.Epoch1.FitsCapacity header bitzPlan source states :=
  zicclsm_fitsCapacity_of_replay adm bits rows header bitzPlan admits hn link cover tiles
    adm.ramAligned (sailStepsReplayRows hn inst hot lanes entry extracted)

end BinaryJoltQed.Piop.Stages
