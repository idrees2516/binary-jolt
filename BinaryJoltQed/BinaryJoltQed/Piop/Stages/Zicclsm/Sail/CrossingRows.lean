import BinaryJoltQed.Piop.Stages.Zicclsm.LaneQuiet
import BinaryJoltQed.Piop.Stages.Zicclsm.Sail.FitsCapacity
import BinaryJoltQed.Cycle.Straddle.Decode
import BinaryJoltQed.Cycle.Straddle.Records

/-!
# The crossing steps of a mask-2 Sail run are crossing rows of the trace

The crossing census of a mask-2 run (`zicclsm_fitsCapacity`) follows each Sail step whose access
crosses a word to the trace row of the same cycle. This file shows that such a row crosses with
the same class (`ZicclsmAdmitted.SailCrossingsOnTrace`), from one per-cycle fact of the
extraction.

That fact, `ZicclsmAdmitted.SailStepsReplayRows`, says that Sail step $m$ is cycle $m$ of the
trace: the Sail PC lists an instruction $i$ whose row is the row that cycle $m$ fetches, the lane
relation of cycle $m$ holds at some base words, and the base register that Sail reads for a load
or store is the base register value of those words. It is the replay of the mask-2 extraction:
`ZicclsmAdmitted.sailStepsReplayRows` proves it for a Sail run on the extracted states.

From it the class follows. The lane relation of a load or store under Zicclsm makes the RAM
address of the cycle, $8\cdot\mathit{index} + (\mathit{pos} \bmod 8)$, equal to the base value
plus the immediate minus the lowest RAM address (`Configured.load_decoded_zicclsm`). The lowest
address is a multiple of 8, so the Sail address and the cycle's position have the same byte
offset. The row of a load or store accesses the instruction's width, so its crossing bit is set
exactly when the Sail access crosses, and its access kind is the instruction's (a load to `x0`
keeps its discard kind, `Constraints.Run.Epoch1.loadKind`).

## Main definitions

* `ZicclsmAdmitted.BaseReadMatches`: Sail reads the lane's base register value.
* `ZicclsmAdmitted.SailStepsReplayRows`: each Sail step replays the row of its cycle.

## Main statements

* `Constraints.Run.Epoch1.loadKind`: a load row has the instruction's access kind under Zicclsm.
* `ZicclsmAdmitted.sailCrossingsOnTrace_of_replay`: the replay gives `SailCrossingsOnTrace`.
* `zicclsm_fitsCapacity_of_replay`: `zicclsm_fitsCapacity` with the replay in place of
  `SailCrossingsOnTrace`.

## References

* `crates/binary-jolt-prover/src/stages/link/ports/straddle.rs:169-187` (`straddle_class`): the
  class of a crossing step is its row's access kind and byte offset.
* `crates/binary-jolt-arith/src/layout.rs:471-473`: admission rejects a lowest RAM address that
  is not a multiple of 8.
-/

open Sail Sail.ConcurrencyInterfaceV1 LeanRV64D LeanRV64D.Functions

namespace BinaryJoltQed.Constraints.Run.Epoch1

open BinaryJoltQed.Bytecode (Configuration BytecodeRow)
open BinaryJoltQed.Rv64i

/-- Under Zicclsm the row and the source instruction select the same discard kind. -/
theorem loadKind {cfg : Configuration} (lines : cfg.ZicclsmLines)
    (low pc : Word) (op : LoadOp) (rd a : Reg) (imm : BitVec 12) :
    (rowOf low pc (.load op rd a imm)).accessKind cfg =
      (Instr.load op rd a imm).accessKind := by
  by_cases discard : rd = 0 <;> cases op <;>
    simp only [Instr.accessKind, rowOf, BytecodeRow.accessKind, sourceRow, discard, ↓reduceIte,
      Option.bind_some, Bytecode.Variant.lineFor_eq_withFlags cfg, lines.1, lines.2] <;> rfl

end BinaryJoltQed.Constraints.Run.Epoch1

namespace BinaryJoltQed.Piop.Stages

open BinaryJoltQed.Protocol (laneParts laneParts_pos_lt)
open BinaryJoltQed.Bytecode (BaseWords BytecodeRow SourceParts Sources straddles)
open BinaryJoltQed.Rv64i (Program Instr Word rowOf)
open BinaryJoltQed.Spec.Epoch1 (straddlePairOf)

/-- The low three bits of the cycle's RAM address are those of its position. The `RamAddress`
source is `(ramIndex << 3) ^ (Pos & 7)`.
`crates/binary-jolt-arith/src/recipe.rs::ram_address` -/
private theorem ramAddress_mod_eight (row : BytecodeRow) (base : BaseWords) (parts : SourceParts)
    (low : Word) :
    (Sources.fromParts row base parts low .RamAddress).toNat % 8 = parts.pos.toNat % 8 := by
  have low3 : ∀ {w : ℕ} (x : BitVec w), x.toNat % 8 = (x.setWidth 3).toNat := fun x => by
    rw [BitVec.toNat_setWidth]
  rw [low3, low3]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> simp [Sources.fromParts]

/-- Subtracting a multiple of 8 keeps the byte offset. -/
private theorem sub_mod_eight {low : Word} (aligned : low.toNat % 8 = 0) (x : Word) :
    (x - low).toNat % 8 = x.toNat % 8 := by
  have hx := x.isLt
  have hl := low.isLt
  rw [BitVec.toNat_sub]
  omega

/-- The crossing class of a load or store row of width `width` at byte offset `off`: the
crossing bit tests the width, and the kind is the row's. -/
private theorem crossing_of_width {row : BytecodeRow} {width off : ℕ}
    (hw : row.accessWidth = some width) (hoff : off < 8) :
    row.crossesWord zicclsmConfiguration off = decide (8 < off + width) := by
  rw [BytecodeRow.crosses_word_eq, hw]
  simp [straddles, hoff]

namespace ZicclsmAdmitted

variable (adm : ZicclsmAdmitted) (bits : adm.layout.BitTable)

/-- **Sail reads the lane's base register value**: for a load or store, the base register that
Sail reads in `state` holds the base register word of the cycle's base words. Other instructions
read no base register for an access. -/
def BaseReadMatches (state : SailState) (base : BaseWords) : Instr → Prop
  | .load _ _ rs1 _ => Spec.sailRegister state rs1 = base.rs2Value
  | .store _ _ rs1 _ => Spec.sailRegister state rs1 = base.rs2Value
  | _ => True

/-- **Each Sail step replays the row of its cycle.** For step `m` of the Sail run there are a PC,
an instruction and base words such that the Sail PC is that PC, the program lists the instruction
there, its configured row is the row that cycle `m` fetches, the lane relation of cycle `m` holds
at those base words, and Sail reads the base register value of those words.

This is the per-cycle fact of the mask-2 extraction: the base words are the cycle's lane base
words, and the register file of the extracted state is the register history. It does not follow
from facts about the bit table alone, since `states` is free: a first state whose register map
has no PC entry has `Spec.sailPc` equal to `none`. `ZicclsmAdmitted.sailStepsReplayRows` proves
it when the PC and the registers of each state are those of the extracted state of the same
cycle.
`crates/binary-jolt-prover/src/plane/replay.rs:181-210` -/
def SailStepsReplayRows {n : ℕ} (hn : n ≤ 2 ^ adm.layout.logT) (source : Program)
    (states : Fin (n + 1) → SailState) : Prop :=
  ∀ step : Fin n, ∃ (pc : Word) (i : Instr) (base : BaseWords),
    Spec.sailPc (states step.castSucc) = some pc ∧ source pc = some i ∧
    Rv64i.Configured.lower zicclsmConfiguration adm.lowestAddress.toBitVec pc i =
      some (Constraints.Run.laneRow zicclsmConfiguration bits adm.widths adm.pub
        ⟨step.val, step.isLt.trans_le hn⟩) ∧
    Lane.CycleRelation (Rv64i.Configured.laneWords zicclsmConfiguration
      adm.lowestAddress.toBitVec
      (Constraints.Run.laneRow zicclsmConfiguration bits adm.widths adm.pub
        ⟨step.val, step.isLt.trans_le hn⟩) base
      (laneParts bits adm.widths ⟨step.val, step.isLt.trans_le hn⟩)) ∧
    BaseReadMatches (states step.castSucc) base i

variable {adm bits}

/-- The class of one access: when the row of cycle `j` has width `width`, the Sail address has
the cycle's byte offset, and the row and instruction have the same kind, the Sail class of the
access is the row's crossing class. -/
private theorem rowCrossing_of_access {j : Fin (2 ^ adm.layout.logT)} {width : ℕ}
    {address : Word} {kind : Option Bytecode.AccessKind}
    (hw : (Constraints.Run.laneRow zicclsmConfiguration bits adm.widths adm.pub j).accessWidth =
      some width)
    (hk : (Constraints.Run.laneRow zicclsmConfiguration bits adm.widths adm.pub j).accessKind
      zicclsmConfiguration = kind)
    (off : address.toNat % 8 = (laneParts bits adm.widths j).pos.toNat % 8) {pair}
    (hit : (kind.bind fun k => if 8 < address.toNat % 8 + width then
      some (⟨k, address.toNat % 8⟩ : Reduce.Ports.StraddlePair) else none) = some pair) :
    adm.rowCrossing bits j = some pair := by
  unfold rowCrossing Constraints.Run.crossingBit
  rw [crossing_of_width hw (Nat.mod_lt _ (by decide)), hk, ← off]
  by_cases cross : 8 < address.toNat % 8 + width
  · cases kind <;> simp_all
  · cases kind <;> simp_all

variable {n : ℕ} {hn : n ≤ 2 ^ adm.layout.logT} {source : Program}
  {states : Fin (n + 1) → SailState}

/-- **The replay puts every crossing Sail step on a crossing row of the same class.** If each
Sail step replays the row of its cycle and the lowest RAM address is a multiple of 8, then every
Sail step whose access crosses a word is a crossing row of the trace with the same class.
`crates/binary-jolt-prover/src/stages/link/ports/straddle.rs:169-187` (`straddle_class`) -/
theorem sailCrossingsOnTrace_of_replay (aligned : adm.lowestAddress.toNat % 8 = 0)
    (replay : adm.SailStepsReplayRows bits hn source states) :
    adm.SailCrossingsOnTrace bits hn source states := by
  intro step pair hit
  obtain ⟨pc, i, base, hpc, hfetch, hlower, hlane, hreg⟩ := replay step
  have hf : Spec.fetchedInstruction source (states step.castSucc) = some i := by
    simp only [Spec.fetchedInstruction, hpc, Option.bind_some, hfetch]
  have low : adm.lowestAddress.toBitVec.toNat % 8 = 0 := aligned
  have dec := (Rv64i.Configured.laneWords_relation _ _ _ _ _ (laneParts_pos_lt _ _ _)).mp hlane
  cases i with
  | load op rd rs1 imm =>
    have hrow := (Option.some.inj hlower).symm
    rw [hrow] at dec
    have addr := ((Rv64i.Configured.load_decoded_zicclsm zicclsmConfiguration_lines
      _ _ _ _ _ _ _ _).mp dec).1
    have hreg : Spec.sailRegister (states step.castSucc) rs1 = base.rs2Value := hreg
    have off : (Spec.sailRegister (states step.castSucc) rs1 + Rv64i.sext imm).toNat % 8 =
        (laneParts bits adm.widths ⟨step.val, step.isLt.trans_le hn⟩).pos.toNat % 8 := by
      rw [← sub_mod_eight low, ← ramAddress_mod_eight _ base _ adm.lowestAddress.toBitVec, addr,
        Rv64i.add_sub_lowestAddress, hreg]
    simp only [straddlePairOf, hf, Spec.accessOf, Option.bind_eq_bind, Option.bind_some] at hit
    exact rowCrossing_of_access (hrow ▸ Rv64i.load_access_width ..)
      (hrow ▸ Constraints.Run.Epoch1.loadKind zicclsmConfiguration_lines ..) off hit
  | store op src rs1 imm =>
    have hrow := (Option.some.inj hlower).symm
    rw [hrow] at dec
    have addr := ((Rv64i.Configured.store_decoded_zicclsm zicclsmConfiguration_lines
      _ _ _ _ _ _ _ _).mp dec).1
    have hreg : Spec.sailRegister (states step.castSucc) rs1 = base.rs2Value := hreg
    have off : (Spec.sailRegister (states step.castSucc) rs1 + Rv64i.sext imm).toNat % 8 =
        (laneParts bits adm.widths ⟨step.val, step.isLt.trans_le hn⟩).pos.toNat % 8 := by
      rw [← sub_mod_eight low, ← ramAddress_mod_eight _ base _ adm.lowestAddress.toBitVec, addr,
        Rv64i.add_sub_lowestAddress, hreg]
    simp only [straddlePairOf, hf, Spec.accessOf, Option.bind_eq_bind, Option.bind_some] at hit
    exact rowCrossing_of_access (hrow ▸ Rv64i.store_access_width ..)
      (hrow ▸ Rv64i.store_access_kind ..) off hit
  | _ => simp [straddlePairOf, hf, Spec.accessOf] at hit

end ZicclsmAdmitted

open ZicclsmAdmitted (CensusMatchesHeader SailStepsReplayRows)

/-- **A mask-2 Sail run that replays the trace fits every record capacity.** This is
`zicclsm_fitsCapacity` with its crossing premise discharged: each Sail step replays the row of
its cycle (`ZicclsmAdmitted.SailStepsReplayRows`, the per-cycle fact of the extraction) and the
lowest RAM address is a multiple of 8, which admission checks
(`crates/binary-jolt-arith/src/layout.rs:471-473`). -/
theorem zicclsm_fitsCapacity_of_replay (adm : ZicclsmAdmitted) (bits : adm.layout.BitTable)
    (rows : StraddleRows) {cfg : Bytecode.Configuration} {logT : ℕ}
    (header : Spec.Epoch1.Header cfg logT) (bitzPlan : Option Spec.BitzPlan) {source : Program}
    (admits : source.Admits false) {n : ℕ} (hn : n ≤ 2 ^ adm.layout.logT)
    {states : Fin (n + 1) → SailState} (link : StraddleKeyLinkHolds adm bits rows)
    (cover : StraddleCoverageHolds adm bits rows) (tiles : CensusMatchesHeader adm header)
    (aligned : adm.lowestAddress.toNat % 8 = 0)
    (replay : SailStepsReplayRows adm bits hn source states) :
    Spec.Epoch1.FitsCapacity header bitzPlan source states :=
  zicclsm_fitsCapacity adm bits rows header bitzPlan admits hn link cover tiles
    (ZicclsmAdmitted.sailCrossingsOnTrace_of_replay aligned replay)

end BinaryJoltQed.Piop.Stages
