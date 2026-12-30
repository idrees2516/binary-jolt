import BinaryJoltQed.Piop.Stages.Zicclsm.Sail.Constraints
import BinaryJoltQed.Piop.Stages.Zicclsm.Sail.Represented

/-!
# The capacity inputs of a mask-2 proof

`ZicclsmAdmitted.fitsCapacity_of_represents` shows that the Sail run of a mask-2 proof fits every
record capacity, from facts about the bit table. This file derives those facts from the input
claims `ZicclsmPre` and the value bind's identity `Zicclsm.StraddleValueHolds`.

* **The lane relation on the crossing rows.** The replay of the rows reads the lane witness with
  the committed updates of the crossing rows (`Constraints.Run.Epoch1.laneWitness`). The
  whole-run entries give the lane relation with the record updates of the rebuilt records. A
  crossing row's committed port update is its `rowWrite` (`Crossing.writeAt_crossingPort`), so
  the two witnesses agree whenever every committed store $\Delta$ is its rebuilt increment
  (`Crossing.laneWitness_epoch1`), which the value identity gives.
* **Coverage.** With a declared family the input claims state the coverage identity. With none,
  the vanishing routed lane residual and the one-hot constraint chunks clear the crossing bit of
  every cycle (`zicclsmQuietWithoutFamilies_of_residual`).

The census premise `CensusMatchesHeader` stays open: no file proves it.

## Main statements

* `Crossing.laneWitness_epoch1`: the lane witness with committed updates is the one with the
  records rebuilt from the rows.
* `ZicclsmAdmitted.quiet_of_pre`, `ZicclsmAdmitted.crossingLanes_of_pre`: the two inputs above.
* `ZicclsmAdmitted.fitsCapacity_of_pre`: a Sail run that represents the configured extraction of
  a mask-2 proof fits every record capacity.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open BinaryJoltQed.Protocol
open BinaryJoltQed.Rv64i (Program Represents StraddleRecord Window)
open BinaryJoltQed.Piop.Reduce.Ports (StraddlePair)
open BinaryJoltQed.Piop.Straddle (Projected)
open BinaryJoltQed.Protocol.Layout (ChunkWidths)
open BinaryJoltQed.Protocol.Tables (PublicRows logKRam logKBytecode)
open BinaryJoltQed.Verifier.Transcript (F128)
open Interactive (OracleBundle)

namespace Crossing

/-- **The committed port update of a crossing row is its `rowWrite`**: a store row writes lane 0
of its $\Delta$ at its base word and lane 1 at the next word, a load row writes nothing.
`crates/binary-jolt-verifier/src/stages/reduce/ports/straddle/words.rs:49-59` (`delta_words`):
lane $\ell$ of $\Delta$ is the increment of word $A + \ell$. -/
theorem writeAt_crossingPort (row : StraddlePair × Projected) (k : ℕ) :
    (Constraints.Run.Epoch1.crossingPort row).writeAt k = rowWrite row k := by
  simp only [Constraints.Run.Epoch1.crossingPort, Piop.Ports.Epoch1.CommittedRecord.writeAt,
    Piop.Ports.Epoch1.ofCrossing, List.foldl_cons, List.foldl_nil, Piop.Ports.PortAccess.writeAt,
    rowWrite]
  cases store : row.1.kind.isStore with
  | false => simp [Ext.Direction.writes]
  | true =>
    by_cases first : k = row.2.baseWord
    · subst first
      cases h : row.2.delta <;> simp [Ext.Direction.writes, Piop.Ports.Epoch1.deltaLane, h]
    by_cases second : k = row.2.baseWord + 1
    · subst second
      cases h : row.2.delta <;> simp [Ext.Direction.writes, Piop.Ports.Epoch1.deltaLane, h]
    have outside : ¬ (row.2.baseWord ≤ k ∧ k < row.2.baseWord + 2) := by omega
    simp [first, second, outside]

/-- The committed update table of `Constraints.Run.Epoch1` is `Crossing.increment`. -/
theorem recordIncrement_epoch1 {R : Type*} [CommRing R] {T : ℕ} (widths : ChunkWidths)
    (rows : List (StraddlePair × Projected)) (k : Fin (2 ^ logKRam widths)) (i : Fin 64)
    (j : Fin T) :
    Constraints.Run.Epoch1.recordIncrement (R := R) widths rows k i j =
      increment widths rows k i j := by
  unfold Constraints.Run.Epoch1.recordIncrement increment
  simp only [← Bool.beq_eq_decide_eq, writeAt_crossingPort]

variable {T : ℕ} (boolBits : Fin T → Fin 256 → Bool) (widths : ChunkWidths)
  (pub : PublicRows (logKRam widths) (logKBytecode widths))
  {rows : List (StraddlePair × Projected)}

/-- **The lane witness with committed updates is the one with the rebuilt records**, for every
Boolean table, when every row's class straddles and every committed store $\Delta$ is the
increment of its rebuilt record: the two read the same RAM word at every cycle. -/
theorem laneWitness_epoch1 (straddling : RowsStraddle rows)
    (deltas : DeltasMatch boolBits widths pub rows) (boolBits' : Fin T → Fin 256 → Bool)
    (cfg : Bytecode.Configuration) (low : Rv64i.Word) :
    Constraints.Run.Epoch1.laneWitness rows boolBits' widths pub cfg low =
      Constraints.Run.laneWitness (records boolBits widths pub rows) boolBits' widths pub cfg
        low := by
  funext j
  simp only [Constraints.Run.Epoch1.laneWitness, Constraints.Run.laneWitness,
    Constraints.Run.Epoch1.laneBase, Constraints.Run.laneBase, Constraints.Run.Epoch1.ramRead,
    Constraints.Run.ramRead, Constraints.Run.Epoch1.ramVal, Constraints.Run.ramVal,
    recordIncrement_epoch1, increment_eq_of_deltasMatch boolBits widths pub rows straddling deltas]

end Crossing

namespace ZicclsmAdmitted

variable {adm : ZicclsmAdmitted} {O : OracleBundle} (view : TableView adm.layout O)
  (bitsOf : O.Data → adm.layout.BitTable) (d : O.Data)

/-- The vanishing lane residual of the input claims, on the routed witness of the rebuilt
records: under the value identity the reading's increments are the record updates. -/
private theorem residual_of_pre (pre : ZicclsmPre adm view bitsOf d)
    (value : Zicclsm.StraddleValueHolds adm view bitsOf d) :
    ∀ i j, Tables.laneResidual Encoding.theta
      (Constraints.Run.routedWitness adm.widths (bitsField (bitsOf d))
        (adm.straddleRecords (bitsOf d) (adm.straddleRowsOf view d)) adm.pub
        (zicclsmRoutes adm)) i j = 0 := by
  have residual := pre.1.1
  rw [adm.zicclsmLaneWitness_readingOf (bitsOf d) _
    (deltasMatch_of_valueHolds adm view bitsOf d pre value)] at residual
  exact residual

/-- The entry PC of a 0/1 table read over $\mathbb{F}_{2^{128}}$ is the entry PC of its Boolean
table: the embedding is injective on bits. -/
private theorem entryPc_boolTable {B : adm.layout.BitTable}
    (entry : EntryPc adm.widths (bitsField B) adm.pub) :
    EntryPc adm.widths (boolTable B) adm.pub := by
  have mapped : bitsField B = Tables.mapTable Tables.bitHom (boolTable B) :=
    Tables.embed_eq_mapTable B
  intro i
  apply Run.Sound.bitHom_injective (F := F128)
  rw [← Tables.pc_map, ← mapped, Tables.map_wordBit, entry]

/-- **With no declared family no cycle crosses a word**, from the input claims `pre` and the
value identity `value`: `zicclsmQuietWithoutFamilies_of_residual` with the one-hot chunks of
`zicclsmNativePre_oneHot` and the vanishing routed residual, which the first conjunct of
`ZicclsmNativePre` gives once `value` makes the reading's increments the record updates. -/
theorem quiet_of_pre (pre : ZicclsmPre adm view bitsOf d)
    (value : Zicclsm.StraddleValueHolds adm view bitsOf d) :
    ZicclsmQuietWithoutFamilies adm (bitsOf d) :=
  zicclsmQuietWithoutFamilies_of_residual (zicclsmNativePre_oneHot adm (bitsOf d) pre.1)
    (residual_of_pre view bitsOf d pre value)

/-- **The lane relation on the crossing rows**: at every cycle the lane witness with the committed
updates of the decoded crossing rows satisfies the lane rows. The whole-run entries give the lane
relation on the rebuilt records (`zicclsmPre_constraintEquations`), and the value identity makes
the two witnesses equal (`Crossing.laneWitness_epoch1`).
`crates/binary-jolt-verifier/src/claims/spartan_outer.rs::SpartanOuterSymbolic` -/
theorem crossingLanes_of_pre (pre : ZicclsmPre adm view bitsOf d)
    (value : Zicclsm.StraddleValueHolds adm view bitsOf d) (j : Fin (2 ^ adm.layout.logT)) :
    Lane.Holds (Constraints.Run.Epoch1.laneWitness (adm.crossingRows (adm.straddleRowsOf view d))
      (bitsOf d) adm.widths adm.pub zicclsmConfiguration adm.lowestAddress.toBitVec j) := by
  obtain ⟨B, embed, holds⟩ :=
    (zicclsmPre_constraintEquations view bitsOf d pre value fun _ => 0).laneRows
  cases boolBits_eq_of_embed (R := F128) (b₁ := bitsOf d) embed
  rw [Crossing.laneWitness_epoch1 (bitsOf d) adm.widths adm.pub (adm.crossingRows_straddle _)
    (deltasMatch_of_valueHolds adm view bitsOf d pre value)]
  exact holds j

/-- **A Sail run on the configured extraction of a mask-2 proof fits every record capacity**:
`fitsCapacity_of_represents` with the key link of the input claims, the coverage identity
(`straddleCoverageHolds_of_quiet` with `quiet_of_pre`), the one-hot chunks, the lane relation on
the crossing rows (`crossingLanes_of_pre`) and the entry PC of the input claims. The census
premise `tiles` (`CensusMatchesHeader`) is open: no file proves it. The valid instance `inst` is
a fact about the public instance. -/
theorem fitsCapacity_of_pre (pre : ZicclsmPre adm view bitsOf d)
    (value : Zicclsm.StraddleValueHolds adm view bitsOf d) {cfg : Bytecode.Configuration}
    {logT : ℕ} (header : Spec.Epoch1.Header cfg logT) (bitzPlan : Option Spec.BitzPlan)
    {source : Program} (admits : source.Admits false) {n : ℕ} (hn : n ≤ 2 ^ adm.layout.logT)
    {states : Fin (n + 1) → SailState} (tiles : CensusMatchesHeader adm header)
    (inst : Constraints.Run.ValidInstance zicclsmConfiguration adm.layout.logT adm.widths
      adm.pub adm.lowestAddress.toBitVec source)
    {image : ℕ → Option (BitVec 8)} {w : Window (2 ^ logKRam adm.widths)}
    {records : List StraddleRecord}
    (rep : ∀ m : Fin (n + 1), Represents source image w
      (Constraints.Run.extract zicclsmConfiguration adm.widths (bitsField (bitsOf d)) records
        adm.pub (Fin.castLE (Nat.succ_le_succ hn) m)) (states m)) :
    Spec.Epoch1.FitsCapacity header bitzPlan source states :=
  adm.fitsCapacity_of_represents (bitsOf d) (adm.straddleRowsOf view d) header bitzPlan admits hn
    pre.2.1.2.1 (straddleCoverageHolds_of_quiet pre.2.1 (quiet_of_pre view bitsOf d pre value))
    tiles inst (zicclsmNativePre_oneHot adm (bitsOf d) pre.1)
    (crossingLanes_of_pre view bitsOf d pre value) (entryPc_boolTable pre.1.2.1) rep

end ZicclsmAdmitted

end BinaryJoltQed.Piop.Stages
