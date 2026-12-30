import BinaryJoltQed.Piop.Stages.Zicclsm.Sail.Counts
import BinaryJoltQed.Piop.Straddle.Proofs.LoadResidual

/-!
# The straddle obligations of the rebuilt records

The whole-run entries `Constraints.Run.ConstraintEquations` ask that the straddle records hold
(`Constraints.Run.StraddleRecordsHold`): every record names a trace cycle, and at every cycle the
records naming it have odd count exactly when the access crosses a word and each agrees with the
cycle (`Rv64i.StraddleObligations`). This file proves that entry for the rebuilt records of a
mask-2 proof (`ZicclsmAdmitted.straddleRecords`) from the input claims `ZicclsmPre` and the value
bind's identity `Zicclsm.StraddleValueHolds`.

* **Parity.** The coverage identity makes the count odd exactly at crossings
  (`ZicclsmAdmitted.straddleRecords_parity`). The input claims state coverage only when some
  family is declared. With no declared family there is no record, and the parity asks that no
  cycle crosses a word: `ZicclsmQuietWithoutFamilies`, which the vanishing routed lane residual
  and one-hot constraint chunks give (`zicclsmQuietWithoutFamilies_of_residual`, in
  `Sail/Constraints.lean`).
* **Agreement.** The key link fixes a record's kind, base word and offset to the cycle's. The
  decoded tables put both words inside RAM. The rebuilt old words are the committed history before
  the cycle (`Crossing.reconstruct_agrees_history`), which under `Crossing.DeltasMatch` is the
  record-aware history that `Constraints.Run.tableState` reads. A store's source is the cycle's
  `RdPreValue` by construction. A load's result is `RdPreValue ⊕ Inc` by the value identity of
  the load family (`loadRow_result`), the load form of `storeRow_delta_eq`.

## Main definitions

* `ZicclsmQuietWithoutFamilies`: with no declared family, no cycle crosses a word.

## Main statements

* `ZicclsmAdmitted.straddleSource_load`: the load source that the value identity reads is
  `RdPreValue ⊕ Inc`.
* `loadRow_result`: the value identity makes a rebuilt load record's result the cycle's.
* `zicclsmPre_straddleRecordsHold`: the rebuilt records satisfy `StraddleRecordsHold`.

## References

* `crates/binary-jolt-verifier/src/stages/router/cycles/straddle.rs::StraddleValues::pairs`: the
  key link of each record's code and address to its cycle. The record values are bound
  separately, by the value bind (`Zicclsm.StraddleValueHolds`).
* `crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs::trace_source` (lines 143-149): the
  load source is `RdPre + Inc`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open BinaryJoltQed.Protocol
open BinaryJoltQed.Rv64i (StraddleRecord)
open BinaryJoltQed.Piop.Reduce.Ports (StraddlePair)
open BinaryJoltQed.Piop.Straddle (Family boolF wordBits pairBits resultWord)
open BinaryJoltQed.Verifier.Transcript (F128)
open Interactive (OracleBundle)

/-- In $\mathbb{F}_{2^{128}}$ the 0/1 embedding of a bit is `boolF`, and two embedded bits add to
their exclusive or. -/
private theorem ofBool_add_boolF (a b : Bool) :
    boolF a + (Tables.ofBool b : F128) = boolF (a ^^ b) := by
  cases a <;> cases b <;>
    simp [boolF, Tables.ofBool, CharTwo.add_self_eq_zero]

/-- Every class of the store family is a store. -/
private theorem store_pair_isStore (h : Fin Family.store.flagCount) :
    (Family.store.pair h).kind.isStore = true := by
  revert h
  decide

namespace ZicclsmAdmitted

variable (adm : ZicclsmAdmitted) {O : OracleBundle} (view : TableView adm.layout O)
  (bitsOf : O.Data → adm.layout.BitTable) (d : O.Data)

/-- **The load source that the value identity reads is `RdPreValue ⊕ Inc`**, bit by bit, at a
cycle of the trace: the value the load writes to its destination.
`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs::trace_source` (lines 143-149) -/
theorem straddleSource_load {c : ℕ} (hc : c < 2 ^ adm.layout.logT) :
    Zicclsm.straddleSource adm bitsOf d .load c =
      wordBits ((laneBase (bitsOf d) adm.widths adm.pub ⟨c, hc⟩).rdPreValue ^^^
        (laneParts (bitsOf d) adm.widths ⟨c, hc⟩).inc) := by
  funext z
  have store := congrFun (adm.straddleSource_store bitsOf d hc) z
  unfold Zicclsm.straddleSource at store ⊢
  by_cases hz : z < 64
  · rw [dite_eq_left ⟨hc, hz⟩, ite_eq_right (by decide), add_zero] at store
    rw [dite_eq_left ⟨hc, hz⟩, ite_eq_left rfl, store]
    have inc : Tables.incTable (bitsField (bitsOf d)) ⟨z, hz⟩ ⟨c, hc⟩ =
        Tables.ofBool ((laneParts (bitsOf d) adm.widths ⟨c, hc⟩).inc.getLsbD z) := by
      rw [laneParts, Routes.getLsbD_boolWord' _ z hz]
      exact Tables.column_ofBool (bitsOf d) ⟨c, hc⟩ _
    rw [inc, wordBits, ofBool_add_boolF, wordBits, BitVec.getLsbD_xor]
  · rw [dite_eq_right (fun h => hz h.2)]
    change (0 : F128) = boolF (BitVec.getLsbD _ z)
    rw [BitVec.getLsbD_of_ge _ z (by omega)]
    rfl

end ZicclsmAdmitted

section Load

variable (adm : ZicclsmAdmitted) {O : OracleBundle} (view : TableView adm.layout O)
  (bitsOf : O.Data → adm.layout.BitTable) (d : O.Data)

/-- **A rebuilt load record's result is the cycle's `RdPreValue ⊕ Inc`**, under the value
identity: the residual of the rank is the load equation of the rebuilt record, whose old words
are what the identity reads, and its trace word is the value the cycle writes.
`crates/binary-jolt-verifier/src/stages/reduce/ports/straddle/words.rs::result_word` -/
theorem loadRow_result (pre : ZicclsmPre adm view bitsOf d)
    (value : Zicclsm.StraddleValueHolds adm view bitsOf d) {m g x : ℕ}
    {h : Fin Family.load.flagCount} (hm : adm.occupancy.records .load = some m)
    (hu : (adm.census .load).unrank g = some (h, x)) {record : StraddleRecord}
    (hrec : Crossing.reconstruct (bitsOf d) adm.widths adm.pub
      (adm.crossingRows (adm.straddleRowsOf view d))
      (Family.load.pair h, adm.straddleRowsOf view d .load g) = some record)
    (hc : (adm.straddleRowsOf view d .load g).cycle < 2 ^ adm.layout.logT) :
    record.loadResult =
      (laneBase (bitsOf d) adm.widths adm.pub ⟨_, hc⟩).rdPreValue ^^^
        (laneParts (bitsOf d) adm.widths ⟨_, hc⟩).inc := by
  have hg : g < (adm.census .load).live :=
    ((adm.census .load).unrank_isSome_iff g).mp (by rw [hu]; rfl)
  obtain ⟨-, hbase, -⟩ := pre.2.1.1 .load m hm g hg
  obtain ⟨fcycle, fpair, fbase⟩ := Crossing.reconstruct_fields _ _ _ _ hrec
  obtain ⟨low, high, -⟩ := Crossing.reconstruct_agrees_history (bitsOf d) adm.widths
    adm.pub _ (zicclsmNativePre_oneHot adm (bitsOf d) pre.1) _ record hrec ⟨_, hc⟩ fcycle
  have bound : g < 2 ^ (adm.table .load (adm.straddleRowsOf view d .load)).logRecords := by
    have ranks := adm.ranks_le .load m hm
    change g < 2 ^ (adm.occupancy.records Family.load).getD 0
    rw [hm]
    exact hg.trans_le (ranks.1.trans ranks.2)
  have hold : ∀ lane < 2, ∀ z < 64, Zicclsm.straddleOldWords adm view bitsOf d .load g lane z =
      pairBits record.oldPair lane z := by
    intro lane hl z hz
    have hk : (adm.straddleRowsOf view d .load g).baseWord + lane < 2 ^ adm.layout.logKRam := by
      omega
    rw [adm.straddleOldWords_eq view bitsOf d hk hz hc]
    obtain rfl | rfl : lane = 0 ∨ lane = 1 := by omega
    · rw [low ⟨_, hk⟩ (by rw [fbase]; rfl)]
      simp only [pairBits, StraddleRecord.oldPair, BitVec.getLsbD_append, Nat.mul_zero,
        Nat.zero_add, ite_eq_left hz]
    · rw [high ⟨_, hk⟩ (by rw [fbase])]
      simp only [pairBits, StraddleRecord.oldPair, BitVec.getLsbD_append, Nat.mul_one,
        ite_eq_right (show ¬64 + z < 64 by omega), Nat.add_sub_cancel_left]
  have result := (Straddle.residual_load_iff_of_agree _
    (Zicclsm.straddleWitness adm view bitsOf d .load) hu _ record.oldPair
    (adm.straddleSource_load bitsOf d hc) hold).mp
    fun i hi => value .load m hm g bound i (lt_of_lt_of_eq hi rfl)
  rw [← Straddle.resultWord_eq_loadResult, result]
  exact congrArg (fun pair => resultWord pair record.oldPair) fpair

end Load

/-! ## The straddle records entry -/

variable (adm : ZicclsmAdmitted)

/-- **With no declared family no cycle crosses a word**: when the proof declares neither
straddle family, the configured crossing bit of every cycle is clear. The input claims state the
coverage identity only when some family is declared (`ZicclsmStraddlePre`). With no family the
Variant router still adds the crossing bit, with zero record counts, to control bit 3 of the lane
residual, which then forces the bit to zero. `zicclsmQuietWithoutFamilies_of_residual` (in
`Sail/Constraints.lean`) proves this from two premises: the vanishing routed lane residual on the
rebuilt records, and one-hot constraint chunks, which make the fetched row a stored row and give
the control identity of bit 3. `ZicclsmAdmitted.quiet_of_pre` (in `Sail/Capacity.lean`) takes the
chunks from `zicclsmNativePre_oneHot` and the residual from the first conjunct of
`ZicclsmNativePre` with the value bind's identity.
`crates/binary-jolt-verifier/src/public/routes/builder.rs::Builder::collect` -/
def ZicclsmQuietWithoutFamilies (bits : adm.layout.BitTable) : Prop :=
  adm.occupancy.any = false → ∀ j : Fin (2 ^ adm.layout.logT),
    Constraints.Run.crossingBit zicclsmConfiguration bits adm.widths adm.pub j = false

variable {adm}

/-- **The coverage identity holds whether or not a family is declared**: from the input claims
when one is, and from `ZicclsmQuietWithoutFamilies` when none is, where no record table enters. -/
theorem straddleCoverageHolds_of_quiet {bits : adm.layout.BitTable} {rows : StraddleRows}
    (pre : ZicclsmStraddlePre adm bits rows) (quiet : ZicclsmQuietWithoutFamilies adm bits) :
    StraddleCoverageHolds adm bits rows := by
  cases hany : adm.occupancy.any
  · obtain ⟨hl, hs⟩ := adm.records_eq_none_of_any_eq_false hany
    have tables : adm.recordTables rows = [] := by
      simp [ZicclsmAdmitted.recordTables, ZicclsmOccupancy.occupied, ZicclsmOccupancy.records,
        hl, hs]
    intro j hj
    simp [tables, hj, quiet hany ⟨j, hj⟩, boolF]
  · exact pre.2.2 hany

variable {O : OracleBundle} (view : TableView adm.layout O)
  (bitsOf : O.Data → adm.layout.BitTable) (d : O.Data)

/-- **Every rebuilt record agrees with the cycle it names**: under the input claims and the value
identity, a rebuilt record naming cycle `j` has the kind, base word and offset of the cycle's
access, both its words inside RAM, its old words equal to the record-aware RAM before `j`, a
store's source equal to the cycle's `RdPreValue` and a load's result equal to the value the cycle
writes.
`crates/binary-jolt-verifier/src/stages/router/cycles/straddle.rs::StraddleValues::pairs` -/
theorem straddleRecords_agree (pre : ZicclsmPre adm view bitsOf d)
    (value : Zicclsm.StraddleValueHolds adm view bitsOf d) (j : Fin (2 ^ adm.layout.logT))
    (record : StraddleRecord)
    (mem : record ∈ StraddleRecord.recordsAt
      (adm.straddleRecords (bitsOf d) (adm.straddleRowsOf view d)) j.val) :
    record.Agrees zicclsmConfiguration
      (Constraints.Run.tableState (adm.straddleRecords (bitsOf d) (adm.straddleRowsOf view d))
        (bitsOf d) adm.widths adm.pub j)
      (Constraints.Run.laneRow zicclsmConfiguration (bitsOf d) adm.widths adm.pub j)
      (Constraints.Run.laneBase (adm.straddleRecords (bitsOf d) (adm.straddleRowsOf view d))
        (bitsOf d) adm.widths adm.pub j)
      (laneParts (bitsOf d) adm.widths j) := by
  obtain ⟨inRecords, atCycle⟩ := List.mem_filter.mp mem
  obtain ⟨row, hrow, hrec⟩ := List.mem_filterMap.mp inRecords
  obtain ⟨family, live⟩ :
      ∃ family, row ∈ adm.familyLive (adm.straddleRowsOf view d) family :=
    (List.mem_append.mp hrow).elim (fun h => ⟨.load, h⟩) (fun h => ⟨.store, h⟩)
  obtain ⟨m, hm, g, h, x, hu, rfl⟩ := adm.familyLive_mem live
  have hg : g < (adm.census family).live :=
    ((adm.census family).unrank_isSome_iff g).mp (by rw [hu]; rfl)
  obtain ⟨hc, hbase, -⟩ := pre.2.1.1 family m hm g hg
  obtain ⟨fcycle, fpair, fbase⟩ := Crossing.reconstruct_fields _ _ _ _ hrec
  obtain rfl : j = ⟨_, hc⟩ := Fin.ext ((beq_iff_eq.mp atCycle).symm.trans fcycle)
  have pairAt : Zicclsm.tablePair (adm.table family (adm.straddleRowsOf view d family)) g =
      some (family.pair h) := by
    change ((adm.census family).unrank g).map (fun p => family.pair p.1) = _
    rw [hu]
    rfl
  obtain ⟨kind, ramIndex, offset⟩ := pre.2.1.2.1 family m hm g _ pairAt hc
  obtain ⟨low, high, source⟩ := Crossing.reconstruct_agrees_history (bitsOf d) adm.widths
    adm.pub _ (zicclsmNativePre_oneHot adm (bitsOf d) pre.1) _ record hrec ⟨_, hc⟩ fcycle
  have history := Crossing.ramVal_eq_of_deltasMatch (bitsOf d) adm.widths adm.pub _
    (adm.crossingRows_straddle _) (deltasMatch_of_valueHolds adm view bitsOf d pre value)
    (boolTable (bitsOf d))
  rw [history] at low high
  have recKind : record.kind = (family.pair h).kind := congrArg StraddlePair.kind fpair
  refine
    { kind := by rw [recKind]; exact kind
      baseWord := fbase.trans ramIndex.symm
      offset := (congrArg StraddlePair.offset fpair).trans offset.symm
      inside := by rw [fbase]; exact hbase
      oldLow := (low _ rfl).symm
      oldHigh := (high _ rfl).symm
      source := source
      result := fun load => ?_ }
  cases family with
  | load => exact loadRow_result adm view bitsOf d pre value hm hu hrec hc
  | store =>
    rw [recKind, store_pair_isStore] at load
    exact absurd load (by decide)

/-- **The rebuilt records satisfy the straddle records entry** of the whole-run equations, on the
0/1 embedding of the bit table: every record names a trace cycle, and at every cycle the records
naming it are odd in number exactly when the cycle crosses a word, and each agrees with the
cycle. The premises are the input claims, the value bind's identity, and
`ZicclsmQuietWithoutFamilies` for a proof with no declared family.
`crates/binary-jolt-verifier/src/public/routes/builder.rs::Builder::collect`,
`crates/binary-jolt-verifier/src/stages/router/cycles/straddle.rs::StraddleValues::pairs` -/
theorem zicclsmPre_straddleRecordsHold (pre : ZicclsmPre adm view bitsOf d)
    (value : Zicclsm.StraddleValueHolds adm view bitsOf d)
    (quiet : ZicclsmQuietWithoutFamilies adm (bitsOf d)) :
    Constraints.Run.StraddleRecordsHold zicclsmConfiguration adm.widths (bitsField (bitsOf d))
      (adm.straddleRecords (bitsOf d) (adm.straddleRowsOf view d)) adm.pub := by
  refine ⟨adm.straddleRecords_cycle_lt (bitsOf d) _ pre.2.1.1, bitsOf d, fun _ _ => rfl,
    fun j => ⟨?_, straddleRecords_agree view bitsOf d pre value j⟩⟩
  exact adm.straddleRecords_parity (bitsOf d) _
    (straddleCoverageHolds_of_quiet pre.2.1 quiet) j

end BinaryJoltQed.Piop.Stages
