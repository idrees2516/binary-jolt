import BinaryJoltQed.Piop.Stages.Zicclsm.FieldTables
import BinaryJoltQed.Piop.Stages.Zicclsm.RowsHonest
import BinaryJoltQed.Piop.Stages.Zicclsm.Sail.Entries
import BinaryJoltQed.Piop.Straddle.Proofs.StoreResidual
import BinaryJoltQed.Protocol.Routes.Correct.Sources

/-!
# The committed increments from the value identity

A mask-2 proof commits each store crossing record's increment $\Delta$ and no old word. The
extractor rebuilds each record from the scan of committed increments (`Crossing.reconstruct`), and
the whole-run entries need every committed $\Delta$ to be the increment of its rebuilt record
(`Crossing.DeltasMatch`). This file derives that from the value bind's input identity
`Zicclsm.StraddleValueHolds` and the input claims `ZicclsmPre`.

The value identity of a live store rank of class $h$ says, bit by bit, that the committed cell plus
the masked part of $D_h$ on the rank's old words and source vanishes in $\mathbb{F}_{2^{128}}$.
The old words that the identity reads are the RAM history of the input claims before the rank's
cycle, whose increments are the committed updates of the crossing rows
(`ZicclsmAdmitted.readingOf_increment`). That history is the image in $\mathbb{F}_{2^{128}}$ of
the $\mathbb{F}_2$ history whose words are the rebuilt record's old words
(`Crossing.reconstruct_agrees_history`), and the source is the bits of the cycle's `RdPreValue`,
the rebuilt record's source. So the equation is the store equation of the rebuilt record
(`Straddle.residual_store_iff_of_agree`): every committed cell is the bit of the record's
increment, hence a bit, and the decoded $\Delta$, which reads a cell as set exactly when it holds
one, is the record's increment.

## Main statements

* `ZicclsmAdmitted.zicclsmRamVal_readingOf`: the history of the input claims is the image of the
  committed $\mathbb{F}_2$ history.
* `ZicclsmAdmitted.straddleRowsOf_delta_getLsbD`: a decoded increment bit is whether its cell is
  one.
* `deltasMatch_of_valueHolds`: the value identity gives `Crossing.DeltasMatch`.
* `zicclsmPre_runEntries_of_valueHolds`: `ZicclsmPre` and the value identity give the whole-run
  entries `ZicclsmRunEntries`.

## References

* `crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs::ValuePoint::register`
  (lines 179-196): the value identity sums to zero.
* `crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs:236-241`: the old words are gathered
  from `SourceId::RamPre`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open BinaryJoltQed.Protocol
open BinaryJoltQed.Rv64i (StraddleRecord)
open BinaryJoltQed.Piop.Reduce.Ports (StraddlePair)
open BinaryJoltQed.Piop.Straddle (Family boolF wordBits pairBits deltaWord deltaPair)
open BinaryJoltQed.Protocol.Tables (bitHom mapTable)
open BinaryJoltQed.Verifier.Transcript (F128)
open Interactive (OracleBundle)

/-! ## Field bits -/

/-- In $\mathbb{F}_{2^{128}}$ the 0/1 embedding of the tables is `boolF`. -/
private theorem ofBool_eq_boolF (b : Bool) : (Tables.ofBool b : F128) = boolF b := by
  cases b <;> rfl

/-- A 0/1 field element is one exactly on `true`. -/
private theorem decide_boolF_eq_one (b : Bool) : decide ((boolF b : F128) = 1) = b := by
  cases b <;> simp [boolF]

/-- Bit `z < 64` of `wordOf f` in $\mathbb{F}_{2^{128}}$ is the image of `f z`. -/
private theorem boolF_getLsbD_wordOf (f : Fin 64 → ZMod 2) {z : ℕ} (hz : z < 64) :
    (boolF ((wordOf f).getLsbD z) : F128) = bitHom (f ⟨z, hz⟩) := by
  rw [← Routes.ofBool_getLsbD_wordOf' f z hz, Tables.map_ofBool, ofBool_eq_boolF]

/-- A table cell is set exactly when its committed value is one: `cellSet` and `cellValue` read
the same committed cell, and a cell outside the table is neither set nor nonzero. -/
theorem SizedTable.cellSet_eq_decide {logT : ℕ} {O : OracleBundle} (view : SizedTable logT O)
    (d : O.Data) (cell : Option (ℕ × ℕ)) :
    view.cellSet d cell = decide (view.cellValue d cell = 1) := by
  rcases cell with _ | ⟨column, row⟩
  · simp [SizedTable.cellSet, SizedTable.cellValue, SizedTable.cellIndex]
  · simp only [SizedTable.cellSet, SizedTable.cellValue, SizedTable.cellIndex]
    split_ifs
    · rfl
    · simp

/-! ## The committed history over two fields -/

namespace Crossing

variable {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {T : ℕ}
  (widths : Layout.ChunkWidths)
  (pub : Tables.PublicRows (Tables.logKRam widths) (Tables.logKBytecode widths))
  (rows : List (StraddlePair × Straddle.Projected))

/-- The committed update table is the image of its table over any other ring. -/
theorem increment_map (k : Fin (2 ^ Tables.logKRam widths)) (i : Fin 64) (j : Fin T) :
    increment (R := S) widths rows k i j = φ (increment (R := R) widths rows k i j) := by
  simp only [increment, map_list_sum, List.map_map, Function.comp_def, Tables.map_ofBool]

/-- **The committed history commutes with a ring hom**: the history of the image table is the
image of the history. -/
theorem ramVal_map (bits : Fin T → Fin 256 → R) (k : Fin (2 ^ Tables.logKRam widths))
    (i : Fin 64) (j : Fin T) :
    ramVal widths pub rows (mapTable φ bits) k i j = φ (ramVal widths pub rows bits k i j) := by
  simp only [ramVal, Tables.ramVal_map, map_add, map_sum, map_mul, Tables.map_indicator,
    increment_map (R := R) φ]

end Crossing

/-! ## What the value identity reads -/

namespace ZicclsmAdmitted

variable (adm : ZicclsmAdmitted)

/-- **A crossing row is a live rank of a declared family**: it is the row of a rank `g` that the
census assigns to class `h`, with that class. -/
theorem familyLive_mem {rows : StraddleRows} {family : Family}
    {row : StraddlePair × Straddle.Projected} (mem : row ∈ adm.familyLive rows family) :
    ∃ m, adm.occupancy.records family = some m ∧ ∃ g h x,
      (adm.census family).unrank g = some (h, x) ∧ row = (family.pair h, rows family g) := by
  unfold familyLive at mem
  split at mem
  · rename_i declared
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp declared
    obtain ⟨g, -, atRank⟩ := List.mem_filterMap.mp mem
    obtain ⟨⟨h, x⟩, hu, rfl⟩ := Option.map_eq_some_iff.mp atRank
    exact ⟨m, hm, g, h, x, hu, rfl⟩
  · simp at mem

/-- **The RAM history of the input claims is the committed history**: with the reading of decoded
rows, $\mathrm{RamVal}$ in $\mathbb{F}_{2^{128}}$ is the image of the $\mathbb{F}_2$ history
`Crossing.ramVal` of the crossing rows, whose words the rebuilt records read.
`crates/binary-jolt-verifier/src/claims/val_evaluation.rs:300-310` -/
theorem zicclsmRamVal_readingOf (bits : adm.layout.BitTable) (rows : StraddleRows)
    (k : Fin (2 ^ adm.layout.logKRam)) (i : Fin 64) (j : Fin (2 ^ adm.layout.logT)) :
    zicclsmRamVal adm bits (adm.readingOf rows) k i j =
      bitHom (Crossing.ramVal adm.widths adm.pub (adm.crossingRows rows) (boolTable bits) k i
        j) := by
  rw [← Crossing.ramVal_map, ← Tables.embed_eq_mapTable]
  unfold zicclsmRamVal Crossing.ramVal
  simp only [adm.readingOf_increment]
  rfl

variable {O : OracleBundle} (view : TableView adm.layout O)
  (bitsOf : O.Data → adm.layout.BitTable) (d : O.Data)

/-- **The store source that the value identity reads is the cycle's `RdPreValue`**, bit by bit,
at a cycle of the trace.
`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs::trace_source` (lines 143-149) -/
theorem straddleSource_store {c : ℕ} (hc : c < 2 ^ adm.layout.logT) :
    Zicclsm.straddleSource adm bitsOf d .store c =
      wordBits (laneBase (bitsOf d) adm.widths adm.pub ⟨c, hc⟩).rdPreValue := by
  funext z
  unfold Zicclsm.straddleSource
  by_cases hz : z < 64
  · rw [dite_eq_left ⟨hc, hz⟩, ite_eq_right (by decide), add_zero]
    change _ = boolF ((wordOf fun i =>
      Tables.rdPre adm.widths (boolTable (bitsOf d)) adm.pub i ⟨c, hc⟩).getLsbD z)
    rw [boolF_getLsbD_wordOf _ hz, ← Tables.rdPre_map, ← Tables.embed_eq_mapTable]
    rfl
  · rw [dite_eq_right (fun h => hz h.2)]
    change (0 : F128) = boolF (BitVec.getLsbD _ z)
    rw [BitVec.getLsbD_of_ge _ z (by omega)]
    rfl

/-- **The old words that the value identity reads are the committed history's words** before the
rank's cycle, at a word of the RAM and a bit below 64. -/
theorem straddleOldWords_eq {family : Family} {g lane z : ℕ}
    (hk : (adm.straddleRowsOf view d family g).baseWord + lane < 2 ^ adm.layout.logKRam)
    (hz : z < 64) (hc : (adm.straddleRowsOf view d family g).cycle < 2 ^ adm.layout.logT) :
    Zicclsm.straddleOldWords adm view bitsOf d family g lane z =
      boolF ((wordOf fun i => Crossing.ramVal adm.widths adm.pub
        (adm.crossingRows (adm.straddleRowsOf view d)) (boolTable (bitsOf d)) ⟨_, hk⟩ i
          ⟨_, hc⟩).getLsbD z) := by
  unfold Zicclsm.straddleOldWords
  rw [dite_eq_left ⟨hk, hz, hc⟩, zicclsmRamVal_readingOf, boolF_getLsbD_wordOf _ hz]

/-- **A decoded increment bit is whether its committed cell is one**: bit `i` of the decoded
$\Delta$ of store rank `g` reads cell `i` of segment 0, the cell `Zicclsm.straddleCommitted`
reads.
`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs::delta_claim` (lines 258-279) -/
theorem straddleRowsOf_delta_getLsbD (g : ℕ) {i : ℕ} (hi : i < 128) :
    ((adm.straddleRowsOf view d .store g).delta.getD 0).getLsbD i =
      decide (Zicclsm.straddleCommitted adm view d .store g i = 1) := by
  let bit := straddleRecordBit adm.placement adm.ranks adm.layout.logKRam view d .store g
  have decoded := straddleDelta_eq (bit := bit)
    (delta := BitVec.ofFnLE fun i : Fin 128 => bit .delta 7 i.val)
    (fun i hi => by rw [BitVec.getLsbD_ofFnLE, dite_eq_left hi])
  have idx : (segmentOrder Family.store (straddleDigitWidths adm.layout.logT)
      (straddleDigitWidths adm.layout.logKRam)).idxOf StraddleSegment.delta = 0 := by
    simp [segmentOrder]
  change ((if Family.store = .store then some (straddleDelta bit) else none :
    Option (BitVec 128)).getD 0).getLsbD i = _
  rw [ite_eq_left rfl, Option.getD_some, decoded, BitVec.getLsbD_ofFnLE, dite_eq_left hi]
  change view.cellSet d _ = decide (view.cellValue d _ = 1)
  rw [SizedTable.cellSet_eq_decide, idx]

end ZicclsmAdmitted

/-! ## The committed increments -/

section Deltas

variable (adm : ZicclsmAdmitted) {O : OracleBundle} (view : TableView adm.layout O)
  (bitsOf : O.Data → adm.layout.BitTable) (d : O.Data)

/-- Every class of the store family is a store. -/
private theorem store_pair_isStore (h : Fin Family.store.flagCount) :
    (Family.store.pair h).kind.isStore = true := by
  revert h
  decide

/-- No class of the load family is a store. -/
private theorem load_pair_isStore (h : Fin Family.load.flagCount) :
    (Family.load.pair h).kind.isStore = false := by
  revert h
  decide

/-- **The committed increment of a live store rank is its rebuilt record's increment**, under the
value identity: the residual of the rank is the store equation of the rebuilt record, whose old
words and source are what the identity reads. -/
theorem storeRow_delta_eq (pre : ZicclsmPre adm view bitsOf d)
    (value : Zicclsm.StraddleValueHolds adm view bitsOf d) {m g x : ℕ}
    {h : Fin Family.store.flagCount} (hm : adm.occupancy.records .store = some m)
    (hu : (adm.census .store).unrank g = some (h, x)) {record : StraddleRecord}
    (hrec : Crossing.reconstruct (bitsOf d) adm.widths adm.pub
      (adm.crossingRows (adm.straddleRowsOf view d))
      (Family.store.pair h, adm.straddleRowsOf view d .store g) = some record) :
    (adm.straddleRowsOf view d .store g).delta.getD 0 = deltaPair record := by
  have hg : g < (adm.census .store).live :=
    ((adm.census .store).unrank_isSome_iff g).mp (by rw [hu]; rfl)
  obtain ⟨hc, hbase, -⟩ := pre.2.1.1 .store m hm g hg
  obtain ⟨fcycle, fpair, fbase⟩ := Crossing.reconstruct_fields _ _ _ _ hrec
  obtain ⟨low, high, source⟩ := Crossing.reconstruct_agrees_history (bitsOf d) adm.widths
    adm.pub _ (zicclsmNativePre_oneHot adm (bitsOf d) pre.1) _ record hrec ⟨_, hc⟩ fcycle
  have isStore : record.kind.isStore = true :=
    (congrArg (fun p : StraddlePair => p.kind.isStore) fpair).trans (store_pair_isStore h)
  have valid : ((adm.table .store (adm.straddleRowsOf view d .store)).valueShape 0).Valid := by
    have := adm.ranks_le .store m hm
    change _ ≤ _ ∧ _ ≤ 2 ^ (adm.occupancy.records Family.store).getD 0
    rw [hm]
    exact this
  have hold : ∀ lane < 2, ∀ z < 64, Zicclsm.straddleOldWords adm view bitsOf d .store g lane z =
      pairBits record.oldPair lane z := by
    intro lane hl z hz
    have hk : (adm.straddleRowsOf view d .store g).baseWord + lane < 2 ^ adm.layout.logKRam := by
      omega
    rw [adm.straddleOldWords_eq view bitsOf d hk hz hc]
    obtain rfl | rfl : lane = 0 ∨ lane = 1 := by omega
    · rw [low ⟨_, hk⟩ (by rw [fbase]; rfl)]
      simp only [pairBits, StraddleRecord.oldPair, BitVec.getLsbD_append, Nat.mul_zero,
        Nat.zero_add, ite_eq_left hz]
    · rw [high ⟨_, hk⟩ (by rw [fbase])]
      simp only [pairBits, StraddleRecord.oldPair, BitVec.getLsbD_append, Nat.mul_one,
        ite_eq_right (show ¬64 + z < 64 by omega), Nat.add_sub_cancel_left]
  have cells := (Straddle.residual_store_iff_of_agree _ valid
    (Zicclsm.straddleWitness adm view bitsOf d .store) hu record.source record.oldPair
    (by rw [source isStore]; exact adm.straddleSource_store bitsOf d hc) hold).mp
    fun i hi => value .store m hm g (hg.trans_le (valid.1.trans valid.2)) i
      (lt_of_lt_of_eq hi rfl)
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hl : i / 64 < 2 := by omega
  have bit := cells (i / 64) hl (i % 64) (Nat.mod_lt _ (by norm_num))
  rw [Nat.div_add_mod] at bit
  change Zicclsm.straddleCommitted adm view d .store g i = _ at bit
  have inc := Straddle.deltaWord_eq_increment record isStore ⟨i / 64, hl⟩
  change deltaWord record.pair record.oldPair record.source (i / 64) =
    record.increment ⟨i / 64, hl⟩ at inc
  have samePair : record.pair = Family.store.pair h := fpair
  rw [adm.straddleRowsOf_delta_getLsbD view d g hi, bit, decide_boolF_eq_one, ← samePair, inc,
    deltaPair, BitVec.getLsbD_append]
  by_cases lo : i < 64
  · rw [ite_eq_left lo,
      show (⟨i / 64, hl⟩ : Fin 2) = 0 from Fin.ext (show i / 64 = 0 by omega),
      Nat.mod_eq_of_lt lo]
  · rw [ite_eq_right lo,
      show (⟨i / 64, hl⟩ : Fin 2) = 1 from Fin.ext (show i / 64 = 1 by omega),
      show i % 64 = i - 64 by omega]

/-- **The value identity makes every committed increment the rebuilt one**: under the input
claims, when the value bind's identity holds for every declared family, every store crossing row's
decoded $\Delta$ is the increment of both lanes of its rebuilt record. A load row is not
constrained.
`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs::ValuePoint::register`
(lines 179-196) -/
theorem deltasMatch_of_valueHolds (pre : ZicclsmPre adm view bitsOf d)
    (value : Zicclsm.StraddleValueHolds adm view bitsOf d) :
    Crossing.DeltasMatch (bitsOf d) adm.widths adm.pub
      (adm.crossingRows (adm.straddleRowsOf view d)) := by
  intro row mem store record hrec
  obtain ⟨family, live⟩ :
      ∃ family, row ∈ adm.familyLive (adm.straddleRowsOf view d) family :=
    (List.mem_append.mp mem).elim (fun h => ⟨.load, h⟩) (fun h => ⟨.store, h⟩)
  obtain ⟨m, hm, g, h, x, hu, rfl⟩ := adm.familyLive_mem live
  cases family with
  | load => exact absurd store (by rw [load_pair_isStore h]; decide)
  | store => exact storeRow_delta_eq adm view bitsOf d pre value hm hu hrec

/-- **The Zicclsm input claims and the value identity give four whole-run entries** on the
rebuilt records: the value identity supplies `Crossing.DeltasMatch`
(`deltasMatch_of_valueHolds`), which `zicclsmPre_runEntries` takes.
`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs::ValuePoint::register`
(lines 179-196) -/
theorem zicclsmPre_runEntries_of_valueHolds (pre : ZicclsmPre adm view bitsOf d)
    (value : Zicclsm.StraddleValueHolds adm view bitsOf d) :
    ZicclsmRunEntries adm view bitsOf d :=
  zicclsmPre_runEntries adm view bitsOf d pre
    (deltasMatch_of_valueHolds adm view bitsOf d pre value)

end Deltas

end BinaryJoltQed.Piop.Stages
