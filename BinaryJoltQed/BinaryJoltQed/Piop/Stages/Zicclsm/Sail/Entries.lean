import BinaryJoltQed.Piop.Stages.Zicclsm.Admitted
import BinaryJoltQed.Piop.Stages.Zicclsm.Sail.Reconstruct
import BinaryJoltQed.Piop.Straddle.Proofs.Family
import BinaryJoltQed.Protocol.Constraints.Lemmas

/-!
# The Zicclsm input claims on the reconstructed straddle records

A mask-2 proof commits each live crossing record as its projection, and the input claims
`ZicclsmPre` read the RAM history with the increments of the decoded store rows
(`ZicclsmAdmitted.readingOf`). The whole-run entries `Constraints.Run.ConstraintEquations`, which
the Sail lift `Machine.Run.ConfiguredSailExtractSound` consumes through
`Constraints.Run.SoundPremises`, read the same history with the record updates of semantic
records (`Constraints.Run.recordIncrement`). This file connects the two.

The crossing rows of a decoded instance are the live rows of the declared load family followed by
those of the declared store family (`ZicclsmAdmitted.crossingRows`). An undeclared family
contributes no row: the reading gives it no increment, whatever its census says. The semantic
records are the reconstructed records of these rows (`Crossing.records`).

The increment that the input claims read is the committed update of the crossing rows
(`ZicclsmAdmitted.readingOf_increment`): a load row updates nothing, and a store row adds lane 0
of its $\Delta$ at its base word and lane 1 at the next word. When every committed store
$\Delta$ is the increment of its reconstructed record (`Crossing.DeltasMatch`), this is the
record update (`ZicclsmAdmitted.readingOf_increment_eq_records`), and three entries of the
whole run follow from the native input claims: the final RAM agrees with the outputs, the summed
record updates at each protected word, bit and cycle are zero, and the RAM chunks select one word
whose history is updated by the native store and the record updates.

## Main definitions

* `ZicclsmAdmitted.familyLive`, `ZicclsmAdmitted.crossingRows`: the live rows of the declared
  families.
* `ZicclsmAdmitted.straddleRecords`: the reconstructed records of those rows.
* `ZicclsmRunEntries`: the four whole-run entries that the input claims give.

## Main statements

* `ZicclsmAdmitted.crossingRows_straddle`: every crossing row's class straddles.
* `ZicclsmAdmitted.readingOf_increment`: the reading's increment is the committed update.
* `ZicclsmAdmitted.readingOf_increment_eq_records`: under `DeltasMatch` it is the record update.
* `zicclsmNativePre_outputsAgree`, `zicclsmNativePre_protectionHolds`,
  `zicclsmNativePre_ramAccess`: three whole-run entries from the native input claims.
* `ZicclsmAdmitted.straddleRecords_cycle_lt`: every reconstructed record names a trace cycle.
* `zicclsmPre_runEntries`: `ZicclsmPre` and `DeltasMatch` give `ZicclsmRunEntries`.

## References

* `crates/binary-jolt-verifier/src/stages/reduce/ports/straddle/words.rs::delta_words`
  (lines 49-59): lane $\ell$ of $\Delta$ is the increment of word $A + \ell$.
* `crates/binary-jolt-verifier/src/claims/val_evaluation.rs:300-310`: the value check adds the
  port write shares to the native increment.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open scoped BigOperators
open BinaryJoltQed.Protocol
open BinaryJoltQed.Rv64i (StraddleRecord)
open BinaryJoltQed.Piop.Reduce.Ports (StraddlePair)
open BinaryJoltQed.Piop.Straddle (Family Table Projected)
open BinaryJoltQed.Verifier.Transcript (F128)

/-! ## The crossing rows -/

/-- No class of the load family is a store. -/
private theorem load_pair_not_store (h : Fin Family.load.flagCount) :
    (Family.load.pair h).kind.isStore = false := by
  revert h
  decide

/-- Every class of the store family is a store. -/
private theorem store_pair_store (h : Fin Family.store.flagCount) :
    (Family.store.pair h).kind.isStore = true := by
  revert h
  decide

/-- A live row of a family table holds a class of the family. -/
private theorem live_pair {family : Family} {table : Table family}
    {row : StraddlePair × Projected} (mem : row ∈ table.live) :
    ∃ h, row.1 = family.pair h := by
  obtain ⟨g, -, atRank⟩ := List.mem_filterMap.mp mem
  obtain ⟨⟨h, _⟩, -, rfl⟩ := Option.map_eq_some_iff.mp atRank
  exact ⟨h, rfl⟩

/-- A load row updates no RAM word. -/
private theorem rowWrite_of_not_store {row : StraddlePair × Projected}
    (load : row.1.kind.isStore = false) (k : ℕ) : Crossing.rowWrite row k = 0 := by
  rw [Crossing.rowWrite, ite_eq_right (by simp [load])]

/-- Bit `i < 64` of a store row's update of word `k` is the row's increment bit
`rowIncrement`: lane 0 of its $\Delta$ at the base word and lane 1 at the next word. -/
private theorem rowWrite_bit {row : StraddlePair × Projected} (store : row.1.kind.isStore = true)
    (k : ℕ) {i : ℕ} (hi : i < 64) :
    (Tables.ofBool ((Crossing.rowWrite row k).getLsbD i) : F128) = rowIncrement row.2 k i := by
  unfold Crossing.rowWrite rowIncrement
  rw [ite_eq_left store]
  split_ifs <;>
    simp [hi, Tables.ofBool]

namespace ZicclsmAdmitted

variable (adm : ZicclsmAdmitted)

/-- **The live rows of a declared family**, each with the public class of its tile, in rank
order; an undeclared family has none. -/
def familyLive (rows : StraddleRows) (family : Family) : List (StraddlePair × Projected) :=
  if (adm.occupancy.records family).isSome then (adm.table family (rows family)).live else []

/-- **The crossing rows of decoded rows**: the live load rows followed by the live store rows of
the declared families.
`crates/binary-jolt-arith/src/straddle.rs::Family::ALL` -/
def crossingRows (rows : StraddleRows) : List (StraddlePair × Projected) :=
  adm.familyLive rows .load ++ adm.familyLive rows .store

/-- A crossing row holds a class of its family. -/
private theorem familyLive_pair {rows : StraddleRows} {family : Family}
    {row : StraddlePair × Projected} (mem : row ∈ adm.familyLive rows family) :
    ∃ h, row.1 = family.pair h := by
  unfold familyLive at mem
  split at mem
  · exact live_pair mem
  · simp at mem

/-- **Every crossing row's class straddles**, as every class of a family does. -/
theorem crossingRows_straddle (rows : StraddleRows) :
    Crossing.RowsStraddle (adm.crossingRows rows) := by
  intro row mem
  obtain ⟨family, live⟩ : ∃ family, row ∈ adm.familyLive rows family :=
    (List.mem_append.mp mem).elim (fun h => ⟨.load, h⟩) (fun h => ⟨.store, h⟩)
  obtain ⟨h, e⟩ := adm.familyLive_pair live
  rw [e]
  exact family.pair_straddles h

/-- The load rows add nothing to the committed update. -/
private theorem increment_load (rows : StraddleRows) (k : Fin (2 ^ adm.layout.logKRam))
    (i : Fin 64) (j : Fin (2 ^ adm.layout.logT)) :
    Crossing.increment (R := F128) adm.widths (adm.familyLive rows .load) k i j = 0 := by
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hx
  obtain ⟨h, e⟩ := adm.familyLive_pair (List.mem_filter.mp hrow).1
  rw [rowWrite_of_not_store (by rw [e]; exact load_pair_not_store h)]
  simp [Tables.ofBool]

/-- The store rows add the reading's increment. -/
private theorem increment_store (rows : StraddleRows) (k : Fin (2 ^ adm.layout.logKRam))
    (i : Fin 64) (j : Fin (2 ^ adm.layout.logT)) :
    (adm.readingOf rows).increment k i j =
      Crossing.increment (R := F128) adm.widths (adm.familyLive rows .store) k i j := by
  show (if adm.occupancy.hasStore then _ else 0) = _
  unfold familyLive Crossing.increment
  by_cases hs : adm.occupancy.hasStore = true
  · rw [ite_eq_left hs, ite_eq_left (show (adm.occupancy.records .store).isSome = true from hs)]
    congr 1
    simp only [Table.live, ← List.filterMap_eq_map, List.filterMap_filter,
      List.filter_filterMap, List.filterMap_filterMap]
    apply List.filterMap_congr
    intro g hg
    obtain ⟨⟨h, x⟩, hu⟩ := Option.isSome_iff_exists.mp
      (((adm.census .store).unrank_isSome_iff g).mpr (List.mem_range.mp hg))
    change (adm.census .store).unrank g = some (h, x) at hu
    have bit := rowWrite_bit (row := (Family.store.pair h, rows .store g)) (store_pair_store h)
      k.val i.isLt
    by_cases hc : (rows .store g).cycle = j.val
    · simp only [ZicclsmAdmitted.table, hu, hc, Option.map_some, Option.filter_some]
      simpa using bit.symm
    · simp [ZicclsmAdmitted.table, hu, hc, Option.filter_some]
  · rw [ite_eq_right hs,
      ite_eq_right (show ¬(adm.occupancy.records .store).isSome = true from hs)]
    rfl

/-- **The reading's increment is the committed update of the crossing rows**: bit `i` of RAM
word `k` at cycle `j` is the sum of the update bits of the crossing rows naming `j`. A load row
updates nothing, and a store row's update is the embedded increment bit of `rowIncrement`.
`crates/binary-jolt-verifier/src/stages/reduce/ports/straddle/words.rs::delta_words`
(lines 49-59) -/
theorem readingOf_increment (rows : StraddleRows) (k : Fin (2 ^ adm.layout.logKRam))
    (i : Fin 64) (j : Fin (2 ^ adm.layout.logT)) :
    (adm.readingOf rows).increment k i j =
      Crossing.increment adm.widths (adm.crossingRows rows) k i j := by
  rw [increment_store, crossingRows]
  unfold Crossing.increment
  rw [List.filter_append, List.map_append, List.sum_append]
  have load := adm.increment_load rows k i j
  unfold Crossing.increment at load
  rw [load, zero_add]

variable (bits : adm.layout.BitTable) (rows : StraddleRows)

/-- **The semantic records of the crossing rows**: each crossing row reconstructed from the scan
of committed updates on the bit table `bits` (`Crossing.records`). -/
def straddleRecords : List StraddleRecord :=
  Crossing.records bits adm.widths adm.pub (adm.crossingRows rows)

/-- **Under `DeltasMatch` the reading's increment is the record update** of the reconstructed
records: when every committed store $\Delta$ is the increment of its reconstructed record, bit
`i` of the increment of RAM word `k` at cycle `j` is `Constraints.Run.recordIncrement`. -/
theorem readingOf_increment_eq_records
    (deltas : Crossing.DeltasMatch bits adm.widths adm.pub (adm.crossingRows rows))
    (k : Fin (2 ^ adm.layout.logKRam)) (i : Fin 64) (j : Fin (2 ^ adm.layout.logT)) :
    (adm.readingOf rows).increment k i j =
      Constraints.Run.recordIncrement adm.widths (adm.straddleRecords bits rows) k i j := by
  rw [readingOf_increment]
  exact Crossing.increment_eq_of_deltasMatch bits adm.widths adm.pub _
    (adm.crossingRows_straddle rows) deltas k i j

/-- A crossing row is the row of a live rank of a declared family. -/
private theorem familyLive_rank {rows : StraddleRows} {family : Family}
    {row : StraddlePair × Projected} (mem : row ∈ adm.familyLive rows family) :
    ∃ m, adm.occupancy.records family = some m ∧
      ∃ g < (adm.census family).live, row.2 = rows family g := by
  unfold familyLive at mem
  split at mem
  · rename_i declared
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp declared
    obtain ⟨g, hg, atRank⟩ := List.mem_filterMap.mp mem
    obtain ⟨⟨h, _⟩, -, rfl⟩ := Option.map_eq_some_iff.mp atRank
    exact ⟨m, hm, g, List.mem_range.mp hg, rfl⟩
  · simp at mem

/-- **Every reconstructed record names a cycle of the trace**, when the decoded tables are in
range: a record keeps its row's cycle, and a live row of a declared family names a trace cycle.
`crates/binary-jolt-arith/src/straddle/geometry.rs::Segment` -/
theorem straddleRecords_cycle_lt (valid : StraddleTablesValid adm rows) :
    ∀ record ∈ adm.straddleRecords bits rows, record.cycle < 2 ^ adm.layout.logT := by
  intro record mem
  obtain ⟨row, hrow, found⟩ := List.mem_filterMap.mp mem
  rw [(Crossing.reconstruct_fields bits adm.widths adm.pub _ found).1]
  obtain ⟨family, live⟩ : ∃ family, row ∈ adm.familyLive rows family :=
    (List.mem_append.mp hrow).elim (fun h => ⟨.load, h⟩) (fun h => ⟨.store, h⟩)
  obtain ⟨m, hm, g, hg, e⟩ := adm.familyLive_rank live
  rw [e]
  exact (valid family m hm g hg).1

end ZicclsmAdmitted

/-! ## Three whole-run entries from the native input claims -/

section Native

variable (adm : ZicclsmAdmitted) (bits : adm.layout.BitTable) (rows : StraddleRows)

/-- **The final RAM with the record updates agrees with the outputs**: the output conjunct of
the native input claims on the reading of the crossing rows, under `DeltasMatch`.
`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamReadPorts` -/
theorem zicclsmNativePre_outputsAgree
    (pre : ZicclsmNativePre adm bits (adm.readingOf rows))
    (deltas : Crossing.DeltasMatch bits adm.widths adm.pub (adm.crossingRows rows)) :
    Constraints.Run.OutputsAgree adm.widths (bitsField bits) (adm.straddleRecords bits rows)
      adm.pub := by
  have outputs := pre.2.2.1
  simp only [adm.readingOf_increment_eq_records bits rows deltas] at outputs
  exact outputs

/-- **The protection entry with the record updates**: the protection conjunct of the native input
claims on the reading of the crossing rows, under `DeltasMatch`. The entry asks that the native
store increment, weighted by the cycle's RAM selection of protected words, be zero
(`Protocol.ProtectedStoresKeep`), and that at each protected word, bit and cycle the sum of the
updates of all records naming that cycle be zero. That sum does not by itself exclude two records
whose updates cancel.
`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamReadPorts::protect`
(line 322) -/
theorem zicclsmNativePre_protectionHolds
    (pre : ZicclsmNativePre adm bits (adm.readingOf rows))
    (deltas : Crossing.DeltasMatch bits adm.widths adm.pub (adm.crossingRows rows)) :
    Constraints.Run.ProtectionHolds adm.widths (bitsField bits) (adm.straddleRecords bits rows)
      adm.pub adm.protectedWords := by
  have protect := pre.2.2.2.1
  simp only [adm.readingOf_increment_eq_records bits rows deltas] at protect
  exact protect

/-- **The native input claims make every chunk one-hot**: at every cycle each RAM and bytecode
chunk of the bit table selects exactly one value, from the one-hot conjunct of
`ZicclsmNativePre` on the mirrored chunks.
`crates/binary-jolt-arith/src/layout.rs::ram_index` -/
theorem zicclsmNativePre_oneHot {R : StraddleReading adm.layout}
    (pre : ZicclsmNativePre adm bits R) (j : Fin (2 ^ adm.layout.logT)) :
    ∀ c ∈ Layout.constraintChunks adm.widths, Tables.OneHot (bits j) c.1 c.2 := by
  refine Run.Sound.oneHot_of_chunksOneHot adm.widths bits (fun c j => ?_) j
  obtain ⟨v, hv⟩ := pre.2.2.2.2.1 c j
  refine ⟨v, fun w => Run.Sound.bitHom_injective (F := F128) ?_⟩
  rw [← Tables.mirrorChunk_map, ← Tables.embed_eq_mapTable bits]
  exact (hv w).trans (Tables.map_indicator _ _).symm

/-- **RAM access with the record updates**: on one-hot chunks the RAM chunks select one word
$k_j$ at every cycle, the read word is that word's history, and the next history adds the native
store increment at $k_j$ and the record update of every word. This holds for any record list;
only the one-hot conjunct of the native input claims is used.
`crates/binary-jolt-arith/src/layout.rs::ram_index` -/
theorem zicclsmNativePre_ramAccess {R : StraddleReading adm.layout}
    (pre : ZicclsmNativePre adm bits R) (records : List StraddleRecord) :
    Constraints.Run.RamAccess adm.widths (bitsField bits) records adm.pub := by
  intro j
  have hot := zicclsmNativePre_oneHot adm bits pre j
  obtain ⟨lt, selected⟩ := ramWordSelected_ramIndex (R := F128) adm.widths bits j
    (fun c hc => hot c (by simp [Layout.constraintChunks, hc]))
  have sel : ∀ k, Tables.ramRa adm.widths (bitsField bits) k j = _ := selected
  refine ⟨_, sel, fun i => ⟨?_, fun h k' => ?_⟩⟩
  · simp only [Constraints.Run.ramRead, sel, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  · unfold Constraints.Run.ramVal
    rw [Run.Sound.ramVal_eq_ramAt, Run.Sound.ramVal_eq_ramAt, Run.Sound.ramAt_succ (h := j.isLt)]
    have split := Run.Sound.sum_prefix_succ (T := 2 ^ adm.layout.logT)
      (fun l => Constraints.Run.recordIncrement (R := F128) adm.widths records k' i l) j.val
    simp only [Fin.lt_def] at split ⊢
    rw [split, dite_eq_left j.isLt]
    simp only [Fin.eta, sel k']
    split_ifs <;> ring

end Native

/-! ## The entries of the Zicclsm input claims -/

section Pre

variable (adm : ZicclsmAdmitted) {O : Interactive.OracleBundle} (view : TableView adm.layout O)
  (bitsOf : O.Data → adm.layout.BitTable) (d : O.Data)

/-- **The whole-run entries that the Zicclsm input claims give** on the reconstructed records of
the decoded rows (`ZicclsmAdmitted.straddleRecords`), with the 0/1 embedding of the bit table:
every record names a trace cycle (the first conjunct of `Constraints.Run.StraddleRecordsHold`),
the RAM access entry, the output entry and the protection entry of
`Constraints.Run.ConstraintEquations` and `Constraints.Run.ProtectionPremises`, each with the
record updates. -/
structure ZicclsmRunEntries : Prop where
  /-- Every reconstructed record names a cycle of the trace. -/
  recordCycles : ∀ record ∈ adm.straddleRecords (bitsOf d) (adm.straddleRowsOf view d),
    record.cycle < 2 ^ adm.layout.logT
  /-- Batch `router.cycles`: the RAM access with record updates. -/
  ramAccess : Constraints.Run.RamAccess adm.widths (bitsField (bitsOf d))
    (adm.straddleRecords (bitsOf d) (adm.straddleRowsOf view d)) adm.pub
  /-- Batch `memory.read`: the final RAM with record updates agrees with the outputs. -/
  outputs : Constraints.Run.OutputsAgree adm.widths (bitsField (bitsOf d))
    (adm.straddleRecords (bitsOf d) (adm.straddleRowsOf view d)) adm.pub
  /-- Batch `memory.read`: the protection entry. The native store increment at protected words is
  zero, and at each protected word, bit and cycle the summed record updates are zero. -/
  protection : Constraints.Run.ProtectionHolds adm.widths (bitsField (bitsOf d))
    (adm.straddleRecords (bitsOf d) (adm.straddleRowsOf view d)) adm.pub adm.protectedWords

/-- **The Zicclsm input claims give four whole-run entries** on the reconstructed records, when
every committed store $\Delta$ of a crossing row is the increment of its reconstructed record
(`Crossing.DeltasMatch`). The theorem takes `DeltasMatch` as the hypothesis `deltas`; the value
bind's identity `Zicclsm.StraddleValueHolds` gives it under the input claims
(`deltasMatch_of_valueHolds`, in `Sail/Deltas.lean`).
`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs::ValuePoint::register`
(lines 179-196) -/
theorem zicclsmPre_runEntries (pre : ZicclsmPre adm view bitsOf d)
    (deltas : Crossing.DeltasMatch (bitsOf d) adm.widths adm.pub
      (adm.crossingRows (adm.straddleRowsOf view d))) :
    ZicclsmRunEntries adm view bitsOf d where
  recordCycles := adm.straddleRecords_cycle_lt (bitsOf d) _ pre.2.1.1
  ramAccess := zicclsmNativePre_ramAccess adm (bitsOf d) pre.1 _
  outputs := zicclsmNativePre_outputsAgree adm (bitsOf d) _ pre.1 deltas
  protection := zicclsmNativePre_protectionHolds adm (bitsOf d) _ pre.1 deltas

end Pre

end BinaryJoltQed.Piop.Stages
