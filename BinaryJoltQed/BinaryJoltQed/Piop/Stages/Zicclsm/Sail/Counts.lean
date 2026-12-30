import BinaryJoltQed.Piop.Stages.Zicclsm.Sail.Deltas

/-!
# The record counts of the input claims are those of the rebuilt records

The input claims read, for each declared straddle family $P$ and cycle $j$, the count table
$\mathrm{Cnt}_P(j)$ of its decoded table (`ZicclsmAdmitted.readingOf`): the number of live ranks
whose cycle pointer names $j$. The whole-run entries read instead the number of semantic records
naming $j$ whose kind is a store or a load (`Constraints.Run.familyCount`). The two agree on the
rebuilt records (`ZicclsmAdmitted.straddleRecords`): each crossing row is rebuilt into exactly
one record with the same class and cycle (`Crossing.records_map`), the crossing rows of a family
are its live ranks in order, and every class of the load family is a load and every class of the
store family a store.

With the coverage identity, which the Variant router's crossing toggle enforces, the number of
rebuilt records naming a cycle is odd exactly when its access crosses a word: the parity
obligation of `Rv64i.StraddleObligations`.

## Main statements

* `KeyLink.countTable_eq_coverCount`: the count table is the live count.
* `ZicclsmAdmitted.readingOf_count`: the count that the input claims read is the family count of
  the rebuilt records.
* `ZicclsmAdmitted.straddleRecords_parity`: under the coverage identity, the number of rebuilt
  records naming a cycle is odd exactly when the cycle crosses a word.

## References

* `crates/binary-jolt-verifier/src/stages/reduce/ports/straddle/members.rs:52-79`: the count
  table that the record member `LinkCount` reduces.
* `crates/binary-jolt-verifier/src/public/routes.rs::RouteTensors::lane` (lines 461-474): the
  Variant router adds the two counts at source words 13 and 14.
* `crates/binary-jolt-verifier/src/public/routes/builder.rs::Builder::collect`: the crossing
  toggle.
-/

noncomputable section

namespace BinaryJoltQed.Piop.KeyLink

open BinaryJoltQed.Piop.VirtualOperands (RecordTable)

/-- **The count table is the live count**: $\mathrm{Cnt}(j)$ is the number of live records that
point at cycle `j`, cast to the ring. -/
theorem countTable_eq_coverCount {F : Type} [CommRing F] (T : RecordTable) (j : ℕ) :
    countTable T j = (coverCount T j : F) := by
  simp only [countTable, pushWeight, RecordTable.push, coverCount, Finset.sum_boole]

end BinaryJoltQed.Piop.KeyLink

namespace BinaryJoltQed.Piop.Stages

open BinaryJoltQed.Protocol
open BinaryJoltQed.Rv64i (StraddleRecord)
open BinaryJoltQed.Piop.Reduce.Ports (StraddlePair)
open BinaryJoltQed.Piop.Straddle (Family Projected)
open BinaryJoltQed.Verifier.Transcript (F128)

/-- The kind of every class of a family is a store exactly for the store family. -/
private theorem pair_isStore (family : Family) (h : Fin family.flagCount) :
    (family.pair h).kind.isStore = decide (family = .store) := by
  cases family <;> revert h <;> decide

namespace ZicclsmAdmitted

variable (adm : ZicclsmAdmitted)

/-- A crossing row of a family holds a store class exactly for the store family. -/
private theorem familyLive_isStore {rows : StraddleRows} {family : Family}
    {row : StraddlePair × Projected} (mem : row ∈ adm.familyLive rows family) :
    row.1.kind.isStore = decide (family = .store) := by
  obtain ⟨-, -, -, h, -, -, rfl⟩ := adm.familyLive_mem mem
  exact pair_isStore family h

/-- **The cycles of a declared family's crossing rows** are the cycle pointers of its live
ranks, in rank order. -/
theorem familyLive_cycles {rows : StraddleRows} {family : Family}
    (declared : (adm.occupancy.records family).isSome = true) :
    (adm.familyLive rows family).map (fun row => row.2.cycle) =
      (List.range (adm.census family).live).map fun g => (rows family g).cycle := by
  unfold familyLive Straddle.Table.live
  rw [ite_eq_left declared, List.map_filterMap, ← List.filterMap_eq_map]
  apply List.filterMap_congr
  intro g hg
  obtain ⟨⟨h, x⟩, hu⟩ := Option.isSome_iff_exists.mp
    (((adm.census family).unrank_isSome_iff g).mpr (List.mem_range.mp hg))
  change (adm.census family).unrank g = some (h, x) at hu
  simp only [ZicclsmAdmitted.table, hu, Option.map_some, Function.comp_apply]

/-- **A family's crossing rows naming a cycle** number its count: the live count of its record
table at that cycle when declared, and zero otherwise. -/
theorem familyLive_countP (rows : StraddleRows) (family : Family) (j : ℕ) :
    (adm.familyLive rows family).countP (fun row => row.2.cycle == j) =
      if (adm.occupancy.records family).isSome then
        Zicclsm.coverCount (Zicclsm.tableRecords (adm.table family (rows family))) j
      else 0 := by
  by_cases declared : (adm.occupancy.records family).isSome = true
  · rw [ite_eq_left declared]
    have counted := congrArg (List.countP fun c => c == j)
      (adm.familyLive_cycles (rows := rows) declared)
    simp only [List.countP_map] at counted
    refine counted.trans ?_
    simp only [KeyLink.coverCount, Straddle.Table.records, ZicclsmAdmitted.table,
      List.countP_eq_length_filter, Finset.card_def, Finset.filter_val, Finset.range_val,
      Multiset.range, Multiset.filter_coe, Multiset.coe_card, Function.comp_def]
    exact congrArg List.length (List.filter_congr fun _ _ => Bool.eq_iff_iff.mpr (by simp))
  · rw [ite_eq_right declared]
    unfold familyLive
    rw [ite_eq_right declared, List.countP_nil]

/-- **The count that the input claims read is the number of crossing rows** of the family naming
the cycle. -/
theorem readingOf_count_eq_countP (rows : StraddleRows) (family : Family)
    (j : Fin (2 ^ adm.layout.logT)) :
    (adm.readingOf rows).count family j =
      ((adm.familyLive rows family).countP (fun row => row.2.cycle == j.val) : F128) := by
  rw [familyLive_countP]
  simp only [readingOf]
  split_ifs
  · exact KeyLink.countTable_eq_coverCount _ _
  · rw [Nat.cast_zero]

variable (bits : adm.layout.BitTable) (rows : StraddleRows)

/-- **The rebuilt records count as their rows**: for any test of class and cycle, as many
rebuilt records pass it as crossing rows. -/
theorem straddleRecords_countP (p : StraddlePair → ℕ → Bool) :
    (adm.straddleRecords bits rows).countP (fun record => p record.pair record.cycle) =
      (adm.crossingRows rows).countP fun row => p row.1 row.2.cycle := by
  have counted := congrArg (List.countP fun x : StraddlePair × ℕ × ℕ => p x.1 x.2.1)
    (Crossing.records_map bits adm.widths adm.pub _ (adm.crossingRows_straddle rows))
  simp only [List.countP_map, Function.comp_def] at counted
  exact counted

/-- The crossing rows of a family that hold a store class or a load class, as `isStore` says,
and name a cycle: those naming the cycle for the matching family, and none otherwise. -/
private theorem familyLive_countP_kind (family : Family) (isStore : Bool) (j : ℕ) :
    (adm.familyLive rows family).countP
        (fun row => row.1.kind.isStore == isStore && row.2.cycle == j) =
      if decide (family = .store) = isStore then
        (adm.familyLive rows family).countP (fun row => row.2.cycle == j)
      else 0 := by
  split_ifs with same
  · refine List.countP_congr fun row mem => ?_
    rw [adm.familyLive_isStore mem, same, beq_self_eq_true, Bool.true_and]
  · refine List.countP_eq_zero.mpr fun row mem => ?_
    rw [adm.familyLive_isStore mem, beq_eq_false_iff_ne.mpr same, Bool.false_and]
    exact Bool.false_ne_true

/-- **The family count of the rebuilt records is the count of the input claims**: at every
cycle, the number of rebuilt records naming it with a store kind (for the store family) or a
load kind (for the load family) is the count table that the Variant router reads.
`crates/binary-jolt-verifier/src/stages/reduce/ports/straddle/members.rs:52-79` -/
theorem readingOf_count (family : Family) (j : Fin (2 ^ adm.layout.logT)) :
    (adm.readingOf rows).count family j =
      Constraints.Run.familyCount (adm.straddleRecords bits rows) (decide (family = .store)) j := by
  have records := adm.straddleRecords_countP bits rows
    (fun pair cycle => pair.kind.isStore == decide (family = .store) && cycle == j.val)
  rw [crossingRows, List.countP_append, familyLive_countP_kind, familyLive_countP_kind] at records
  rw [readingOf_count_eq_countP, Constraints.Run.familyCount, StraddleRecord.recordsAt,
    List.filter_filter, ← List.countP_eq_length_filter]
  refine congrArg Nat.cast (Eq.trans ?_ records.symm)
  cases family <;> simp

/-- The number of rebuilt records naming a cycle is the sum of the count tables of the declared
families there. -/
private theorem recordsAt_length (j : ℕ) :
    (StraddleRecord.recordsAt (adm.straddleRecords bits rows) j).length =
      ((adm.recordTables rows).map fun T => Zicclsm.coverCount T j).sum := by
  have records := adm.straddleRecords_countP bits rows (fun _ cycle => cycle == j)
  rw [crossingRows, List.countP_append, familyLive_countP, familyLive_countP] at records
  rw [StraddleRecord.recordsAt, ← List.countP_eq_length_filter]
  refine records.trans ?_
  cases hl : adm.occupancy.load <;> cases hs : adm.occupancy.store <;>
    simp [recordTables, ZicclsmOccupancy.occupied, ZicclsmOccupancy.records, hl, hs]

/-- **Coverage makes the record count odd exactly at crossings**: under the coverage identity,
the number of rebuilt records naming a cycle of the trace is odd exactly when the access of the
row that the cycle fetches crosses a word at the cycle's byte offset. This is the parity
obligation of `Rv64i.StraddleObligations`.
`crates/binary-jolt-verifier/src/public/routes/builder.rs::Builder::collect` -/
theorem straddleRecords_parity (coverage : StraddleCoverageHolds adm bits rows)
    (j : Fin (2 ^ adm.layout.logT)) :
    (StraddleRecord.recordsAt (adm.straddleRecords bits rows) j.val).length % 2 =
      (Constraints.Run.crossingBit zicclsmConfiguration bits adm.widths adm.pub j).toNat := by
  have parity := Zicclsm.coverage_parity (fun x : F128 => CharTwo.add_self_eq_zero x) coverage
    j.val j.isLt
  simp only [dite_eq_left j.isLt, Fin.eta] at parity
  rw [recordsAt_length]
  exact parity

end ZicclsmAdmitted

end BinaryJoltQed.Piop.Stages
