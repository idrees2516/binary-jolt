import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Cells
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Tensors

/-!
# The reserved packing reads the advice words

The logical scan follows the header's dyadic rank order. When the upper
halves have separate rectangles, filtering that order to wide opcodes
yields their compact indices. Both the honest prover and the soundness proof of the sparse
block use the result.

## Main results

* `reads_advice`: every advice cell of the reserved packing holds the requested record bit.
-/

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalAdvice

open Spec Integer Integer.Records
open Integer.Records.Admission
open private Admission.shared_tiles from BinaryJoltQed.Piop.Integer.Records.Proofs.Admission.Plan
open private rank_lookup from BinaryJoltQed.Piop.Integer.Records.Proofs.Bridge
open private filtered_range_index from BinaryJoltQed.Piop.Composition.Proofs.Honest.Widths
open private LocalPacking.counts LocalPacking.upper_entry LocalPacking.half_width
  LocalPacking.integer_dimensions LocalPacking.rank_entry LocalPacking.rank_bound from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Packing
open private LocalCells.shared_cell LocalCells.upper_cell from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Cells
open Interactive Hosted Integer Integer.Records Integer.Bridge Verifier.Transcript
open private record_rank from BinaryJoltQed.Piop.Integer.Records.Proofs.Bridge
open private positive_wide from BinaryJoltQed.Piop.Integer.Records.Proofs.Witness.Packing
open private MachineProofs.packed_record MachineProofs.packed_advice from
  BinaryJoltQed.Piop.Integer.Bridge.Proofs.CommittedFront
open private advice_cell from BinaryJoltQed.Piop.Composition.Proofs.Honest.Packed

variable (u : FrontPacking) (v : u.ReaderValid)

include v in
/-- The arithmetic scan and physical reader agree on every shared rank. -/
private theorem rank_record_eq (rank : ℕ) :
    (packedPlan u.packing).rankRecord rank = u.packing.placement.atRank rank := by
  let p := u.packing.placement
  have counts : (packedPlan u.packing).layout.counts = p.counts := funext fun op => (u.live op).symm
  have tiles : recordTiles (packedPlan u.packing).layout.counts = canonicalTiles p.counts := by
    rw [counts]
    symm
    apply canonicalTiles_eq_recordTiles
    intro op
    have admitted : p.Admitted := u.admitted v
    have allocation := admitted.2.2.2.2.2.2.1
    have time := admitted.2.2.2.1
    have capacity : p.capacity op ≤ (MOpcode.all.map p.capacity).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨_, MOpcode.mem_all _, rfl⟩)
    exact lt_of_le_of_lt ((allocation.1 op).trans (capacity.trans allocation.2.1))
      (Nat.pow_lt_pow_right (by decide) (by omega))
  unfold ConfiguredLayout.rankRecord RecordPlacement.atRank
  rw [tiles]

/-- Every reserved record is wide exactly when the placement reserves no narrow records. -/
private theorem shared_width :
    u.physical.sharedWidth = 2 ^ u.integer.adviceWidth := by
  let p := u.packing.placement
  have selected := Spec.Epoch1.selectedIntegerLayout u.frame.admitted.1
  rw [u.selected] at selected
  have layout : LiveLayout u.frame.header.integerCapacity u.integer := selected.2
  have capacity : p.capacity = fun op => u.frame.header.integerCapacity op.index := u.capacity
  have high : wideCount u.frame.header.integerCapacity = p.wideCount := by
    simp [wideCount, RecordPlacement.wideCount, capacity, MOpcode.all, MOpcode.width,
      List.filter]
  have total : (MOpcode.all.map p.capacity).sum = ∑ op, u.frame.header.integerCapacity op :=
    census_sum p capacity
  change (if p.wideCount = (MOpcode.all.map p.capacity).sum then 64 else 32) = _
  rw [(adviceProperties layout).1, high, total]
  split <;> rfl

include v in
/-- Filtering the rank numbers by the lookup keeps the indices of exactly the wide rows. -/
private theorem upper_indices (width : u.physical.sharedWidth = 32) :
    let keep := fun rank => ((packedPlan u.packing).rankRecord rank).any fun entry =>
      decide (u.physical.sharedWidth < entry.1.width)
    ((u.frame.integerRanks.map Prod.fst).zipIdx.filter fun pair =>
      decide (32 < Constraints.Run.MOp.width pair.1)).map Prod.snd =
        (List.range u.frame.integerRanks.length).filter keep := by
  intro keep
  have order : (u.frame.integerRanks.map Prod.fst).zipIdx.map Prod.snd =
      List.range u.frame.integerRanks.length := by
    rw [List.zipIdx_map_snd, ← List.range_eq_range', List.length_map]
  rw [← order, List.filter_map]
  apply congrArg (List.map Prod.snd)
  apply List.filter_congr
  rintro ⟨op, rank⟩ member
  have entry : (u.frame.integerRanks.map Prod.fst)[rank]? = some op :=
    List.mem_zipIdx_iff_getElem?.mp member
  rw [List.getElem?_map] at entry
  obtain ⟨⟨other, index⟩, hit, eq⟩ := Option.map_eq_some_iff.mp entry
  change other = op at eq
  subst other
  rw [Spec.Epoch1.PlacedHeader.integerRanks, Admission.shared_tiles, ← LocalPacking.counts u] at hit
  have found : u.packing.placement.atRank rank = some (op, index) :=
    (rank_lookup u.packing.placement rank).trans hit
  simp only [Function.comp_def, keep, rank_record_eq u v, found, Option.any_some, width]
  cases op <;> rfl

include v in
/-- The upper-word rank counts precisely the wide records preceding this shared rank. -/
private theorem upper_slot (op : MOpcode) (index : ℕ)
    (active : index < u.packing.placement.counts op) (wide : op.width = 64)
    (mixed : u.packing.placement.mixed) :
    let p := u.packing.placement
    u.physical.upperSlot (p.recordRanks op index).1 =
      (p.recordRanks op index).2 := by
  intro p
  have width := (shared_width u).trans (LocalPacking.half_width u mixed)
  have entry := congrArg (Option.map Prod.snd) (LocalPacking.upper_entry u op index active wide)
  rw [← List.getElem?_map, upper_indices u v width, Option.map_some] at entry
  exact filtered_range_index entry

include v in
/-- The interleaving predicate compares the same two rounded capacities as the allocator. -/
private theorem in_word : u.physical.inWord = u.packing.placement.interleaved := by
  let p := u.packing.placement
  change (p.interleaved && decide (u.physical.sharedWidth = 32 ∧ 0 < p.wideCount ∧
    Nat.clog 2 p.wideCount = Nat.clog 2 (MOpcode.all.map p.capacity).sum)) = p.interleaved
  cases h : p.interleaved with
  | false => rfl
  | true =>
    obtain ⟨mixed, same⟩ := (u.admitted v).2.2.2.2.2.2.1.2.2.1 h
    have width := (shared_width u).trans (LocalPacking.half_width u mixed)
    have pos : 0 < p.wideCount := by
      have hm : p.mixed = true := mixed
      simp [RecordPlacement.mixed] at hm
      exact Nat.pos_of_ne_zero hm.1
    have height : Nat.clog 2 p.ranks = Nat.clog 2 (MOpcode.all.map p.capacity).sum := by
      simp only [Records.RecordPlacement.ranks]
      split
      · exact Nat.clog_pow 2 _ (by decide)
      · rfl
    have equal : Nat.clog 2 p.wideCount = Nat.clog 2 (MOpcode.all.map p.capacity).sum :=
      same.trans height
    simp [width, pos, equal]

/-- The packed record's advice is unchanged by truncation and virtualization. -/
private theorem packed_source (sheets : u.packing.placement.Witness) (op : MOpcode) (i : ℕ)
    (active : i < u.packing.placement.counts op) (bit : Fin (2 ^ wordBits)) :
    MSource.read ((packedPlan u.packing).recordsOf sheets op i) bit (.word .advice) =
      boolField ((u.packing.placement.advice sheets op i).getLsbD bit.val) := by
  let p := u.packing.placement
  have bound : i < u.layout.layout.counts op := active.trans_eq (u.live op)
  have fits : (packedRecord u.packing sheets op i).cycle <
      2 ^ (packedPlan u.packing).logT := (p.pointer sheets op i).isLt
  change MSource.read ((packedPlan u.packing).recordsOf sheets op i) bit _ = _
  simp only [ConfiguredLayout.recordsOf, MachineProofs.packed_record u.packing sheets op i
    bound, dite_eq_left fits, classRecord, Constraints.Run.CommittedMRecord.virtualize,
    MSource.read, MRecord.word, MachineProofs.packed_advice, BitVec.testBit_toNat]

include v in
/-- With interleaving, the stride doubles the 32-bit shared width. -/
private theorem paired_width (inter : u.packing.placement.interleaved) :
    u.physical.sharedWidth = 32 ∧
      u.packing.placement.wordLogStride = 6 := by
  let p := u.packing.placement
  have mixed := ((u.admitted v).2.2.2.2.2.2.1.2.2.1 inter).1
  have nz : p.wideCount ≠ 0 := by
    have h : p.mixed = true := mixed
    simp [Records.RecordPlacement.mixed] at h
    exact h.1
  refine ⟨(shared_width u).trans (LocalPacking.half_width u mixed), ?_⟩
  change p.wordLogStride = 6
  simp [Records.RecordPlacement.wordLogStride, nz, show p.interleaved = true from inter]

variable {bundle : OracleBundle} {view : BridgeView bundle}
    {read : bundle.Data → u.packing.placement.Witness}
    (time : view.admitted.logT = u.packing.placement.logT)
    (sheets : view.pointer.committedSheetsLog = u.packing.placement.logSheets)
    (flat : ∀ d j z, view.pointer.cell d j z = read d
      (Fin.ofNat _ (z.val / 256)) (Fin.ofNat _ j.val) (Fin.ofNat 256 z.val))

include v time sheets flat in
/-- The reserved packing reads the advice words of the packed records. Each cell that a nonzero
advice weight reads lies in the commitment and holds the requested record bit. The premises `time`
and `sheets` match the committed dimensions with the packing. The premise `flat` says that each
committed cell is the bit that `read` places there. -/
theorem reads_advice (data : bundle.Data) :
    u.physical.ReadsAdvice (committedTable view) data
      ((packedPlan u.packing).recordsOf (read data)) := by
  intro rank _ op index atRank bit low
  let p := u.packing.placement
  rw [rank_record_eq u v] at atRank
  obtain ⟨active, rfl⟩ := record_rank p atRank
  have inside := LocalPacking.rank_bound u (LocalPacking.rank_entry u active)
  have limit : bit.val < 64 := bit.isLt
  rw [packed_source u (read data) op index active,
    advice_cell p (read data) op index bit.val low]
  dsimp only [MPlacement.adviceCell]
  rw [in_word u v]
  by_cases inter : p.interleaved
  · obtain ⟨width, stride⟩ := paired_width u v inter
    rw [ite_eq_left inter, ite_eq_left inter, width]
    exact LocalCells.shared_cell u v time sheets flat data _ _ inside (by rw [stride]; omega)
  have plain := Bool.eq_false_iff.mpr inter
  have width : u.physical.sharedWidth = 2 ^ p.wordLogStride := by
    rw [shared_width u]
    have dims := LocalPacking.integer_dimensions u
    have stride := dims.1
    rw [dims.2.2.1, ite_eq_right inter, Nat.add_zero] at stride
    rw [stride]
  rw [ite_eq_right inter, ite_eq_right inter]
  by_cases separate : p.mixed && decide (32 ≤ bit.val)
  · obtain ⟨mixed, top⟩ := Bool.and_eq_true_iff.mp separate
    have high := of_decide_eq_true top
    have wide : op.width = 64 := by
      cases op <;> simp [MOpcode.width] at low ⊢
      omega
    have count := (upper_lookup p (u.admitted v)).choose_spec op index active wide
    have short := (shared_width u).trans (LocalPacking.half_width u mixed)
    rw [ite_eq_left separate, short, ite_eq_right (not_lt.mpr high),
      upper_slot u v op index active wide mixed]
    exact LocalCells.upper_cell u v time sheets flat data _ _ mixed plain count.1 (by omega)
  · have fitsCell : bit.val < 2 ^ p.wordLogStride := by
      by_cases top : 32 ≤ bit.val
      · have single : p.mixed = false := by simpa [top] using separate
        have wide : op.width = 64 := by
          cases op <;> simp [MOpcode.width] at low ⊢
          omega
        have nz : p.wideCount ≠ 0 := positive_wide (u.admitted v) op index active wide
        simp [Records.RecordPlacement.wordLogStride, nz, single, limit]
      · unfold Records.RecordPlacement.wordLogStride
        split <;> omega
    rw [ite_eq_right separate, width, ite_eq_left fitsCell]
    exact LocalCells.shared_cell u v time sheets flat data _ _ inside fitsCell

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalAdvice
