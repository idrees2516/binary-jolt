import BinaryJoltQed.Piop.Bigint.Defs.Spans
import BinaryJoltQed.Piop.Bigint.Proofs.Records
import BinaryJoltQed.Piop.Integer.Records.Proofs.Layout.Cube

/-!
# The packed Xbigint record claims agree with the logical ones

Rust states each record claim on the committed pointer rectangles. `Records.lean` states it on
the logical record table. Under the layout facts `PackedSpans`, the two claims have the same
value, so they hold together.

The proof undoes the packing in three steps. The aligned blocks of a rectangle cover its offsets
exactly once. A rank span's scale times its low equality weight is the equality weight of the
rank. Disjoint rectangles give each stored indicator at most one home.

## Main statements

* `sum_alignedBlocks`: the aligned blocks cover their range once.
* `alignedBlocks_aligned`: each block starts at a multiple of its size.
* `RecordReduction.packedRead_eq`: a packed read is a read of the logical table.
* `RecordReduction.packedReadClaimsHold_iff`: the packed claims hold exactly when the logical
  claims hold.
* `RecordReduction.packedReadClaimsHold_iff_readsHold`: they hold exactly on the honest reads.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Bigint

open Interactive Verifier.Transcript
open Integer (cubeWeight multilinearAt)

/-! ## Aligned blocks -/

/-- A block fits in the offsets it starts. -/
private theorem blockLog_pow_le {start stop : ℕ} (lt : start < stop) :
    2 ^ blockLog start stop ≤ stop - start := by
  have top : 2 ^ Nat.log 2 (stop - start) ≤ stop - start := Nat.pow_log_le_self 2 (by omega)
  unfold blockLog
  split_ifs
  · exact top
  · exact le_trans (Nat.pow_le_pow_right (by norm_num) (min_le_right _ _)) top

/-- **The aligned blocks cover their range once**: summing a function over the cells of each
block sums it over the offsets from `start` to `stop`.
`crates/binary-jolt-verifier/src/bitz/bridge/certificate.rs::aligned_blocks` -/
theorem sum_alignedBlocks (f : ℕ → F128) (start stop : ℕ) :
    ((alignedBlocks start stop).map fun block =>
      ∑ j ∈ Finset.range (2 ^ block.2), f (block.1 + j)).sum =
      ∑ offset ∈ Finset.Ico start stop, f offset := by
  rw [alignedBlocks]
  split_ifs with lt
  · have pos : 0 < 2 ^ blockLog start stop := pow_pos (by norm_num) _
    have le := blockLog_pow_le lt
    simp only [List.map_cons, List.sum_cons]
    rw [sum_alignedBlocks f (start + 2 ^ blockLog start stop) stop,
      ← Finset.sum_Ico_consecutive f (Nat.le_add_right start (2 ^ blockLog start stop))
        (by omega : start + 2 ^ blockLog start stop ≤ stop),
      Finset.sum_Ico_eq_sum_range f start, Nat.add_sub_cancel_left]
  · rw [List.map_nil, List.sum_nil, Finset.Ico_eq_empty_of_le (not_lt.mp lt), Finset.sum_empty]
termination_by stop - start
decreasing_by
  generalize 2 ^ blockLog start stop = width at *
  omega

/-- **Each aligned block starts at a multiple of its size**. So the table window and the
fixed-bit selector of a read pick exactly the block's cells.
`crates/binary-jolt-verifier/src/bitz/bridge/certificate.rs::block_log` -/
theorem alignedBlocks_aligned (start stop : ℕ) :
    ∀ block ∈ alignedBlocks start stop, 2 ^ block.2 ∣ block.1 := by
  rw [alignedBlocks]
  split_ifs with lt
  · have pos : 0 < 2 ^ blockLog start stop := pow_pos (by norm_num) _
    intro block mem
    rcases List.mem_cons.mp mem with rfl | tail
    · show 2 ^ blockLog start stop ∣ start
      unfold blockLog
      split_ifs with zero
      · rw [zero]
        exact dvd_zero _
      · exact (Nat.pow_dvd_pow 2 (min_le_left _ _)).trans (pow_multiplicity_dvd 2 start)
    · exact alignedBlocks_aligned (start + 2 ^ blockLog start stop) stop block tail
  · intro block mem
    simp at mem
termination_by stop - start
decreasing_by
  generalize 2 ^ blockLog start stop = width at *
  omega

/-- A rectangle's local range, shifted back, is the read's range cut to the rectangle. Offsets
outside the rectangle contribute nothing. -/
private theorem sum_window (G : ℕ → F128) {first stop base width : ℕ}
    (zero : ∀ offset, offset < base ∨ base + width ≤ offset → G offset = 0) :
    ∑ x ∈ Finset.Ico (max first base - base) (min stop (base + width) - base), G (base + x) =
      ∑ offset ∈ Finset.Ico first stop, G offset := by
  rw [Finset.sum_Ico_add G, Nat.sub_add_cancel (le_max_right first base)]
  apply Finset.sum_subset_zero_on_sdiff
  · intro offset mem
    simp only [Finset.mem_Ico] at mem ⊢
    omega
  · intro offset mem
    simp only [Finset.mem_sdiff, Finset.mem_Ico] at mem
    exact zero offset (by omega)
  · intro _ _
    rfl

/-- A sum over a span of indices from `first` is the sum over all of `Fin count`, when the
summand vanishes off the span. -/
private theorem sum_range_shift (g : ℕ → F128) {first size count : ℕ}
    (fits : first + size ≤ count)
    (zero : ∀ index, index < first ∨ first + size ≤ index → g index = 0) :
    ∑ i ∈ Finset.range size, g (first + i) = ∑ index : Fin count, g index := by
  rw [← Finset.sum_range g]
  have shifted := Finset.sum_Ico_eq_sum_range g first (first + size)
  rw [Nat.add_sub_cancel_left] at shifted
  rw [← shifted]
  apply Finset.sum_subset_zero_on_sdiff
  · intro index mem
    simp only [Finset.mem_Ico, Finset.mem_range] at mem ⊢
    omega
  · intro index mem
    simp only [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_range] at mem
    exact zero index (by omega)
  · intro _ _
    rfl

/-- The first hit of a list is the sum of all hits, when no two elements both hit. -/
private theorem findSome_eq_sum {α β : Type} (g : Option β → F128) (none_zero : g none = 0)
    (f : α → Option β) :
    ∀ list : List α, list.Pairwise (fun a b => f a = none ∨ f b = none) →
      g (list.findSome? f) = (list.map fun a => g (f a)).sum
  | [], _ => by simp [none_zero]
  | a :: rest, pairwise => by
    rw [List.pairwise_cons] at pairwise
    rw [List.findSome?_cons, List.map_cons, List.sum_cons]
    cases found : f a with
    | none =>
      show g (rest.findSome? f) = g none + _
      rw [none_zero, zero_add]
      exact findSome_eq_sum g none_zero f rest pairwise.2
    | some b =>
      have others : (rest.map fun a => g (f a)).sum = 0 := by
        refine List.sum_eq_zero fun x mem => ?_
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp mem
        rcases pairwise.1 c hc with h | h
        · rw [found] at h
          cases h
        · rw [h, none_zero]
      show g (some b) = g (some b) + _
      rw [others, add_zero]

namespace RecordReduction

variable {O : OracleBundle} (R : RecordReduction O)

/-! ## Cells and stored indicators -/

/-- A stored indicator is the committed cell at its address. -/
private theorem stored_eq_cellValue (data : O.Data) (record : Fin (2 ^ R.logRecords))
    (index : Fin R.digitCount) (entry : Fin (2 ^ R.pointer.width index - 1)) :
    R.pointer.stored data record index entry =
      R.cellValue data (R.pointer.address record index entry) := by
  unfold Integer.Bridge.PointerLayout.stored
  generalize R.pointer.address record index entry = cell
  rcases cell with _ | ⟨cycle, column⟩ <;> rfl

/-- **A stored indicator is the sum of the rectangles' cells** at its rank and offset, since
the rectangles are disjoint.
`crates/binary-jolt-arith/src/family/pointer/packed.rs::RecordRects::locate` -/
theorem stored_eq_flat (facts : R.PackedSpans) (data : O.Data) (record : Fin (2 ^ R.logRecords))
    (index : Fin R.digitCount) (entry : Fin (2 ^ R.pointer.width index - 1)) :
    R.pointer.stored data record index entry =
      R.flatStored data record (R.pointer.offset index + entry.val) := by
  rw [R.stored_eq_cellValue]
  exact findSome_eq_sum (R.cellValue data) rfl
    (fun span => span.address R.logT record (R.pointer.offset index + entry.val))
    R.pointer.spans (facts.disjoint.imp fun h => h record (R.pointer.offset index + entry.val))

/-- **A digit's stored indicators end within the indicator count**.
`crates/binary-jolt-arith/src/family/pointer/packed.rs::Pointer::packed_chunks` -/
theorem offset_add_le (index : Fin R.digitCount) :
    R.pointer.offset index + (2 ^ R.pointer.width index - 1) ≤ R.indicatorCount := by
  have key : ∑ earlier ∈ insert index (Finset.Iio index), (2 ^ R.pointer.width earlier - 1) ≤
      ∑ earlier, (2 ^ R.pointer.width earlier - 1) :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [Finset.sum_insert (by simp : index ∉ Finset.Iio index)] at key
  exact (Nat.add_comm _ _).trans_le key

/-- A rectangle holds nothing outside its ranks and offsets. -/
private theorem spanCell_eq_zero (data : O.Data) (span : Integer.Bridge.RecordSpan)
    {rank offset : ℕ}
    (outside : ¬ (span.first ≤ rank ∧ rank < span.first + 2 ^ span.logRecords ∧
      span.offset ≤ offset ∧ offset < span.offset + 2 ^ span.logWidth)) :
    R.spanCell data span rank offset = 0 := by
  unfold spanCell Integer.Bridge.RecordSpan.address
  rw [ite_eq_right outside]
  rfl

/-- An offset outside a rectangle reads zero there. -/
private theorem offsetRead_eq_zero (data : O.Data) (point : Fin R.logRecords → F128)
    (table : ℕ → F128) (first : ℕ) (k : Fin R.pointer.spans.length) {offset : ℕ}
    (outside : offset < R.pointer.spans[k.1].offset ∨
      R.pointer.spans[k.1].offset + 2 ^ R.pointer.spans[k.1].logWidth ≤ offset) :
    R.offsetRead data point table first k offset = 0 := by
  unfold offsetRead
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [R.spanCell_eq_zero data R.pointer.spans[k.1] (rank := R.pointer.spans[k.1].first + i)
    (offset := offset) (by omega), mul_zero]

/-! ## The packed read is a read of the logical table -/

/-- **The read of one offset in one rectangle** weighs each rank by its equality weight at
$\rho$. The scale and the low equality weight multiply to it, since the rank span is aligned.
`crates/binary-jolt-verifier/src/bitz/bridge/certificate.rs::linear_claims` -/
theorem offsetRead_eq (facts : R.PackedSpans) (data : O.Data) (point : Fin R.logRecords → F128)
    (table : ℕ → F128) (first : ℕ) (k : Fin R.pointer.spans.length) (offset : ℕ) :
    R.offsetRead data point table first k offset =
      ∑ record : Fin (2 ^ R.logRecords), cubeWeight point record *
        (table (offset - first) * R.spanCell data R.pointer.spans[k.1] record offset) := by
  have mem : R.pointer.spans[k.1] ∈ R.pointer.spans := List.getElem_mem k.2
  have fits := facts.fits _ mem
  have small : R.pointer.spans[k.1].logRecords ≤ R.logRecords :=
    (Nat.pow_le_pow_iff_right (by norm_num)).mp (le_trans (Nat.le_add_left _ _) fits)
  refine Eq.trans ?_ (sum_range_shift (fun record => cubeWeight point record *
    (table (offset - first) * R.spanCell data R.pointer.spans[k.1] record offset)) fits
    fun record outside => ?_)
  · unfold offsetRead
    rw [facts.rank_span k]
    refine Finset.sum_congr rfl fun i mem_i => ?_
    have split := Integer.Records.LayoutProof.cubeWeight_split point small
      (Finset.mem_range.mp mem_i)
      (R.pointer.spans[k.1].first / 2 ^ R.pointer.spans[k.1].logRecords)
    rw [Nat.mul_div_cancel' (facts.aligned _ mem), Nat.add_comm i] at split
    dsimp only
    rw [split]
    ring
  · show cubeWeight point record *
      (table (offset - first) * R.spanCell data R.pointer.spans[k.1] record offset) = 0
    rw [R.spanCell_eq_zero data R.pointer.spans[k.1] (rank := record) (offset := offset)
      (by omega), mul_zero, mul_zero]

/-- **The reads of one rectangle** sum, over the read's offsets and the records, the equality
weight times the weight times the rectangle's cell.
`crates/binary-jolt-verifier/src/bitz/bridge/certificate.rs::linear_claims` -/
theorem spanRead_eq (facts : R.PackedSpans) (data : O.Data) (point : Fin R.logRecords → F128)
    (first len : ℕ) (table : ℕ → F128) (k : Fin R.pointer.spans.length) :
    ((alignedBlocks (max first R.pointer.spans[k.1].offset - R.pointer.spans[k.1].offset)
        (min (min (first + len) R.indicatorCount)
          (R.pointer.spans[k.1].offset + 2 ^ R.pointer.spans[k.1].logWidth) -
          R.pointer.spans[k.1].offset)).map (R.blockRead data point table first k)).sum =
      ∑ offset ∈ Finset.Ico first (min (first + len) R.indicatorCount),
        ∑ record : Fin (2 ^ R.logRecords), cubeWeight point record *
          (table (offset - first) * R.spanCell data R.pointer.spans[k.1] record offset) := by
  calc _ = ∑ x ∈ Finset.Ico (max first R.pointer.spans[k.1].offset - R.pointer.spans[k.1].offset)
          (min (min (first + len) R.indicatorCount)
            (R.pointer.spans[k.1].offset + 2 ^ R.pointer.spans[k.1].logWidth) -
            R.pointer.spans[k.1].offset),
          R.offsetRead data point table first k (R.pointer.spans[k.1].offset + x) :=
        sum_alignedBlocks
          (fun x => R.offsetRead data point table first k (R.pointer.spans[k.1].offset + x)) _ _
    _ = ∑ offset ∈ Finset.Ico first (min (first + len) R.indicatorCount),
          R.offsetRead data point table first k offset :=
        sum_window (R.offsetRead data point table first k)
          fun _ outside => R.offsetRead_eq_zero data point table first k outside
    _ = _ := Finset.sum_congr rfl fun offset _ =>
        R.offsetRead_eq facts data point table first k offset

/-- **A packed read is a read of the logical table**: the sum, over the records, of the
equality weight at $\rho$ times the weighted stored indicators in the read's range.

Why the premise: `PackedSpans` gives each stored indicator at most one rectangle, and each rank
one equality weight. An indicator outside every rectangle reads zero on both sides.
`crates/binary-jolt-verifier/src/bitz/bridge/certificate.rs::linear_claims` -/
theorem packedRead_eq (facts : R.PackedSpans) (data : O.Data) (point : Fin R.logRecords → F128)
    (first len : ℕ) (table : ℕ → F128) :
    R.packedRead data point first len table =
      ∑ record : Fin (2 ^ R.logRecords), cubeWeight point record *
        ∑ offset ∈ Finset.Ico first (min (first + len) R.indicatorCount),
          table (offset - first) * R.flatStored data record offset := by
  have flat : ∀ record offset : ℕ, R.flatStored data record offset =
      ∑ k : Fin R.pointer.spans.length, R.spanCell data R.pointer.spans[k.1] record offset :=
    fun record offset =>
      (Fin.sum_univ_fun_getElem R.pointer.spans fun span => R.spanCell data span record offset).symm
  simp only [flat, Finset.mul_sum]
  calc R.packedRead data point first len table
      = ∑ k : Fin R.pointer.spans.length,
          ∑ offset ∈ Finset.Ico first (min (first + len) R.indicatorCount),
            ∑ record : Fin (2 ^ R.logRecords), cubeWeight point record *
              (table (offset - first) * R.spanCell data R.pointer.spans[k.1] record offset) :=
        Finset.sum_congr rfl fun k _ => R.spanRead_eq facts data point first len table k
    _ = ∑ offset ∈ Finset.Ico first (min (first + len) R.indicatorCount),
          ∑ k : Fin R.pointer.spans.length, ∑ record : Fin (2 ^ R.logRecords),
            cubeWeight point record *
              (table (offset - first) * R.spanCell data R.pointer.spans[k.1] record offset) :=
        Finset.sum_comm
    _ = ∑ offset ∈ Finset.Ico first (min (first + len) R.indicatorCount),
          ∑ record : Fin (2 ^ R.logRecords), ∑ k : Fin R.pointer.spans.length,
            cubeWeight point record *
              (table (offset - first) * R.spanCell data R.pointer.spans[k.1] record offset) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ record : Fin (2 ^ R.logRecords),
          ∑ offset ∈ Finset.Ico first (min (first + len) R.indicatorCount),
            ∑ k : Fin R.pointer.spans.length, cubeWeight point record *
              (table (offset - first) * R.spanCell data R.pointer.spans[k.1] record offset) :=
        Finset.sum_comm

/-! ## The digit and combined claims -/

/-- A digit's direct read gives no weight to the other digits. -/
private theorem readWeight_digit_ne (cycle : Fin R.logT → F128)
    (draws : Fin R.mirrorCount → F128) {index other : Fin R.digitCount} (ne : other ≠ index)
    (entry : Fin (2 ^ R.pointer.width other - 1)) :
    R.readWeight cycle draws (R.digit index) other entry = 0 := by
  have below := index.isLt
  have notPadding : R.digit index ≠ R.padding := fun same => by
    have value : index.val = R.digitCount + R.mirrored.length := congrArg Fin.val same
    omega
  have notDigit : R.digit index ≠ R.digit other := fun same =>
    ne (Fin.ext (congrArg Fin.val same).symm)
  have vanish : ∀ value, R.valueWeight cycle draws (R.digit index) other value = 0 := by
    intro value
    simp only [valueWeight, ite_eq_right notPadding, ite_eq_right notDigit]
    refine Finset.sum_eq_zero fun mirror _ => ite_eq_right fun both => ?_
    have value : index.val = R.digitCount + mirror.val := congrArg Fin.val both.1
    omega
  simp only [readWeight, vanish, add_zero]

/-- **A digit's packed claim reads the digit's logical claim**.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint_record/terminal.rs::bigint_claims_with` -/
theorem packedRead_digit (facts : R.PackedSpans) (data : O.Data) (cycle : Fin R.logT → F128)
    (draws : Fin R.mirrorCount → F128) (point : Fin R.logRecords → F128)
    (index : Fin R.digitCount) :
    R.packedRead data point (R.pointer.offset index) (2 ^ R.pointer.width index - 1)
        (R.digitTable cycle draws index) =
      multilinearAt point (R.linearRead data (R.readWeight cycle draws (R.digit index))) := by
  rw [R.packedRead_eq facts, min_eq_left (R.offset_add_le index)]
  unfold multilinearAt linearRead
  refine Finset.sum_congr rfl fun record _ => ?_
  congr 1
  simp only [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Finset.sum_range]
  rw [Finset.sum_eq_single index (fun other _ ne => Finset.sum_eq_zero fun entry _ => by
    rw [R.readWeight_digit_ne cycle draws ne, zero_mul]) (by simp)]
  refine Finset.sum_congr rfl fun entry _ => ?_
  simp only [digitTable, dite_eq_left entry.isLt, Fin.eta, R.stored_eq_flat facts]

/-- **The combined packed claim reads the logical claim** of any digit-indexed weight, laid
out as one array.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint_record/terminal.rs::bigint_claims_with` -/
theorem packedRead_flat (facts : R.PackedSpans) (data : O.Data) (point : Fin R.logRecords → F128)
    (weight : ∀ index : Fin R.digitCount, Fin (2 ^ R.pointer.width index - 1) → F128) :
    R.packedRead data point 0 R.indicatorCount (R.flatWeight weight) =
      multilinearAt point (R.linearRead data weight) := by
  rw [R.packedRead_eq facts, zero_add, min_self]
  unfold multilinearAt linearRead
  refine Finset.sum_congr rfl fun record _ => ?_
  congr 1
  calc ∑ offset ∈ Finset.Ico 0 R.indicatorCount,
        R.flatWeight weight (offset - 0) * R.flatStored data record offset
      = ∑ index, ∑ entry, ∑ offset ∈ Finset.Ico 0 R.indicatorCount,
          if R.pointer.offset index + entry.val = offset then
            weight index entry * R.flatStored data record offset else 0 := by
        simp only [Nat.sub_zero, flatWeight, Finset.sum_mul, ite_mul, zero_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ index, ∑ entry, weight index entry * R.pointer.stored data record index entry := by
        refine Finset.sum_congr rfl fun index _ => Finset.sum_congr rfl fun entry _ => ?_
        have bound := R.offset_add_le index
        have small := entry.isLt
        rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩),
          R.stored_eq_flat facts]

/-- **The packed claims hold exactly when the logical claims hold**.

How to read it: `PackedReadClaimsHold` is what Rust's verifier forms. `ReadClaimsHold` is the
form of `Records.lean`.

Why the premise: `PackedSpans` holds for the rectangles that `RecordRects::new` builds.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint_record/terminal.rs::bigint_claims_with` -/
theorem packedReadClaimsHold_iff (facts : R.PackedSpans) (data : O.Data)
    (cycle : Fin R.logT → F128) (draws : Fin R.mirrorCount → F128)
    (point : Fin R.logRecords → F128) (values : Fin R.outputCount → F128) :
    R.PackedReadClaimsHold data cycle draws point values ↔
      R.ReadClaimsHold data cycle draws point values := by
  simp only [PackedReadClaimsHold, ReadClaimsHold, PackedClaimHolds, TensorClaimHolds,
    R.packedRead_digit facts, R.packedRead_flat facts]

/-- **The packed claims hold exactly on the honest reads**: each opened digit is its direct
read's extension, and the combined value is the folded residual plus the mirror constant.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint_record/terminal.rs::bigint_outputs` -/
theorem packedReadClaimsHold_iff_readsHold (facts : R.PackedSpans) (data : O.Data)
    (cycle : Fin R.logT → F128) (draws : Fin R.mirrorCount → F128)
    (point : Fin R.logRecords → F128) (values : Fin R.outputCount → F128) :
    R.PackedReadClaimsHold data cycle draws point values ↔
      R.ReadsHold data cycle draws point values :=
  (R.packedReadClaimsHold_iff facts data cycle draws point values).trans
    (R.readClaimsHold_iff data cycle draws point values)

end RecordReduction

end BinaryJoltQed.Piop.Bigint
