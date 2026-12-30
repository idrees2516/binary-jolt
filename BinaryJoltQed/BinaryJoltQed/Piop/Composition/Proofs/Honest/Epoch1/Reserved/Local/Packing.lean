import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Packed
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.PackedInput
import BinaryJoltQed.Spec.Proofs.Cells.Epoch1
import BinaryJoltQed.Spec.Proofs.Straddle.Epoch1

/-!
# Decoding M records after the epoch-1 crossing prefix

The crossing prefix changes the rectangle indices of the integer reader. After
dropping that prefix, the dyadic spans identify the advice and pointer bits of
the same live record. Padding ranks carry no nonzero indicators.
-/

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalPacking

open Integer Integer.Records Spec Rv64i Protocol
open Spec.Epoch1 (PlacedHeader)
open private FrontPacking.descriptor from BinaryJoltQed.Piop.Composition.Proofs.Reduction.FrontPacking
open private contains covered_span positive_wide from
  BinaryJoltQed.Piop.Integer.Records.Proofs.Witness.Packing
open private indicator_sizes indicator_entry from BinaryJoltQed.Piop.Composition.Proofs.Honest.Digits
open private wordOffsets paired_column shared_entry wide_entry from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Advice
open private advice_cell pointer_of_points from BinaryJoltQed.Piop.Composition.Proofs.Honest.Packed
open private rank_record rank_lookup records_nodup from
  BinaryJoltQed.Piop.Integer.Records.Proofs.Bridge
open BinaryJoltQed.Piop.Integer.Records.LayoutProof (tileRecords)
open private wideRecords from BinaryJoltQed.Piop.Integer.Records.Proofs.Witness.Ranks
open private Admission.shared_tiles from BinaryJoltQed.Piop.Integer.Records.Proofs.Admission.Plan
open private location from BinaryJoltQed.Spec.Proofs.Cells.Epoch1
open private rankLocation from BinaryJoltQed.Spec.Proofs.Straddle.Epoch1

variable (u : FrontPacking)

/-- The decoder uses the header's live counts in opcode order. -/
private theorem counts :
    u.packing.placement.counts = fun op => u.frame.header.integerCount op.index :=
  funext fun op => (u.live op).trans (u.census op)

/-- The first integer rectangle follows the two crossing families. -/
private theorem integer_suffix :
    u.frame.blocks.drop u.frame.header.prefix.segments.length =
      (integerCells u.frame.logT u.integer (u.frame.integerRanks.map Prod.fst)).map
        (·.map Spec.Epoch1.RecordCell.integer) := by
  have size (family : Piop.Straddle.Family) :
      (Spec.Epoch1.crossingCells u.frame.logT u.frame.logKRam (u.frame.ranks family)
        family).length = (u.frame.header.straddlePrefix
          (if family == .store then .store else .load)).length := by
    suffices eq : (Spec.Epoch1.crossingCells u.frame.logT u.frame.logKRam
        (u.frame.ranks family) family).map List.length =
        (u.frame.header.straddlePrefix (if family == .store then .store else .load)).map
          (fun k => 2 ^ k) by
      simpa only [List.length_map] using congrArg List.length eq
    rw [Spec.Epoch1.crossingCells_length,
      Spec.Epoch1.Header.straddlePrefix, Spec.Epoch1.straddleSegments, List.map_flatMap]
    simp only [List.map_map, Function.comp_def]
    cases family <;> rfl
  simp only [PlacedHeader.blocks, u.selected, Option.toList_some, List.flatMap_singleton]
  apply List.drop_left'
  simp only [Spec.Epoch1.Header.prefix, Piop.Straddle.Family.all, StraddleFamily.all,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append, List.length_map, size]
  rfl

/-- A flat coordinate of the placed frame names the same bit after the two
dimension equalities of the arithmetic reader. -/
private theorem written (f : PlacedHeader) (table : Fin (2 ^ f.logT) → Fin 256 → Bool)
    (rs : List StraddleRecord) (ms : List Constraints.Run.MRecord) {t l : ℕ}
    (ht : t = f.logT) (hl : l = f.placement.logSheets)
    (w : Fin (2 ^ l) → Fin (2 ^ t) → Fin 256 → Bool)
    (same : HEq w (f.placeRecords table rs ms)) {x y : ℕ} {c : Spec.Epoch1.RecordCell}
    (hit : ((x, y), c) ∈ f.recordCells) :
    (if hs : y / 2 ^ t < 2 ^ l then
      if hc : x < 256 then w ⟨_, hs⟩ (Fin.ofNat _ y) ⟨_, hc⟩ else false
    else false) = f.recordBit rs ms c := by
  subst t l
  obtain rfl := eq_of_heq same
  obtain ⟨hc, hr, free, unique⟩ := location f hit
  change x < 256 at hc
  let T := 2 ^ f.logT
  have pos : 0 < T := Nat.two_pow_pos _
  have hs : y / T < 2 ^ f.placement.logSheets := (Nat.div_lt_iff_lt_mul pos).mpr hr
  have spare : ¬(y / T = 0 ∧ x < f.nativeColumns) := by
    change f.nativeColumns ≤ x ∨ T ≤ y at free
    rw [Nat.div_eq_zero_iff_lt pos]
    omega
  have recover : y / T * T + y % T = y := Nat.div_add_mod' y T
  obtain ⟨⟨p, other⟩, entry⟩ := Option.isSome_iff_exists.mp
    ((List.find?_isSome (xs := f.recordCells) (p := fun e => e.1 == (x, y))).mpr
      ⟨((x, y), c), hit, by simp⟩)
  have hp : p = (x, y) := by simpa using List.find?_some entry
  subst p
  obtain rfl := unique _ (List.mem_of_find?_eq_some entry)
  dsimp only [T] at hs spare recover
  rw [dite_eq_left hs, dite_eq_left hc]
  simp only [PlacedHeader.placeRecords, Fin.val_ofNat, ite_eq_right spare, recover, entry,
    Option.any_some]

variable (table : Fin (2 ^ u.frame.logT) → Fin 256 → Bool)
    (straddles : List StraddleRecord) (integer : List Constraints.Run.MRecord)
    {w : u.packing.placement.Witness} (same : HEq w (u.frame.placeRecords table straddles integer))
    (v : u.ReaderValid)

/-- The selected suffix fixes the shared stride, padded ranks and optional upper segment. -/
private theorem integer_dimensions :
    let p := u.packing.placement
    (u.integer.adviceWidth + if u.integer.inWord then 1 else 0) = p.wordLogStride ∧
      u.integer.ranks = p.ranks ∧ u.integer.inWord = p.interleaved ∧
      u.integer.upper = (if p.mixed && !p.interleaved then
        some (p.wideCount, 5) else none) := by
  exact ⟨(FrontPacking.descriptor u).2.1, u.ranks.symm, rfl, (FrontPacking.descriptor u).2.2.1⟩

include same in
/-- A hit in a named integer block reads the bit written there by the prover. -/
private theorem packed_entry
    (spans : List RecordSpan) (start rank column : ℕ) (name : RecordCell)
    (cover : ∃ span ∈ spans, contains span rank column)
    (assigned : ∀ i span, spans[i]? = some span → ∃ names,
      (integerCells u.frame.logT u.integer (u.frame.integerRanks.map Prod.fst))[start + i]? =
        some names ∧ (contains span rank column →
          names[(rank - span.first) * 2 ^ span.logWidth + (column - span.offset)]? = some name)) :
    u.packing.placement.packedBit w
      spans start rank column = u.frame.recordBit straddles integer (.integer name) := by
  let p := u.packing.placement
  let portCount := u.frame.header.prefix.segments.length
  have located (i : ℕ) (span : RecordSpan) (found : spans[i]? = some span) :
      ∃ rect, (p.rectangles.drop start)[i]? = some rect ∧
        (contains span rank column →
          (rect.coordinate ((rank - span.first) * 2 ^ span.logWidth + (column - span.offset)),
            .integer name) ∈ u.frame.recordCells) := by
    obtain ⟨names, block, entry⟩ := assigned i span found
    have tagged := congrArg (Option.map (List.map Spec.Epoch1.RecordCell.integer)) block
    rw [← List.getElem?_map, ← integer_suffix u, List.getElem?_drop, Option.map_some] at tagged
    have length := u.frame.blocks_fit.length_eq
    rw [List.length_map] at length
    have inside : portCount + (start + i) < u.frame.placement.rects.length :=
      lt_of_lt_of_eq (List.getElem?_eq_some_iff.mp tagged).choose length
    have rectangle := List.getElem?_eq_getElem inside
    refine ⟨u.frame.placement.rects[portCount + (start + i)], ?_, fun hit => ?_⟩
    · rw [show p.rectangles = u.frame.placement.rects.drop portCount from u.suffix,
        List.getElem?_drop, List.getElem?_drop, rectangle]
    · have atCell := congrArg (Option.map Spec.Epoch1.RecordCell.integer) (entry hit)
      rw [← List.getElem?_map, Option.map_some] at atCell
      exact List.mem_flatMap.mpr ⟨(_, _), List.mem_iff_getElem?.mpr
        ⟨_, List.getElem?_zip_eq_some.mpr ⟨rectangle, tagged⟩⟩, List.mem_map.mpr
        ⟨(_, _), List.mem_zipIdx_iff_getElem?.mpr atCell, rfl⟩⟩
  let hit : RecordSpan × Rect → Bool := fun (span, _) =>
    decide (span.first ≤ rank ∧ rank < span.first + 2 ^ span.logRecords ∧
      span.offset ≤ column ∧ column < span.offset + 2 ^ span.logWidth)
  dsimp only [RecordPlacement.packedBit]
  cases found : (spans.zip (p.rectangles.drop start)).find? hit with
  | none =>
    obtain ⟨s, mem, inside⟩ := cover
    obtain ⟨i, hs⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨rect, hr, _⟩ := located i s hs
    have pair : (s, rect) ∈ spans.zip (p.rectangles.drop start) :=
      List.mem_iff_getElem?.mpr ⟨i, List.getElem?_zip_eq_some.mpr ⟨hs, hr⟩⟩
    exact False.elim (List.find?_eq_none.mp found _ pair (decide_eq_true inside))
  | some pair =>
    obtain ⟨s, rect⟩ := pair
    have bounds := List.find?_some found
    simp only [hit, decide_eq_true_eq] at bounds
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (List.mem_of_find?_eq_some found)
    obtain ⟨hs, hr⟩ := List.getElem?_zip_eq_some.mp hi
    obtain ⟨other, ho, address⟩ := located i s hs
    cases Option.some.inj (ho.symm.trans hr)
    exact written u.frame table straddles integer u.time u.sheets w same (address bounds)

/-- The first packed pointer rectangle follows the shared and optional upper words. -/
private theorem pointer_blocks :
    let p := u.packing.placement
    let start := p.sharedSpans.length + p.upperSpans.length
    let cols := (pointerIndicators p.pointerWidths).flatten
    (integerCells u.frame.logT u.integer (u.frame.integerRanks.map Prod.fst)).drop start =
      (Integer.Records.recordSpans p.ranks cols.length).map fun span =>
        (((List.range p.ranks).drop span.first).take (2 ^ span.logRecords)).flatMap fun rank =>
          ((cols.drop span.offset).take (2 ^ span.logWidth)).map (RecordCell.pointer rank) := by
  intro p start cols
  have dims := (integer_dimensions u)
  have ranks : u.integer.ranks = p.ranks := dims.2.1
  have words : (Spec.recordSpans (List.range u.integer.ranks)).length =
      p.sharedSpans.length := by
    simp only [Spec.recordSpans, ranks, shared_spans, List.length_map, List.length_range]
  have upper {β : Type} (f : ℕ × ℕ → List β)
      (sized : ∀ x, (f x).length = (Spec.dyadicSpans x.1).length) :
      (u.integer.upper.toList.flatMap f).length = p.upperSpans.length := by
    rw [dims.2.2.2, RecordPlacement.upperSpans]
    change ((if p.mixed && !p.interleaved then some (p.wideCount, 5) else none).toList.flatMap
      f).length = _
    cases p.mixed && !p.interleaved
    · rfl
    · rw [upper_spans]
      simp [sized]
  have grid := span_grids (List.range p.ranks) cols RecordCell.pointer
  rw [List.length_range] at grid
  rw [← grid, integerCells, List.drop_left' (by
    simp only [start, List.length_append, List.length_map, words]
    rw [upper]
    rintro ⟨slots, stride⟩
    simp [Spec.recordSpans]), ranks]
  unfold cols RecordPlacement.pointerWidths
  rw [show p.logT = u.frame.logT from u.time]
  rfl

include same in
/-- An indicator reads its assigned column even when the rank is padding. -/
private theorem pointer_bit
    (rank : ℕ) (inside : rank < u.packing.placement.ranks) :
    let p := u.packing.placement
    ∀ (i : Fin p.pointerWidths.length) (value : ℕ), 1 ≤ value → value < 2 ^ p.pointerWidths[i] →
      p.pointerBit w rank i value =
        u.frame.recordBit straddles integer (.integer (.pointer rank
          ⟨(p.pointerWidths.take i.val).sum, p.pointerWidths[i], value⟩)) := by
  intro p i value lo hi
  let cols := (pointerIndicators p.pointerWidths).flatten
  let column := ((p.pointerWidths.take i.val).map Layout.indicators).sum + value - 1
  let indicator := PointerIndicator.mk (p.pointerWidths.take i.val).sum p.pointerWidths[i] value
  have digit : cols[column]? = some indicator := indicator_entry p.pointerWidths i value lo hi
  have spans : p.pointerSpans = Integer.Records.recordSpans p.ranks cols.length := by
    have length : cols.length = (p.pointerWidths.map Layout.indicators).sum := by
      unfold cols
      rw [List.length_flatten, indicator_sizes]
    rw [RecordPlacement.pointerSpans, length]
  unfold RecordPlacement.pointerBit
  refine packed_entry u table straddles integer same _ _ _ _ (.pointer rank indicator)
    ?_ ?_
  · rw [spans]
    exact covered_span inside (List.getElem?_eq_some_iff.mp digit).choose
  · intro k span hs
    rw [spans] at hs
    rw [← List.getElem?_drop, pointer_blocks u, List.getElem?_map, hs, Option.map_some]
    refine ⟨_, rfl, fun hit => ?_⟩
    have member := List.mem_iff_getElem?.mpr ⟨k, hs⟩
    exact span_entry RecordCell.pointer (List.getElem?_range inside) digit
      (by rw [List.length_range]; exact member) hit

/-- Header tiles and the placement reader give the same rank to every class index. -/
private theorem rank_entry {op : MOpcode} {index : ℕ}
    (active : index < u.packing.placement.counts op) :
    u.frame.integerRanks[(u.packing.placement.recordRanks op index).1]? =
      some (op, index) := by
  have entry := rank_record u.packing.placement op index active
  rw [rank_lookup] at entry
  rw [PlacedHeader.integerRanks, Admission.shared_tiles, ← counts u]
  exact entry

/-- Every live rank fits even when the allocator rounds the length up to a power of two. -/
private theorem rank_bound {op : MOpcode} {index rank : ℕ}
    (entry : u.frame.integerRanks[rank]? = some (op, index)) :
    rank < u.packing.placement.ranks := by
  have chosen := Spec.Epoch1.selectedIntegerLayout u.frame.admitted.1
  rw [u.selected] at chosen
  have member := (rankLocation u.frame (layout := u.integer) chosen.2 entry).1
  rw [flattenSpans, List.mem_range, ← u.ranks] at member
  exact member

include same in
/-- Each live rank points to its original execution cycle in the packed reader. -/
private theorem points_to
    {op : MOpcode} {rank index : ℕ} {record : Constraints.Run.MRecord}
    (entry : u.frame.integerRanks[rank]? = some (op, index))
    (found : (integer.filter fun r => r.op = op)[index]? = some record)
    (bound : record.cycle < 2 ^ u.layout.logT) :
    let p := u.packing.placement
    p.PointsTo w rank ⟨record.cycle, bound⟩ := by
  intro p i value lo hi
  rw [pointer_bit u table straddles integer same rank (rank_bound u entry) i value lo hi]
  simp only [PlacedHeader.recordBit, entry, Option.bind_some, found, Option.any_some]
  rfl

/-- The common advice width is 32 whenever the writer pairs or separates two halves. -/
private theorem half_width (mixed : u.packing.placement.mixed) :
    2 ^ u.integer.adviceWidth = 32 := by
  let p := u.packing.placement
  have nz : p.wideCount ≠ 0 := by
    have h : p.mixed := mixed
    simp [RecordPlacement.mixed] at h
    exact h.1
  have stride : u.integer.adviceWidth + (if p.interleaved then 1 else 0) =
      p.wordLogStride := (integer_dimensions u).1
  change p.mixed = true at mixed
  cases h : p.interleaved <;>
    simp [RecordPlacement.wordLogStride, h, mixed, nz] at stride <;> rw [stride] <;> rfl

include v in
/-- The column order fills exactly one word of the stride selected at admission. -/
private theorem word_columns :
    let p := u.packing.placement
    let offsets := wordOffsets (2 ^ u.integer.adviceWidth) u.integer.inWord
    offsets.length = 2 ^ p.wordLogStride ∧
    ∀ cell < 2 ^ p.wordLogStride,
      offsets[cell]? = some (if p.interleaved then cell / 2 + cell % 2 * 32 else cell) := by
  intro p offsets
  have stride := (integer_dimensions u).1
  have paired : u.integer.inWord = p.interleaved := (integer_dimensions u).2.2.1
  unfold offsets
  rw [paired]
  rw [paired] at stride
  change u.integer.adviceWidth + (if p.interleaved then 1 else 0) = p.wordLogStride at stride
  rw [← stride]
  cases h : p.interleaved with
  | false =>
    have single (xs : List ℕ) : (xs.flatMap fun x => [x]) = xs := by
      induction xs with
      | nil => rfl
      | cons x xs ih => simp [ih]
    simp only [wordOffsets, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, single,
      List.length_range]
    exact ⟨trivial, fun _ bound => List.getElem?_range bound⟩
  | true =>
    have width := half_width u ((u.admitted v).2.2.2.2.2.2.1.2.2.1 h).1
    simp only [↓reduceIte, pow_succ, width]
    exact ⟨by decide, paired_column⟩

include same v in
/-- The packed shared reader returns the named bit, including the unused upper twins. -/
private theorem shared_bit (rank cell : ℕ) (hr : rank < u.packing.placement.ranks)
    (hc : cell < 2 ^ u.packing.placement.wordLogStride) :
    let p := u.packing.placement
    p.packedBit w p.sharedSpans 0 rank cell =
      u.frame.recordBit straddles integer
        (.integer (.advice rank (if p.interleaved then cell / 2 + cell % 2 * 32 else cell))) := by
  intro p
  have covered : ∃ s ∈ p.sharedSpans, contains s rank cell := by
    unfold RecordPlacement.sharedSpans
    exact covered_span hr hc
  refine packed_entry u table straddles integer same p.sharedSpans 0 rank cell
    (.advice rank (if p.interleaved then cell / 2 + cell % 2 * 32 else cell)) covered ?_
  exact shared_entry p u.frame.logT u.integer (u.frame.integerRanks.map Prod.fst)
    (integer_dimensions u).2.1 rank cell _ hr (word_columns u v).1 ((word_columns u v).2 cell hc)

/-- Retaining the original rank when filtering wide records locates the writer's upper row. -/
private theorem upper_entry (op : MOpcode) (index : ℕ)
    (active : index < u.packing.placement.counts op) (wide : op.width = 64) :
    let p := u.packing.placement
    ((u.frame.integerRanks.map Prod.fst).zipIdx.filter fun pair =>
      decide (32 < Constraints.Run.MOp.width pair.1))[(p.recordRanks op index).2]? =
        some (op, (p.recordRanks op index).1) := by
  intro p
  let keep := fun pair : (MOpcode × ℕ) × ℕ => pair.1.1.width == 64
  let key := fun pair : (MOpcode × ℕ) × ℕ => (pair.1.1, pair.2)
  have mapped : (u.frame.integerRanks.map Prod.fst).zipIdx = u.frame.integerRanks.zipIdx.map key := by
    apply List.ext_getElem <;> simp [key]
  have agrees : (fun pair => decide (32 < Constraints.Run.MOp.width (key pair).1)) = keep := by
    funext pair
    rcases pair with ⟨⟨op, _⟩, _⟩
    cases op <;> rfl
  have entries : (u.frame.integerRanks.zipIdx.filter keep).map Prod.fst =
      wideRecords (canonicalTiles p.counts) := by
    unfold wideRecords
    have order : u.frame.integerRanks = (canonicalTiles p.counts).flatMap tileRecords := by
      rw [PlacedHeader.integerRanks, Admission.shared_tiles, ← counts u]
      rfl
    rw [← order]
    conv_rhs => rw [← List.zipIdx_map_fst 0 u.frame.integerRanks, List.filter_map]
    rfl
  have found := wide_entry p op index active wide
  rw [← entries, List.getElem?_map] at found
  obtain ⟨⟨⟨a, i⟩, rank⟩, hit, eq⟩ := Option.map_eq_some_iff.mp found
  change (a, i) = (op, index) at eq
  obtain ⟨ha, hi⟩ := Prod.mk.inj eq
  subst a i
  have member := (List.mem_filter.mp (List.mem_of_getElem? hit)).1
  have entry : u.frame.integerRanks[rank]? = some (op, index) := List.mem_zipIdx_iff_getElem?.mp member
  have same := rank_entry u active
  have unique : u.frame.integerRanks.Nodup := by
    rw [PlacedHeader.integerRanks, Admission.shared_tiles, ← counts u]
    exact records_nodup _
  obtain ⟨_, left⟩ := List.getElem?_eq_some_iff.mp entry
  obtain ⟨_, right⟩ := List.getElem?_eq_some_iff.mp same
  have atRank := unique.getElem_inj_iff.mp (left.trans right.symm)
  rw [mapped, List.filter_map, Function.comp_def, agrees, List.getElem?_map, hit, Option.map_some]
  exact congrArg (fun r => some (op, r)) atRank

include same v

/-- A high bit in a separate upper word uses the rank among wide records, with no padding gaps. -/
private theorem upper_bit (op : MOpcode) (index cell : ℕ)
    (active : index < u.packing.placement.counts op) (wide : op.width = 64)
    (mixed : u.packing.placement.mixed)
    (plain : u.packing.placement.interleaved = false) (hc : cell < 32) :
    let p := u.packing.placement
    p.packedBit w p.upperSpans p.sharedSpans.length
      (p.recordRanks op index).2 cell =
        u.frame.recordBit straddles integer (.integer (.advice (p.recordRanks op index).1 (32 + cell))) := by
  intro p
  obtain ⟨lookup, valid⟩ := upper_lookup p (u.admitted v)
  have upper : p.upperSpans = Integer.Records.recordSpans p.wideCount (2 ^ 5) := by
    simp [RecordPlacement.upperSpans, show p.mixed = true from mixed,
      show p.interleaved = false from plain]
  have layout : u.integer.upper = some (p.wideCount, 5) := by
    rw [(integer_dimensions u).2.2.2, mixed, plain]
    rfl
  have words : (Spec.recordSpans (List.range u.integer.ranks)).length = p.sharedSpans.length := by
    simp only [Spec.recordSpans, (integer_dimensions u).2.1, shared_spans, List.length_map,
      List.length_range, p]
  have slot := (valid op index active wide).1
  have cell : cell < 2 ^ 5 := lt_of_lt_of_eq hc (by norm_num)
  have entry := congrArg (Option.map Prod.snd) (upper_entry u op index active wide)
  rw [← List.getElem?_map, Option.map_some] at entry
  refine packed_entry u table straddles integer same _ _ _ _ _ ?_ ?_
  · rw [upper]
    exact covered_span slot cell
  intro i span found
  rw [upper] at found
  obtain ⟨names, hit, read⟩ := upper_names _ p.wideCount 32 entry slot cell i span found
  refine ⟨names, ?_, read⟩
  rw [integerCells, List.append_assoc,
    List.getElem?_append_right (by simp only [List.length_map, words]; exact Nat.le_add_right _ _),
    List.length_map, words, Nat.add_sub_cancel_left, layout, half_width u mixed]
  simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [List.getElem?_append_left]
  · exact hit
  · exact (List.getElem?_eq_some_iff.mp hit).choose

/-- The decoder truncates at the opcode width and reads every lower bit from the assigned cell. -/
private theorem advice_read {index : ℕ} {record : Constraints.Run.MRecord}
    (active : index < u.packing.placement.counts record.op)
    (found : (integer.filter fun r => r.op = record.op)[index]? = some record) :
    let p := u.packing.placement
    (p.advice w record.op index).setWidth
      (Constraints.Run.MOp.width record.op) = record.committed.advice := by
  intro p
  let op : MOpcode := record.op
  have entry := rank_entry u active
  have rank := rank_bound u entry
  have stored (i : ℕ) :
      u.frame.recordBit straddles integer (.integer (.advice (p.recordRanks op index).1 i)) =
        record.committed.advice.getLsbD i := by
    simp only [PlacedHeader.recordBit, show u.frame.integerRanks[(p.recordRanks op index).1]? =
      some (op, index) from entry, Option.bind_some, show (integer.filter
      fun r => r.op = op)[index]? = some record from found, Option.any_some]
  apply BitVec.eq_of_getLsbD_eq
  intro bit hb
  have low : bit < op.width := hb
  have width : op.width = 64 ∨ op.width = 32 := by cases op <;> simp [MOpcode.width]
  have bound : bit < 64 := by omega
  rw [BitVec.getLsbD_setWidth, decide_eq_true hb, Bool.true_and,
    advice_cell p w op index bit low]
  by_cases inter : p.interleaved
  · have mixed := ((u.admitted v).2.2.2.2.2.2.1.2.2.1 inter).1
    have stride : p.wordLogStride = 6 := by
      have h : p.mixed = true := mixed
      simp [RecordPlacement.mixed] at h
      simp [RecordPlacement.wordLogStride, h.1, inter]
    rw [ite_eq_left inter, shared_bit u table straddles integer same v _ _ rank
      (by rw [stride]; omega), ite_eq_left inter, stored]
    congr 1
    omega
  rw [ite_eq_right inter]
  by_cases split : p.mixed && decide (32 ≤ bit)
  · obtain ⟨mixed, top⟩ := Bool.and_eq_true_iff.mp split
    have high := of_decide_eq_true top
    have wide : op.width = 64 := by omega
    rw [ite_eq_left split, upper_bit u table straddles integer same v op index _ active wide
      mixed (Bool.eq_false_iff.mpr inter) (by omega), Nat.add_sub_of_le high]
    exact stored bit
  · have fitsCell : bit < 2 ^ p.wordLogStride := by
      by_cases top : 32 ≤ bit
      · have single : p.mixed = false := by simpa [top] using split
        have wide : op.width = 64 := by omega
        have nz : p.wideCount ≠ 0 := positive_wide (u.admitted v) op index active wide
        simp [RecordPlacement.wordLogStride, nz, single, bound]
      · unfold RecordPlacement.wordLogStride
        split <;> omega
    rw [ite_eq_right split, shared_bit u table straddles integer same v _ _ rank fitsCell,
      ite_eq_right inter]
    exact stored bit

/-- The class-local decoder follows the unique cycle pointer and recovers the committed advice. -/
private theorem packed_read {op : MOpcode} {index : ℕ} {record : Constraints.Run.MRecord}
    (active : index < u.packing.placement.counts op) (opcode : record.op = op)
    (found : (integer.filter fun r => r.op = op)[index]? = some record)
    (bound : record.cycle < 2 ^ u.layout.logT) :
    Bridge.packedRecord u.packing w op index =
      record.committed := by
  subst op
  let sheets := w
  have entry := rank_entry u active
  have points := points_to u table straddles integer same entry found bound
  have pointer := pointer_of_points (u.admitted v) sheets record.op index
    ⟨record.cycle, bound⟩ (rank_bound u entry) points
  have advice := advice_read u table straddles integer same v active found
  exact congrArg₂ (fun cycle word => Constraints.Run.CommittedMRecord.mk cycle record.op word)
    (congrArg Fin.val pointer) advice

/-- The packed reader enumerates the committed M records in class order. -/
private theorem decoded
    (lengths : ∀ op, (integer.filter fun r => r.op = op).length = u.layout.layout.counts op)
    (bounded : ∀ record ∈ integer, record.cycle < 2 ^ u.layout.logT) :
    ((Bridge.packedPlan u.packing).geometry.decodeInteger w).Perm
      (integer.map Constraints.Run.MRecord.committed) := by
  apply List.Perm.trans _ ((groupedInteger integer).map Constraints.Run.MRecord.committed)
  apply List.Perm.of_eq
  rw [List.map_flatMap]
  change (MOpcode.all.flatMap fun op => (List.range (u.layout.layout.counts op)).map
      (Bridge.packedRecord u.packing w op)) = _
  apply List.flatMap_congr
  intro op _
  have length : (integer.filter fun r => r.op = op).length = u.layout.layout.counts op :=
    lengths op
  rw [← List.filterMap_eq_map]
  apply filterMapRange _ _ _ _ length.le
  intro i active
  have bound := active.trans_eq length.symm
  have found := List.getElem?_eq_getElem bound
  obtain ⟨member, opcode⟩ := List.mem_filter.mp (List.getElem_mem bound)
  rw [found, Option.map_some]
  exact congrArg some (packed_read u table straddles integer same v
    (active.trans_eq (u.live op).symm) (of_decide_eq_true opcode) found
    (bounded _ member))

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalPacking
