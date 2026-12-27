import BinaryJoltQed.Piop.Integer.Records.Proofs.SourceOrder

/-!
# Decoder pieces from the block structure alone

The decoder inventory of a sparse plan lists the quotient and the gap of each remainder class
whenever its blocks and placement are those that its capacities determine. The proof reads
neither the slot and bit exponents nor the capacity bounds nor the choice of widen mask, so it
applies to a layout that fails admission, such as the one bound to the joint plan's M form.

## Main definitions

* `MLayout.BlocksPlaced`: the blocks and placement are the P1 ones of the capacities under some
  widen mask, or the shared blocks are the class blocks.

## Main results

* `LeafProof.parts_of_placed`: the decoder pieces of each class block, in order.
-/

namespace BinaryJoltQed.Piop.Integer.Records

/-- **The layout's blocks and placement are those of its capacities.** A P1 layout has the rank
spans and rectangles of its capacities and live counts under some widen mask. A shared layout
has one block per reserved class. The slot and bit exponents, the capacity bounds and the
optimality of the widen mask are not constrained.
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs::IntegerLayout::from_bigint_plan`,
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs::IntegerLayout::from_shared` -/
def MLayout.BlocksPlaced (layout : MLayout) : Prop :=
  match layout.placement with
  | .perClass _ => ∃ widenMask,
      layout.blocks = (p1Layout layout.capacities layout.counts widenMask).blocks ∧
      layout.placement = (p1Layout layout.capacities layout.counts widenMask).placement
  | .shared _ _ => layout.blocks = layout.classBlocks

/-- An admitted layout has the blocks and placement of its capacities. -/
theorem MLayout.Admitted.blocksPlaced {layout : MLayout} (ha : layout.Admitted) :
    layout.BlocksPlaced := by
  have h := ha.2.2
  unfold MLayout.BlocksPlaced
  cases hp : layout.placement with
  | perClass rs =>
    rw [hp] at h
    obtain ⟨mask, _, same⟩ := h
    refine ⟨mask, congrArg MLayout.blocks same, ?_⟩
    rw [← hp]
    exact congrArg MLayout.placement same
  | shared w ts =>
    rw [hp] at h
    exact h.1

namespace LeafProof

open LayoutProof

/-- The class scan and the span scan visit the same opcodes, for a layout whose blocks are
those of its capacities.
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs::IntegerLayout::packed` -/
theorem class_opcodes_of_placed {l : MLayout} (placed : l.BlocksPlaced) (op : MOpcode) :
    op ∈ l.blocks.map Block.opcode ↔ op ∈ l.classBlocks.map Block.opcode := by
  have h := placed
  unfold MLayout.BlocksPlaced at h
  cases hp : l.placement with
  | shared w ts =>
    rw [hp] at h
    rw [h]
  | perClass rs =>
    rw [hp] at h
    obtain ⟨mask, same, _⟩ := h
    let caps := l.capacities
    let ranks := MOpcode.all.flatMap fun opcode =>
      (dyadicRanges (caps opcode)).map fun (first, log) => (opcode, first, log)
    have order : (l.blocks.map Block.opcode).Perm (ranks.map Prod.fst) := by
      rw [same]
      simp only [p1Layout, slotSpansWith, List.map_map, Function.comp_def]
      refine List.Perm.trans ?_ ((List.mergeSort_perm ranks rankBefore).map Prod.fst)
      conv_rhs => rw [← List.zipIdx_map_fst 0 (ranks.mergeSort rankBefore), List.map_map]
      exact List.Perm.refl _
    rw [order.mem_iff]
    have nonempty : (∃ range, range ∈ dyadicRanges (caps op)) ↔ caps op ≠ 0 := by
      constructor
      · rintro ⟨x, hx⟩ zero
        simp [zero, dyadicRanges, dyadicExponents] at hx
      · intro pos
        apply List.exists_mem_of_ne_nil
        intro empty
        have ranges := flatMap_dyadicExponents_eq_range (caps op)
        have none : dyadicExponents (caps op) = [] := List.map_eq_nil_iff.mp empty
        simp [none, pos] at ranges
    have classes : op ∈ l.classBlocks.map Block.opcode ↔ caps op ≠ 0 := by
      simp [MLayout.classBlocks, Function.comp_def, catalog_mem, caps]
    rw [classes, ← nonempty]
    constructor
    · intro member
      obtain ⟨⟨o, a, b⟩, hm, rfl⟩ := List.mem_map.mp member
      obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp hm
      obtain ⟨⟨x,y⟩, hx, he⟩ := List.mem_map.mp hc
      cases he
      exact ⟨_, hx⟩
    · rintro ⟨⟨x, y⟩, hxy⟩
      exact List.mem_map.mpr ⟨(op, x, y), List.mem_flatMap.mpr
        ⟨op, catalog_mem op, List.mem_map.mpr ⟨(x, y), hxy, rfl⟩⟩, rfl⟩

open private span_parts from BinaryJoltQed.Piop.Integer.Records.Proofs.Layout.Geometry in
/-- A block's local rectangles have a fixed order, for a P1 layout whose blocks and rectangles
are those of its capacities under some widen mask.
`crates/binary-jolt-arith/src/family/capacity/slots.rs::SlotSpans::with_widen_mask` -/
theorem local_parts_of_placed {l : MLayout} {rs : List Rectangle}
    (hp : l.placement = .perClass rs) (placed : l.BlocksPlaced) {i : ℕ} {b : Block}
    (get : l.blocks[i]? = some b) :
    ∃ split, partsOf i rs = classParts b.opcode.integerClass.logicalBits split := by
  have h := placed
  unfold MLayout.BlocksPlaced at h
  rw [hp] at h
  obtain ⟨mask, blocks, place⟩ := h
  rw [blocks] at get
  generalize l.capacities = caps at get place
  generalize l.counts = counts at get place
  unfold p1Layout at place get
  simp only [List.getElem?_map] at get
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp get
  cases place
  simp only [partsOf, List.filter_map, List.map_map, Function.comp_def]
  exact span_parts caps mask i a ha

open private filter_collect filter_columns rank_pos catalog_parts
  from BinaryJoltQed.Piop.Integer.Records.Proofs.SourceOrder in
/-- Only the span starting at rank zero contributes to the class catalogue, for a layout whose
blocks and placement are those of its capacities.
`crates/binary-jolt-verifier/src/bitz/leaves/compile/sizes.rs::original_sizes` -/
theorem by_opcode_of_placed {l : MLayout} (placed : l.BlocksPlaced) {b : Block}
    (hb : b ∈ l.blocks) :
    l.originalClasses.filter (fun entry => decide (entry.1 = b.opcode)) = catalog b.opcode := by
  have nd := class_keys l
  unfold MLayout.originalClasses
  cases hp : l.placement with
  | perClass rs =>
    obtain ⟨i, first, get, same, zero⟩ := first_block (l := l)
      (List.mem_map_of_mem (f := Block.opcode) hb)
    obtain ⟨split, localEq⟩ := local_parts_of_placed hp placed get
    rw [same] at localEq
    have scan (rects : List Rectangle) :
        (((rects.filter fun r => l.rankStarts.getD r.block 0 == 0).flatMap fun r =>
          match l.blocks[r.block]? with
          | none => []
          | some a => a.opcode.columnClasses r.firstBit (2 ^ r.logWidth)).filter
            (fun entry => decide (entry.1 = b.opcode))) =
          (partsOf i rects).flatMap fun p => b.opcode.columnClasses p.1 (2 ^ p.2) := by
      induction rects with
      | nil => rfl
      | cons r rects ih =>
        unfold partsOf at *
        simp only [List.filter_cons, beq_iff_eq, decide_eq_true_eq]
        by_cases eq : r.block = i
        · simp only [eq, zero, ↓reduceIte, List.flatMap_cons, List.filter_append, get,
            filter_columns, same, List.map_cons, ih]
        by_cases start : l.rankStarts.getD r.block 0 = 0
        · have ne : ∀ a, l.blocks[r.block]? = some a → a.opcode ≠ b.opcode := by
            intro a h e
            rcases lt_or_gt_of_ne eq with lt | gt
            · exact (rank_pos hp h get (e.trans same.symm) lt).ne' zero
            · exact (rank_pos hp get h (same.trans e.symm) gt).ne' start
          cases found : l.blocks[r.block]? with
          | none =>
            simp only [eq, start, found, ↓reduceIte, List.flatMap_cons, List.nil_append, ih]
          | some a => simp only [eq, start, found, ↓reduceIte, List.flatMap_cons,
              List.filter_append, filter_columns, ne _ found, List.nil_append, ih]
        · simp only [start, eq, ↓reduceIte, ih]
    dsimp only
    rw [← collect, filter_collect]
    erw [scan rs, localEq]
    exact catalog_parts _ _
  | shared w ts =>
    have h := placed
    unfold MLayout.BlocksPlaced at h
    rw [hp] at h
    rw [← h] at nd
    have only (bs : List Block) (hnd : (bs.map Block.opcode).Nodup) (mem : b ∈ bs) :
        ((bs.flatMap fun a => a.opcode.columnClasses 0 a.opcode.integerClass.logicalBits).filter
          fun entry => decide (entry.1 = b.opcode)) =
          b.opcode.columnClasses 0 b.opcode.integerClass.logicalBits := by
      induction bs with
      | nil => contradiction
      | cons a bs ih =>
        obtain ⟨out, tail⟩ := List.nodup_cons.mp hnd
        rw [List.flatMap_cons, List.filter_append, filter_columns]
        rcases List.mem_cons.mp mem with rfl | mem
        · rw [List.filter_flatMap, List.flatMap_eq_nil_iff.mpr]
          · simp
          intro c hc
          rw [filter_columns, ite_eq_right]
          exact fun e => out (List.mem_map.mpr ⟨c, hc, e⟩)
        · have ne : a.opcode ≠ b.opcode := fun e => out (List.mem_map.mpr ⟨b, mem, e.symm⟩)
          rw [ite_eq_right ne, List.nil_append, ih tail mem]
    dsimp only
    rw [← collect, filter_collect, only _ nd hb]
    rfl

open private catalog_decoder from BinaryJoltQed.Piop.Integer.Records.Proofs.SourceOrder in
/-- **Each class block has its decoder pieces, in order**, for a sparse plan whose layout has the
blocks and placement of its capacities: the quotient and the gap for a remainder class, none
otherwise. Unlike `parts`, sparse admission is not assumed.
`crates/binary-jolt-verifier/src/bitz/leaves/compile/sizes.rs::original_sizes`,
`crates/binary-jolt-verifier/src/bitz/sparse.rs::SparseGeometry::new` -/
theorem parts_of_placed {p : SparsePlan} (placed : p.layout.BlocksPlaced) {b : Block}
    (hb : b ∈ p.layout.classBlocks) :
    (p.shape.piecesOf b.opcode).map DecoderSource.part =
      if SparseShape.hasDecoder b.opcode then [.quotient, .gap] else [] := by
  obtain ⟨span, hs, eq⟩ := List.mem_map.mp ((class_opcodes_of_placed placed b.opcode).mpr
    (List.mem_map_of_mem (f := Block.opcode) hb))
  have scan := by_opcode_of_placed placed hs
  rw [eq] at scan
  rw [← catalog_decoder, ← scan]
  change ((p.layout.decoderInventory.filter _).map _) = _
  unfold MLayout.decoderInventory
  generalize p.layout.originalClasses = xs
  generalize 0 = start
  induction xs generalizing start with
  | nil => rfl
  | cons e xs ih =>
    rcases e with ⟨op, _ | part⟩ <;> by_cases eq : op = b.opcode <;>
      simp [List.zipIdx_cons, List.filterMap_cons, partOf, eq, ih]

end LeafProof

end BinaryJoltQed.Piop.Integer.Records
