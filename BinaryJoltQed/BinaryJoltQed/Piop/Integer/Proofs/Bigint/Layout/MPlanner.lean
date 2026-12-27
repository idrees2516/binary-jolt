import BinaryJoltQed.Piop.Integer.Defs.Bigint.Layout

/-!
# The catalogue planner on M capacities is the M planner

Rust plans an M-only layout with the catalogue planner and zero Xbigint capacities. Lean has
two planners. The M planner is `Records.slotSpansWith` with `Records.optimalWidenMask`. The
catalogue planner is `classSpans`, `classPieces` and `classWidenMask`. This file proves that
the catalogue planner on M capacities gives the M planner's spans, pieces and widen mask, and so
the same class layout. Each M span and piece maps to the catalogue span and piece of its class.

## Main statements

* `classSpans_mCapacities`: the catalogue spans are the M spans.
* `classPieces_mCapacities`: the catalogue pieces are the M pieces.
* `classWidenMask_mCapacities`: the catalogue widen mask is the M widen mask.
* `classSlotCount_mCapacities`, `classBitCount_mCapacities`: the slot and bit counts agree.
* `planLayout_mCapacities`: the catalogue planner's class layout is the M planner's P1 layout as
  a class layout.
-/

namespace BinaryJoltQed.Piop.Integer

open Records (MOpcode SlotSpan BitPiece slotSpansWith optimalWidenMask dyadicRanges
  dyadicExponents isPowerOfTwo setBits rankBefore pieceBefore)

/-- **The catalogue capacities of M capacities**: each M class keeps its capacity, and each
Xbigint class has none.
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs:412` (`IntegerLayout::from_plan`) -/
def mCapacities (capacities : MOpcode → ℕ) : CatalogueClass → ℕ
  | .m op => capacities op
  | .bigint _ => 0

/-- **An M span as a catalogue span**: the same ranks and slots, in the opcode's class. -/
def Records.SlotSpan.toClassSpan (span : SlotSpan) : ClassSpan :=
  ⟨.m span.opcode, span.firstRank, span.logHeight, span.slotBase⟩

/-- **An M piece as a catalogue piece**: the same bits, in the catalogue span. -/
def Records.BitPiece.toClassPiece (piece : BitPiece) : ClassPiece :=
  ⟨piece.span.toClassSpan, piece.firstBit, piece.logWidth, piece.offset⟩

/-- Two opcodes with the same index are equal. -/
theorem MOpcode.index_val_eq_iff {a b : MOpcode} : a.index.val = b.index.val ↔ a = b := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have inj : Function.Injective MOpcode.index := by
    intro x y
    rcases x with x | x <;> rcases y with y | y <;> cases x <;> cases y <;> decide
  exact inj (Fin.ext h)

/-- A count of zero has no dyadic ranges. -/
theorem dyadicRanges_zero : dyadicRanges 0 = [] := by
  simp [dyadicRanges, dyadicExponents, Nat.log2_zero]

/-- An M rank as a catalogue rank. -/
def mRank (rank : MOpcode × ℕ × ℕ) : CatalogueClass × ℕ × ℕ :=
  (.m rank.1, rank.2.1, rank.2.2)

/-- **The catalogue ranks of M capacities are the M ranks**, in the same order. -/
theorem classRanks_mCapacities (capacities : MOpcode → ℕ) :
    classRanks (mCapacities capacities) = (MOpcode.all.flatMap fun opcode =>
      (dyadicRanges (capacities opcode)).map fun (first, log) => (opcode, first, log)).map
        mRank := by
  simp only [classRanks, BitzVersion.catalogue, List.flatMap_append, List.flatMap_map,
    mCapacities, dyadicRanges_zero, List.map_nil, List.map_flatMap, List.map_map]
  have hnil : (bigintCatalogue.flatMap fun _ => ([] : List (CatalogueClass × ℕ × ℕ))) = [] := by
    simp
  rw [hnil, List.append_nil]
  refine List.flatMap_congr fun op _ => List.map_congr_left fun r _ => ?_
  obtain ⟨first, log⟩ := r
  rfl

/-- **Placed spans by position.** The span at position $i$ has the rank at position $i$, and
starts after the heights of the earlier ranks. -/
theorem placeSpans_getElem? : ∀ (base : ℕ) (ranks : List (CatalogueClass × ℕ × ℕ)) (i : ℕ),
    (placeSpans base ranks)[i]? = ranks[i]?.map fun rank =>
      ⟨rank.1, rank.2.1, rank.2.2, base + ((ranks.take i).map fun prior => 2 ^ prior.2.2).sum⟩
  | _, [], _ => rfl
  | base, (cls, first, log) :: rest, 0 => by simp [placeSpans]
  | base, (cls, first, log) :: rest, i + 1 => by
    simp only [placeSpans, List.getElem?_cons_succ, List.take_succ_cons, List.map_cons,
      List.sum_cons, placeSpans_getElem? (base + 2 ^ log) rest i, Nat.add_assoc]

/-- **Placed pieces by position.** The piece at position $i$ is the piece at position $i$, at
the offset after the areas of the earlier pieces. -/
theorem placePieces_getElem? : ∀ (offset : ℕ) (pieces : List ClassPiece) (i : ℕ),
    (placePieces offset pieces)[i]? = pieces[i]?.map fun piece =>
      { piece with
        offset := offset + ((pieces.take i).map fun prior => 2 ^ prior.logArea).sum }
  | _, [], _ => rfl
  | offset, piece :: rest, 0 => by simp [placePieces]
  | offset, piece :: rest, i + 1 => by
    simp only [placePieces, List.getElem?_cons_succ, List.take_succ_cons, List.map_cons,
      List.sum_cons, placePieces_getElem? (offset + 2 ^ piece.logArea) rest i, Nat.add_assoc]

/-- **The catalogue spans of M capacities are the M spans.** Both sort the ranks by decreasing
height, then class, then first rank, and place them from slot zero. An M class's number is its
opcode index.
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs:412` (`IntegerLayout::from_plan`) -/
theorem classSpans_mCapacities (capacities : MOpcode → ℕ) (widenMask : ℕ) :
    classSpans (mCapacities capacities) =
      (slotSpansWith capacities widenMask).spans.map SlotSpan.toClassSpan := by
  have hl : ∀ a b : MOpcode × ℕ × ℕ, rankBefore a b = classRankBefore (mRank a) (mRank b) := by
    intro a b
    simp only [rankBefore, classRankBefore, mRank, CatalogueClass.number, Fin.lt_def,
      MOpcode.index_val_eq_iff]
  unfold classSpans
  rw [classRanks_mCapacities, ← List.map_mergeSort fun a _ b _ => hl a b]
  simp only [slotSpansWith]
  refine List.ext_getElem? fun i => ?_
  rw [placeSpans_getElem?]
  simp only [List.getElem?_map, List.getElem?_zipIdx, Option.map_map]
  congr 1
  funext rank
  obtain ⟨op, first, log⟩ := rank
  simp only [Function.comp_apply, zero_add, ← List.map_take, List.map_map]
  rfl

/-- **The pieces of an M span are the M pieces.** An M class's width and widen bit are its
opcode's. -/
theorem ClassSpan.pieces_toClassSpan (widenMask : ℕ) (span : SlotSpan) :
    span.toClassSpan.pieces widenMask =
      (if isPowerOfTwo span.opcode.integerClass.logicalBits ||
          (widenMask &&& Records.widenBit span.opcode != 0) then
        [(⟨span, 0, Nat.clog 2 span.opcode.integerClass.logicalBits, 0⟩ : BitPiece)]
      else (dyadicRanges span.opcode.integerClass.logicalBits).map fun (first, log) =>
        (⟨span, first, log, 0⟩ : BitPiece)).map BitPiece.toClassPiece := by
  simp only [ClassSpan.pieces, SlotSpan.toClassSpan, CatalogueClass.logicalBits,
    CatalogueClass.widenBit, CatalogueClass.number, Records.widenBit]
  split_ifs with h
  · simp only [h, ↓reduceIte, List.map_cons, List.map_nil]
    rfl
  · simp only [h, Bool.false_eq_true, ↓reduceIte, List.map_map]
    refine List.map_congr_left fun r _ => ?_
    obtain ⟨first, log⟩ := r
    rfl

/-- **The catalogue pieces of M capacities are the M pieces.** Both sort the pieces by
decreasing area, then class, first rank and first bit, and place them from bit zero.
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs:412` (`IntegerLayout::from_plan`) -/
theorem classPieces_mCapacities (capacities : MOpcode → ℕ) (widenMask : ℕ) :
    classPieces (mCapacities capacities) widenMask =
      (slotSpansWith capacities widenMask).pieces.map BitPiece.toClassPiece := by
  have hl : ∀ a b : BitPiece, pieceBefore a b = classPieceBefore a.toClassPiece b.toClassPiece := by
    intro a b
    simp only [pieceBefore, classPieceBefore, BitPiece.toClassPiece, SlotSpan.toClassSpan,
      ClassPiece.logArea, BitPiece.logArea, CatalogueClass.number, Fin.lt_def,
      MOpcode.index_val_eq_iff]
  unfold classPieces
  rw [classSpans_mCapacities capacities widenMask, List.flatMap_map]
  simp only [ClassSpan.pieces_toClassSpan, ← List.map_flatMap]
  rw [← List.map_mergeSort fun a _ b _ => hl a b]
  simp only [slotSpansWith]
  refine List.ext_getElem? fun i => ?_
  rw [placePieces_getElem?]
  simp only [List.getElem?_map, List.getElem?_zipIdx, Option.map_map]
  congr 1
  funext piece
  simp only [Function.comp_apply, zero_add, ← List.map_take, List.map_map]
  rfl

/-- The catalogue slot count of M capacities is the M slot count. -/
theorem classSlotCount_mCapacities (capacities : MOpcode → ℕ) (widenMask : ℕ) :
    classSlotCount (mCapacities capacities) = (slotSpansWith capacities widenMask).equations := by
  rw [classSlotCount, classSpans_mCapacities capacities widenMask, List.map_map]
  rfl

/-- The catalogue bit count of M capacities is the M bit count. -/
theorem classBitCount_mCapacities (capacities : MOpcode → ℕ) (widenMask : ℕ) :
    classBitCount (mCapacities capacities) widenMask =
      (slotSpansWith capacities widenMask).bits := by
  rw [classBitCount, classPieces_mCapacities, List.map_map]
  rfl

/-- Keeping no entry of a list gives the empty list. -/
theorem filterMap_const_none {α β : Type} (l : List α) :
    l.filterMap (fun _ => (none : Option β)) = [] := by
  simp

/-- **The catalogue widen mask of M capacities is the M widen mask.** The Xbigint classes add no
logical bits and offer no widening, and each M class's widen bit is its opcode's.
`crates/binary-jolt-arith/src/family/capacity/slots.rs:58` (`optimal_widen_mask`) -/
theorem classWidenMask_mCapacities (capacities : MOpcode → ℕ) :
    classWidenMask (mCapacities capacities) = optimalWidenMask capacities := by
  unfold classWidenMask optimalWidenMask
  simp only [BitzVersion.catalogue, List.map_append, List.sum_append, List.filterMap_append,
    List.map_map, List.filterMap_map, Function.comp_def, mCapacities, CatalogueClass.logicalBits,
    CatalogueClass.widenBit, CatalogueClass.number, Records.widenBit, Nat.mul_zero,
    List.map_const', List.sum_replicate_nat, Nat.add_zero, true_or,
    ↓reduceIte, filterMap_const_none, List.append_nil]

/-- An M span is determined by its catalogue span. -/
theorem Records.SlotSpan.toClassSpan_inj {s t : SlotSpan} :
    s.toClassSpan = t.toClassSpan ↔ s = t := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  obtain ⟨_, _, _, _⟩ := s
  obtain ⟨_, _, _, _⟩ := t
  simp only [SlotSpan.toClassSpan, ClassSpan.mk.injEq, CatalogueClass.m.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- **The first hit of a search decides the first equal entry.** If entry `i` is the first that
satisfies `q`, the first entry equal to `x` is entry `i` exactly when entry `i` is `x`. -/
theorem findIdx_beq_iff {α : Type} [DecidableEq α] {l : List α} {q : α → Bool} {i : ℕ}
    (h : l.findIdx? q = some i) (x : α) : l.findIdx (· == x) = i ↔ l[i]? = some x := by
  obtain ⟨hi, hq, hmin⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  rw [List.findIdx_eq hi, List.getElem?_eq_getElem hi, Option.some.injEq, beq_iff_eq]
  refine ⟨And.left, fun hx => ⟨hx, fun j hj => Bool.eq_false_iff.mpr fun hjx => hmin j hj ?_⟩⟩
  rw [beq_iff_eq.mp hjx, ← hx]
  exact hq

/-- The entry that a search finds is the entry at the index that a search by an equal test
finds. -/
theorem find?_eq_getElem?_of_findIdx? {α : Type} {l : List α} {p q : α → Bool} {i : ℕ}
    (hpq : ∀ a, p a = q a) (h : l.findIdx? q = some i) : l.find? p = l[i]? := by
  obtain ⟨hi, hq, hmin⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  rw [funext hpq, List.find?_eq_getElem?_findIdx,
    (List.findIdx_eq hi).mpr ⟨hq, fun j hj => Bool.eq_false_iff.mpr (hmin j hj)⟩]

/-- A search by index followed by a lookup is a search. -/
theorem findIdx?_bind_map {α β : Type} (p : α → Bool) (g : α → β) (l : List α) :
    ((l.findIdx? p).bind fun i => l[i]?.map g) = (l.find? p).map g := by
  rw [List.findIdx?_eq_guard_findIdx_lt, List.find?_eq_getElem?_findIdx]
  by_cases h : l.findIdx p < l.length
  · simp [Option.guard, h]
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt h)]
    simp [Option.guard, h]

/-- **The catalogue planner's layout on M capacities is the M planner's layout.** The slot and
bit counts, the blocks, the class of each slot and the position of each logical bit agree, for
every live count.
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs:412` (`IntegerLayout::from_plan`) -/
theorem planLayout_mCapacities (capacities counts : MOpcode → ℕ) (widenMask : ℕ) :
    planLayout (mCapacities capacities) widenMask =
      (Records.p1Layout capacities counts widenMask).toClassLayout := by
  unfold planLayout Records.MLayout.toClassLayout
  rw [classSlotCount_mCapacities capacities widenMask,
    classBitCount_mCapacities capacities widenMask, classSpans_mCapacities capacities widenMask,
    classPieces_mCapacities capacities widenMask]
  simp only [Records.p1Layout, Records.MLayout.slotRecord, ClassLayout.mk.injEq, List.map_map,
    List.find?_map, List.findIdx?_map, List.getElem?_map, true_and]
  refine ⟨rfl, funext fun slot => ?_, funext fun slot => funext fun bit => ?_⟩
  · simp only [Option.map_map, Option.map_bind, Function.comp_def]
    rw [findIdx?_bind_map]
    rfl
  · dsimp only [Records.MLayout.bitPosition]
    simp only [List.findIdx?_map, List.getElem?_map, List.find?_map, Function.comp_def]
    split
    · rename_i heq
      rw [(List.find?_eq_none (p := fun x : SlotSpan => ClassSpan.holds slot x.toClassSpan)).mpr
        fun x hx => Bool.eq_false_iff.mp (List.findIdx?_eq_none_iff.mp heq x hx)]
      rfl
    · rename_i index heq
      obtain ⟨hi, -, -⟩ := List.findIdx?_eq_some_iff_getElem.mp heq
      rw [find?_eq_getElem?_of_findIdx?
        (p := fun x : SlotSpan => ClassSpan.holds slot x.toClassSpan) (fun _ => rfl) heq,
        List.getElem?_eq_getElem hi]
      have hpred : ∀ piece : BitPiece,
          ClassPiece.holds (slotSpansWith capacities widenMask).spans[index].toClassSpan bit
              piece.toClassPiece =
            decide ((slotSpansWith capacities widenMask).spans.findIdx (· == piece.span) = index ∧
              piece.firstBit ≤ bit ∧ bit < piece.firstBit + 2 ^ piece.logWidth) := by
        intro piece
        simp only [ClassPiece.holds, BitPiece.toClassPiece, SlotSpan.toClassSpan_inj,
          findIdx_beq_iff heq, List.getElem?_eq_getElem hi, Option.some.injEq, eq_comm]
      simp only [Option.map_some, Option.bind_some, Option.map_map, hpred]
      rfl

end BinaryJoltQed.Piop.Integer
