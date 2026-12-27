import BinaryJoltQed.Piop.Integer.Defs.Bigint.Layout
import BinaryJoltQed.Piop.Integer.Proofs.Bigint.RecordVector
import BinaryJoltQed.Piop.Integer.Records.Proofs.Layout.Position

/-!
# The Xbigint plan places logical bits apart

The layout of the Xbigint plan gives every logical bit of a used slot its own position. So the
honest bit vector holds each record's logical bits at its slot's positions.

The proof needs no admission check. The pieces take consecutive bits, so two pieces never share
a position. Inside one piece, a column and a local slot determine the position. Each class's
pieces of a span cover all its logical bits.

## Main statements

* `planLayout_placesBitsApart`: the plan's layout places bits apart, for every widen mask.
* `planLayout_projectBit_logicalVector`: the honest bit vector holds each record at its slot.
* `planLayout_equationsHoldOn_encode`, `planLayout_equationsHoldOn_dummy`: an encoded or a
  padding Xbigint record satisfies its class equations on the honest bit vector.
-/

namespace BinaryJoltQed.Piop.Integer

open Records (dyadicRanges dyadicExponents dyadicStart isPowerOfTwo)
open Ext.Bigint (Call)

/-! ### Consecutive placement -/

/-- A placed piece keeps its area. -/
@[simp] theorem ClassPiece.logArea_withOffset (piece : ClassPiece) (offset : ℕ) :
    ({ piece with offset := offset } : ClassPiece).logArea = piece.logArea := rfl

/-- **A placed piece lies between the start and the end of the placement.** -/
theorem placePieces_bounds : ∀ {start : ℕ} {pieces : List ClassPiece} {piece : ClassPiece},
    piece ∈ placePieces start pieces → start ≤ piece.offset ∧
      piece.offset + 2 ^ piece.logArea ≤
        start + ((placePieces start pieces).map fun p => 2 ^ p.logArea).sum
  | _, [], _, h => by simp [placePieces] at h
  | start, head :: rest, piece, h => by
    simp only [placePieces, List.mem_cons] at h
    rcases h with rfl | h
    · refine ⟨le_rfl, ?_⟩
      show start + 2 ^ head.logArea ≤ start + (2 ^ head.logArea +
        ((placePieces (start + 2 ^ head.logArea) rest).map fun p => 2 ^ p.logArea).sum)
      omega
    · have ih := placePieces_bounds h
      show start ≤ piece.offset ∧ piece.offset + 2 ^ piece.logArea ≤ start + (2 ^ head.logArea +
        ((placePieces (start + 2 ^ head.logArea) rest).map fun p => 2 ^ p.logArea).sum)
      exact ⟨le_trans (Nat.le_add_right _ _) ih.1, by omega⟩

/-- **Two placed pieces that share a position are equal.** The pieces take consecutive bits. -/
theorem placePieces_eq_of_overlap : ∀ {start : ℕ} {pieces : List ClassPiece}
    {piece piece' : ClassPiece} {x : ℕ}, piece ∈ placePieces start pieces →
    piece' ∈ placePieces start pieces → piece.offset ≤ x → x < piece.offset + 2 ^ piece.logArea →
    piece'.offset ≤ x → x < piece'.offset + 2 ^ piece'.logArea → piece = piece'
  | _, [], _, _, _, h, _, _, _, _, _ => by simp [placePieces] at h
  | start, head :: rest, piece, piece', x, h, h', lo, hi, lo', hi' => by
    simp only [placePieces, List.mem_cons] at h h'
    rcases h with rfl | h <;> rcases h' with rfl | h'
    · rfl
    · have := (placePieces_bounds h').1
      change x < start + 2 ^ head.logArea at hi
      omega
    · have := (placePieces_bounds h).1
      change x < start + 2 ^ head.logArea at hi'
      omega
    · exact placePieces_eq_of_overlap h h' lo hi lo' hi'

/-- **Placement keeps each piece's span and columns.** -/
theorem exists_mem_placePieces : ∀ {start : ℕ} {pieces : List ClassPiece} {piece : ClassPiece},
    piece ∈ pieces → ∃ placed ∈ placePieces start pieces, placed.span = piece.span ∧
      placed.firstBit = piece.firstBit ∧ placed.logWidth = piece.logWidth
  | _, [], _, h => by simp at h
  | start, head :: rest, piece, h => by
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨_, List.mem_cons_self .., rfl, rfl, rfl⟩
    · obtain ⟨placed, mem, eq⟩ := exists_mem_placePieces (start := start + 2 ^ head.logArea) h
      exact ⟨placed, List.mem_cons_of_mem _ mem, eq⟩

/-! ### Each span's pieces cover its class's bits -/

/-- **Some piece of a span holds each logical bit of the span's class.** -/
theorem exists_piece_holds (widenMask : ℕ) (span : ClassSpan) {bit : ℕ}
    (hbit : bit < span.cls.logicalBits) :
    ∃ piece ∈ span.pieces widenMask, piece.span = span ∧ piece.firstBit ≤ bit ∧
      bit < piece.firstBit + 2 ^ piece.logWidth := by
  dsimp only [ClassSpan.pieces]
  split
  · exact ⟨_, List.mem_singleton_self _, rfl, Nat.zero_le _,
      by simpa using hbit.trans_le (Nat.le_pow_clog (by decide) _)⟩
  · have mem : bit ∈ List.range span.cls.logicalBits := List.mem_range.mpr hbit
    rw [← Records.LayoutProof.flatMap_dyadicExponents_eq_range] at mem
    obtain ⟨j, hj, hc⟩ := List.mem_flatMap.mp mem
    obtain ⟨c, hcr, rfl⟩ := List.mem_map.mp hc
    refine ⟨⟨span, dyadicStart span.cls.logicalBits j, j, 0⟩, ?_, rfl, Nat.le_add_right _ _,
      by simpa using List.mem_range.mp hcr⟩
    exact List.mem_map.mpr ⟨(dyadicStart _ j, j), List.mem_map.mpr ⟨j, hj, rfl⟩, rfl⟩

/-- **Some piece of the plan holds each logical bit of a span's class.** -/
theorem exists_classPiece_holds {capacities : CatalogueClass → ℕ} (widenMask : ℕ)
    {span : ClassSpan} (hspan : span ∈ classSpans capacities) {bit : ℕ}
    (hbit : bit < span.cls.logicalBits) :
    ∃ piece ∈ classPieces capacities widenMask, piece.holds span bit = true := by
  obtain ⟨piece, mem, hs, lo, hi⟩ := exists_piece_holds widenMask span hbit
  obtain ⟨placed, hp, h1, h2, h3⟩ : ∃ placed ∈ classPieces capacities widenMask,
      placed.span = piece.span ∧ placed.firstBit = piece.firstBit ∧
        placed.logWidth = piece.logWidth :=
    exists_mem_placePieces ((List.mergeSort_perm _ _).mem_iff.mpr
      (List.mem_flatMap.mpr ⟨span, hspan, mem⟩))
  exact ⟨placed, hp, decide_eq_true ⟨h1.trans hs, h2 ▸ lo, h2 ▸ h3 ▸ hi⟩⟩

/-! ### The plan's layout places bits apart -/

/-- **A placed bit of the plan's layout**: the span and the piece that hold it, and its cell. -/
theorem planLayout_bitPosition_eq {capacities : CatalogueClass → ℕ} {widenMask slot bit x : ℕ}
    (h : (planLayout capacities widenMask).bitPosition slot bit = some x) :
    ∃ span ∈ classSpans capacities, span.holds slot = true ∧
      ∃ piece ∈ classPieces capacities widenMask, piece.holds span bit = true ∧
        x = piece.offset + (bit - piece.firstBit) + 2 ^ piece.logWidth * (slot - span.slotBase) := by
  simp only [planLayout, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨span, hs, piece, hp, rfl⟩ := h
  exact ⟨span, List.mem_of_find?_eq_some hs, List.find?_some hs, piece,
    List.mem_of_find?_eq_some hp, List.find?_some hp, rfl⟩

/-- **A placed bit lies inside its piece.** -/
theorem cell_mem_piece {span : ClassSpan} {piece : ClassPiece} {slot bit : ℕ}
    (hs : span.holds slot = true) (hp : piece.holds span bit = true) :
    bit - piece.firstBit < 2 ^ piece.logWidth ∧
      slot - span.slotBase < 2 ^ piece.span.logHeight ∧
      piece.offset + (bit - piece.firstBit) + 2 ^ piece.logWidth * (slot - span.slotBase) <
        piece.offset + 2 ^ piece.logArea := by
  obtain ⟨s1, s2⟩ := of_decide_eq_true hs
  obtain ⟨rfl, p1, p2⟩ := of_decide_eq_true hp
  have hc : bit - piece.firstBit < 2 ^ piece.logWidth := by omega
  have hr : slot - piece.span.slotBase < 2 ^ piece.span.logHeight := by omega
  refine ⟨hc, hr, ?_⟩
  have := Records.LayoutProof.cell_lt hc hr
  rw [ClassPiece.logArea, pow_add]
  omega

/-- **The plan's layout places logical bits apart**, for every widen mask. Each logical bit of a
used slot has a position below $2^n$, and no two bits share one.

No premise is needed. The pieces take consecutive bits, and a column and a local slot determine
a position inside a piece.
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs:515` (`IntegerLayout::check_rectangles`) -/
theorem planLayout_placesBitsApart (capacities : CatalogueClass → ℕ) (widenMask : ℕ) :
    (planLayout capacities widenMask).PlacesBitsApart where
  positioned {slot cls} _ hc bit hbit := by
    simp only [planLayout, Option.map_eq_some_iff] at hc
    obtain ⟨span, hs, rfl⟩ := hc
    have hspan := List.mem_of_find?_eq_some hs
    obtain ⟨piece, hp, hold⟩ := exists_classPiece_holds widenMask hspan hbit
    obtain ⟨found, hf⟩ : ∃ found, (classPieces capacities widenMask).find?
        (ClassPiece.holds span bit) = some found :=
      Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨piece, hp, hold⟩)
    have cell := (cell_mem_piece (List.find?_some hs) (List.find?_some hf)).2.2
    have bound := (placePieces_bounds (List.mem_of_find?_eq_some hf)).2
    refine ⟨found.offset + (bit - found.firstBit) + 2 ^ found.logWidth * (slot - span.slotBase),
      ?_, by simp [planLayout, hs, hf]⟩
    calc _ < found.offset + 2 ^ found.logArea := cell
      _ ≤ classBitCount capacities widenMask := by rw [zero_add] at bound; exact bound
      _ ≤ 2 ^ Nat.clog 2 (classBitCount capacities widenMask) := Nat.le_pow_clog (by decide) _
  apart {slot slot' bit bit' x} _ _ h h' := by
    obtain ⟨span, -, hs, piece, hp, hold, rfl⟩ := planLayout_bitPosition_eq h
    obtain ⟨span', -, hs', piece', hp', hold', he⟩ := planLayout_bitPosition_eq h'
    have c := cell_mem_piece hs hold
    have c' := cell_mem_piece hs' hold'
    have same := placePieces_eq_of_overlap hp hp' (Nat.le_add_right_of_le (Nat.le_add_right _ _))
      c.2.2 (by rw [he]; exact Nat.le_add_right_of_le (Nat.le_add_right _ _))
      (by rw [he]; exact c'.2.2)
    subst same
    obtain ⟨rfl, -, -⟩ := of_decide_eq_true hold
    obtain ⟨hspan, -, -⟩ := of_decide_eq_true hold'
    subst hspan
    obtain ⟨s1, -⟩ := of_decide_eq_true hs
    obtain ⟨s1', -⟩ := of_decide_eq_true hs'
    obtain ⟨-, b1, -⟩ := of_decide_eq_true hold
    obtain ⟨-, b1', -⟩ := of_decide_eq_true hold'
    obtain ⟨hi, hb⟩ := Records.LayoutProof.cell_inj (i := slot - piece.span.slotBase)
      (j := slot' - piece.span.slotBase) c.1 c'.1 (by omega)
    omega

/-- **An admitted plan places logical bits apart.** This is `planLayout_placesBitsApart`; the
admission checks are not needed for it.
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs:515` (`IntegerLayout::check_rectangles`) -/
theorem PlanAdmitted.placesBitsApart {capacities : CatalogueClass → ℕ} {widenMask : ℕ}
    (_ : PlanAdmitted capacities widenMask) : (planLayout capacities widenMask).PlacesBitsApart :=
  planLayout_placesBitsApart capacities widenMask

/-! ### The honest bit vector of the plan -/

/-- **The plan's honest bit vector holds each record at its slot's positions.** Read logical bit
`bit` of a used slot from the honest bit vector. The result is that bit of the slot's record.

The premise `hbit` keeps the bit among the class's logical bits.
`crates/binary-jolt-prover/src/bitz/witness/packed.rs:400` (`PackedLogical::new_bigint`) -/
theorem planLayout_projectBit_logicalVector (capacities : CatalogueClass → ℕ) (widenMask : ℕ)
    (records : (slot : ℕ) → (cls : CatalogueClass) → cls.Record) {slot : ℕ}
    (hs : slot < 2 ^ (planLayout capacities widenMask).logSlots) {cls : CatalogueClass}
    (hc : (planLayout capacities widenMask).slotClass slot = some cls) {bit : ℕ}
    (hbit : bit < cls.logicalBits) :
    (planLayout capacities widenMask).projectBit
        ((planLayout capacities widenMask).logicalVector records) slot bit =
      cls.recordBit (records slot cls) bit :=
  ClassLayout.projectBit_logicalVector (planLayout_placesBitsApart capacities widenMask) records
    hs hc hbit

/-- **A plan slot that holds an encoded Xbigint record satisfies its class equations** on the
honest bit vector.

The premise `h` says the slot's record comes from Rust's encoder.
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::encode` -/
theorem planLayout_equationsHoldOn_encode (capacities : CatalogueClass → ℕ) (widenMask : ℕ)
    (records : (slot : ℕ) → (cls : CatalogueClass) → cls.Record) {slot : ℕ}
    (hs : slot < 2 ^ (planLayout capacities widenMask).logSlots) {call : Call}
    (hc : (planLayout capacities widenMask).slotClass slot = some (.bigint call)) {a b : ℕ}
    (h : Bigint.encode call a b = some (records slot (.bigint call))) :
    (CatalogueClass.bigint call).EquationsHoldOn ((CatalogueClass.bigint call).decodedViews
      ((planLayout capacities widenMask).projectBit
        ((planLayout capacities widenMask).logicalVector records) slot)) :=
  ClassLayout.equationsHoldOn_logicalVector_encode
    (planLayout_placesBitsApart capacities widenMask) records hs hc h

/-- **A plan slot that holds a padding Xbigint record satisfies its class equations** on the
honest bit vector.

The premise `hdummy` says the slot holds the padding record.
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::dummy` -/
theorem planLayout_equationsHoldOn_dummy (capacities : CatalogueClass → ℕ) (widenMask : ℕ)
    (records : (slot : ℕ) → (cls : CatalogueClass) → cls.Record) {slot : ℕ}
    (hs : slot < 2 ^ (planLayout capacities widenMask).logSlots) {call : Call}
    (hc : (planLayout capacities widenMask).slotClass slot = some (.bigint call))
    (hdummy : records slot (.bigint call) = Bigint.dummyRecord call) :
    (CatalogueClass.bigint call).EquationsHoldOn ((CatalogueClass.bigint call).decodedViews
      ((planLayout capacities widenMask).projectBit
        ((planLayout capacities widenMask).logicalVector records) slot)) :=
  ClassLayout.equationsHoldOn_logicalVector_dummy
    (planLayout_placesBitsApart capacities widenMask) records hs hc hdummy

end BinaryJoltQed.Piop.Integer
