import BinaryJoltQed.Piop.Integer.Proofs.Bigint.Layout.Packing
import BinaryJoltQed.Piop.Integer.Proofs.Bigint.LayoutXbigint

/-!
# Rust's Xbigint layout reads each live record bit once

The classes of an Xbigint call in Rust's layout of the plan read the record's words in bit
order: the RAM words through the two native classes at their offsets, then each advice word,
then the scalar bit of `MULMOD`. So together they read every logical bit of every live record
once. The plan places bits apart (`planLayout_placesBitsApart`), and a slot holds one rank of one
class, so no two read bits share a place. Hence the classes read each bit of the live records'
region once and no other bit (`XbigintLayout.Covers`).

## Main definitions

* `planXbigintRegion`: the places of the live Xbigint records' logical bits.

## Main statements

* `planXbigintLayout_classes_sum`: a call's classes read its live records' logical bits.
* `planXbigintPosition_inj`: no two record bits share a place.
* `planXbigintLayout_covers`: Rust's layout covers the region.
* `classPieces_filter_span`: a span's rectangles, in the layout's order, are its pieces in order.
-/

namespace BinaryJoltQed.Piop.Integer

open Ext.Bigint (Call)
open BF128Ghash

/-- **The tiles of a record of `bits` logical bits**: its 64-bit words from bit zero, then the
bits left after them. -/
def xbigintTiles (bits : ℕ) : List (ℕ × ℕ) :=
  (List.range (bits / 64)).map (fun k => (64 * k, 64)) ++
    if bits % 64 = 0 then [] else [(64 * (bits / 64), bits % 64)]

/-- **The chunks a class reads**, as ordinal, first bit and width: its own chunk for an advice
class, and each word of its side at the word offsets `offsets` for a native class. -/
def XbigintLeafClass.reads (offsets : ℕ → XbigintRamSide → List ℕ) :
    XbigintLeafClass → List (ℕ × ℕ × ℕ)
  | .advice ordinal firstBit bits => [(ordinal, firstBit, bits.width)]
  | .native ordinal side => (offsets ordinal side).map fun k => (ordinal, 64 * k, 64)

/-- The chunks that each call's classes read are its tiles. -/
private theorem reads_eq : ∀ flavour : Fin 10,
    (mergeClassRuns (((xbigintChunksBetween (xbigintRamBits (Ports.bigintCall flavour)) 0
        (Bigint.logicalBits (Ports.bigintCall flavour))).getD []).map
        (XbigintChunk.leafClass flavour.val))).flatMap
      (XbigintLeafClass.reads xbigintLayoutOffsets) =
      (xbigintTiles (Bigint.logicalBits (Ports.bigintCall flavour))).map
        fun tile => (flavour.val, tile) := by
  decide

/-- A list of sums over one set is the sum over the set of the lists. -/
private theorem list_sum_finset_sum {α : Type} (l : List α) (s : Finset ℕ)
    (g : ℕ → α → ConcreteBF128Ghash) :
    (l.map fun a => ∑ r ∈ s, g r a).sum = ∑ r ∈ s, (l.map (g r)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Finset.sum_add_distrib]

/-- The sum over a list's chunks of their sums is the sum over the flattened list. -/
private theorem sum_map_flatMap {α β : Type} (l : List α) (f : α → List β)
    (g : β → ConcreteBF128Ghash) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-- **The tiles of a record read each of its bits once.** -/
theorem sum_xbigintTiles (g : ℕ → ConcreteBF128Ghash) (bits : ℕ) :
    ((xbigintTiles bits).map fun tile => ∑ i ∈ Finset.range tile.2, g (tile.1 + i)).sum =
      ∑ i ∈ Finset.range bits, g i := by
  have words : ∀ q, (((List.range q).map fun k => (64 * k, 64)).map
      fun tile : ℕ × ℕ => ∑ i ∈ Finset.range tile.2, g (tile.1 + i)).sum =
        ∑ i ∈ Finset.range (64 * q), g i := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [List.range_succ, List.map_append, List.map_append, List.sum_append, ih,
        Nat.mul_succ, Finset.sum_range_add]
      simp
  conv_rhs => rw [← Nat.div_add_mod bits 64]
  rw [xbigintTiles, List.map_append, List.sum_append, words, Finset.sum_range_add]
  split
  · rename_i h
    simp [h]
  · simp

namespace XbigintLayout

variable {logBits : ℕ} (layout : XbigintLayout logBits)

/-- A class's pairing is the sum of the chunks it reads. -/
theorem classSum_eq_reads (f : Fin (2 ^ logBits) → ConcreteBF128Ghash)
    (cls : XbigintLeafClass) :
    layout.classSum f cls = ((cls.reads layout.offsets).map fun read =>
      layout.chunk f read.1 read.2.1 read.2.2).sum := by
  cases cls <;> simp [classSum, XbigintLeafClass.reads, Function.comp_def]

end XbigintLayout

variable {capacities counts : CatalogueClass → ℕ} {widenMask logBits : ℕ}

/-- The class ordinal of the call of a flavour index is the index. -/
private theorem xbigintCallOf?_val (flavour : Fin 10) :
    xbigintCallOf? flavour.val = some (Ports.bigintCall flavour) := by
  simp [xbigintCallOf?]

/-- **A call's classes read its live records' logical bits**: in Rust's layout of the plan, the
pairings of an Xbigint call's classes with a functional sum to its pairing with every logical
bit of every live record of the call. -/
theorem planXbigintLayout_classes_sum (f : Fin (2 ^ logBits) →
    ConcreteBF128Ghash) (call : Call) :
    ((xbigintClasses widenMask call).map
        ((planXbigintLayout capacities counts widenMask logBits).classSum f)).sum =
      ∑ record ∈ Finset.range (counts (.bigint call)),
        ∑ bit ∈ Finset.range (Bigint.logicalBits call),
          XbigintLayout.pick f
            (planXbigintPosition capacities widenMask logBits (xbigintOrdinal call) record
              bit) := by
  obtain ⟨flavour, rfl⟩ : ∃ flavour, call = Ports.bigintCall flavour :=
    ⟨_, (Ports.bigintCall_bigintFlavour call).symm⟩
  have ordinal : xbigintOrdinal (Ports.bigintCall flavour) = flavour.val := by
    simp [xbigintOrdinal]
  have reads : (planXbigintLayout capacities counts widenMask logBits).classSum f = fun cls =>
      ((cls.reads xbigintLayoutOffsets).map fun read =>
        (planXbigintLayout capacities counts widenMask logBits).chunk f read.1 read.2.1
          read.2.2).sum :=
    funext (XbigintLayout.classSum_eq_reads _ f)
  rw [reads, ← sum_map_flatMap, xbigintClasses, xbigintChunks_eq, ordinal]
  erw [reads_eq flavour]
  rw [List.map_map]
  simp only [Function.comp_def, XbigintLayout.chunk]
  rw [list_sum_finset_sum]
  have count : (planXbigintLayout capacities counts widenMask logBits).count flavour.val =
      counts (.bigint (Ports.bigintCall flavour)) := by
    simp [planXbigintLayout, xbigintCallOf?_val]
  rw [count]
  refine Finset.sum_congr rfl fun record _ => ?_
  exact sum_xbigintTiles (fun bit => XbigintLayout.pick f
    (planXbigintPosition capacities widenMask logBits flavour.val record bit)) _

/-- **A placed record bit**: its call, the span that holds its rank and its place in the slot. -/
theorem planXbigintPosition_eq_some {ordinal record bit : ℕ}
    {index : Fin (2 ^ logBits)}
    (h : planXbigintPosition capacities widenMask logBits ordinal record bit = some index) :
    ∃ flavour : Fin 10, flavour.val = ordinal ∧ ∃ span ∈ classSpans capacities,
      span.cls = .bigint (Ports.bigintCall flavour) ∧ span.firstRank ≤ record ∧
        record - span.firstRank < 2 ^ span.logHeight ∧
        (planLayout capacities widenMask).bitPosition
          (span.slotBase + (record - span.firstRank)) bit = some index.val := by
  have hv := congrArg (Option.map Fin.val) h
  rw [planXbigintPosition_map_val, Option.map_some] at hv
  unfold xbigintCallOf? at hv
  split at hv
  · rename_i hlt
    simp only [Option.bind_some, Option.bind_eq_some_iff, planRankSlot, Option.map_eq_some_iff]
      at hv
    obtain ⟨slot, ⟨span, hspan, rfl⟩, position, hp, hin⟩ := hv
    have found := List.find?_some hspan
    simp only [decide_eq_true_eq] at found
    obtain ⟨hcls, hlo, hhi⟩ := found
    split at hin
    · cases hin
      exact ⟨⟨ordinal, hlt⟩, rfl, span, List.mem_of_find?_eq_some hspan, hcls, hlo, by omega,
        hp⟩
    · cases hin
  · cases hv

/-- **No two record bits share a place** in Rust's layout of the plan: the plan places bits of
slots apart, and a slot holds one rank of one class. -/
theorem planXbigintPosition_inj {ordinal ordinal' record record' bit bit' : ℕ}
    {index : Fin (2 ^ logBits)}
    (h : planXbigintPosition capacities widenMask logBits ordinal record bit = some index)
    (h' : planXbigintPosition capacities widenMask logBits ordinal' record' bit' = some index) :
    ordinal = ordinal' ∧ record = record' ∧ bit = bit' := by
  obtain ⟨flavour, rfl, span, hspan, hcls, hlo, hhi, hp⟩ := planXbigintPosition_eq_some h
  obtain ⟨flavour', rfl, span', hspan', hcls', hlo', hhi', hp'⟩ :=
    planXbigintPosition_eq_some h'
  obtain ⟨hslot, rfl⟩ := (planLayout_placesBitsApart capacities widenMask).apart
    (slot_lt_of_span hspan hhi) (slot_lt_of_span hspan' hhi') hp hp'
  have holds : span.holds (span.slotBase + (record - span.firstRank)) = true :=
    decide_eq_true ⟨Nat.le_add_right _ _, by omega⟩
  have holds' : span'.holds (span.slotBase + (record - span.firstRank)) = true := by
    rw [hslot]
    exact decide_eq_true ⟨Nat.le_add_right _ _, by omega⟩
  have same := (classSpans_find_eq hspan holds).symm.trans (classSpans_find_eq hspan' holds')
  cases same
  rw [hcls, CatalogueClass.bigint.injEq] at hcls'
  have flavours := congrArg Ports.bigintFlavour hcls'
  simp only [Ports.bigintFlavour_bigintCall] at flavours
  subst flavours
  exact ⟨rfl, by omega, rfl⟩

open Classical in
/-- **The region of Rust's Xbigint layout**: the places of the logical bits of the live records
of the plan's Xbigint calls. -/
noncomputable def planXbigintRegion (capacities counts : CatalogueClass → ℕ)
    (widenMask logBits : ℕ) :
    Finset (Fin (2 ^ logBits)) :=
  Finset.univ.filter fun index => ∃ call ∈ planXbigintCalls capacities,
    ∃ record < counts (.bigint call), ∃ bit < Bigint.logicalBits call,
      planXbigintPosition capacities widenMask logBits (xbigintOrdinal call) record bit = some index

/-- The unit functional at a place picks one at that place. -/
private theorem pick_unit {logBits : ℕ} (index : Fin (2 ^ logBits))
    (place : Option (Fin (2 ^ logBits))) :
    XbigintLayout.pick (fun position => if position = index then 1 else 0) place =
      if place = some index then 1 else 0 := by
  cases place with
  | none => rfl
  | some position => simp [XbigintLayout.pick]

/-- Distinct calls have distinct class ordinals. -/
private theorem xbigintOrdinal_inj {call call' : Call}
    (h : xbigintOrdinal call = xbigintOrdinal call') : call = call' := by
  rw [← Ports.bigintCall_bigintFlavour call, ← Ports.bigintCall_bigintFlavour call',
    Fin.ext h]

/-- **Rust's Xbigint layout covers its region** (`XbigintLayout.Covers`): its classes read each
place of a live record's logical bit once and no other place. No premise is needed: a call's
classes read each of its live records' bits once (`planXbigintLayout_classes_sum`), and no two
record bits share a place (`planXbigintPosition_inj`).
`crates/binary-jolt-verifier/src/bitz/leaves/compile.rs:130-162` (`BigintChunk::for_rectangle`),
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs:515` (`IntegerLayout::check_rectangles`) -/
theorem planXbigintLayout_covers (capacities counts : CatalogueClass → ℕ)
    (widenMask logBits : ℕ) :
    (planXbigintLayout capacities counts widenMask logBits).Covers
      (planXbigintRegion capacities counts widenMask logBits) := by
  intro index
  simp only [List.get_eq_getElem, Fin.sum_univ_fun_getElem]
  rw [show (planXbigintLayout capacities counts widenMask logBits).classes =
    (planXbigintCalls capacities).flatMap (xbigintClasses widenMask) from rfl,
    sum_map_flatMap]
  simp only [planXbigintLayout_classes_sum, pick_unit]
  have nodup : (planXbigintCalls capacities).Nodup :=
    List.Nodup.filter _ (by decide)
  rw [← List.sum_toFinset _ nodup]
  split
  · rename_i hin
    obtain ⟨call, hcall, record, hrecord, bit, hbit, hpos⟩ := (Finset.mem_filter.1 hin).2
    rw [Finset.sum_eq_single_of_mem call (List.mem_toFinset.2 hcall)]
    · rw [Finset.sum_eq_single_of_mem record (Finset.mem_range.2 hrecord),
        Finset.sum_eq_single_of_mem bit (Finset.mem_range.2 hbit), ite_eq_left hpos]
      · intro other _ hne
        rw [ite_eq_right]
        intro hother
        exact hne (planXbigintPosition_inj hother hpos).2.2
      · intro other _ hne
        refine Finset.sum_eq_zero fun b _ => ite_eq_right fun hother => hne ?_
        exact (planXbigintPosition_inj hother hpos).2.1
    · intro other _ hne
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun b _ =>
        ite_eq_right fun hother => ?_
      exact hne (xbigintOrdinal_inj (planXbigintPosition_inj hother hpos).1)
  · rename_i hout
    refine Finset.sum_eq_zero fun call hcall => Finset.sum_eq_zero fun record hrecord =>
      Finset.sum_eq_zero fun bit hbit => ite_eq_right fun hpos => hout ?_
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, call, List.mem_toFinset.1 hcall, record,
      Finset.mem_range.1 hrecord, bit, Finset.mem_range.1 hbit, hpos⟩

/-! ### The order of a span's rectangles -/

/-- **Placement keeps each piece's span and columns**, in order. -/
theorem placePieces_map : ∀ (start : ℕ) (pieces : List ClassPiece),
    (placePieces start pieces).map (fun p => (p.span, p.firstBit, p.logWidth)) =
      pieces.map fun p => (p.span, p.firstBit, p.logWidth)
  | _, [] => rfl
  | start, head :: rest =>
    congrArg₂ List.cons rfl (placePieces_map (start + 2 ^ head.logArea) rest)

/-- **The sorted pieces are in Rust's order.** -/
theorem pairwise_sortedPieces (pieces : List ClassPiece) :
    (pieces.mergeSort classPieceBefore).Pairwise fun a b => classPieceBefore a b = true :=
  List.pairwise_mergeSort
    (fun a b c hab hbc => by
      simp only [classPieceBefore, decide_eq_true_eq] at hab hbc ⊢
      omega)
    (fun a b => by
      simp only [classPieceBefore, Bool.or_eq_true, decide_eq_true_eq]
      omega)
    pieces

/-- A piece of a span, before placement, starts at bit zero of the bit vector. -/
private theorem offset_of_mem_pieces {widenMask : ℕ} {span : ClassSpan} {piece : ClassPiece}
    (h : piece ∈ span.pieces widenMask) : piece.offset = 0 := by
  dsimp only [ClassSpan.pieces] at h
  split at h
  · rw [List.mem_singleton] at h
    subst h
    rfl
  · obtain ⟨⟨_, _⟩, -, rfl⟩ := List.mem_map.mp h
    rfl

/-- **One span's pieces are in Rust's order**: widest first. -/
private theorem pieces_pairwise_before (widenMask : ℕ) (span : ClassSpan) :
    (span.pieces widenMask).Pairwise fun a b => classPieceBefore a b = true := by
  dsimp only [ClassSpan.pieces]
  split
  · exact List.pairwise_singleton _ _
  · rw [List.pairwise_map, Records.dyadicRanges, List.pairwise_map]
    refine (dyadicExponents_pairwise _).imp fun {a b} hab => ?_
    simp only [classPieceBefore, ClassPiece.logArea, decide_eq_true_eq]
    omega

/-- The pieces of distinct spans, filtered to one span, are that span's pieces. -/
private theorem flatMap_filter_span {widenMask : ℕ} {span : ClassSpan} :
    ∀ {spans : List ClassSpan}, spans.Nodup → span ∈ spans →
      (spans.flatMap (ClassSpan.pieces widenMask)).filter (fun p => decide (p.span = span)) =
        span.pieces widenMask
  | [], _, h => absurd h List.not_mem_nil
  | a :: t, nd, h => by
    obtain ⟨hat, ndt⟩ := List.nodup_cons.1 nd
    rw [List.flatMap_cons, List.filter_append]
    by_cases ha : a = span
    · subst ha
      rw [List.filter_eq_self.2 fun p hp => decide_eq_true (ClassSpan.span_of_mem_pieces hp),
        List.filter_eq_nil_iff.2 fun p hp he => ?_, List.append_nil]
      obtain ⟨s, hs, hps⟩ := List.mem_flatMap.1 hp
      exact hat ((ClassSpan.span_of_mem_pieces hps).symm.trans (of_decide_eq_true he) ▸ hs)
    · rw [List.filter_eq_nil_iff.2 fun p hp he =>
        ha ((ClassSpan.span_of_mem_pieces hp).symm.trans (of_decide_eq_true he)),
        List.nil_append]
      exact flatMap_filter_span ndt ((List.mem_cons.1 h).resolve_left fun e => ha e.symm)

/-- The columns of a span's pieces depend only on its class. -/
private theorem pieces_columns (widenMask : ℕ) (span : ClassSpan) :
    (span.pieces widenMask).map (fun p => (p.firstBit, p.logWidth)) =
      ((⟨span.cls, 0, 0, 0⟩ : ClassSpan).pieces widenMask).map
        fun p => (p.firstBit, p.logWidth) := by
  dsimp only [ClassSpan.pieces]
  split_ifs
  · rfl
  · rw [List.map_map, List.map_map]
    exact List.map_congr_left fun ⟨_, _⟩ _ => rfl

/-- **Rust's rectangles of a span are its pieces in order.** In Rust's layout of a plan, the
rectangles of one span, in the layout's rectangle order, have the first bits and widths of
`ClassSpan.pieces` of the span's class, in that order: the layout sorts the pieces by decreasing
area, and one span's pieces have distinct widths, widest first. So the leaf compiler, which reads
the first span's rectangles in layout order, reads the record's chunks in the order that
`xbigintChunks` lists them.
`crates/binary-jolt-verifier/src/bitz/leaves/compile/sizes.rs:65-84` (`original_sizes`),
`crates/binary-jolt-arith/src/family/capacity/slots.rs:142` (`SlotSpans::with_widen_mask`) -/
theorem classPieces_filter_span (capacities : CatalogueClass → ℕ) (widenMask : ℕ)
    {span : ClassSpan} (h : span ∈ classSpans capacities) :
    ((classPieces capacities widenMask).filter fun p => decide (p.span = span)).map
        (fun p => (p.firstBit, p.logWidth)) =
      ((⟨span.cls, 0, 0, 0⟩ : ClassSpan).pieces widenMask).map
        fun p => (p.firstBit, p.logWidth) := by
  have factor : ∀ L : List ClassPiece, (L.filter fun p => decide (p.span = span)).map
      (fun p => (p.firstBit, p.logWidth)) = (((L.map fun p => (p.span, p.firstBit,
        p.logWidth)).filter fun t => decide (t.1 = span)).map Prod.snd) := fun L => by
    rw [List.filter_map, List.map_map]
    rfl
  have nd : (classSpans capacities).Nodup := (placeSpans_pairwise 0 _).imp fun {a b} hab e => by
    subst e
    have := Nat.two_pow_pos a.logHeight
    omega
  rw [← pieces_columns, classPieces, factor, placePieces_map, ← factor]
  congr 1
  apply List.Perm.eq_of_pairwise (le := fun a b => classPieceBefore a b = true)
  · intro a b ha hb hab hba
    have hspa := of_decide_eq_true (List.mem_filter.1 ha).2
    have hoa : a.offset = 0 := by
      obtain ⟨s, -, hp⟩ := List.mem_flatMap.1 (List.mem_mergeSort.1 (List.mem_filter.1 ha).1)
      exact offset_of_mem_pieces hp
    have hspb := ClassSpan.span_of_mem_pieces hb
    have hob := offset_of_mem_pieces hb
    simp only [classPieceBefore, ClassPiece.logArea, hspa, hspb, decide_eq_true_eq] at hab hba
    have hw : a.logWidth = b.logWidth := by omega
    have hf : a.firstBit = b.firstBit := by omega
    cases a
    cases b
    simp only at hspa hspb hoa hob hw hf
    subst hspa hspb hoa hob hw hf
    rfl
  · exact (pairwise_sortedPieces _).filter _
  · exact pieces_pairwise_before widenMask span
  · exact ((List.mergeSort_perm _ _).filter _).trans
      (List.Perm.of_eq (flatMap_filter_span nd h))

end BinaryJoltQed.Piop.Integer
