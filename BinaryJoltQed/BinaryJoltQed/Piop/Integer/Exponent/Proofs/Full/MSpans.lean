import BinaryJoltQed.Piop.Integer.Exponent.Proofs.Full.Padding
import BinaryJoltQed.Piop.Integer.Proofs.Bigint.Layout.MPlanner
import BinaryJoltQed.Piop.Integer.Records.Proofs.Admission.Size

/-!
# The M classes of a joint plan, laid out alone

The leaf compiler of the M classes reads an M layout (`Records.MLayout`). Rust has no M layout
of a joint plan: it compiles the M rectangles of the joint layout in place
(`crates/binary-jolt-verifier/src/bitz/leaves/compile/sizes.rs:16-64`, `original_sizes`). This
file builds an M layout of the plan's M classes alone, the P1 layout of their capacities with
the joint layout's widen mask, and matches its logical bits with the joint plan's. Each logical
bit of each M rank, padding columns of a widened class included, has one position in it and one
in the joint layout, and the match sends the first to the second. With the joint mask the leaf
compiler's classes on this layout are those of `jointMClasses`, the Lean transcription of Rust's
loop `original_sizes` on the joint layout (`p1Layout_classes_eq_jointMClasses`); the
transcription is a definition, and its agreement with the Rust code is by reading, not by proof.

The M-only layout is placed (`Records.MLayout.Placed`) when some M capacity is positive and every
M capacity fits in 32 bits. It need not be admitted: the joint mask may widen an M class into
spare bits that only the Xbigint classes create.

## Main definitions

* `planMLayout`: the P1 layout of the plan's M capacities with the joint widen mask.
* `planRankPosition`: the position of a logical bit of a class rank in a plan.
* `RankPositionsMatch`: two positions hold the same logical bit of the same class rank.

## Main statements

* `planMLayout_placed`: the M-only layout is placed.
* `exists_span_of_capacity_eq`: a span of one plan has a span of the same rank in a plan with
  the same capacity for its class.
* `planRankPosition_inj`: a plan places distinct bits of distinct ranks apart.
* `exists_planRankPosition`: a placed bit of a rank of one plan is placed in another.
* `exists_rankPositionsMatch`: each placed bit of the M-only layout has a joint position.
* `planMLayout_slotRecord`: an M-only slot holds the rank of its span.
-/

namespace BinaryJoltQed.Piop.Integer

open Records (MOpcode MLayout dyadicRanges dyadicStart isPowerOfTwo slotSpansWith)

/-! ### The M-only layout -/

/-- **The M capacities of a plan**: the capacity of each M class. -/
def planMCapacities (capacities : CatalogueClass → ℕ) (op : MOpcode) : ℕ := capacities (.m op)

/-- **The M live counts of a plan**, at most the capacity. A rank of a span is below the
capacity, so the bound changes no record. -/
def planMCounts (capacities counts : CatalogueClass → ℕ) (op : MOpcode) : ℕ :=
  min (counts (.m op)) (capacities (.m op))

/-- **The M-only layout of a plan with widen mask `widenMask`**: the P1 layout of its M
capacities, built with the joint layout's mask. Rust never builds it: the joint layout holds the
M blocks (`crates/binary-jolt-verifier/src/bitz/piop/layout.rs:426`,
`IntegerLayout::from_bigint_plan`). With the same mask each M span has the pieces it has in the
joint layout, so each logical bit of an M rank, padding columns of a widened class included, has
a position in both. -/
@[irreducible]
def planMLayout (capacities counts : CatalogueClass → ℕ) (widenMask : ℕ) : MLayout :=
  Records.p1Layout (planMCapacities capacities) (planMCounts capacities counts) widenMask

/-- The M-only layout's live counts are the plan's M live counts. -/
theorem planMLayout_counts (capacities counts : CatalogueClass → ℕ) (widenMask : ℕ) :
    (planMLayout capacities counts widenMask).counts = planMCounts capacities counts := by
  unfold planMLayout
  rfl

/-- The M logical bits of capacities below $2^{32}$ fit in $2^{47}$ bits. -/
private theorem mLogical_le (caps : MOpcode → ℕ) (fits : ∀ op, caps op < 2 ^ 32) :
    (MOpcode.all.map fun op => op.integerClass.logicalBits * caps op).sum ≤ 2 ^ 47 :=
  calc _ ≤ (MOpcode.all.map fun op => op.integerClass.logicalBits * 2 ^ 32).sum :=
        List.sum_le_sum fun op _ => Nat.mul_le_mul_left _ (fits op).le
    _ ≤ 2 ^ 47 := by decide +kernel

/-- Placement keeps the area of each piece. -/
private theorem placePieces_logArea : ∀ (offset : ℕ) (pieces : List ClassPiece),
    (placePieces offset pieces).map ClassPiece.logArea = pieces.map ClassPiece.logArea
  | _, [] => rfl
  | offset, piece :: rest =>
    congrArg₂ List.cons rfl (placePieces_logArea (offset + 2 ^ piece.logArea) rest)

/-- A sum over a flat map is the sum of the sums of its parts. -/
private theorem areas_flatMap {α β : Type} (l : List α) (f : α → List β) (g : β → ℕ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l <;> simp_all

/-- **The bit count of a plan is the sum of its spans' piece areas.** -/
private theorem classBitCount_eq_spans (capacities : CatalogueClass → ℕ) (widenMask : ℕ) :
    classBitCount capacities widenMask = ((classSpans capacities).map fun span =>
      ((span.pieces widenMask).map fun piece => 2 ^ piece.logArea).sum).sum := by
  have h : ((classPieces capacities widenMask).map fun piece => 2 ^ piece.logArea) =
      (((classSpans capacities).flatMap (ClassSpan.pieces widenMask)).mergeSort
        classPieceBefore).map fun piece => 2 ^ piece.logArea := by
    rw [classPieces, show (fun piece : ClassPiece => 2 ^ piece.logArea) =
      (2 ^ ·) ∘ ClassPiece.logArea from rfl, ← List.map_map, placePieces_logArea, List.map_map]
  rw [classBitCount, h, ((List.mergeSort_perm _ _).map _).sum_eq, areas_flatMap]

/-- The dyadic pieces of a width have exactly its total length. -/
private theorem sum_dyadicRanges (n : ℕ) : ((dyadicRanges n).map fun p => 2 ^ p.2).sum = n := by
  have h := congrArg List.length (Records.LayoutProof.flatMap_dyadicExponents_eq_range n)
  simpa only [List.length_flatMap, List.length_range, List.length_map, dyadicRanges,
    List.map_map, Function.comp_def] using h

/-- A positive width rounds up to a power of two below twice the width. -/
private theorem pow_clog_le_two_mul {b : ℕ} (hb : 0 < b) : 2 ^ Nat.clog 2 b ≤ 2 * b := by
  rcases Nat.lt_or_ge 1 b with h | h
  · have lt := Nat.pow_pred_clog_lt_self 2 h
    have pos : 0 < Nat.clog 2 b := Nat.clog_pos (by decide) h
    calc 2 ^ Nat.clog 2 b = 2 * 2 ^ (Nat.clog 2 b).pred := by
          rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel pos]
      _ ≤ 2 * b := by omega
  · obtain rfl : b = 1 := by omega
    simp [Nat.clog_one_right]

/-- **Widening a span at most doubles its bits**: a width $b \ge 1$ rounds up to
$2^{\lceil \log_2 b \rceil} \le 2b$ columns. -/
private theorem span_area_le (widenMask : ℕ) (span : ClassSpan) (hb : 0 < span.cls.logicalBits) :
    ((span.pieces widenMask).map fun piece => 2 ^ piece.logArea).sum ≤
      2 * ((span.pieces 0).map fun piece => 2 ^ piece.logArea).sum := by
  have split : (((dyadicRanges span.cls.logicalBits).map fun (first, log) =>
      (⟨span, first, log, 0⟩ : ClassPiece)).map fun piece => 2 ^ piece.logArea).sum =
        span.cls.logicalBits * 2 ^ span.logHeight := by
    conv_rhs => rw [← sum_dyadicRanges span.cls.logicalBits]
    rw [← List.sum_map_mul_right, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun ⟨_, _⟩ _ => ?_)
    simp only [Function.comp_apply, ClassPiece.logArea, pow_add]
  dsimp only [ClassSpan.pieces]
  by_cases hp : isPowerOfTwo span.cls.logicalBits = true
  · simp only [hp, Bool.true_or, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    omega
  · rw [show (isPowerOfTwo span.cls.logicalBits || (0 &&& span.cls.widenBit != 0)) = false by
      simpa using hp]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [split]
    split
    · have key := Nat.mul_le_mul_right (2 ^ span.logHeight) (pow_clog_le_two_mul hb)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        ClassPiece.logArea, pow_add]
      linarith
    · rw [split]
      exact Nat.le_mul_of_pos_left _ (by decide)

/-- An M-only span has an M class. -/
theorem exists_m_of_mem_classSpans {capacities : MOpcode → ℕ} {span : ClassSpan}
    (h : span ∈ classSpans (mCapacities capacities)) : ∃ op, span.cls = .m op := by
  have pos := capacity_pos_of_mem_classSpans h
  cases hc : span.cls with
  | m op => exact ⟨op, rfl⟩
  | bigint call => rw [hc] at pos; exact absurd pos (lt_irrefl 0)

/-- **A widen mask at most doubles the bits of M capacities.** -/
private theorem slotSpansWith_bits_le (caps : MOpcode → ℕ) (widenMask : ℕ) :
    (slotSpansWith caps widenMask).bits ≤ 2 * (slotSpansWith caps 0).bits := by
  rw [← classBitCount_mCapacities, ← classBitCount_mCapacities, classBitCount_eq_spans,
    classBitCount_eq_spans, ← List.sum_map_mul_left]
  refine List.sum_le_sum fun span hspan => span_area_le widenMask span ?_
  obtain ⟨op, hop⟩ := exists_m_of_mem_classSpans hspan
  rw [hop]
  rcases op with op | op <;> cases op <;> decide

/-- **The M-only layout is placed** when some M capacity is positive and every M capacity fits
in 32 bits. Its bit count is at most twice the logical size, which is below $2^{47}$: thirteen
opcodes of at most 512 logical bits, each below $2^{32}$ records. The layout need not pass the
bit-exponent check of an M-only layout (`divuInvmod_mLayout_not_admitted`); Rust checks the
exponent of the joint layout instead
(`crates/binary-jolt-verifier/src/bitz/piop/layout.rs:497-511`). -/
theorem planMLayout_placed {capacities : CatalogueClass → ℕ} (counts : CatalogueClass → ℕ)
    (widenMask : ℕ) (fits : ∀ op, capacities (.m op) < 2 ^ 32)
    (present : ∃ op, capacities (.m op) ≠ 0) :
    (planMLayout capacities counts widenMask).Placed := by
  unfold planMLayout
  have caps : (Records.p1Layout (planMCapacities capacities) (planMCounts capacities counts)
      widenMask).capacities = planMCapacities capacities :=
    Records.MLayout.capacity_map _ _ rfl
  obtain ⟨hzero, -, -⟩ := Records.Admission.minimal_area (planMCapacities capacities) 0
  refine ⟨?_, ⟨?_, ?_, fun op => ?_⟩, widenMask, ?_⟩
  · change Nat.clog 2 (slotSpansWith _ widenMask).bits ≤ _
    refine Nat.clog_le_of_le_pow ((slotSpansWith_bits_le _ widenMask).trans ?_)
    rw [hzero]
    exact (Nat.mul_le_mul_left 2 (mLogical_le _ fits)).trans_eq rfl
  · rw [caps]; exact present
  · rw [caps]; exact fits
  · rw [caps]; exact min_le_right _ _
  · rw [caps]; rfl

/-! ### Spans of two plans -/

/-- **A rank of a plan** is a class of the catalogue and a dyadic range of its capacity. -/
theorem mem_classRanks_iff {capacities : CatalogueClass → ℕ} {cls : CatalogueClass}
    {first log : ℕ} : (cls, first, log) ∈ classRanks capacities ↔
      cls ∈ BitzVersion.xbigint.catalogue ∧ (first, log) ∈ dyadicRanges (capacities cls) := by
  simp only [classRanks, List.mem_flatMap, List.mem_map, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨c, hc, f, l, hm, rfl, rfl, rfl⟩
    exact ⟨hc, hm⟩
  · rintro ⟨hc, hm⟩
    exact ⟨cls, hc, first, log, hm, rfl, rfl, rfl⟩

/-- The ranks of a plan's spans are its ranks. -/
theorem mem_classSpans_rank_iff {capacities : CatalogueClass → ℕ}
    {rank : CatalogueClass × ℕ × ℕ} :
    rank ∈ (classSpans capacities).map ClassSpan.rank ↔ rank ∈ classRanks capacities := by
  rw [classSpans_eq, placeSpans_map_rank]
  exact List.mem_mergeSort

/-- **The span correspondence**: a span of one plan has a span of the same class, first rank
and height in a plan that gives its class the same capacity. Both are the dyadic ranges of that
capacity. -/
theorem exists_span_of_capacity_eq {capacities capacities' : CatalogueClass → ℕ}
    {span : ClassSpan} (h : span ∈ classSpans capacities)
    (heq : capacities span.cls = capacities' span.cls) :
    ∃ span' ∈ classSpans capacities', span'.rank = span.rank := by
  have hr := mem_classSpans_rank_iff.1 (List.mem_map_of_mem (f := ClassSpan.rank) h)
  simp only [ClassSpan.rank, mem_classRanks_iff] at hr
  exact List.mem_map.1 (mem_classSpans_rank_iff.2 (by
    simp only [ClassSpan.rank, mem_classRanks_iff]
    exact ⟨hr.1, heq ▸ hr.2⟩))

/-- A dyadic range of `n` ends at most at `n`. -/
theorem add_pow_le_of_mem_dyadicRanges {n first log : ℕ} (h : (first, log) ∈ dyadicRanges n) :
    first + 2 ^ log ≤ n := by
  obtain ⟨j, hj, he⟩ := List.mem_map.1 h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have pos := Nat.one_le_two_pow (n := j)
  have mem : dyadicStart n j + (2 ^ j - 1) ∈ List.range n := by
    rw [← Records.LayoutProof.flatMap_dyadicExponents_eq_range]
    exact List.mem_flatMap.2 ⟨j, hj, List.mem_map.2 ⟨2 ^ j - 1, List.mem_range.2 (by omega),
      rfl⟩⟩
  have := List.mem_range.1 mem
  omega

/-- The ranks of a span of a plan are below its class's capacity. -/
theorem rank_lt_of_mem_classSpans {capacities : CatalogueClass → ℕ} {span : ClassSpan}
    (h : span ∈ classSpans capacities) {rank : ℕ}
    (hi : rank < span.firstRank + 2 ^ span.logHeight) : rank < capacities span.cls := by
  have hr := mem_classSpans_rank_iff.1 (List.mem_map_of_mem (f := ClassSpan.rank) h)
  simp only [ClassSpan.rank, mem_classRanks_iff] at hr
  have := add_pow_le_of_mem_dyadicRanges hr.2
  omega

/-- **A placed bit of a plan lies in a piece of its slot's span.** -/
theorem exists_piece_of_bitPosition {capacities : CatalogueClass → ℕ} {widenMask slot bit x : ℕ}
    (h : (planLayout capacities widenMask).bitPosition slot bit = some x) :
    ∃ span ∈ classSpans capacities, span.holds slot = true ∧
      ∃ piece ∈ span.pieces widenMask, piece.holds span bit = true := by
  obtain ⟨span, hspan, hs, piece, hp, hold, -⟩ := planLayout_bitPosition_eq h
  obtain ⟨hps, lo, hi⟩ := of_decide_eq_true hold
  obtain ⟨unplaced, hu, hus, huf, huw⟩ := mem_placePieces hp
  obtain ⟨owner, -, hmem⟩ := List.mem_flatMap.1 ((List.mergeSort_perm _ _).mem_iff.1 hu)
  have howner := ClassSpan.span_of_mem_pieces hmem
  rw [hus, hps] at howner
  subst howner
  refine ⟨_, hspan, hs, unplaced, hmem, decide_eq_true ⟨hus.trans hps, ?_, ?_⟩⟩
  · rw [huf]; exact lo
  · rw [huf, huw]; exact hi

/-- **The pieces of a span depend only on its class**: a piece of one span that holds a bit
gives a piece of any span of the same class that holds it. -/
theorem ClassSpan.exists_piece_holds_of_cls {widenMask bit : ℕ} {span span' : ClassSpan}
    (hc : span'.cls = span.cls) {piece : ClassPiece} (hp : piece ∈ span.pieces widenMask)
    (hold : piece.holds span bit = true) :
    ∃ piece' ∈ span'.pieces widenMask, piece'.holds span' bit = true := by
  obtain ⟨-, lo, hi⟩ := of_decide_eq_true hold
  refine ⟨⟨span', piece.firstBit, piece.logWidth, 0⟩, ?_, decide_eq_true ⟨rfl, lo, hi⟩⟩
  dsimp only [ClassSpan.pieces] at hp ⊢
  rw [hc]
  by_cases hw : (isPowerOfTwo span.cls.logicalBits ||
      (widenMask &&& span.cls.widenBit != 0)) = true
  · simp only [hw, ↓reduceIte] at hp ⊢
    rw [List.mem_singleton] at hp
    subst hp
    exact List.mem_singleton_self _
  · simp only [hw, Bool.false_eq_true, ↓reduceIte] at hp ⊢
    obtain ⟨⟨f, l⟩, hm, rfl⟩ := List.mem_map.1 hp
    exact List.mem_map.2 ⟨(f, l), hm, rfl⟩

/-- A placed bit of a plan lies below its bit count. -/
theorem planLayout_bitPosition_lt {capacities : CatalogueClass → ℕ} {widenMask slot bit x : ℕ}
    (h : (planLayout capacities widenMask).bitPosition slot bit = some x) :
    x < 2 ^ (planLayout capacities widenMask).logBits := by
  obtain ⟨span, -, hs, piece, hp, hold, rfl⟩ := planLayout_bitPosition_eq h
  have bound := (placePieces_bounds hp).2
  rw [zero_add] at bound
  calc _ < piece.offset + 2 ^ piece.logArea := (cell_mem_piece hs hold).2.2
    _ ≤ classBitCount capacities widenMask := bound
    _ ≤ 2 ^ Nat.clog 2 (classBitCount capacities widenMask) := Nat.le_pow_clog (by decide) _

/-! ### Positions of ranks -/

/-- **The position of logical bit `bit` of rank `rank` of class `cls`** in the plan's layout,
through the slot of the rank (`planRankSlot`). -/
def planRankPosition (capacities : CatalogueClass → ℕ) (widenMask : ℕ) (cls : CatalogueClass)
    (rank bit : ℕ) : Option ℕ :=
  (planRankSlot capacities cls rank).bind fun slot =>
    (planLayout capacities widenMask).bitPosition slot bit

/-- **The slot of a rank** lies in a span of the rank's class that holds the rank, below the
slot count, and has the rank's class. -/
theorem planRankSlot_spec {capacities : CatalogueClass → ℕ} (widenMask : ℕ)
    {cls : CatalogueClass} {rank slot : ℕ} (h : planRankSlot capacities cls rank = some slot) :
    ∃ span ∈ classSpans capacities, span.cls = cls ∧ span.holds slot = true ∧
      rank = span.firstRank + (slot - span.slotBase) ∧
      slot < 2 ^ (planLayout capacities widenMask).logSlots ∧
      (planLayout capacities widenMask).slotClass slot = some cls := by
  obtain ⟨span, hf, rfl⟩ := Option.map_eq_some_iff.1 h
  have found := List.find?_some hf
  simp only [decide_eq_true_eq] at found
  obtain ⟨hc, lo, hi⟩ := found
  have hspan := List.mem_of_find?_eq_some hf
  have holds : span.holds (span.slotBase + (rank - span.firstRank)) = true :=
    decide_eq_true ⟨Nat.le_add_right _ _, by omega⟩
  refine ⟨span, hspan, hc, holds, by omega, slot_lt_of_span hspan (by omega), ?_⟩
  simp only [planLayout, classSpans_find_eq hspan holds, Option.map_some, hc]

/-- **The slot of a rank of a span** is its offset in the span. -/
theorem planRankSlot_of_holds {capacities : CatalogueClass → ℕ} {span : ClassSpan}
    (h : span ∈ classSpans capacities) {slot : ℕ} (hs : span.holds slot = true) :
    planRankSlot capacities span.cls (span.firstRank + (slot - span.slotBase)) = some slot := by
  obtain ⟨lo, hi⟩ := of_decide_eq_true hs
  rw [planRankSlot_eq h (Nat.le_add_right _ _) (by omega)]
  congr 1
  omega

/-- **One slot holds one rank**: two ranks with the same slot are the same rank of the same
class. -/
theorem planRankSlot_inj {capacities : CatalogueClass → ℕ} {cls cls' : CatalogueClass}
    {rank rank' slot : ℕ} (h : planRankSlot capacities cls rank = some slot)
    (h' : planRankSlot capacities cls' rank' = some slot) : cls = cls' ∧ rank = rank' := by
  obtain ⟨span, hspan, rfl, hs, rfl, -⟩ := planRankSlot_spec 0 h
  obtain ⟨span', hspan', rfl, hs', rfl, -⟩ := planRankSlot_spec 0 h'
  have := (classSpans_find_eq hspan hs).symm.trans (classSpans_find_eq hspan' hs')
  cases this
  exact ⟨rfl, rfl⟩

/-- **A plan places distinct bits of distinct ranks apart.** -/
theorem planRankPosition_inj {capacities : CatalogueClass → ℕ} {widenMask : ℕ}
    {cls cls' : CatalogueClass} {rank rank' bit bit' x : ℕ}
    (h : planRankPosition capacities widenMask cls rank bit = some x)
    (h' : planRankPosition capacities widenMask cls' rank' bit' = some x) :
    cls = cls' ∧ rank = rank' ∧ bit = bit' := by
  obtain ⟨slot, hslot, hx⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨slot', hslot', hx'⟩ := Option.bind_eq_some_iff.1 h'
  obtain ⟨-, -, -, -, -, hlt, -⟩ := planRankSlot_spec widenMask hslot
  obtain ⟨-, -, -, -, -, hlt', -⟩ := planRankSlot_spec widenMask hslot'
  obtain ⟨rfl, rfl⟩ := (planLayout_placesBitsApart capacities widenMask).apart hlt hlt' hx hx'
  obtain ⟨rfl, rfl⟩ := planRankSlot_inj hslot hslot'
  exact ⟨rfl, rfl, rfl⟩

/-- **A placed bit of a rank of one plan is placed in another** that gives its class the same
capacity, with the same widen mask: the rank has a slot there, in a span of the same class, and
the pieces of a span depend only on its class. -/
theorem exists_planRankPosition {capacities capacities' : CatalogueClass → ℕ} {widenMask : ℕ}
    {cls : CatalogueClass} {rank bit x : ℕ}
    (h : planRankPosition capacities widenMask cls rank bit = some x)
    (heq : capacities cls = capacities' cls) :
    ∃ x', planRankPosition capacities' widenMask cls rank bit = some x' := by
  obtain ⟨slot, hslot, hpos⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨span, hspan, rfl, hs, hrank, -⟩ := planRankSlot_spec 0 hslot
  obtain ⟨span₀, hspan₀, hs₀, piece, hp, hold⟩ := exists_piece_of_bitPosition hpos
  obtain rfl : span₀ = span :=
    Option.some_injective _ ((classSpans_find_eq hspan₀ hs₀).symm.trans
      (classSpans_find_eq hspan hs))
  obtain ⟨lo, hi⟩ := of_decide_eq_true hs
  obtain ⟨span', hspan', he⟩ := exists_span_of_capacity_eq hspan heq
  simp only [ClassSpan.rank, Prod.mk.injEq] at he
  obtain ⟨hc, hf, hl⟩ := he
  have hslot' := planRankSlot_eq hspan' (rank := rank) (by omega) (by rw [hl]; omega)
  rw [hc] at hslot'
  obtain ⟨span'', hspan'', hc'', hs'', -⟩ := planRankSlot_spec widenMask hslot'
  obtain ⟨piece', hp', hold'⟩ := ClassSpan.exists_piece_holds_of_cls hc'' hp hold
  obtain ⟨hps, lo', hi'⟩ := of_decide_eq_true hold'
  obtain ⟨placed, hpl, h1, h2, h3⟩ : ∃ placed ∈ classPieces capacities' widenMask,
      placed.span = piece'.span ∧ placed.firstBit = piece'.firstBit ∧
        placed.logWidth = piece'.logWidth :=
    exists_mem_placePieces ((List.mergeSort_perm _ _).mem_iff.mpr
      (List.mem_flatMap.mpr ⟨span'', hspan'', hp'⟩))
  obtain ⟨found, hfound⟩ : ∃ found, (classPieces capacities' widenMask).find?
      (ClassPiece.holds span'' bit) = some found :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr
      ⟨placed, hpl, decide_eq_true ⟨h1.trans hps, h2 ▸ lo', h2 ▸ h3 ▸ hi'⟩⟩)
  refine Option.isSome_iff_exists.mp ?_
  simp only [planRankPosition, hslot', Option.bind_some, planLayout,
    classSpans_find_eq hspan'' hs'', hfound, Option.map_some, Option.isSome_some]

/-! ### The match of M-only and joint positions -/

/-- **Two positions hold the same logical bit of the same class rank**: `index` in the M-only
layout of the plan's M classes, `index'` in the plan's layout, both with widen mask
`widenMask`. The bit may be a padding column of a widened class. -/
def RankPositionsMatch (capacities : CatalogueClass → ℕ) (widenMask index index' : ℕ) : Prop :=
  ∃ cls rank bit,
    planRankPosition (mCapacities (planMCapacities capacities)) widenMask cls rank bit =
      some index ∧
    planRankPosition capacities widenMask cls rank bit = some index'

namespace RankPositionsMatch

variable {capacities : CatalogueClass → ℕ} {widenMask index index' : ℕ}

/-- A matched joint position is below the joint bit count. -/
theorem lt (h : RankPositionsMatch capacities widenMask index index') :
    index' < 2 ^ (planLayout capacities widenMask).logBits := by
  obtain ⟨_, _, _, _, hx⟩ := h
  obtain ⟨_, _, hpos⟩ := Option.bind_eq_some_iff.1 hx
  exact planLayout_bitPosition_lt hpos

/-- One M-only position matches at most one joint position. -/
theorem unique {index'' : ℕ} (h : RankPositionsMatch capacities widenMask index index')
    (h' : RankPositionsMatch capacities widenMask index index'') : index' = index'' := by
  obtain ⟨cls, rank, bit, hm, hx⟩ := h
  obtain ⟨cls', rank', bit', hm', hx'⟩ := h'
  obtain ⟨rfl, rfl, rfl⟩ := planRankPosition_inj hm hm'
  exact Option.some_injective _ (hx.symm.trans hx')

/-- One joint position matches at most one M-only position. -/
theorem injective {index'' : ℕ} (h : RankPositionsMatch capacities widenMask index index')
    (h' : RankPositionsMatch capacities widenMask index'' index') : index = index'' := by
  obtain ⟨cls, rank, bit, hm, hx⟩ := h
  obtain ⟨cls', rank', bit', hm', hx'⟩ := h'
  obtain ⟨rfl, rfl, rfl⟩ := planRankPosition_inj hx hx'
  exact Option.some_injective _ (hm.symm.trans hm')

end RankPositionsMatch

/-- **Each placed bit of the M-only layout has a joint position.** -/
theorem exists_rankPositionsMatch {capacities : CatalogueClass → ℕ} (widenMask : ℕ)
    {slot bit index : ℕ}
    (h : (planLayout (mCapacities (planMCapacities capacities)) widenMask).bitPosition
      slot bit = some index) :
    ∃ index', RankPositionsMatch capacities widenMask index index' := by
  obtain ⟨span, hspan, hs, -⟩ := exists_piece_of_bitPosition h
  obtain ⟨op, hop⟩ := exists_m_of_mem_classSpans hspan
  have hm : planRankPosition (mCapacities (planMCapacities capacities)) widenMask span.cls
      (span.firstRank + (slot - span.slotBase)) bit = some index := by
    simp only [planRankPosition, planRankSlot_of_holds hspan hs, Option.bind_some, h]
  obtain ⟨x, hx⟩ := exists_planRankPosition hm (capacities' := capacities) (by rw [hop]; rfl)
  exact ⟨x, _, _, bit, hm, hx⟩

/-- **Each logical bit of a joint M slot has an M-only position**, placed in the M-only
layout. -/
theorem exists_rankPositionsMatch_of_joint {capacities : CatalogueClass → ℕ} {widenMask : ℕ}
    {slot bit index' : ℕ} {op : MOpcode}
    (hc : (planLayout capacities widenMask).slotClass slot = some (.m op))
    (h : (planLayout capacities widenMask).bitPosition slot bit = some index') :
    ∃ mslot < 2 ^ (planLayout (mCapacities (planMCapacities capacities)) widenMask).logSlots,
      ∃ index < 2 ^ (planLayout (mCapacities (planMCapacities capacities)) widenMask).logBits,
      (planLayout (mCapacities (planMCapacities capacities)) widenMask).bitPosition mslot bit =
        some index ∧ RankPositionsMatch capacities widenMask index index' := by
  obtain ⟨span, hf, hcls⟩ := Option.map_eq_some_iff.1 hc
  have hspan := List.mem_of_find?_eq_some hf
  have hj : planRankPosition capacities widenMask span.cls
      (span.firstRank + (slot - span.slotBase)) bit = some index' := by
    simp only [planRankPosition, planRankSlot_of_holds hspan (List.find?_some hf),
      Option.bind_some, h]
  rw [hcls] at hj
  obtain ⟨x, hx⟩ := exists_planRankPosition hj
    (capacities' := mCapacities (planMCapacities capacities)) rfl
  obtain ⟨mslot, hm, hpos⟩ := Option.bind_eq_some_iff.1 hx
  obtain ⟨-, -, -, -, -, hlt, -⟩ := planRankSlot_spec widenMask hm
  exact ⟨mslot, hlt, x, planLayout_bitPosition_lt hpos, hpos, _, _, bit, hx, hj⟩

open Classical in
/-- **The joint place of an M-only position**: the joint position that holds the same logical
bit of the same class rank, or zero when the position holds no bit. -/
noncomputable def planMPlace (capacities : CatalogueClass → ℕ) (widenMask index : ℕ) : ℕ :=
  if h : ∃ index', RankPositionsMatch capacities widenMask index index' then h.choose else 0

/-- The joint place of a matched position is its match. -/
theorem planMPlace_eq {capacities : CatalogueClass → ℕ} {widenMask index index' : ℕ}
    (h : RankPositionsMatch capacities widenMask index index') :
    planMPlace capacities widenMask index = index' := by
  unfold planMPlace
  split
  · next ex => exact ex.choose_spec.unique h
  · next ex => exact absurd ⟨_, h⟩ ex

/-- Every joint place is below the joint bit count. -/
theorem planMPlace_lt (capacities : CatalogueClass → ℕ) (widenMask index : ℕ) :
    planMPlace capacities widenMask index < 2 ^ (planLayout capacities widenMask).logBits := by
  unfold planMPlace
  split
  · next h => exact h.choose_spec.lt
  · exact Nat.two_pow_pos _

/-! ### The M-only slots -/

/-- **An M-only slot holds the rank of its span**: the M-only layout reads the slot's record at
the span's first rank plus the slot's offset, as its blocks' rank starts are the spans' first
ranks (`spanRanksFollowCapacity`). -/
theorem planMLayout_slotRecord {capacities counts : CatalogueClass → ℕ} {widenMask : ℕ}
    (ha : (planMLayout capacities counts widenMask).Placed) {span : ClassSpan}
    (hspan : span ∈ classSpans (mCapacities (planMCapacities capacities))) {op : MOpcode}
    (hcls : span.cls = .m op) {slot : ℕ} (hs : span.holds slot = true) :
    (planMLayout capacities counts widenMask).slotRecord slot =
      some (op, span.firstRank + (slot - span.slotBase)) := by
  obtain ⟨lo, hi⟩ := of_decide_eq_true hs
  obtain ⟨i, hi'⟩ := List.mem_iff_getElem?.1 hspan
  have first := spanRanksFollowCapacity _ i span hi'
  rw [classSpans_mCapacities (planMCapacities capacities) widenMask, List.getElem?_map,
    Option.map_eq_some_iff] at hi'
  obtain ⟨sp, hsp, rfl⟩ := hi'
  simp only [Records.SlotSpan.toClassSpan, CatalogueClass.m.injEq] at hcls lo hi first ⊢
  subst hcls
  have get : (planMLayout capacities counts widenMask).blocks[i]? =
      some ⟨sp.opcode, min (planMCounts capacities counts sp.opcode - sp.firstRank)
        (2 ^ sp.logHeight), sp.logHeight, sp.slotBase⟩ := by
    simp only [planMLayout, Records.p1Layout, List.getElem?_map, hsp, Option.map_some]
  obtain ⟨rs, hp⟩ : ∃ rs, (planMLayout capacities counts widenMask).placement = .perClass rs :=
    ⟨_, by unfold planMLayout; rfl⟩
  have block := Records.LayoutProof.slot_block hp ha get (j := slot - sp.slotBase)
    (by show slot - sp.slotBase < 2 ^ sp.logHeight; omega)
  dsimp only at block
  rw [show sp.slotBase + (slot - sp.slotBase) = slot by omega] at block
  rw [block, first, classSpans_mCapacities (planMCapacities capacities) widenMask]
  simp only [Records.MLayout.rankStarts, planMLayout, Records.p1Layout,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx, hsp, Option.map_some,
    Option.getD_some, ← List.map_take, List.filter_map, List.map_map, Function.comp_def,
    Records.SlotSpan.toClassSpan, CatalogueClass.m.injEq]
  congr 4
  rw [zero_add]
  congr 1
  exact List.filter_congr fun x _ => by rw [Bool.eq_iff_iff]; simp

/-! ### A small joint plan -/

/-- Eight `MUL` records and one `MULMOD` record over the secp256k1 base field. -/
private def smallJointCapacities : CatalogueClass → ℕ
  | .m (.inl .mul) => 8
  | .bigint (.mulmod .secp256k1Base) => 1
  | _ => 0

/-- The small joint plan's spans: the `MUL` span, then the `MULMOD` span. -/
private theorem smallJointSpans : classSpans smallJointCapacities =
    [⟨.m (.inl .mul), 0, 3, 0⟩, ⟨.bigint (.mulmod .secp256k1Base), 0, 0, 8⟩] := by
  rw [classSpans, List.mergeSort_of_pairwise (by decide +kernel)]
  decide +kernel

/-- The small plan's M-only layout is placed. -/
example : (planMLayout smallJointCapacities smallJointCapacities 0).Placed :=
  planMLayout_placed _ 0 (fun op => by rcases op with op | op <;> cases op <;> decide)
    ⟨.inl .mul, by decide⟩

/-- Bit 5 of the second `MUL` record sits at position 261 of both layouts. -/
example : RankPositionsMatch smallJointCapacities 0 261 261 := by
  refine ⟨.m (.inl .mul), 1, 5, by decide +kernel, ?_⟩
  simp only [planRankPosition, planRankSlot, planLayout, classPieces, smallJointSpans]
  rw [List.mergeSort_of_pairwise (by decide +kernel)]
  decide +kernel

end BinaryJoltQed.Piop.Integer
