import BinaryJoltQed.Piop.Integer.Proofs.Bigint.Layout.Apart

/-!
# One span per slot and one piece per bit in the Xbigint plan

The plan's layout reads a slot's span and a bit's piece with a search. The honest prover writes
through every span and every piece. They agree because each slot lies in one span. Each logical
bit of a span lies in one of its pieces.

The spans take consecutive slots, so they never share one. The pieces of one span split its bits
into disjoint dyadic ranges, or form a single piece.

## Main statements

* `classSpans_find_eq`: the search finds the span that holds a slot.
* `classPieces_find_eq`: the search finds the piece that holds a bit of a span.
-/

namespace BinaryJoltQed.Piop.Integer

open Records (dyadicRanges dyadicExponents dyadicStart)

/-! ### Spans -/

/-- **A placed span lies between the start and the end of the placement.** -/
theorem placeSpans_bounds : ∀ {start : ℕ} {ranks : List (CatalogueClass × ℕ × ℕ)}
    {span : ClassSpan}, span ∈ placeSpans start ranks → start ≤ span.slotBase ∧
      span.slotBase + 2 ^ span.logHeight ≤
        start + ((placeSpans start ranks).map fun s => 2 ^ s.logHeight).sum
  | _, [], _, h => by simp [placeSpans] at h
  | start, (cls, first, log) :: rest, span, h => by
    simp only [placeSpans, List.mem_cons] at h
    rcases h with rfl | h
    · refine ⟨le_rfl, ?_⟩
      show start + 2 ^ log ≤ start + (2 ^ log +
        ((placeSpans (start + 2 ^ log) rest).map fun s => 2 ^ s.logHeight).sum)
      omega
    · have ih := placeSpans_bounds h
      show start ≤ span.slotBase ∧ span.slotBase + 2 ^ span.logHeight ≤ start + (2 ^ log +
        ((placeSpans (start + 2 ^ log) rest).map fun s => 2 ^ s.logHeight).sum)
      exact ⟨le_trans (Nat.le_add_right _ _) ih.1, by omega⟩

/-- **Each placed span ends before every later one starts.** -/
theorem placeSpans_pairwise : ∀ (start : ℕ) (ranks : List (CatalogueClass × ℕ × ℕ)),
    (placeSpans start ranks).Pairwise fun a b => a.slotBase + 2 ^ a.logHeight ≤ b.slotBase
  | _, [] => List.Pairwise.nil
  | start, (cls, first, log) :: rest => by
    show List.Pairwise _ (⟨cls, first, log, start⟩ :: placeSpans (start + 2 ^ log) rest)
    exact List.pairwise_cons.mpr
      ⟨fun _ hb => (placeSpans_bounds hb).1, placeSpans_pairwise (start + 2 ^ log) rest⟩

/-- **Two placed spans that hold one slot are equal.** -/
theorem placeSpans_eq_of_holds : ∀ {start : ℕ} {ranks : List (CatalogueClass × ℕ × ℕ)}
    {span span' : ClassSpan} {slot : ℕ}, span ∈ placeSpans start ranks →
    span' ∈ placeSpans start ranks → span.holds slot = true → span'.holds slot = true →
    span = span'
  | _, [], _, _, _, h, _, _, _ => by simp [placeSpans] at h
  | start, (cls, first, log) :: rest, span, span', slot, h, h', hs, hs' => by
    obtain ⟨lo, hi⟩ := of_decide_eq_true hs
    obtain ⟨lo', hi'⟩ := of_decide_eq_true hs'
    simp only [placeSpans, List.mem_cons] at h h'
    rcases h with rfl | h <;> rcases h' with rfl | h'
    · rfl
    · have := (placeSpans_bounds h').1
      change slot < start + 2 ^ log at hi
      omega
    · have := (placeSpans_bounds h).1
      change slot < start + 2 ^ log at hi'
      omega
    · exact placeSpans_eq_of_holds h h' hs hs'

/-- **The search finds the span that holds a slot.** -/
theorem classSpans_find_eq {capacities : CatalogueClass → ℕ} {span : ClassSpan}
    (hspan : span ∈ classSpans capacities) {slot : ℕ} (hs : span.holds slot = true) :
    (classSpans capacities).find? (ClassSpan.holds slot) = some span := by
  obtain ⟨found, hf⟩ : ∃ found, (classSpans capacities).find? (ClassSpan.holds slot) =
      some found :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨span, hspan, hs⟩)
  rw [hf, placeSpans_eq_of_holds (List.mem_of_find?_eq_some hf) hspan (List.find?_some hf) hs]

/-! ### Pieces -/

/-- **Two pieces are apart**: if they belong to one span, no logical bit lies in both. -/
def PiecesApart (p q : ClassPiece) : Prop :=
  p.span = q.span → ∀ bit, p.firstBit ≤ bit → bit < p.firstBit + 2 ^ p.logWidth →
    q.firstBit ≤ bit → bit < q.firstBit + 2 ^ q.logWidth → False

/-- Being apart is symmetric. -/
theorem PiecesApart.symm {p q : ClassPiece} (h : PiecesApart p q) : PiecesApart q p :=
  fun e bit l1 u1 l2 u2 => h e.symm bit l2 u2 l1 u1

/-- **The dyadic ranges of a width are disjoint.** -/
theorem dyadicRanges_apart (n : ℕ) : (dyadicRanges n).Pairwise fun a b =>
    ∀ bit, a.1 ≤ bit → bit < a.1 + 2 ^ a.2 → b.1 ≤ bit → bit < b.1 + 2 ^ b.2 → False := by
  have nd := List.nodup_range (n := n)
  rw [← Records.LayoutProof.flatMap_dyadicExponents_eq_range n, List.nodup_flatMap] at nd
  rw [dyadicRanges, List.pairwise_map]
  refine nd.2.imp fun {a b} h => ?_
  intro bit l1 u1 l2 u2
  change dyadicStart n a ≤ bit at l1
  change bit < dyadicStart n a + 2 ^ a at u1
  change dyadicStart n b ≤ bit at l2
  change bit < dyadicStart n b + 2 ^ b at u2
  have m1 : bit ∈ (List.range (2 ^ a)).map (dyadicStart n a + ·) :=
    List.mem_map.mpr ⟨bit - dyadicStart n a, List.mem_range.mpr (by omega), by omega⟩
  have m2 : bit ∈ (List.range (2 ^ b)).map (dyadicStart n b + ·) :=
    List.mem_map.mpr ⟨bit - dyadicStart n b, List.mem_range.mpr (by omega), by omega⟩
  exact h m1 m2

/-- Every piece of a span belongs to it. -/
theorem ClassSpan.span_of_mem_pieces {widenMask : ℕ} {span : ClassSpan} {piece : ClassPiece}
    (h : piece ∈ span.pieces widenMask) : piece.span = span := by
  dsimp only [ClassSpan.pieces] at h
  split at h
  · rw [List.mem_singleton] at h
    subst h
    rfl
  · obtain ⟨⟨_, _⟩, -, rfl⟩ := List.mem_map.mp h
    rfl

/-- **The pieces of one span are apart.** -/
theorem ClassSpan.pieces_pairwise (widenMask : ℕ) (span : ClassSpan) :
    (span.pieces widenMask).Pairwise PiecesApart := by
  dsimp only [ClassSpan.pieces]
  split
  · exact List.pairwise_singleton _ _
  · rw [List.pairwise_map]
    exact (dyadicRanges_apart _).imp fun {a b} h _ bit l1 u1 l2 u2 => h bit l1 u1 l2 u2

/-- **Placement keeps each piece's span and columns.** -/
theorem mem_placePieces : ∀ {start : ℕ} {pieces : List ClassPiece} {piece : ClassPiece},
    piece ∈ placePieces start pieces → ∃ unplaced ∈ pieces, unplaced.span = piece.span ∧
      unplaced.firstBit = piece.firstBit ∧ unplaced.logWidth = piece.logWidth
  | _, [], _, h => by simp [placePieces] at h
  | start, head :: rest, piece, h => by
    simp only [placePieces, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨head, List.mem_cons_self .., rfl, rfl, rfl⟩
    · obtain ⟨unplaced, mem, eq⟩ := mem_placePieces h
      exact ⟨unplaced, List.mem_cons_of_mem _ mem, eq⟩

/-- **Placement keeps the pieces apart.** -/
theorem placePieces_pairwise : ∀ {start : ℕ} {pieces : List ClassPiece},
    pieces.Pairwise PiecesApart → (placePieces start pieces).Pairwise PiecesApart
  | _, [], _ => List.Pairwise.nil
  | start, head :: rest, h => by
    rw [List.pairwise_cons] at h
    refine List.pairwise_cons.mpr ⟨fun b hb => ?_, placePieces_pairwise h.2⟩
    obtain ⟨unplaced, mem, e1, e2, e3⟩ := mem_placePieces hb
    have := h.1 unplaced mem
    simpa only [PiecesApart, e1, e2, e3] using this

/-- **Pieces of different spans are apart**, since the plan's spans are distinct. -/
theorem classSpans_pieces_apart (capacities : CatalogueClass → ℕ) (widenMask : ℕ) :
    (classSpans capacities).Pairwise fun a b =>
      ∀ x ∈ a.pieces widenMask, ∀ y ∈ b.pieces widenMask, PiecesApart x y := by
  refine (placeSpans_pairwise 0 _).imp fun {a b} hab => ?_
  intro x hx y hy e
  have hab' : a = b := by
    rw [← ClassSpan.span_of_mem_pieces hx, ← ClassSpan.span_of_mem_pieces hy]
    exact e
  subst hab'
  have := Nat.two_pow_pos a.logHeight
  exfalso
  omega

/-- **The plan's pieces are apart.** -/
theorem classPieces_pairwise (capacities : CatalogueClass → ℕ) (widenMask : ℕ) :
    (classPieces capacities widenMask).Pairwise PiecesApart :=
  placePieces_pairwise ((List.mergeSort_perm _ _).symm.pairwise
    (List.pairwise_flatMap.mpr ⟨fun span _ => ClassSpan.pieces_pairwise widenMask span,
      classSpans_pieces_apart capacities widenMask⟩) PiecesApart.symm)

/-- **Two pieces of the plan that hold one bit of a span are equal.** -/
theorem classPieces_eq_of_holds {capacities : CatalogueClass → ℕ} {widenMask : ℕ}
    {p q : ClassPiece} (hp : p ∈ classPieces capacities widenMask)
    (hq : q ∈ classPieces capacities widenMask) {span : ClassSpan} {bit : ℕ}
    (hpb : p.holds span bit = true) (hqb : q.holds span bit = true) : p = q := by
  have : Std.Symm PiecesApart := ⟨fun _ _ h => PiecesApart.symm h⟩
  by_contra hne
  obtain ⟨e1, l1, u1⟩ := of_decide_eq_true hpb
  obtain ⟨e2, l2, u2⟩ := of_decide_eq_true hqb
  exact (classPieces_pairwise capacities widenMask).forall hp hq hne (e1.trans e2.symm) bit
    l1 u1 l2 u2

/-- **The search finds the piece that holds a bit of a span.** -/
theorem classPieces_find_eq {capacities : CatalogueClass → ℕ} {widenMask : ℕ}
    {piece : ClassPiece} (hpiece : piece ∈ classPieces capacities widenMask) {span : ClassSpan}
    {bit : ℕ} (hold : piece.holds span bit = true) :
    (classPieces capacities widenMask).find? (ClassPiece.holds span bit) = some piece := by
  obtain ⟨found, hf⟩ : ∃ found, (classPieces capacities widenMask).find?
      (ClassPiece.holds span bit) = some found :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨piece, hpiece, hold⟩)
  rw [hf, classPieces_eq_of_holds (List.mem_of_find?_eq_some hf) hpiece (List.find?_some hf)
    hold]

end BinaryJoltQed.Piop.Integer
