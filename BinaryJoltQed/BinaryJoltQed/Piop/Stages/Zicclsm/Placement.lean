import BinaryJoltQed.Piop.Stages.Zicclsm.FreeRects

/-!
# The segment allocator

The verifier does not check the rectangles of the committed segments: it recomputes them with
the segment allocator `Placement::new`, a function of the layout's used columns, $\log T$ and
the segments' size exponents. This module models that allocator on a layout of one trace sheet
and proves that its output is a valid placement.

The free space starts as the spare columns of the trace sheet, split into maximal aligned
power-of-two runs. The segments are placed largest first, ties in list order. Each run of equal
sizes takes the free rectangle of the largest width, then the least height, row and column, and
cuts its tiles from the top left; the rest of the rectangle goes back to the free space. When
nothing fits, the committed sheets double.

## Main definitions

* `Inside`, `Apart`: a rectangle is aligned and inside a table of $2^{\mathit{rows}}$ rows; two
  rectangles share no cell.
* `singleSpare`, `take`, `carve`, `grow`, `place`, `allocate`: the allocator.

## Main statements

* `allocate_valid`: every successful allocation gives one rectangle per segment, each aligned,
  inside the committed table and of the segment's size, and the rectangles are pairwise apart.
-/

namespace BinaryJoltQed.Piop.Stages.SegmentAllocator

/-- The largest committed row exponent.
`crates/binary-jolt-arith/src/family/segments.rs::MAX_LOG_ROWS` (line 19) -/
def maxLogRows : ℕ := 32

/-- `MAX_SIZE + 1`, with `MAX_SIZE = MAX_LOG_ROWS + LOG_SHEET_COLUMNS`: the counting order
gives every exponent at least this one the same key, and the allocator requests this size for
them. `crates/binary-jolt-arith/src/family/segments.rs::MAX_SIZE` (line 161) and
`SegmentOrder::count` (lines 195-221) -/
def sizeCap : ℕ := 41

/-- A rectangle inside a table of at most `2^maxLogRows` rows has a size exponent below
`sizeCap`. -/
theorem Inside.size_lt {rows : ℕ} {r : StraddleRect} (h : Inside rows r)
    (hrows : rows ≤ maxLogRows) : r.logColumns + r.logRows < sizeCap := by
  have hc : r.logColumns ≤ 8 := by
    by_contra hc
    have := Nat.pow_le_pow_right (n := 2) (by omega) (show 9 ≤ r.logColumns by omega)
    have := h.2.2.1
    have : 2 ^ 9 = 512 := rfl
    omega
  have hr : r.logRows ≤ rows := by
    by_contra hr
    have := Nat.pow_le_pow_right (n := 2) (by omega) (show rows + 1 ≤ r.logRows by omega)
    have := h.2.2.2
    have := Nat.two_pow_pos rows
    rw [Nat.pow_succ] at *
    omega
  simp only [sizeCap, maxLogRows] at *
  omega

/-! ## Growth -/

/-- **The sheet block added by growth** from `2^rows` committed rows: the next `2^rows` rows,
all 256 columns. -/
def sheetBlock (rows : ℕ) : StraddleRect := ⟨0, 2 ^ rows, 8, rows⟩

/-- **Double the committed sheets until a new block holds `2^size` cells**: each doubling adds a
block of the old row count; the blocks too small go to the free space. Growth past the row limit
fails. Rust stops when the row exponent equals the limit; the model stops at the limit or above,
which agrees because the exponent starts at most at the limit.
`crates/binary-jolt-arith/src/family/segments.rs::Placement::allocate_until` (lines 411-431) -/
def grow (logT size logSheets : ℕ) (free : List StraddleRect) :
    Option (StraddleRect × ℕ × List StraddleRect) :=
  if maxLogRows ≤ logT + logSheets then none
  else if size ≤ 8 + (logT + logSheets) then
    some (sheetBlock (logT + logSheets), logSheets + 1, free)
  else grow logT size (logSheets + 1) (free ++ [sheetBlock (logT + logSheets)])
termination_by maxLogRows - (logT + logSheets)

/-- Growth stays within the row limit, holds the request, and adds aligned blocks above the old
rows that are pairwise apart. -/
theorem grow_spec {logT size : ℕ} : ∀ {logSheets : ℕ} {free : List StraddleRect}
    {r : StraddleRect} {logSheets' : ℕ} {free' : List StraddleRect},
    grow logT size logSheets free = some (r, logSheets', free') →
      logT + logSheets' ≤ maxLogRows ∧ logSheets ≤ logSheets' ∧
        size ≤ r.logColumns + r.logRows ∧ ∃ added, free' = free ++ added ∧
          (∀ q ∈ r :: added, Inside (logT + logSheets') q ∧ 2 ^ (logT + logSheets) ≤ q.row) ∧
            (r :: added).Pairwise Apart := by
  intro logSheets
  induction h : maxLogRows - (logT + logSheets) using Nat.strong_induction_on
    generalizing logSheets with
  | _ n ih =>
  intro free r logSheets' free' hg
  rw [grow] at hg
  have hblock : ∀ k, Inside (k + 1) (sheetBlock k) := fun k =>
    ⟨dvd_zero _, dvd_rfl, by show 0 + 2 ^ 8 ≤ 256; decide, by
      show 2 ^ k + 2 ^ k ≤ 2 ^ (k + 1); rw [pow_succ]; omega⟩
  split at hg
  · cases hg
  · next hlt =>
    split at hg
    · next hs =>
      cases hg
      refine ⟨by omega, by omega, by simp only [sheetBlock]; omega, [], by simp, ?_,
        List.pairwise_singleton _ _⟩
      intro q hq
      rcases List.mem_singleton.mp hq with rfl
      exact ⟨by rw [← Nat.add_assoc]; exact hblock _, le_rfl⟩
    · next hs =>
      obtain ⟨h1, h2, h3, added, rfl, h5, h6⟩ := ih _ (by omega) rfl hg
      have hup := Nat.pow_le_pow_right (by decide : 0 < 2)
        (by omega : logT + logSheets ≤ logT + (logSheets + 1))
      refine ⟨h1, by omega, h3, sheetBlock (logT + logSheets) :: added, by simp, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨(h5 q (List.mem_cons_self ..)).1, by
            have := (h5 q (List.mem_cons_self ..)).2; omega⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨(hblock _).mono (by omega), le_rfl⟩
        · exact ⟨(h5 q (List.mem_cons_of_mem _ hq)).1, by
            have := (h5 q (List.mem_cons_of_mem _ hq)).2; omega⟩
      · have hab : ∀ q ∈ r :: added, Apart q (sheetBlock (logT + logSheets)) := by
          intro q hq
          have := (h5 q hq).2
          have h2 : 2 ^ (logT + logSheets) + 2 ^ (logT + logSheets) ≤
              2 ^ (logT + (logSheets + 1)) := by rw [← Nat.add_assoc, pow_succ]; omega
          exact Or.inr (Or.inr (Or.inr (by simp only [sheetBlock]; omega)))
        obtain ⟨hr, hp⟩ := List.pairwise_cons.mp h6
        refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨fun q hq =>
          (hab q (List.mem_cons_of_mem _ hq)).symm, hp⟩⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hab r (List.mem_cons_self ..)
        · exact hr q hq

/-! ## Placing the segments -/

/-- **The allocator state**: the committed sheet bits, the free space and the placed tiles with
their segment indices. -/
structure State where
  /-- `log P_C`, the committed sheet bits. -/
  logSheets : ℕ
  /-- The free rectangles. -/
  free : List StraddleRect
  /-- The segment index and tile of each placed segment. -/
  placed : List (ℕ × StraddleRect)

/-- The free and placed rectangles of a state. -/
def State.rects (s : State) : List StraddleRect := s.free ++ s.placed.map Prod.snd

/-- **A rectangle for a request of `2^size` cells**: a free one, or the block that growth adds,
with the new sheet bits and free space.
`crates/binary-jolt-arith/src/family/segments.rs::Placement::allocate_until` (lines 411-431) -/
def pick (logT size : ℕ) (s : State) : Option (StraddleRect × ℕ × List StraddleRect) :=
  match take size s.free with
  | some (r, free) => some (r, s.logSheets, free)
  | none => grow logT size s.logSheets s.free

/-- The run of segments of the request size `size` at the head of the remaining segments. -/
def sizeRun (size : ℕ) (todo : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  todo.takeWhile fun x => min x.2 sizeCap == size

/-- **Place the next batch** of the run from the picked rectangle: the number of segments placed
and the new state. `crates/binary-jolt-arith/src/family/segments.rs::Placement::allocate_until`
(lines 432-436) and `crates/binary-jolt-arith/src/family/segments/free_rects.rs::FreeRects::carve`
(lines 224-228) -/
def advance (todo : List (ℕ × ℕ)) (size : ℕ) (p : StraddleRect × ℕ × List StraddleRect)
    (placed : List (ℕ × StraddleRect)) : ℕ × State :=
  let cut := carve p.2.2 p.1 size (sizeRun size todo).length todo.length
  let batch := (sizeRun size todo).take cut.1
  (batch.length, ⟨p.2.1, cut.2,
    placed ++ (batch.map Prod.fst).zip ((List.range batch.length).map (tile p.1 size))⟩)

/-- **Place the remaining segments** `todo`, in order, with `fuel` steps: each step places at
least one segment, so the number of segments suffices. Segments of size exponent `sizeCap` or
more request `2^sizeCap` cells.
`crates/binary-jolt-arith/src/family/segments.rs::Placement::allocate_until` (lines 377-445) -/
def place (logT : ℕ) : ℕ → List (ℕ × ℕ) → State → Option State
  | _, [], s => some s
  | 0, _ :: _, _ => none
  | fuel + 1, (j, e) :: rest, s =>
    (pick logT (min e sizeCap) s).bind fun p =>
      let a := advance ((j, e) :: rest) (min e sizeCap) p s.placed
      place logT fuel (((j, e) :: rest).drop a.1) a.2

/-- **The placement order**: the segment indices and exponents, largest exponent first and ties
in list order; exponents of `sizeCap` or more share one key.
`crates/binary-jolt-arith/src/family/segments.rs::SegmentOrder::count` (lines 195-221) -/
def placementOrder (exponents : List ℕ) : List (ℕ × ℕ) :=
  (exponents.zipIdx.map Prod.swap).mergeSort fun a b => decide (min b.2 sizeCap ≤ min a.2 sizeCap)

/-- The rectangle placed for segment `j`, the zero rectangle when none is.
`crates/binary-jolt-arith/src/family/segments.rs::Placement::allocate_until` (lines 391-399) -/
def rectAt (placed : List (ℕ × StraddleRect)) (j : ℕ) : StraddleRect :=
  ((placed.find? fun p => p.1 == j).map Prod.snd).getD ⟨0, 0, 0, 0⟩

/-- **The segment allocator on a layout of one trace sheet** with `used` native columns: the
committed sheet bits and one rectangle per segment, in segment order.
`crates/binary-jolt-arith/src/family/segments.rs::Placement::new` (lines 355-357), with
`Site::new` (lines 246-253) and `Placement::allocate` (lines 359-375) -/
def allocate (logT used : ℕ) (exponents : List ℕ) : Option (ℕ × List StraddleRect) :=
  if maxLogRows < logT then none
  else (place logT exponents.length (placementOrder exponents)
      ⟨0, singleSpare logT used, []⟩).map fun s =>
    (s.logSheets, (List.range exponents.length).map (rectAt s.placed))

/-! ## The allocator's output is valid -/

/-- **The allocator invariant** for the segment list `order` with `todo` left: the rows stay in
the limit, the free and placed rectangles form a packing, every segment is placed or left once,
and each placed tile has the size its segment requests. -/
structure Good (logT : ℕ) (order todo : List (ℕ × ℕ)) (s : State) : Prop where
  rows_le : logT + s.logSheets ≤ maxLogRows
  packing : Packing (logT + s.logSheets) s.rects
  perm : (s.placed.map Prod.fst ++ todo.map Prod.fst).Perm (order.map Prod.fst)
  todo_mem : ∀ x ∈ todo, x ∈ order
  sized : ∀ p ∈ s.placed, ∃ e, (p.1, e) ∈ order ∧ p.2.logColumns + p.2.logRows = min e sizeCap

/-- **`pick` keeps the allocator invariant's packing**: from a state within the row limit whose
rectangles form a packing, the rectangle it picks has at least `2^size` cells, the rows stay in
the limit, and the picked rectangle, the new free space and the placed rectangles form a packing
of the new rows. -/
theorem pick_spec {logT size : ℕ} {s : State} {p : StraddleRect × ℕ × List StraddleRect}
    (hs : logT + s.logSheets ≤ maxLogRows) (hp : Packing (logT + s.logSheets) s.rects)
    (h : pick logT size s = some p) :
    logT + p.2.1 ≤ maxLogRows ∧ size ≤ p.1.logColumns + p.1.logRows ∧
      Packing (logT + p.2.1) (p.1 :: (p.2.2 ++ s.placed.map Prod.snd)) := by
  unfold pick at h
  split at h
  · next r free ht =>
    cases h
    obtain ⟨hm, rfl, hsz⟩ := take_spec ht
    exact ⟨hs, hsz, hp.perm ((List.perm_cons_erase hm).append_right _)⟩
  · obtain ⟨h1, h2, h3, added, hfree, h5, h6⟩ := grow_spec h
    refine ⟨h1, h3, ?_⟩
    rw [hfree]
    have hle : logT + s.logSheets ≤ logT + p.2.1 := Nat.add_le_add_left h2 _
    refine Packing.perm (rs := (p.1 :: added) ++ s.rects) ⟨fun q hq => ?_, ?_⟩ ?_
    · rcases List.mem_append.mp hq with hq | hq
      · exact (h5 q hq).1
      · exact (hp.1 q hq).mono hle
    · refine List.pairwise_append.mpr ⟨h6, hp.2, fun a ha b hb => ?_⟩
      have := (h5 a ha).2
      have := (hp.1 b hb).2.2.2
      exact Or.inr (Or.inr (Or.inr (by omega)))
    · simp only [State.rects, List.cons_append, List.perm_cons, List.append_assoc]
      exact List.perm_iff_count.mpr fun a => by simp only [List.count_append]; omega

private theorem apart_of_mem {placed : List (ℕ × StraddleRect)}
    (h : (placed.map Prod.snd).Pairwise Apart) {a b : ℕ × StraddleRect} (ha : a ∈ placed)
    (hb : b ∈ placed) (hne : a ≠ b) : Apart a.2 b.2 := by
  induction placed with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.map_cons, List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with ha' | ha' <;> rcases List.mem_cons.mp hb with hb' | hb'
    · exact absurd (ha'.trans hb'.symm) hne
    · rw [ha']; exact h.1 _ (List.mem_map.mpr ⟨_, hb', rfl⟩)
    · rw [hb']; exact (h.1 _ (List.mem_map.mpr ⟨_, ha', rfl⟩)).symm
    · exact ih h.2 ha' hb'

/-- **One step keeps the invariant.** -/
theorem advance_good {logT : ℕ} {order rest : List (ℕ × ℕ)} {j e : ℕ} {s : State}
    {p : StraddleRect × ℕ × List StraddleRect} (hg : Good logT order ((j, e) :: rest) s)
    (h : pick logT (min e sizeCap) s = some p) :
    Good logT order (((j, e) :: rest).drop (advance ((j, e) :: rest) (min e sizeCap) p
      s.placed).1) (advance ((j, e) :: rest) (min e sizeCap) p s.placed).2 := by
  obtain ⟨hrows, hsize, hpack⟩ := pick_spec hg.rows_le hg.packing h
  set todo := (j, e) :: rest with htodo
  set size := min e sizeCap with hsz
  have hrun : 0 < (sizeRun size todo).length := by
    simp [sizeRun, todo, size]
  obtain ⟨added, hfree, hc1, -, hpieces⟩ :=
    carve_spec (free := p.2.2) (remaining := todo.length) (hpack.1 _ (List.mem_cons_self ..))
      hsize hrun
  set cut := carve p.2.2 p.1 size (sizeRun size todo).length todo.length with hcut
  set batch := (sizeRun size todo).take cut.1 with hbatch
  have hbl : batch.length ≤ cut.1 := List.length_take_le _ _
  have hpre : batch = todo.take batch.length :=
    List.prefix_iff_eq_take.mp ((List.take_prefix _ _).trans (List.takeWhile_prefix _))
  have hfst : ((batch.map Prod.fst).zip ((List.range batch.length).map (tile p.1 size))).map
      Prod.fst = batch.map Prod.fst := List.map_fst_zip (by simp)
  have hsnd : ((batch.map Prod.fst).zip ((List.range batch.length).map (tile p.1 size))).map
      Prod.snd = (List.range batch.length).map (tile p.1 size) := List.map_snd_zip (by simp)
  obtain ⟨hin, hap⟩ := hpieces batch.length hbl
  refine ⟨hrows, ?_, ?_, fun x hx => hg.todo_mem x (List.mem_of_mem_drop hx), ?_⟩
  · refine (hpack.replace hin hap).perm ?_
    simp only [advance, State.rects, ← hcut, ← hbatch, hfree, List.map_append, hsnd]
    exact List.perm_iff_count.mpr fun a => by simp only [List.count_append]; omega
  · simp only [advance, ← hcut, ← hbatch, List.map_append, hfst, List.append_assoc]
    have htd : batch ++ todo.drop batch.length = todo := by
      nth_rewrite 1 [hpre]
      exact List.take_append_drop _ _
    rw [← List.map_append, htd]
    exact hg.perm
  · intro q hq
    simp only [advance, ← hcut, ← hbatch, List.mem_append] at hq
    rcases hq with hq | hq
    · exact hg.sized q hq
    obtain ⟨h1, h2⟩ := List.of_mem_zip hq
    obtain ⟨x, hx, hxq⟩ := List.mem_map.mp h1
    obtain ⟨i, -, hiq⟩ := List.mem_map.mp h2
    have hxr : x ∈ sizeRun size todo := List.mem_of_mem_take hx
    have hpred := List.all_eq_true.mp List.all_takeWhile x hxr
    refine ⟨x.2, hxq ▸ hg.todo_mem x (List.takeWhile_subset _ hxr), ?_⟩
    rw [← hiq]
    have hw : tileWidth size p.1 ≤ size := min_le_left _ _
    have := beq_iff_eq.mp hpred
    change tileWidth size p.1 + (size - tileWidth size p.1) = _
    omega

/-- **The placement loop keeps the invariant** and ends with every segment placed. -/
theorem place_good {logT : ℕ} {order : List (ℕ × ℕ)} :
    ∀ (fuel : ℕ) (todo : List (ℕ × ℕ)) (s s' : State), Good logT order todo s →
      place logT fuel todo s = some s' → Good logT order [] s'
  | fuel, [], s, s', hg, h => by
    cases fuel <;> (simp only [place, Option.some.injEq] at h; exact h ▸ hg)
  | 0, _ :: _, _, _, _, h => by simp [place] at h
  | fuel + 1, (j, e) :: rest, s, s', hg, h => by
    simp only [place] at h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    exact place_good fuel _ _ _ (advance_good hg hp) h

/-- Entry `i` of the rectangle list is the tile placed for segment `i`, when each is placed once.
`crates/binary-jolt-arith/src/family/segments.rs::Placement::allocate_until` (lines 391-399) -/
theorem rectAt_mem {placed : List (ℕ × StraddleRect)} {n : ℕ}
    (hplaced : (placed.map Prod.fst).Perm (List.range n)) (i : ℕ) (r : StraddleRect)
    (hr : ((List.range n).map (rectAt placed))[i]? = some r) :
    ∃ q ∈ placed, q.1 = i ∧ r = q.2 := by
  obtain ⟨hi, hr⟩ := List.getElem?_eq_some_iff.mp hr
  simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range] at hr
  have : i ∈ placed.map Prod.fst := hplaced.mem_iff.mpr (List.mem_range.mpr hi)
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome.mpr (by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp this
      exact ⟨q, hq, beq_self_eq_true _⟩) : (placed.find? fun p => p.1 == i).isSome)
  refine ⟨q, List.mem_of_find?_eq_some hq, by simpa using List.find?_some hq, ?_⟩
  rw [← hr]
  simp only [rectAt, hq, Option.map_some, Option.getD_some]

/-- **Every successful allocation is a valid placement**: the rows stay within the limit, there
is one rectangle per segment, each aligned, inside the committed table of
$2^{\log T + \log P_C}$ rows and of the segment's size, and rectangles of distinct segments
are apart. -/
theorem allocate_valid {logT used : ℕ} {exponents : List ℕ} {logSheets : ℕ}
    {rects : List StraddleRect} (h : allocate logT used exponents = some (logSheets, rects)) :
    logT + logSheets ≤ maxLogRows ∧ rects.length = exponents.length ∧
      (∀ (i : ℕ) (r : StraddleRect), rects[i]? = some r → Inside (logT + logSheets) r ∧
        exponents[i]? = some (r.logColumns + r.logRows)) ∧
      ∀ (i i' : ℕ) (r r' : StraddleRect), rects[i]? = some r → rects[i']? = some r' → i ≠ i' →
        Apart r r' := by
  unfold allocate at h
  split at h
  · cases h
  next hlogT =>
  obtain ⟨s, hs, he⟩ := Option.map_eq_some_iff.mp h
  cases he
  have keys : (exponents.zipIdx.map Prod.swap).map Prod.fst = List.range exponents.length := by
    simp [List.map_map, Function.comp_def, List.range_eq_range']
  have hperm : ((placementOrder exponents).map Prod.fst).Perm (List.range exponents.length) :=
    keys ▸ (List.mergeSort_perm _ _).map _
  have hinit : Good logT (placementOrder exponents) (placementOrder exponents)
      ⟨0, singleSpare logT used, []⟩ := by
    refine ⟨by simp only [Nat.add_zero]; omega, ?_, by simp, fun _ hx => hx, by simp⟩
    simpa [State.rects] using (singleSpare_packing logT used).2
  have hg := place_good _ _ _ _ hinit hs
  have hplaced : (s.placed.map Prod.fst).Perm (List.range exponents.length) := by
    simpa using hg.perm.trans hperm
  have hat := rectAt_mem hplaced
  have hpl : (s.placed.map Prod.snd).Pairwise Apart := (List.pairwise_append.mp hg.packing.2).2.1
  have hin : ∀ q ∈ s.placed, Inside (logT + s.logSheets) q.2 := fun q hq =>
    hg.packing.1 _ (List.mem_append_right _ (List.mem_map_of_mem hq))
  refine ⟨hg.rows_le, by simp, fun i r hr => ?_, fun i i' r r' hr hr' hne => ?_⟩
  · obtain ⟨q, hq, rfl, rfl⟩ := hat i r hr
    obtain ⟨e, he, hsz⟩ := hg.sized q hq
    obtain ⟨y, hy, hyq⟩ := List.mem_map.mp ((List.mergeSort_perm _ _).mem_iff.mp he)
    have hlt := (hin q hq).size_lt hg.rows_le
    refine ⟨hin q hq, ?_⟩
    have hy' := List.mem_zipIdx_iff_getElem?.mp hy
    have hy1 : y = (e, q.1) := by
      obtain ⟨a, b⟩ := y
      simp only [Prod.swap_prod_mk, Prod.mk.injEq] at hyq
      rw [hyq.1, hyq.2]
    rw [hy1] at hy'
    rw [hy', hsz]
    have : min e sizeCap = e := by omega
    rw [this]
  · obtain ⟨q, hq, rfl, rfl⟩ := hat i r hr
    obtain ⟨q', hq', rfl, rfl⟩ := hat i' r' hr'
    exact apart_of_mem hpl hq hq' fun h => hne (h ▸ rfl)

end BinaryJoltQed.Piop.Stages.SegmentAllocator
