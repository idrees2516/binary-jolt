import BinaryJoltQed.Piop.Stages.Zicclsm.Rows

/-!
# The free space of the segment allocator

The segment allocator keeps the free cells of the committed table as aligned power-of-two
rectangles. This module models the free space: the rectangles and when they form a packing, the
spare columns of one trace sheet that start it, the choice of a free rectangle for a request,
and the cut of tiles from that rectangle, with the pieces that go back to the free space. It
proves that a cut keeps a packing.

The radix trees of `FreeRects` store, for each width and height, the free positions ordered by
row then column. A list with a minimum search returns the same rectangle, so the model keeps the
free space as a list.

## Main definitions

* `Inside`, `Apart`, `Within`, `Packing`: rectangles in a table of $2^{\mathit{rows}}$ rows.
* `singleSpare`, `take`, `carve`: the initial free space, the take order and the cut.

## Main statements

* `singleSpare_packing`, `take_spec`: the spare columns form a packing; a take removes a free
  rectangle with enough cells.
* `carve_spec`: the pieces of a cut and the tiles lie in the rectangle and are pairwise apart.
-/

namespace BinaryJoltQed.Piop.Stages.SegmentAllocator

/-- The trailing zeros of `n` among its `k` low bits. -/
def zerosBelow : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => if n % 2 = 0 then zerosBelow k (n / 2) + 1 else 0

/-- The trailing zeros of a 64-bit word, 64 for zero (`u64::trailing_zeros`). -/
def trailingZeros (n : ℕ) : ℕ := zerosBelow 64 n

/-- **`2` to the trailing zeros of `n` divides `n`**: the `zerosBelow k n` low bits of `n` that
the count passes are zero. -/
theorem two_pow_zerosBelow_dvd : ∀ k n, 2 ^ zerosBelow k n ∣ n
  | 0, _ => by simp [zerosBelow]
  | k + 1, n => by
    unfold zerosBelow
    split
    · next h =>
      have := Nat.mul_dvd_mul_right (two_pow_zerosBelow_dvd k (n / 2)) 2
      rwa [← pow_succ, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)] at this
    · simp

/-- **An address is aligned to `2` to its trailing zeros**, the alignment the allocator reads
off an address with `u64::trailing_zeros`. -/
theorem two_pow_trailingZeros_dvd (n : ℕ) : 2 ^ trailingZeros n ∣ n :=
  two_pow_zerosBelow_dvd 64 n

/-! ## Rectangles -/

/-- **The rectangle is aligned and inside the table**: its column and row are multiples of its
width and height, and it lies in the 256 columns and $2^{\mathit{rows}}$ rows.
`crates/binary-jolt-arith/src/family/segments.rs::Rect::fits_in` (lines 103-113) -/
def Inside (rows : ℕ) (r : StraddleRect) : Prop :=
  2 ^ r.logColumns ∣ r.column ∧ 2 ^ r.logRows ∣ r.row ∧ r.column + 2 ^ r.logColumns ≤ 256 ∧
    r.row + 2 ^ r.logRows ≤ 2 ^ rows

/-- **Two rectangles share no cell**: one ends before the other starts in columns or in rows.
`crates/binary-jolt-arith/src/family/segments.rs::Rect::valid_set` (lines 116-145) -/
def Apart (a b : StraddleRect) : Prop :=
  a.column + 2 ^ a.logColumns ≤ b.column ∨ b.column + 2 ^ b.logColumns ≤ a.column ∨
    a.row + 2 ^ a.logRows ≤ b.row ∨ b.row + 2 ^ b.logRows ≤ a.row

/-- The rectangle `a` lies inside the rectangle `r`. -/
def Within (a r : StraddleRect) : Prop :=
  r.column ≤ a.column ∧ a.column + 2 ^ a.logColumns ≤ r.column + 2 ^ r.logColumns ∧
    r.row ≤ a.row ∧ a.row + 2 ^ a.logRows ≤ r.row + 2 ^ r.logRows

/-- Two rectangles that share no cell are apart in either order. -/
theorem Apart.symm {a b : StraddleRect} (h : Apart a b) : Apart b a := by
  unfold Apart at *
  omega

/-- **A rectangle inside `r` is apart from every rectangle apart from `r`**: the pieces that
the allocator carves out of a free rectangle share no cell with the other free rectangles. -/
theorem Apart.of_within {a r b : StraddleRect} (h : Apart r b) (hw : Within a r) : Apart a b := by
  unfold Apart Within at *
  omega

/-- Rectangles that are apart hold no common cell. -/
theorem Apart.not_contains {a b : StraddleRect} (h : Apart a b) {column row : ℕ}
    (ha : a.Contains column row) : ¬ b.Contains column row := by
  unfold Apart StraddleRect.Contains at *
  omega

/-- **A packing**: every rectangle is aligned and inside the table, and any two are apart. -/
def Packing (rows : ℕ) (rs : List StraddleRect) : Prop :=
  (∀ r ∈ rs, Inside rows r) ∧ rs.Pairwise Apart

/-- A packing stays a packing in any order of its rectangles. -/
theorem Packing.perm {rows : ℕ} {rs ss : List StraddleRect} (h : Packing rows rs)
    (p : rs.Perm ss) : Packing rows ss :=
  ⟨fun _ hr => h.1 _ (p.mem_iff.mpr hr), h.2.perm p Apart.symm⟩

/-- Replacing a rectangle by pairwise apart rectangles inside it keeps a packing. -/
theorem Packing.replace {rows : ℕ} {r : StraddleRect} {rs ns : List StraddleRect}
    (h : Packing rows (r :: rs)) (hin : ∀ q ∈ ns, Within q r ∧ Inside rows q)
    (hp : ns.Pairwise Apart) : Packing rows (ns ++ rs) := by
  obtain ⟨hi, hr⟩ := h
  rw [List.pairwise_cons] at hr
  refine ⟨fun q hq => ?_, List.pairwise_append.mpr ⟨hp, hr.2, fun a ha b hb => ?_⟩⟩
  · rcases List.mem_append.mp hq with hq | hq
    · exact (hin q hq).2
    · exact hi q (List.mem_cons_of_mem _ hq)
  · exact (hr.1 b hb).of_within (hin a ha).1

/-- The table can grow: a packing stays one in a taller table. -/
theorem Inside.mono {rows rows' : ℕ} {r : StraddleRect} (h : Inside rows r) (le : rows ≤ rows') :
    Inside rows' r :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans (Nat.pow_le_pow_right (by decide) le)⟩


private theorem add_le_of_dvd {a b m : ℕ} (ha : m ∣ a) (hb : m ∣ b) (h : a < b) : a + m ≤ b := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
  have : x < y := Nat.lt_of_mul_lt_mul_left h
  have := Nat.mul_le_mul_left m (Nat.succ_le_of_lt this)
  rw [Nat.mul_succ] at this
  exact this

private theorem twice {i j : ℕ} (lt : i < j) : 2 ^ i + 2 ^ i ≤ (2 : ℕ) ^ j := by
  rw [← Nat.mul_two, ← pow_succ]
  exact Nat.pow_le_pow_right (by decide) lt

/-! ## The spare columns -/

/-- **The spare columns of a single trace sheet**, from column `column` up: maximal aligned
power-of-two runs of at most 256 columns, each $T$ rows high.
`crates/binary-jolt-arith/src/family/segments.rs::Placement::single_spare` (lines 567-580) -/
def singleSpare (logT column : ℕ) : List StraddleRect :=
  if column < 256 then
    ⟨column, 0, min (trailingZeros column) 8, logT⟩ ::
      singleSpare logT (column + 2 ^ min (trailingZeros column) 8)
  else []
termination_by 256 - column
decreasing_by have := Nat.two_pow_pos (min (trailingZeros column) 8); omega

/-- The spare runs are aligned, inside the trace sheet, start at `column` or later, and are
pairwise apart. -/
theorem singleSpare_packing (logT column : ℕ) :
    (∀ r ∈ singleSpare logT column, column ≤ r.column) ∧
      Packing logT (singleSpare logT column) := by
  suffices ∀ n column, 256 - column = n → (∀ r ∈ singleSpare logT column, column ≤ r.column) ∧
      Packing logT (singleSpare logT column) from this _ column rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro column hn
  rw [singleSpare]
  split
  · next hc =>
    have hk8 : min (trailingZeros column) 8 ≤ 8 := min_le_right _ _
    have hdvd : 2 ^ min (trailingZeros column) 8 ∣ column :=
      (Nat.pow_dvd_pow 2 (min_le_left _ _)).trans (two_pow_trailingZeros_dvd column)
    have hend : column + 2 ^ min (trailingZeros column) 8 ≤ 256 :=
      add_le_of_dvd hdvd ((Nat.pow_dvd_pow 2 hk8).trans (by decide : 2 ^ 8 ∣ 256)) hc
    have hpos := Nat.two_pow_pos (min (trailingZeros column) 8)
    obtain ⟨hge, hpack⟩ := ih _ (by omega) (column + 2 ^ min (trailingZeros column) 8) rfl
    refine ⟨fun r hr => ?_, fun r hr => ?_, List.pairwise_cons.mpr ⟨fun r hr => ?_, hpack.2⟩⟩
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact le_rfl
      · have := hge r hr
        omega
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨hdvd, dvd_zero _, hend, (Nat.zero_add _).le⟩
      · exact hpack.1 r hr
    · exact Or.inl (hge r hr)
  · exact ⟨fun _ h => by simp at h, fun _ h => by simp at h, List.Pairwise.nil⟩

/-! ## Taking a free rectangle -/

/-- **The take order**: the larger width first, then the smaller height, the lower row and the
lower column. `crates/binary-jolt-arith/src/family/segments/free_rects.rs::FreeRects::take`
(lines 158-180) and `FreeRects::pop_position` (lines 136-153): a bucket's tree keeps its least
position `row · 256 + column` at its left edge. -/
def Before (a b : StraddleRect) : Prop :=
  b.logColumns < a.logColumns ∨ a.logColumns = b.logColumns ∧ (a.logRows < b.logRows ∨
    a.logRows = b.logRows ∧ (a.row < b.row ∨ a.row = b.row ∧ a.column < b.column))

/-- The take order is decidable, so that `better` can compare two rectangles. -/
instance (a b : StraddleRect) : Decidable (Before a b) := by
  unfold Before
  infer_instance

/-- One step of the minimum search over the free rectangles of at least `2^size` cells. -/
def better (size : ℕ) (acc : Option StraddleRect) (r : StraddleRect) : Option StraddleRect :=
  if size ≤ r.logColumns + r.logRows ∧ acc.all (fun b => decide (Before r b)) then some r
  else acc

/-- **Take a free rectangle** of at least `2^size` cells, first in the take order, and remove it
from the free space. `crates/binary-jolt-arith/src/family/segments/free_rects.rs::FreeRects::take`
(lines 158-180) -/
def take (size : ℕ) (free : List StraddleRect) : Option (StraddleRect × List StraddleRect) :=
  (free.foldl (better size) none).map fun r => (r, free.erase r)

private theorem foldl_better {size : ℕ} {r : StraddleRect} :
    ∀ (l : List StraddleRect) (acc : Option StraddleRect), l.foldl (better size) acc = some r →
      acc = some r ∨ (r ∈ l ∧ size ≤ r.logColumns + r.logRows)
  | [], _, h => Or.inl h
  | x :: xs, acc, h => by
    rcases foldl_better xs _ h with h | h
    · unfold better at h
      split at h
      · next hc =>
        cases h
        exact Or.inr ⟨List.mem_cons_self .., hc.1⟩
      · exact Or.inl h
    · exact Or.inr ⟨List.mem_cons_of_mem _ h.1, h.2⟩

/-- **What `take` returns**: a free rectangle `r` of at least `2^size` cells, and the free space
without it. -/
theorem take_spec {size : ℕ} {free rest : List StraddleRect} {r : StraddleRect}
    (h : take size free = some (r, rest)) :
    r ∈ free ∧ rest = free.erase r ∧ size ≤ r.logColumns + r.logRows := by
  obtain ⟨b, hb, he⟩ := Option.map_eq_some_iff.mp h
  cases he
  rcases foldl_better free none hb with h | h
  · cases h
  · exact ⟨h.1, rfl, h.2⟩

/-! ## Cutting tiles -/

/-- The width exponent of a tile of `2^size` cells cut from `r`: as wide as `r` allows. -/
def tileWidth (size : ℕ) (r : StraddleRect) : ℕ := min size r.logColumns

/-- The height exponent of a tile of `2^size` cells cut from `r`. -/
def tileHeight (size : ℕ) (r : StraddleRect) : ℕ := size - tileWidth size r

/-- **Tile `i`** of `2^size` cells of `r`: the tiles stack from the top left of `r`, one tile
height apart. `crates/binary-jolt-arith/src/family/segments/free_rects.rs::FreeRects::carve`
(lines 218-228) -/
def tile (r : StraddleRect) (size i : ℕ) : StraddleRect :=
  ⟨r.column, r.row + i * 2 ^ tileHeight size r, tileWidth size r, tileHeight size r⟩

/-- **The rows of `r` from row `next` on**, returned to the free space as aligned blocks of the
full width of `r`: each block is as high as the trailing zeros of its first row.
`crates/binary-jolt-arith/src/family/segments/free_rects.rs::FreeRects::carve` (lines 232-243) -/
def rowPieces (r : StraddleRect) (next : ℕ) : List StraddleRect :=
  if next < r.row + 2 ^ r.logRows then
    { r with row := next, logRows := trailingZeros next } ::
      rowPieces r (next + 2 ^ trailingZeros next)
  else []
termination_by r.row + 2 ^ r.logRows - next
decreasing_by have := Nat.two_pow_pos (trailingZeros next); omega

/-- **The side pieces of a single tile**: beside a tile of width `2^width` and height
`2^height`, the blocks of widths `2^width, …, 2^(w_r − 1)` at the tile's rows.
`crates/binary-jolt-arith/src/family/segments/free_rects.rs::FreeRects::carve` (lines 244-253) -/
def sidePieces (r : StraddleRect) (width height : ℕ) : List StraddleRect :=
  (List.range' width (r.logColumns - width)).map fun w => ⟨r.column + 2 ^ w, r.row, w, height⟩

/-- **The rows a width guarantees**: the sum of `2^h` over the heights `h` of the free
rectangles of width `2^w`, the bit mask `populated[w]` read as a number.
`crates/binary-jolt-arith/src/family/segments/free_rects.rs::FreeRects` (lines 24-30) -/
def populatedRows (free : List StraddleRect) (w : ℕ) : ℕ :=
  (((free.filter fun r => r.logColumns == w).map (·.logRows)).dedup.map (2 ^ ·)).sum

/-- **The side pieces are dropped** when the tile takes the full width of `r`, or when all
`remaining` segments fit in the tile rows of `r` and the free rows of its width.
`crates/binary-jolt-arith/src/family/segments/free_rects.rs::FreeRects::carve` (lines 208-211) -/
def SkipSides (free : List StraddleRect) (r : StraddleRect) (size remaining : ℕ) : Prop :=
  tileWidth size r = r.logColumns ∨
    remaining ≤ 2 ^ (r.logRows - tileHeight size r) + populatedRows free r.logColumns

/-- Whether the side pieces are dropped is decidable, so that the allocator can branch on it. -/
instance (free : List StraddleRect) (r : StraddleRect) (size remaining : ℕ) :
    Decidable (SkipSides free r size remaining) := by
  unfold SkipSides
  infer_instance

/-- **The number of tiles cut at once**: as many as `r` holds and the run of `run` equal sizes
needs when the side pieces are dropped, otherwise one.
`crates/binary-jolt-arith/src/family/segments/free_rects.rs::FreeRects::carve` (lines 212-216) -/
def cutCount (free : List StraddleRect) (r : StraddleRect) (size run remaining : ℕ) : ℕ :=
  if SkipSides free r size remaining then min (2 ^ (r.logRows - tileHeight size r)) run else 1

/-- **Cut tiles of `2^size` cells from `r`** for a run of `run` equal sizes, with `remaining`
segments left in all: the number of tiles and the new free space. When the tiles are the last
segments nothing returns to the free space; otherwise the rows below the tiles and, unless
dropped, the side pieces do.
`crates/binary-jolt-arith/src/family/segments/free_rects.rs::FreeRects::carve` (lines 185-255) -/
def carve (free : List StraddleRect) (r : StraddleRect) (size run remaining : ℕ) :
    ℕ × List StraddleRect :=
  if remaining = cutCount free r size run remaining then (cutCount free r size run remaining, free)
  else
    (cutCount free r size run remaining,
      free ++ rowPieces r (r.row + cutCount free r size run remaining * 2 ^ tileHeight size r) ++
        if SkipSides free r size remaining then [] else
          sidePieces r (tileWidth size r) (tileHeight size r))

/-- The row pieces of an aligned rectangle from a row inside it: they have its columns, start at
`next` or later, end inside it, are aligned and pairwise apart. -/
theorem rowPieces_spec (r : StraddleRect) (hrow : 2 ^ r.logRows ∣ r.row) (next : ℕ)
    (hnext : r.row < next) :
    (∀ q ∈ rowPieces r next, q.column = r.column ∧ q.logColumns = r.logColumns ∧
      next ≤ q.row ∧ q.row + 2 ^ q.logRows ≤ r.row + 2 ^ r.logRows ∧ 2 ^ q.logRows ∣ q.row) ∧
      (rowPieces r next).Pairwise Apart := by
  suffices ∀ n next, r.row + 2 ^ r.logRows - next = n → r.row < next →
      (∀ q ∈ rowPieces r next, q.column = r.column ∧ q.logColumns = r.logColumns ∧
        next ≤ q.row ∧ q.row + 2 ^ q.logRows ≤ r.row + 2 ^ r.logRows ∧ 2 ^ q.logRows ∣ q.row) ∧
        (rowPieces r next).Pairwise Apart from this _ next rfl hnext
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro next hn hnext
  rw [rowPieces]
  split
  · next hlt =>
    have hd := two_pow_trailingZeros_dvd next
    have hend : next + 2 ^ trailingZeros next ≤ r.row + 2 ^ r.logRows := by
      rcases le_or_gt (trailingZeros next) r.logRows with hle | hgt
      · exact add_le_of_dvd hd (dvd_add ((Nat.pow_dvd_pow 2 hle).trans hrow)
          (Nat.pow_dvd_pow 2 hle)) hlt
      · have := add_le_of_dvd hrow ((Nat.pow_dvd_pow 2 hgt.le).trans hd) hnext
        omega
    have hpos := Nat.two_pow_pos (trailingZeros next)
    obtain ⟨hq, hp⟩ := ih _ (by omega) (next + 2 ^ trailingZeros next) rfl (by omega)
    refine ⟨fun q hmem => ?_, List.pairwise_cons.mpr ⟨fun q hmem => ?_, hp⟩⟩
    · rcases List.mem_cons.mp hmem with rfl | hmem
      · exact ⟨rfl, rfl, le_rfl, hend, hd⟩
      · obtain ⟨h1, h2, h3, h4, h5⟩ := hq q hmem
        exact ⟨h1, h2, by omega, h4, h5⟩
    · exact Or.inr (Or.inr (Or.inl (hq q hmem).2.2.1))
  · exact ⟨fun _ h => by simp at h, List.Pairwise.nil⟩

/-- A tile is no wider than the rectangle it is cut from. -/
theorem tileWidth_le (size : ℕ) (r : StraddleRect) : tileWidth size r ≤ r.logColumns :=
  min_le_right _ _

/-- A tile of at most the cells of `r` is no higher than `r`. -/
theorem tileHeight_le {size : ℕ} {r : StraddleRect} (hsize : size ≤ r.logColumns + r.logRows) :
    tileHeight size r ≤ r.logRows := by
  unfold tileHeight tileWidth
  omega

/-- A cut takes at least one tile, at most the tile rows of `r`, and more than one only in a run.
`crates/binary-jolt-arith/src/family/segments/free_rects.rs::FreeRects::carve` (lines 212-216) -/
theorem cutCount_spec {free : List StraddleRect} {r : StraddleRect} {size run remaining : ℕ}
    (hrun : 0 < run) :
    1 ≤ cutCount free r size run remaining ∧
      cutCount free r size run remaining ≤ 2 ^ (r.logRows - tileHeight size r) ∧
      (cutCount free r size run remaining ≤ run ∨ cutCount free r size run remaining = 1) := by
  have := Nat.two_pow_pos (r.logRows - tileHeight size r)
  unfold cutCount
  split
  · exact ⟨le_min (by omega) hrun, min_le_left _ _, Or.inl (min_le_right _ _)⟩
  · exact ⟨le_rfl, by omega, Or.inr rfl⟩

/-- Tile `i < c` of a cut of `c` tiles lies in `r`, is aligned and inside, and ends by tile `c`. -/
theorem tile_spec {rows : ℕ} {r : StraddleRect} {size c i : ℕ} (hr : Inside rows r)
    (hsize : size ≤ r.logColumns + r.logRows) (hc : c ≤ 2 ^ (r.logRows - tileHeight size r))
    (hi : i < c) :
    Within (tile r size i) r ∧ Inside rows (tile r size i) ∧
      r.row + i * 2 ^ tileHeight size r + 2 ^ tileHeight size r ≤
        r.row + c * 2 ^ tileHeight size r := by
  obtain ⟨hcol, hrw, hcr, hrr⟩ := hr
  have hHr := tileHeight_le hsize
  have hW1 := tileWidth_le size r
  set W := tileWidth size r with hW
  set H := tileHeight size r with hH
  have hcap : 2 ^ (r.logRows - H) * 2 ^ H = 2 ^ r.logRows := by
    rw [← pow_add, Nat.sub_add_cancel hHr]
  have hHdvd : 2 ^ H ∣ r.row := (Nat.pow_dvd_pow 2 hHr).trans hrw
  have hWc := Nat.pow_le_pow_right (by decide : 0 < 2) hW1
  have h1 : i * 2 ^ H + 2 ^ H ≤ c * 2 ^ H := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hi
  have h2 : c * 2 ^ H ≤ 2 ^ r.logRows := hcap ▸ Nat.mul_le_mul_right _ hc
  refine ⟨⟨le_rfl, Nat.add_le_add_left hWc _, Nat.le_add_right _ _, by
    change r.row + i * 2 ^ H + 2 ^ H ≤ _; omega⟩, ⟨(Nat.pow_dvd_pow 2 hW1).trans hcol,
    dvd_add hHdvd (Dvd.intro_left _ rfl), by change r.column + 2 ^ W ≤ 256; omega, by
    change r.row + i * 2 ^ H + 2 ^ H ≤ _; omega⟩, by omega⟩

/-- The first `k ≤ c` tiles of a cut of `c` tiles stack in `r` by tile `c` and are apart. -/
theorem tiles_spec {rows : ℕ} {r : StraddleRect} {size c k : ℕ} (hr : Inside rows r)
    (hsize : size ≤ r.logColumns + r.logRows) (hc : c ≤ 2 ^ (r.logRows - tileHeight size r))
    (hk : k ≤ c) :
    (∀ q ∈ (List.range k).map (tile r size), Within q r ∧ Inside rows q ∧
      q.row + 2 ^ q.logRows ≤ r.row + c * 2 ^ tileHeight size r) ∧
      ((List.range k).map (tile r size)).Pairwise Apart := by
  refine ⟨fun q hq => ?_, List.pairwise_map.mpr (List.pairwise_lt_range.imp fun {i j} hij => ?_)⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    exact tile_spec hr hsize hc (lt_of_lt_of_le (List.mem_range.mp hi) hk)
  · have : i * 2 ^ tileHeight size r + 2 ^ tileHeight size r ≤ j * 2 ^ tileHeight size r := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hij
    have : r.row + i * 2 ^ tileHeight size r + 2 ^ tileHeight size r ≤
        r.row + j * 2 ^ tileHeight size r := by omega
    exact Or.inr (Or.inr (Or.inl this))

/-- The row pieces of an aligned rectangle inside the table, from a row inside it, lie in it. -/
theorem rowPieces_inside {rows : ℕ} {r : StraddleRect} (hr : Inside rows r) {next : ℕ}
    (hnext : r.row < next) : ∀ q ∈ rowPieces r next, Within q r ∧ Inside rows q := by
  obtain ⟨hc, hrw, hcr, hrr⟩ := hr
  intro q hq
  obtain ⟨h1, h2, h3, h4, h5⟩ := (rowPieces_spec r hrw _ hnext).1 q hq
  exact ⟨⟨h1.ge, by rw [h1, h2], by omega, h4⟩, ⟨h2 ▸ h1 ▸ hc, h5, by rw [h1, h2]; exact hcr,
    by omega⟩⟩

/-- The side pieces a cut returns lie in `r` beside its one tile and are pairwise apart.
`crates/binary-jolt-arith/src/family/segments/free_rects.rs::FreeRects::carve` (lines 244-253) -/
theorem cutSides_spec {rows : ℕ} {free : List StraddleRect} {r : StraddleRect}
    {size run remaining : ℕ} (hr : Inside rows r) (hsize : size ≤ r.logColumns + r.logRows) :
    (∀ q ∈ (if SkipSides free r size remaining then [] else
        sidePieces r (tileWidth size r) (tileHeight size r)),
      cutCount free r size run remaining = 1 ∧ Within q r ∧ Inside rows q ∧
        r.column + 2 ^ tileWidth size r ≤ q.column ∧
        q.row + 2 ^ q.logRows = r.row + 2 ^ tileHeight size r) ∧
      (if SkipSides free r size remaining then [] else
        sidePieces r (tileWidth size r) (tileHeight size r)).Pairwise Apart := by
  by_cases hs : SkipSides free r size remaining
  · rw [ite_eq_left hs]
    exact ⟨fun _ h => by simp at h, List.Pairwise.nil⟩
  rw [ite_eq_right hs]
  obtain ⟨hc, hrw, hcr, hrr⟩ := hr
  have hHr := tileHeight_le hsize
  set W := tileWidth size r with hW
  set H := tileHeight size r with hH
  have hHdvd : 2 ^ H ∣ r.row := (Nat.pow_dvd_pow 2 hHr).trans hrw
  have hHr' := Nat.pow_le_pow_right (by decide : 0 < 2) hHr
  refine ⟨fun q hq => ?_, List.pairwise_map.mpr ((List.pairwise_lt_range' 1).imp
    fun {i j} hij => ?_)⟩
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hq
    obtain ⟨hw1, hw2⟩ : W ≤ w ∧ w < r.logColumns := by
      obtain ⟨_, _, rfl⟩ := List.mem_range'.mp hw
      omega
    have := twice hw2
    have h3 := Nat.pow_le_pow_right (by decide : 0 < 2) hw1
    have h4 : 2 ^ w ∣ r.column := (Nat.pow_dvd_pow 2 hw2.le).trans hc
    refine ⟨by simp only [cutCount, ite_eq_right hs], ⟨by dsimp only; omega, by dsimp only; omega,
      le_rfl, by dsimp only; omega⟩, ⟨dvd_add h4 dvd_rfl, hHdvd, by dsimp only; omega,
      by dsimp only; omega⟩, by show r.column + 2 ^ W ≤ r.column + 2 ^ w; omega, rfl⟩
  · have := twice hij
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hij.le
    exact Or.inl (by dsimp only; omega)

/-- **The pieces of a cut**: cutting from an aligned rectangle `r` inside the table with at
least `2^size` cells, for a nonempty run, adds rectangles to the free space that, together with
any `k ≤ count` tiles, lie in `r`, are aligned, inside the table and pairwise apart. At least
one tile is cut, and at most the run when more than one is. -/
theorem carve_spec {rows : ℕ} {free : List StraddleRect} {r : StraddleRect}
    {size run remaining : ℕ} (hr : Inside rows r) (hsize : size ≤ r.logColumns + r.logRows)
    (hrun : 0 < run) :
    ∃ added, (carve free r size run remaining).2 = free ++ added ∧
      1 ≤ (carve free r size run remaining).1 ∧
      ((carve free r size run remaining).1 ≤ run ∨ (carve free r size run remaining).1 = 1) ∧
      ∀ k ≤ (carve free r size run remaining).1,
        (∀ q ∈ added ++ (List.range k).map (tile r size), Within q r ∧ Inside rows q) ∧
          (added ++ (List.range k).map (tile r size)).Pairwise Apart := by
  have hcount1 := cutCount_spec (free := free) (r := r) (size := size) (remaining := remaining) hrun
  obtain ⟨hside, hsidep⟩ := cutSides_spec (free := free) (run := run) (remaining := remaining) hr
    hsize
  have htiles := fun k (hk : k ≤ cutCount free r size run remaining) =>
    tiles_spec hr hsize hcount1.2.1 hk
  set W := tileWidth size r with hW
  set H := tileHeight size r with hH
  set count := cutCount free r size run remaining with hcount
  by_cases hlast : remaining = count
  · refine ⟨[], by simp only [carve, ← hcount, ite_eq_left hlast, List.append_nil], ?_⟩
    simp only [carve, ← hcount, ite_eq_left hlast, List.nil_append]
    exact ⟨hcount1.1, hcount1.2.2, fun k hk => ⟨fun q hq => ⟨((htiles k hk).1 q hq).1,
      ((htiles k hk).1 q hq).2.1⟩, (htiles k hk).2⟩⟩
  have hnext : r.row < r.row + count * 2 ^ H := by
    have := Nat.mul_le_mul_right (2 ^ H) hcount1.1
    have := Nat.two_pow_pos H
    omega
  have hrq := (rowPieces_spec r hr.2.1 _ hnext).1
  have hrows := rowPieces_inside hr hnext
  set sides := if SkipSides free r size remaining then [] else sidePieces r W H with hsides
  refine ⟨rowPieces r (r.row + count * 2 ^ H) ++ sides, ?_, ?_⟩
  · simp only [carve, ← hcount, ite_eq_right hlast, List.append_assoc]
    rfl
  simp only [carve, ← hcount, ite_eq_right hlast]
  refine ⟨hcount1.1, hcount1.2.2, fun k hk => ⟨fun q hq => ?_, ?_⟩⟩
  · rcases List.mem_append.mp hq with hq | hq
    · rcases List.mem_append.mp hq with hq | hq
      · exact hrows q hq
      · exact ⟨(hside q hq).2.1, (hside q hq).2.2.1⟩
    · exact ⟨((htiles k hk).1 q hq).1, ((htiles k hk).1 q hq).2.1⟩
  · refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨(rowPieces_spec r hr.2.1 _
      hnext).2, hsidep, fun a ha b hb => ?_⟩, (htiles k hk).2, fun a ha b hb => ?_⟩
    · obtain ⟨-, -, h3, -⟩ := hrq a ha
      have := (hside b hb).2.2.2.2
      rw [(hside b hb).1, one_mul] at h3
      exact Or.inr (Or.inr (Or.inr (by omega)))
    · have hb' := (htiles k hk).1 b hb
      rcases List.mem_append.mp ha with ha | ha
      · have := (hrq a ha).2.2.1
        exact Or.inr (Or.inr (Or.inr (by omega)))
      · obtain ⟨h1, -, -, h4, -⟩ := hside a ha
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
        have : i = 0 := by have := List.mem_range.mp hi; omega
        subst this
        exact Or.inr (Or.inl (by change r.column + 2 ^ W ≤ a.column; exact h4))

end BinaryJoltQed.Piop.Stages.SegmentAllocator
