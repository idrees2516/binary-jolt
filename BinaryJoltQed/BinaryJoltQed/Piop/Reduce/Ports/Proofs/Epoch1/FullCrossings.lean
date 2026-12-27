import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Epoch1.Materialization
import BinaryJoltQed.Spec.Full.Defs.Placement.Epoch1
import BinaryJoltQed.Spec.Full.Epoch1.BaseGeometry

/-!
# The crossing families inside the full placement

A full epoch-1 placement holds one rectangle per retained segment. The crossing families do not
come first. This module finds where they start and reads the crossing tables from there.

## How Rust orders the retained rectangles

Rust lays out the retained segments in the order of its family catalogue. It walks the catalogue
rows that are retained binary families or Keccak: Xgf128, then Keccak, then Zbc
(`crates/binary-jolt-arith/src/family/catalogue.rs::FAMILIES`). An Xgf128 or Zbc family
adds its segments when it has a capacity. Keccak adds the segments of each present partition,
short before sponge. The crossing segments come last, loads before stores
(`binary/descriptor.rs::RetainedShape::with_precomputed`). The placement then has one rectangle per
segment, in that order.

The verifier reads the crossing rectangles after skipping all Keccak and binary rectangles. It
adds the rectangle counts of the Keccak partitions and of the binary families, and slices the
placement from that offset (`statement/straddle.rs::FamilyDescriptor::straddle_rectangles`). It then
gives each present crossing family, loads first, its segment count times its piece count of
rectangles (`crates/binary-jolt-verifier/src/statement/straddle.rs::placed_straddles`).

## The same order in Lean

`Full.Epoch1.retainedSegmentsOn` lists the Xgf128 segments, the Keccak segments, the Zbc
segments, and then `Full.Epoch1.straddleSegments`. The admission clause
`Full.Epoch1.PlacementAdmitted.rects` says the placement has one rectangle per such segment, of
that size. So the crossing families start at the index `crossingStart`: the Xgf128, Keccak and Zbc
segment counts added up. The rectangles from there on are exactly the crossing segments
(`retained_drop_crossingStart`).

Today's placement `Spec.Epoch1.PlacedHeader` has no binary or Keccak family. Its crossing
segments come first (`Spec.Epoch1.Header.prefix`), so its crossing offset is zero.

## The crossing projection

`crossingAddresses` gives each crossing cell the address it has in the full placement. Block `k`
of the crossing cells fills rectangle `start + k` (`mem_crossingAddresses`). On an admitted
placement, with `start = crossingStart`, each block has exactly the size of its rectangle
(`crossingBlocks_fill`).

## The unused suffix at the full boundary

`crossingRows` reads the crossing tables from the full placement. A rank from the capacity on has
no cell in the crossing blocks, so its row reads as blank on any committed table
(`crossingRows_unused`). `fullCrossingView` is that view at every oracle datum, and
`fullCrossingView_unused` is the table law `PastCapacityUnused` for it. Unlike the law for
`Ported.placedView`, it reads the crossings where Rust does, after the Xgf128, Keccak and Zbc
rectangles.

## Main definitions

* `crossingStart`: the index of the first crossing rectangle in a full placement.
* `crossingBlocks`, `crossingAddresses`: the crossing cells and their full addresses.
* `SheetBits`, `readCrossing`, `crossingRows`, `fullCrossingView`: the crossing tables read from
  the full placement.

## Main statements

* `retained_drop_crossingStart`: the retained segments from that index on are the crossing
  segments.
* `mem_crossingAddresses`: a crossing cell sits in rectangle `start + k` of the full placement.
* `crossingBlocks_lengths`, `crossingBlocks_fill`: the blocks have the sizes of those rectangles.
* `not_mem_crossingBlocks`, `readCrossing_of_not_mem`: suffix cells are absent and read as zero.
* `crossingRows_unused`, `fullCrossingView_unused`: the ranks past the capacity are unused.
-/

namespace BinaryJoltQed.Piop.Reduce.Ports.Epoch1

open BinaryJoltQed.Full.Epoch1 (RecordEntries binaryAux binarySegments keccakSegmentsOn
  retainedSegmentsOf retainedSegmentsOn straddleSegments)
open BinaryJoltQed.Spec (pointerIndicators straddleWidths)
open BinaryJoltQed.Spec.Epoch1 (CrossingCell crossingCells)

/-- **The index of the first crossing rectangle in a full placement.** The Xgf128, Keccak and Zbc
rectangles come first, so the index is their segment count. It is `none` where a Keccak shape
fails, as in `Full.Epoch1.retainedSegmentsOf`.

Read `crossingStart placement logT logKRam logKBytecode entries`. The Keccak segments use the
chunk widths of the selected native layout.

`statement/straddle.rs::FamilyDescriptor::straddle_rectangles` -/
def crossingStart (placement : BinaryJoltQed.Full.Placement) (logT logKRam logKBytecode : ℕ)
    (entries : RecordEntries) : Option ℕ := do
  let keccak ← keccakSegmentsOn logT (placement.widths logKBytecode logKRam) entries
  let aux := binaryAux placement logT
  some ((binarySegments entries aux true).length + keccak.length +
    (binarySegments entries aux false).length)

/-- **The retained segments from the crossing index on are the crossing segments.** Whenever the
retained segments of a full placement are defined, so is `crossingStart`. Dropping that many
segments leaves `Full.Epoch1.straddleSegments`, loads before stores.

Why the premise is there:
* `retained`: the retained segments exist, so every Keccak partition has a shape.

`binary/descriptor.rs::RetainedShape::with_precomputed` -/
theorem retained_drop_crossingStart {placement : BinaryJoltQed.Full.Placement}
    {logT logKRam logKBytecode : ℕ} {entries : RecordEntries} {segments : List ℕ}
    (retained : retainedSegmentsOf placement logT logKRam logKBytecode entries = some segments) :
    ∃ start, crossingStart placement logT logKRam logKBytecode entries = some start ∧
      segments.drop start = straddleSegments logT logKRam entries := by
  unfold retainedSegmentsOf retainedSegmentsOn at retained
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at retained
  obtain ⟨keccak, found, built⟩ := retained
  let aux := binaryAux placement logT
  refine ⟨(binarySegments entries aux true).length + keccak.length +
    (binarySegments entries aux false).length, ?_, ?_⟩
  · unfold crossingStart
    rw [BinaryJoltQed.Full.Placement.widths, found]
    rfl
  · rw [← built]
    exact List.drop_left' (by simp [aux, Nat.add_assoc])

/-! ### The crossing projection of the full placement -/

/-- **The cells of the crossing families, one list per rectangle**: loads, then stores. They are
the cells of `Spec.Epoch1.crossingCells` for the trace and RAM exponents and the physical ranks of
`geometry`. An absent family, with no ranks, has no rectangle.

`crates/binary-jolt-verifier/src/statement/straddle.rs::placed_straddles` -/
def crossingBlocks (geometry : Geometry) : List (List CrossingCell) :=
  Piop.Straddle.Family.all.flatMap fun family =>
    crossingCells geometry.ports.logCycles geometry.ports.logRamWords
      (geometry.ports.recordCapacity family) family

/-- **The address of each crossing cell in the full placement.** The crossing rectangles are the
rectangles from index `start` on. Block `k` of `crossingBlocks` fills rectangle `start + k`, one
cell per local index.

Read `crossingAddresses geometry rects start`. Each entry pairs a `(column, row)` address with the
cell stored there. With `start = crossingStart ...` this is Rust's slice of the placement.

`statement/straddle.rs::FamilyDescriptor::straddle_rectangles`,
`crates/binary-jolt-arith/src/family/segments.rs::Rect::cell` -/
def crossingAddresses (geometry : Geometry) (rects : List BinaryJoltQed.Full.Rect) (start : ℕ) :
    List ((ℕ × ℕ) × CrossingCell) :=
  ((rects.drop start).zip (crossingBlocks geometry)).flatMap fun (rect, cells) =>
    cells.zipIdx.map fun (cell, index) => (rect.cell index, cell)

/-- **A crossing cell sits in the full rectangle at the offset plus its block index.** The cell at
index `index` of crossing block `k` has the address of local index `index` in rectangle
`start + k` of the full placement. Nothing else has an address.

`statement/straddle.rs::FamilyDescriptor::straddle_rectangles` -/
theorem mem_crossingAddresses {geometry : Geometry} {rects : List BinaryJoltQed.Full.Rect}
    {start : ℕ} {address : ℕ × ℕ} {cell : CrossingCell} :
    (address, cell) ∈ crossingAddresses geometry rects start ↔
      ∃ k rect cells index, rects[start + k]? = some rect ∧
        (crossingBlocks geometry)[k]? = some cells ∧ cells[index]? = some cell ∧
        address = rect.cell index := by
  simp only [crossingAddresses, List.mem_flatMap, List.mem_map, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨rect, cells, pair, c, index, entry, rfl, rfl⟩
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp pair
    rw [List.getElem?_zip_eq_some, List.getElem?_drop] at hk
    exact ⟨k, rect, cells, index, hk.1, hk.2, List.mem_zipIdx_iff_getElem?.mp entry, rfl⟩
  · rintro ⟨k, rect, cells, index, hr, hc, hi, rfl⟩
    refine ⟨rect, cells, List.mem_iff_getElem?.mpr ⟨k, ?_⟩, cell, index,
      List.mem_zipIdx_iff_getElem?.mpr hi, rfl, rfl⟩
    rw [List.getElem?_zip_eq_some, List.getElem?_drop]
    exact ⟨hr, hc⟩

/-- **The crossing blocks have the sizes of the crossing segments.** Block `k` has `2 ^ e` cells,
where `e` is crossing segment `k` of the full placement.

Why each premise is there:
* `cycles`, `ram`: the geometry has the trace and RAM exponents of the placement.
* `capacity`: each family has the physical ranks the record entries reserve for it.

`crates/binary-jolt-verifier/src/stages/link/binary/descriptor/retained.rs::build_straddles` -/
theorem crossingBlocks_lengths (geometry : Geometry) {logT logKRam : ℕ} {entries : RecordEntries}
    (cycles : geometry.ports.logCycles = logT) (ram : geometry.ports.logRamWords = logKRam)
    (capacity : ∀ family : StraddleFamily, geometry.ports.recordCapacity family =
      BinaryJoltQed.Full.Epoch1.familyCapacity entries (Spec.Epoch1.familyKind family)) :
    (crossingBlocks geometry).map List.length =
      (straddleSegments logT logKRam entries).map (2 ^ ·) := by
  subst cycles ram
  have load : (Piop.Straddle.Family.load == Piop.Straddle.Family.store) = false := by decide
  simp only [crossingBlocks, List.map_flatMap, Spec.Epoch1.crossingCells_length, straddleSegments,
    Piop.Straddle.Family.all, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append,
    List.map_map, Function.comp_def, capacity, Spec.Epoch1.familyKind, load,
    Spec.Full.Epoch1.dyadicSpans_eq_capacitySpans]
  rfl

/-- **Each crossing block fills the full rectangle at the offset plus its index.** On an admitted
full placement, block `k` of `crossingBlocks` has exactly the cells of rectangle `start + k`,
where `start` is `crossingStart`.

Why each premise is there:
* `cycles`, `ram`, `capacity`: the geometry has the exponents and ranks of the placement.
* `sizes`: the clause `Full.Epoch1.PlacementAdmitted.rects` of the admitted placement.

`statement/straddle.rs::FamilyDescriptor::straddle_rectangles` -/
theorem crossingBlocks_fill (geometry : Geometry) {placement : BinaryJoltQed.Full.Placement}
    {logT logKRam logKBytecode : ℕ} {entries : RecordEntries}
    (cycles : geometry.ports.logCycles = logT) (ram : geometry.ports.logRamWords = logKRam)
    (capacity : ∀ family : StraddleFamily, geometry.ports.recordCapacity family =
      BinaryJoltQed.Full.Epoch1.familyCapacity entries (Spec.Epoch1.familyKind family))
    (sizes : retainedSegmentsOf placement logT logKRam logKBytecode entries =
      some (placement.rects.map BinaryJoltQed.Full.Rect.logCells)) :
    ∃ start, crossingStart placement logT logKRam logKBytecode entries = some start ∧
      (crossingBlocks geometry).map List.length =
        (placement.rects.drop start).map fun rect => 2 ^ rect.logCells := by
  obtain ⟨start, found, dropped⟩ := retained_drop_crossingStart sizes
  refine ⟨start, found, ?_⟩
  rw [crossingBlocks_lengths geometry cycles ram capacity, ← dropped, ← List.map_drop,
    List.map_map]
  rfl

/-! ### The crossing tables read from the full placement -/

/-- The committed Boolean table: one row per cycle and 256 columns per sheet, sheet by sheet. -/
abbrev SheetBits (logT logSheets : ℕ) : Type :=
  Fin (2 ^ logT) → Fin (256 * 2 ^ logSheets) → Bool

private theorem sheetColumn_lt {sheet column sheets : ℕ} (inSheets : sheet < sheets)
    (inSheet : column < 256) : sheet * 256 + column < 256 * sheets := by
  omega

/-- **Read a crossing cell from its full rectangle.** The cell's address gives a sheet, a cycle and
a column. A cell with no address, or one outside the sheets, reads as zero.

Read `readCrossing geometry logSheets rects start bits cell`. Row `row` of the address is cycle
`row % 2 ^ t` of sheet `row / 2 ^ t`, where `t` is the trace exponent.

`crates/binary-jolt-arith/src/family/segments.rs::Rect::cell` -/
def readCrossing (geometry : Geometry) (logSheets : ℕ) (rects : List BinaryJoltQed.Full.Rect)
    (start : ℕ) (bits : SheetBits geometry.ports.logCycles logSheets) (cell : CrossingCell) :
    Bool :=
  match (crossingAddresses geometry rects start).find? (fun entry => entry.2 == cell) with
  | none => false
  | some ((column, row), _) =>
    if inside : row / 2 ^ geometry.ports.logCycles < 2 ^ logSheets ∧ column < 256 then
      bits ⟨row % 2 ^ geometry.ports.logCycles, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
        ⟨row / 2 ^ geometry.ports.logCycles * 256 + column, sheetColumn_lt inside.1 inside.2⟩
    else false

/-- **The crossing tables read from the full placement.** Each row reads its cycle and base
indicators and, for a store, its increment from the crossing rectangles. They start at index
`start` of the full placement. Nothing is decoded, so a malformed pointer reads as it is.

`statement/straddle.rs::FamilyDescriptor::straddle_rectangles` -/
def crossingRows (geometry : Geometry) (logSheets : ℕ) (rects : List BinaryJoltQed.Full.Rect)
    (start : ℕ) (bits : SheetBits geometry.ports.logCycles logSheets) : Tables geometry :=
  fun family g =>
    let read := readCrossing geometry logSheets rects start bits
    ⟨fun i => read (.cycle family (vertexIndex g) (placedIndicator geometry.ports.logCycles i)),
     fun i => read (.base family (vertexIndex g) (placedIndicator geometry.ports.logRamWords i)),
     BitVec.ofFnLE fun bit : Fin 128 => if family = .store then
       read (.delta (vertexIndex g) bit.val) else false⟩

private theorem mem_blocks_of_mem {geometry : Geometry} {rects : List BinaryJoltQed.Full.Rect}
    {start : ℕ} {address : ℕ × ℕ} {cell : CrossingCell}
    (mem : (address, cell) ∈ crossingAddresses geometry rects start) :
    cell ∈ (crossingBlocks geometry).flatten := by
  obtain ⟨_, _, cells, _, _, block, entry, _⟩ := mem_crossingAddresses.mp mem
  exact List.mem_flatten.mpr ⟨cells, List.mem_of_getElem? block, List.mem_of_getElem? entry⟩

/-- **A cell outside the crossing blocks reads as zero**, whatever the committed table. -/
theorem readCrossing_of_not_mem (geometry : Geometry) (logSheets : ℕ)
    (rects : List BinaryJoltQed.Full.Rect) (start : ℕ)
    (bits : SheetBits geometry.ports.logCycles logSheets) {cell : CrossingCell}
    (absent : cell ∉ (crossingBlocks geometry).flatten) :
    readCrossing geometry logSheets rects start bits cell = false := by
  have miss : (crossingAddresses geometry rects start).find? (fun entry => entry.2 == cell) =
      none := by
    apply List.find?_eq_none.mpr
    rintro ⟨address, c⟩ mem same
    have equal : c = cell := by simpa using same
    subst equal
    exact absent (mem_blocks_of_mem mem)
  simp [readCrossing, miss]

private theorem mem_crossingBlocks (geometry : Geometry) (x : CrossingCell) :
    x ∈ (crossingBlocks geometry).flatten ↔ ∃ f : Piop.Straddle.Family,
      ((f = .store ∧ ∃ g < geometry.ports.recordCapacity f, ∃ bit < 128,
          CrossingCell.delta g bit = x) ∨
      (∃ g < geometry.ports.recordCapacity f,
        ∃ d ∈ (pointerIndicators (straddleWidths geometry.ports.logCycles)).flatten,
        CrossingCell.cycle f g d = x)) ∨
      (∃ g < geometry.ports.recordCapacity f,
        ∃ d ∈ (pointerIndicators (straddleWidths geometry.ports.logRamWords)).flatten,
        CrossingCell.base f g d = x) := by
  exact Spec.Epoch1.mem_crossingCells _ _ _ x

/-- **No crossing cell of a rank from the capacity on is in the crossing blocks.** This holds for
the cycle and base indicators of such a rank, and for the increment bits of a store rank. -/
theorem not_mem_crossingBlocks {geometry : Geometry} {family : StraddleFamily} {g : ℕ}
    (high : geometry.ports.recordCapacity family ≤ g) :
    (∀ indicator, CrossingCell.cycle family g indicator ∉ (crossingBlocks geometry).flatten) ∧
      (∀ indicator,
        CrossingCell.base family g indicator ∉ (crossingBlocks geometry).flatten) ∧
      (family = .store →
        ∀ bit, CrossingCell.delta g bit ∉ (crossingBlocks geometry).flatten) := by
  refine ⟨?_, ?_, ?_⟩
  · intro indicator mem
    obtain ⟨f, (⟨_, _, _, _, _, eq⟩ | ⟨_, stored, _, _, eq⟩) | ⟨_, _, _, _, eq⟩⟩ :=
      (mem_crossingBlocks geometry _).mp mem
    all_goals cases eq
    exact (Nat.not_lt.mpr high) stored
  · intro indicator mem
    obtain ⟨f, (⟨_, _, _, _, _, eq⟩ | ⟨_, _, _, _, eq⟩) | ⟨_, stored, _, _, eq⟩⟩ :=
      (mem_crossingBlocks geometry _).mp mem
    all_goals cases eq
    exact (Nat.not_lt.mpr high) stored
  · rintro rfl bit mem
    obtain ⟨f, (⟨rfl, _, stored, _, _, eq⟩ | ⟨_, _, _, _, eq⟩) |
        ⟨_, _, _, _, eq⟩⟩ :=
      (mem_crossingBlocks geometry _).mp mem
    all_goals cases eq
    exact (Nat.not_lt.mpr high) stored

/-- **The crossing tables of the full placement leave every rank past the capacity unused.** Those
ranks have no cells in the crossing blocks, so their rows read as blank on any committed table.
The offset `start` plays no part: the law holds for every slice of the placement.

`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/pieces.rs::RecordPieces::new` -/
theorem crossingRows_unused (geometry : Geometry) (logSheets : ℕ)
    (rects : List BinaryJoltQed.Full.Rect) (start : ℕ)
    (bits : SheetBits geometry.ports.logCycles logSheets) (family : StraddleFamily) :
    PastCapacityUnused geometry family
      (crossingRows geometry logSheets rects start bits family) := by
  intro g high
  obtain ⟨cycle, base, delta⟩ :=
    not_mem_crossingBlocks (geometry := geometry) (family := family) (g := vertexIndex g) high
  refine ⟨fun i => readCrossing_of_not_mem _ _ _ _ _
      (cycle (placedIndicator geometry.ports.logCycles i)),
    fun i => readCrossing_of_not_mem _ _ _ _ _
      (base (placedIndicator geometry.ports.logRamWords i)), ?_⟩
  intro store
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [crossingRows, BitVec.getLsbD_ofFnLE, dite_eq_left hi, ite_eq_left store,
    readCrossing_of_not_mem _ _ _ _ _ (delta store i)]
  simp

/-- **The crossing tables the verifier reads from a full placement.** At each oracle datum the
tables are read from the crossing rectangles, which start at index `start`. On an admitted
placement `start` is `crossingStart`, where Rust slices the placement.

Read `bits data` as the committed Boolean table of the datum `data`.

`statement/straddle.rs::FamilyDescriptor::straddle_rectangles` -/
def fullCrossingView {Data : Type} (geometry : Geometry) (placement : BinaryJoltQed.Full.Placement)
    (start : ℕ) (bits : Data → SheetBits geometry.ports.logCycles placement.logSheets) :
    Data → Tables geometry :=
  fun data => crossingRows geometry placement.logSheets placement.rects start (bits data)

/-- **The full crossing view leaves every rank past the capacity unused, at every datum.** This is
the table law `PastCapacityUnused` that the crossing terminals take as a premise.

`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/pieces.rs::RecordPieces::new` -/
theorem fullCrossingView_unused {Data : Type} (geometry : Geometry)
    (placement : BinaryJoltQed.Full.Placement) (start : ℕ)
    (bits : Data → SheetBits geometry.ports.logCycles placement.logSheets) :
    ∀ data family,
      PastCapacityUnused geometry family
        (fullCrossingView geometry placement start bits data family) :=
  fun data family => crossingRows_unused geometry placement.logSheets placement.rects start
    (bits data) family

end BinaryJoltQed.Piop.Reduce.Ports.Epoch1
