import BinaryJoltQed.Spec.Full.Defs.Placement.Epoch1
import BinaryJoltQed.Spec.Defs.Machine
import BinaryJoltQed.Piop.Ports.Defs.Records

/-!
# The cells of the Keccak and Xbigint records

Rust writes each Keccak record and each Xbigint port record into rectangles of the committed
trace sheets. This file names those cells and reads the records back from the sheets.

Every entry of a record is a packed table. A table gives each rank `width` cells. Its cells split
into aligned blocks and its ranks into the aligned spans of the capacity, widest first. Each pair
of a cell block and a rank span is one rectangle, cell blocks outermost. Rank `r` of the span
from `start` keeps its cell `first + j` of the block from `first` at local index
`2^w (r - start) + j`, for a block of `2^w` cells. `Rect.cell` turns the local index into a column
and a row.

* A Keccak partition's rectangles are its run among the retained rectangles, after the Xgf128
  ones and, for the sponge partition, after the short partition's. Its entries are the checkpoint
  $S_{12}$, the cycle pointer, the base of each port, the two flags and the written increments.
* An Xbigint class's rectangles are its run among the class rectangles, the classes in ordinal
  order. Its entries are the advice, the cycle pointer, the base of each port and the increment
  of the written port. The bases split their cells per digit, not per span.

A pointer stores one indicator cell per nonzero digit value, digits side by side, low digit
first: digit value `d > 0` of a digit whose cells start at `o` is cell `o + d - 1`. A word lane
`ℓ` holds its bit `z` at cell `64ℓ + z`.

Ranks at or above the capacity have no cells, so they read as zeros.

## Main definitions

* `PackedTable`, `PackedTable.cell`, `PackedTable.ofEntries`: a packed table on its rectangles.
* `readCell`, `readAffine`, `readWord`: reading bits, pointers and words.
* `KeccakEntry`, `KeccakPartitionCells`, `keccakPartitionCells`: the cells of a Keccak partition.
* `KeccakPartitionCells.readRecord`: a Keccak record read from the sheets.
* `BigintEntry`, `BigintClassCells`, `bigintClassCells`: the cells of an Xbigint class.
* `BigintClassCells.readRecord`: an Xbigint port record read from the sheets.
-/

namespace BinaryJoltQed.Full.Epoch1

open BinaryJoltQed.Piop.Ports (KeccakPortRecord BigintPortRecord)

/-! ### Packed record tables -/

/-- **A packed record table on its rectangles.** Rank `r` keeps `width` cells, split into the
blocks `blocks`. Each block is paired with each rank span of `ranks`, blocks outermost, and each
pair takes the next rectangle of `rects`.

How to read the fields: a block `(first, w)` holds the cells `first` to `first + 2^w - 1`.
`crates/binary-jolt-arith/src/family/pointer/packed.rs::RecordRects::locate` -/
structure PackedTable where
  /-- The rectangles, one per pair of a block and a rank span. -/
  rects : List Rect
  /-- The ranks of the table, its capacity. -/
  ranks : ℕ
  /-- The cell blocks `(first, log width)`, in placement order. -/
  blocks : List (ℕ × ℕ)

/-- **The blocks of a table of `width` cells**: one aligned block per set bit of `width`, widest
first. `crates/binary-jolt-arith/src/family/capacity.rs::ranges` -/
def wideBlocks (width : ℕ) : List (ℕ × ℕ) :=
  capacityRanges width

/-- **The blocks of a pointer of digit widths `widths`**, digit by digit. A digit of width `w`
has `2^w - 1` cells in blocks of `2^(w-1)`, ..., `2`, `1` cells.
`crates/binary-jolt-arith/src/family/unified_layout.rs::indicator_blocks` -/
def indicatorBlocks (widths : List ℕ) : List (ℕ × ℕ) :=
  ((straddleBlocks widths).foldl
      (fun (state : ℕ × List (ℕ × ℕ)) log => (state.1 + 2 ^ log, state.2 ++ [(state.1, log)]))
      (0, [])).2

/-- The number of rectangles of a table of `ranks` ranks with cell blocks `blocks`. -/
def PackedTable.rectCount (ranks : ℕ) (blocks : List (ℕ × ℕ)) : ℕ :=
  blocks.length * (capacitySpans ranks).length

/-- **The cell of rank `rank`'s cell `offset`**, as a column and a row of the committed table.
It is `none` when no block and rank span hold the pair.

How to read it: the first block `(first, w)` and rank span `(start, l)` that hold the pair pick
the rectangle. The local index is `2^w (rank - start) + (offset - first)`.
`crates/binary-jolt-arith/src/family/pointer/packed.rs::RecordRects::locate` -/
def PackedTable.cell (table : PackedTable) (rank offset : ℕ) : Option (ℕ × ℕ) :=
  let pieces := table.blocks.flatMap fun block =>
    (capacityRanges table.ranks).map fun span => (block, span)
  ((pieces.zip table.rects).find? fun (((first, logWidth), (start, logRecords)), _) =>
      first ≤ offset && offset < first + 2 ^ logWidth && start ≤ rank &&
        rank < start + 2 ^ logRecords).map
    fun (((first, logWidth), (start, _)), rect) =>
      rect.cell ((rank - start) * 2 ^ logWidth + (offset - first))

/-- **The table of one entry of a record** whose entries `entries` share the rectangles `rects`
in order. Entry `e` has the cell blocks `blocks e`. The entries before `entry` take their
rectangles first. -/
def PackedTable.ofEntries {α : Type} [DecidableEq α] (rects : List Rect) (ranks : ℕ)
    (entries : List α) (blocks : α → List (ℕ × ℕ)) (entry : α) : PackedTable where
  rects := (rects.drop ((entries.takeWhile (· ≠ entry)).map
    fun e => PackedTable.rectCount ranks (blocks e)).sum).take
      (PackedTable.rectCount ranks (blocks entry))
  ranks := ranks
  blocks := blocks entry

/-! ### Reading the sheets -/

/-- **The committed bit at a cell.** Row `row` of the stacked table is row `row mod 2^logT` of
sheet `row / 2^logT`. A missing cell, or one outside the sheets, reads as zero. -/
def readCell {logSheets logT : ℕ}
    (sheets : Fin (2 ^ logSheets) → Fin (2 ^ logT) → Fin 256 → Bool) : Option (ℕ × ℕ) → Bool
  | none => false
  | some (column, row) =>
    if inside : row / 2 ^ logT < 2 ^ logSheets ∧ row % 2 ^ logT < 2 ^ logT ∧ column < 256 then
      sheets ⟨_, inside.1⟩ ⟨_, inside.2.1⟩ ⟨_, inside.2.2⟩
    else false

/-- **A pointer read from its indicator cells.** The digits of widths `widths` lie side by side,
low digit first. Digit value `d > 0` is the cell `d - 1` of its digit. A digit with no set cell
is zero; on several, the first wins.
`crates/binary-jolt-arith/src/family/pointer/packed.rs::Pointer::packed_chunks`,
`crates/binary-jolt-arith/src/family/pointer/packed.rs::Pointer::packed_cell` -/
def readAffine (widths : List ℕ) (read : ℕ → Bool) : ℕ :=
  let cells := (Spec.pointerIndicators widths).flatten
  Spec.readPointer widths fun indicator => read (cells.idxOf indicator)

/-- **Word lane `lane`** of an entry whose bit `z` of lane `ℓ` is cell `64ℓ + z`. -/
def readWord (read : ℕ → Bool) (lane : ℕ) : BitVec 64 :=
  BitVec.ofFnLE fun bit : Fin 64 => read (64 * lane + bit.val)

/-! ### Keccak partitions -/

/-- **An entry of a Keccak record**, in placement order.
`crates/binary-jolt-verifier/src/stages/link/keccak_port/shape.rs::KeccakSegment` -/
inductive KeccakEntry
  /-- The checkpoint $S_{12}$: 25 lanes. -/
  | s12
  /-- The cycle pointer. -/
  | cycle
  /-- The base of port `port`. -/
  | base (port : ℕ)
  /-- The two flavour flags. -/
  | flags
  /-- The increments of the written port. -/
  | increment
  deriving DecidableEq

/-- The entries of a record of the Keccak partition `sponge`: one base per port. -/
def keccakEntries (sponge : Bool) : List KeccakEntry :=
  [.s12, .cycle] ++ (List.range (keccakPorts sponge)).map .base ++ [.flags, .increment]

/-- **The cells of a Keccak partition** in the committed table.

How to read the fields: `capacity` is the admitted capacity, `cycleWidths` and `ramWidths` the
digit widths of the cycle pointer and of every base. `rects` are the partition's rectangles.
`crates/binary-jolt-verifier/src/stages/link/keccak_port/shape.rs::KeccakPortShape::cell` -/
structure KeccakPartitionCells where
  /-- The partition: `true` for the sponge, `false` for the short partition. -/
  sponge : Bool
  /-- The capacity of the partition. -/
  capacity : ℕ
  /-- The digit widths of the cycle pointer. -/
  cycleWidths : List ℕ
  /-- The digit widths of each port base. -/
  ramWidths : List ℕ
  /-- The partition's rectangles, in segment order. -/
  rects : List Rect

namespace KeccakPartitionCells

variable (p : KeccakPartitionCells)

/-- The cell blocks of each entry. A word entry has `64` cells per lane, the flags two cells.
`crates/binary-jolt-verifier/src/stages/link/keccak_port/shape.rs::append_exponents` -/
def blocks : KeccakEntry → List (ℕ × ℕ)
  | .s12 => wideBlocks (64 * 25)
  | .cycle => wideBlocks (pointerCommittedBits p.cycleWidths)
  | .base _ => wideBlocks (pointerCommittedBits p.ramWidths)
  | .flags => wideBlocks 2
  | .increment => wideBlocks (64 * keccakWritten p.sponge)

/-- **The cell of rank `rank`'s cell `offset` of entry `entry`**, `none` for an entry the
partition lacks. -/
def cell (rank : ℕ) (entry : KeccakEntry) (offset : ℕ) : Option (ℕ × ℕ) :=
  if entry ∈ keccakEntries p.sponge then
    (PackedTable.ofEntries p.rects p.capacity (keccakEntries p.sponge) p.blocks entry).cell
      rank offset
  else none

/-- **The Keccak record at rank `rank`**, read through `bit`. Words 25 to 31 of the checkpoint,
the increments past the written lanes and the bases of missing ports have no cells. They read
as zero.

How to read it: `bit` reads a cell, normally `readCell` of the sheets.
`crates/binary-jolt-verifier/src/stages/link/keccak_port/shape.rs::visit_cells` -/
def readRecord (bit : Option (ℕ × ℕ) → Bool) (rank : ℕ) : KeccakPortRecord :=
  let read := fun entry offset => bit (p.cell rank entry offset)
  { s12 := Vector.ofFn fun word => readWord (read .s12) word.val
    flags := Vector.ofFn fun flag => read .flags flag.val
    cycle := readAffine p.cycleWidths (read .cycle)
    bases := Vector.ofFn fun port => readAffine p.ramWidths (read (.base port.val))
    increment := Vector.ofFn fun lane => readWord (read .increment) lane.val }

end KeccakPartitionCells

/-- **The cells of the Keccak partition `sponge`** of a placement, `none` when the partition is
absent or its shape fails.

How to read it: the partition's rectangles follow the Xgf128 ones, and the sponge partition's
follow the short partition's. Their count is the partition's segment count.
`crates/binary-jolt-verifier/src/stages/link/binary/descriptor.rs::RetainedShape::new`,
`crates/binary-jolt-prover/src/family/keccak_port.rs::collect_jobs` -/
def keccakPartitionCells (placement : Placement) (logT logKRam logKBytecode : ℕ)
    (entries : RecordEntries) (sponge : Bool) : Option KeccakPartitionCells := do
  let entry ← entries.get (.keccak sponge)
  let widths := placement.widths logKBytecode logKRam
  let cycleWidths ← keccakCycleWidths logT
  let own ← keccakSegments sponge entry.capacity logT widths.ram
  let short ← if sponge then
      match entries.get (.keccak false) with
      | none => some 0
      | some short => (keccakSegments false short.capacity logT widths.ram).map List.length
    else some 0
  let start := (binarySegments entries (binaryAux placement logT) true).length + short
  let rects := (placement.rects.drop start).take own.length
  guard (rects.length = own.length)
  some { sponge, capacity := entry.capacity, cycleWidths, ramWidths := widths.ram, rects }

/-! ### Xbigint classes -/

/-- **An entry of an Xbigint record**, in placement order.
`crates/binary-jolt-verifier/src/statement/bigint/ports.rs::PortShape::append` -/
inductive BigintEntry
  /-- The arithmetic advice. -/
  | advice
  /-- The cycle pointer. -/
  | cycle
  /-- The base of port `port`. -/
  | base (port : ℕ)
  /-- The increment of the written port: four words. -/
  | increment
  deriving DecidableEq

/-- The entries of a record of a class with `ports` ports. -/
def bigintEntries (ports : ℕ) : List BigintEntry :=
  [.advice, .cycle] ++ (List.range ports).map .base ++ [.increment]

/-- **The cells of an Xbigint class** in the committed table.

How to read the fields: `capacity` is the class capacity. `adviceBits` is the advice width.
`pointerWidths` and `ramWidths` are the digit widths of the cycle pointer and of every base.
`rects` are the class's rectangles.
`crates/binary-jolt-prover/src/prover/bigint/ports.rs::collect_class_call_jobs` -/
structure BigintClassCells where
  /-- The capacity of the class. -/
  capacity : ℕ
  /-- The advice cells of one record. -/
  adviceBits : ℕ
  /-- The digit widths of the cycle pointer. -/
  pointerWidths : List ℕ
  /-- The digit widths of each port base. -/
  ramWidths : List ℕ
  /-- The ports of the class. -/
  ports : ℕ
  /-- The class's rectangles, in segment order. -/
  rects : List Rect

namespace BigintClassCells

variable (c : BigintClassCells)

/-- The cell blocks of each entry. A base splits its cells per digit. The increment is one block
of four 64-bit lanes.
`crates/binary-jolt-verifier/src/bitz/bigint/pointer.rs::BigintPointer::blocks_for`,
`crates/binary-jolt-verifier/src/bitz/bigint/pointer.rs::BigintPointer::base_blocks_for` -/
def blocks : BigintEntry → List (ℕ × ℕ)
  | .advice => wideBlocks c.adviceBits
  | .cycle => wideBlocks (pointerCommittedBits c.pointerWidths)
  | .base _ => indicatorBlocks c.ramWidths
  | .increment => [(0, 8)]

/-- **The cell of rank `rank`'s cell `offset` of entry `entry`**, `none` for an entry the class
lacks.
`crates/binary-jolt-verifier/src/bitz/bigint/pointer.rs::PointerBlock::cell` -/
def cell (rank : ℕ) (entry : BigintEntry) (offset : ℕ) : Option (ℕ × ℕ) :=
  if entry ∈ bigintEntries c.ports then
    (PackedTable.ofEntries c.rects c.capacity (bigintEntries c.ports) c.blocks entry).cell
      rank offset
  else none

/-- **The port record of class `flavour` at rank `rank`**, read through `bit`: the cycle, each
port's base and the four increment words.
`crates/binary-jolt-prover/src/prover/bigint/ports.rs::collect_delta_jobs` -/
def readRecord (bit : Option (ℕ × ℕ) → Bool) (flavour : Fin 10) (rank : ℕ) :
    BigintPortRecord flavour :=
  let read := fun entry offset => bit (c.cell rank entry offset)
  { cycle := readAffine c.pointerWidths (read .cycle)
    bases := Vector.ofFn fun port => readAffine c.ramWidths (read (.base port.val))
    increment := Vector.ofFn fun word => readWord (read .increment) word.val }

end BigintClassCells

/-- The rectangles of class `flavour`: its advice, pointer and port segments, `0` without a
capacity. -/
def classRectCount (placement : Placement) (mirrors : Mirrors) (logT logKRam logKBytecode : ℕ)
    (entries : RecordEntries) (flavour : Fin 10) : ℕ :=
  let capacity := entries.capacityOf (.bigint flavour)
  if capacity = 0 then 0
  else (bigintClassSegments flavour capacity (mirrors.bigintPointerWidths logT) ++
    bigintPortSegments flavour capacity (placement.widths logKBytecode logKRam).ram).length

/-- **The cells of Xbigint class `flavour`** of a placement, `none` without a capacity or with
too few class rectangles.

How to read it: the classes take the class rectangles in ordinal order. A MULMOD class has three
ports and an INVMOD class two.
`crates/binary-jolt-verifier/src/statement/bigint.rs::FamilyDescriptor::place_classes`,
`crates/binary-jolt-prover/src/prover/bigint.rs::collect_jobs` -/
def bigintClassCells (placement : Placement) (mirrors : Mirrors) (logT logKRam logKBytecode : ℕ)
    (entries : RecordEntries) (flavour : Fin 10) : Option BigintClassCells := do
  let capacity := entries.capacityOf (.bigint flavour)
  guard (capacity ≠ 0)
  let count := classRectCount placement mirrors logT logKRam logKBytecode entries
  let start := ((List.finRange 10).filter (· < flavour)).map count |>.sum
  let rects := (placement.classRects.drop start).take (count flavour)
  guard (rects.length = count flavour)
  some
    { capacity
      adviceBits := (bigintDescriptor flavour).adviceBits
      pointerWidths := mirrors.bigintPointerWidths logT
      ramWidths := (placement.widths logKBytecode logKRam).ram
      ports := if flavour.val % 2 = 0 then 3 else 2
      rects }

end BinaryJoltQed.Full.Epoch1
