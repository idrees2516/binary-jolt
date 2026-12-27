import BinaryJoltQed.Piop.Binary.Defs.PlacedView
import BinaryJoltQed.Piop.Binary.Proofs.ClassTiles
import BinaryJoltQed.Records.PublicTiles.Proofs.Rank

/-!
# The view of a placed binary family with its class tiles

`BinaryView.onPlacement` takes the kind, the record dimension and the committed word from the
pointer. It keeps the base view's live count and classes, so it needs the premise that the live
records fit the record cube. This file also takes the live count and the classes from the
public statement: they are those of the family's class tiles (`Full.Epoch1.binaryCensus`). The
bound then holds by `CommittedPointer.live_le_ofPlacement`, so the view needs no premise.

The trace sources and the cycle of each record stay the base view's. They are trace tables and
committed pointers, which the statement does not fix.

## Main definitions

* `PlacedBinaryFamily`: what locates a binary family's committed records: the placement, the
  statement's record entries and the placement's pointer digit count.
* `PlacedBinaryFamily.layout`: the balanced digit layout of that digit count.
* `PlacedBinaryFamily.NamesCell`, `PlacedBinaryFamily.cell`: the cells that the placement gives
  the family, and the committed table read only there.
* `PlacedBinaryFamily.pointer`, `PlacedBinaryFamily.census`: its committed pointer and its
  class census.
* `BinaryView.onPlacedFamily`: the view of the family, with the class tiles of the statement.

## What is not a field

The digit layout and the committed cells are not fields. The layout is the balanced layout of
the placement's digit count, so its columns fit the auxiliary width
(`PlacedBinaryFamily.layout_fits`). The cells are the committed table `table`, a parameter
that every family on the same commitment shares, read at the cells the placement names. The
model does not tie `table` to the oracle's answers. That is a fact of the Boolean commitment's
opening.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive Verifier.Transcript
open Records.PublicTiles (Census)

/-- **A binary family on its placement**: the data that locates its committed records. The
family is Xgf128 when `gf` is set, else Zbc.

How to read it: `table` is the committed Boolean table, the bit of each cell by column and row.
It is a parameter, so two families over the same commitment read the same table. `placement`,
`logKRam`, `logKBytecode` and `entries` locate the family's rectangles, as in
`CommittedPointer.ofPlacement`. The entries are the statement's record entries, which also give
the class counts. `digits` is the placement's pointer digit count.

Why the proof fields: `valid` is the header reader's check on the entries. `present` says the
placement holds the family. `pointerDigits` and `digitsSearched` say the placement has a binary
pointer of `digits` digits, a count the retained search tries. Admission gives the last three
for every binary family with a positive capacity (`PlacedBinaryFamily.ofAdmitted`).
`crates/binary-jolt-arith/src/family/capacity/entries.rs::RecordEntries::new`,
`crates/binary-jolt-verifier/src/stages/link/binary/descriptor.rs::RetainedShape::place`,
`binary/descriptor.rs::PointerLayout::balanced_for_trace`
-/
structure PlacedBinaryFamily (O : OracleBundle) (table : O.Data → ℕ × ℕ → Bool) (logT : ℕ)
    (gf : Bool) where
  /-- The admitted placement. -/
  placement : Full.Placement
  /-- The RAM exponent. -/
  logKRam : ℕ
  /-- The bytecode exponent. -/
  logKBytecode : ℕ
  /-- The statement's record entries. -/
  entries : Full.Epoch1.RecordEntries
  /-- The entries pass the header reader's checks. -/
  valid : entries.valid = true
  /-- The placement holds the family. -/
  present : (Full.Epoch1.binaryRectsOf placement logT logKRam logKBytecode entries gf).isSome
  /-- The digit count of the placement's binary pointer. -/
  digits : ℕ
  /-- The placement has a binary pointer of `digits` digits. -/
  pointerDigits : placement.pointerDigits = some digits
  /-- The retained search tries `digits`. -/
  digitsSearched : digits ∈ Full.pointerDigitCounts logT

namespace PlacedBinaryFamily

variable {O : OracleBundle} {table : O.Data → ℕ × ℕ → Bool} {logT : ℕ} {gf : Bool}
  (family : PlacedBinaryFamily O table logT gf)

/-- **The digit layout of the family**: the balanced layout of the placement's digit count.
`binary/descriptor.rs::PointerLayout::without_flags` -/
def layout : DigitLayout logT :=
  DigitLayout.ofCount logT family.digits family.digitsSearched

/-- **A cell that the placement gives the family**: the cell of some column of the word group
or the auxiliary group at some family rank.
`binary/descriptor.rs::BinaryRecordShape::encode_record_into` -/
def NamesCell (c : ℕ × ℕ) : Prop :=
  ∃ group column rank, Full.Epoch1.binaryCellOf family.placement logT family.logKRam
    family.logKBytecode family.entries gf group column rank = some c

open Classical in
/-- **The committed cells of the family**: the committed table at the cells that the placement
gives the family, and zero elsewhere. -/
def cell (data : O.Data) (c : ℕ × ℕ) : Bool :=
  if family.NamesCell c then table data c else false

/-- **The committed pointer of the family**: its family, rectangles and auxiliary width are the
placement's. -/
def pointer : CommittedPointer O logT :=
  CommittedPointer.ofPlacement family.layout family.placement family.logKRam family.logKBytecode
    family.entries gf family.present family.cell

/-- **The class census of the family**: its class counts from the statement's record entries.
-/
def census : Census (Fin 3) :=
  Full.Epoch1.binaryCensus family.entries gf

/-- **The live records fit the record cube of the family's capacity.** -/
theorem live_le : family.census.live ≤ 2 ^ Full.clog2 family.pointer.family.capacity :=
  CommittedPointer.live_le_ofPlacement family.layout family.placement family.logKRam
    family.logKBytecode family.entries gf family.present family.cell family.valid

/-- **The placed family that admission gives.** The digit count is the one of the admitted
placement's binary pointer (`Full.Epoch1.pointerDigits_of_admitted`).

Why the premises: `valid` is the header reader's check on the entries. `admitted` is admission
of the placement. `present` says the placement holds the family.
`crates/binary-jolt-verifier/src/stages/link/binary/descriptor.rs::RetainedShape::place`
-/
def ofAdmitted {mirrors : Full.Epoch1.Mirrors} {placement : Full.Placement}
    {logKRam logKBytecode : ℕ} {entries : Full.Epoch1.RecordEntries}
    (valid : entries.valid = true)
    (admitted : Full.Epoch1.PlacementAdmitted mirrors logT logKRam logKBytecode entries placement)
    (present : (Full.Epoch1.binaryRectsOf placement logT logKRam logKBytecode entries gf).isSome) :
    PlacedBinaryFamily O table logT gf where
  placement := placement
  logKRam := logKRam
  logKBytecode := logKBytecode
  entries := entries
  valid := valid
  present := present
  digits := Classical.choose (Full.Epoch1.pointerDigits_of_admitted admitted present)
  pointerDigits :=
    (Classical.choose_spec (Full.Epoch1.pointerDigits_of_admitted admitted present)).2
  digitsSearched :=
    (Classical.choose_spec (Full.Epoch1.pointerDigits_of_admitted admitted present)).1

end PlacedBinaryFamily

namespace BinaryView

variable {O : OracleBundle} {table : O.Data → ℕ × ℕ → Bool} {gf : Bool}

/-- **The view of a placed binary family, with the class tiles of the statement.**

* The kind is the family's kind.
* The record dimension is $\lceil \log_2 B \rceil$ for the family capacity $B$.
* The live count and the class of each record are those of the class census.
* The committed word of each record is the placed word of the word group.

How to read it: `base` gives only the trace exponent, the trace sources and the cycle of each
record. It needs no premise: the live records fit the record cube by
`PlacedBinaryFamily.live_le`.
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::rounds`,
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::register`,
`crates/binary-jolt-verifier/src/bitz/bridge/gf.rs::register_with` -/
def onPlacedFamily (base : BinaryView O) (family : PlacedBinaryFamily O table base.logT gf) :
    BinaryView O where
  kind := BinaryKind.ofGf family.pointer.family.gf
  logT := base.logT
  logRecords := Full.clog2 family.pointer.family.capacity
  live := family.census.live
  live_le := family.live_le
  classOf record := (family.census.unrank record).map Prod.fst
  classOf_isSome record := by
    simpa only [Option.isSome_map] using family.census.unrank_isSome_iff record
  source := base.source
  pointer := base.pointer
  committed := family.pointer.placedWord

end BinaryView

end BinaryJoltQed.Piop.Binary
