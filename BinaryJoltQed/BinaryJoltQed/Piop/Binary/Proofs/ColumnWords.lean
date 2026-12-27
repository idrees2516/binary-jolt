import Batteries.Data.BitVec.Lemmas
import BinaryJoltQed.Piop.Binary.Defs.ColumnWords
import BinaryJoltQed.Piop.Binary.Defs.TiledView
import BinaryJoltQed.Piop.Binary.Proofs.HostSteps

/-!
# The column facts of a placed binary family

The segment theorems of `Proofs/TiledSegments.lean` take `hColumns`: each live record's typed
record is read from the view's columns. This file proves it for the records read from the
view (`Defs/ColumnWords.lean`).

* The class part: a live record lies inside the class tiles, so its class names the operation
  of the record read from the view.
* The committed-word part: the committed column of a placed family is a Boolean 64-bit word.
  Each bit is a cell of the committed Boolean table, and the word group has 64 columns.
* The source parts: they read the base view's trace columns at the record's cycle. They hold
  when those columns hold Boolean words (`BinaryView.SourcesBoolean`), a fact of the trace.

## Main statements

* `wordOfColumn_bitColumn`, `IsWordColumn.eq`: reading a Boolean word column returns the word.
* `CommittedPointer.placedWord_isWordColumn`: a placed committed column holds a 64-bit word.
* `BinaryView.carrylessRecordAt_class`, `BinaryView.gfRecordAt_class`: the class part.
* `BinaryView.carrylessRecordAt_committed`, `BinaryView.gfRecordAt_committed`: the
  committed-word part, for a committed column that holds a word.
* `PlacedBinaryFamily.carrylessCommitted`, `PlacedBinaryFamily.gfCommitted`: the committed-word
  part for a placed family.
* `BinaryView.carrylessColumns_readAt`, `BinaryView.gfColumns_readAt`: all parts, for any view.
* `PlacedBinaryFamily.carrylessColumns`, `PlacedBinaryFamily.gfColumns`: `hColumns` of the two
  tiled segment theorems, from `BinaryView.SourcesBoolean` of the base view.
-/

noncomputable section

namespace BinaryJoltQed.Full.Epoch1

/-- **No word cell from bit 64 on.** The word group of a binary family has 64 columns, so a
column at or past 64 has no cell.
`binary/descriptor.rs::BinaryRecordShape::word_layouts` -/
theorem BinaryFamily.cell_word_eq_none (family : BinaryFamily) (aux : ℕ) (rects : List Rect)
    {column : ℕ} (h : 64 ≤ column) (rank : ℕ) :
    family.cell aux rects 0 column rank = none := by
  have hColumn : ¬ column < 64 := by omega
  simp [BinaryFamily.cell, BinaryFamily.groupWidths, hColumn]

end BinaryJoltQed.Full.Epoch1

namespace BinaryJoltQed.Piop.Binary

open Interactive Verifier.Transcript
open VirtualOperands (SourceId)

/-- **Reading a Boolean word column returns the word.** -/
theorem wordOfColumn_bitColumn (w : Rv64i.Word) : wordOfColumn (bitColumn w) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases hw : w[i] <;> simp [wordOfColumn, hi, bitColumn, hw]

/-- **A word column is the column of the word it holds.** -/
theorem IsWordColumn.eq {column : ℕ → F128} (h : IsWordColumn column) :
    column = bitColumn (wordOfColumn column) := by
  obtain ⟨w, rfl⟩ := h
  rw [wordOfColumn_bitColumn]

/-- **A Boolean column that is zero from bit 64 on holds a 64-bit word.**

Why the premises: `bits` says each entry is the field element 0 or 1. `high` says the column
has no bit past the word. -/
theorem isWordColumn_of_bits {column : ℕ → F128}
    (bits : ∀ bit, ∃ b : Bool, column bit = if b then 1 else 0)
    (high : ∀ bit, 64 ≤ bit → column bit = 0) : IsWordColumn column := by
  refine ⟨wordOfColumn column, funext fun bit => ?_⟩
  by_cases h : bit < 64
  · obtain ⟨b, hb⟩ := bits bit
    cases b <;> simp [bitColumn, wordOfColumn, h, hb]
  · rw [high bit (by omega)]
    simp [bitColumn, BitVec.getLsbD_of_ge (wordOfColumn column) bit (by omega)]

/-- **Reading a selector column returns the selector.** -/
theorem selectorOfColumn_scalarColumn (selector : Bool) :
    selectorOfColumn (scalarColumn selector) = selector := by
  cases selector <;> simp [selectorOfColumn, scalarColumn]

/-- **A selector column is the column of the selector it holds.** -/
theorem IsSelectorColumn.eq {column : ℕ → F128} (h : IsSelectorColumn column) :
    column = scalarColumn (selectorOfColumn column) := by
  obtain ⟨selector, rfl⟩ := h
  rw [selectorOfColumn_scalarColumn]

/-- **A gathered word source is the column of the word read from it**, at every cycle.

Why the premises: `hTrace` says the trace sources hold Boolean words. `hMem` and `hShape` say
the source is a gathered word source. -/
theorem BinaryView.SourcesBoolean.source_eq {O : OracleBundle} {view : BinaryView O}
    {data : O.Data} (hTrace : view.SourcesBoolean data) {source : SourceId}
    (hMem : source ∈ BinaryKind.gf128.sources) (hShape : source.shape = .word) (cycle : ℕ) :
    view.source data source cycle = bitColumn (wordOfColumn (view.source data source cycle)) :=
  (hTrace.word source hMem hShape cycle).eq

namespace CommittedPointer

variable {O : OracleBundle} {logT : ℕ} (pointer : CommittedPointer O logT)

/-- **Each placed word bit is 0 or 1**: the bit of a committed cell, or 0 where there is no
cell. -/
theorem placedWord_bit (data : O.Data) (record bit : ℕ) :
    ∃ b : Bool, pointer.placedWord data record bit = if b then 1 else 0 := by
  rcases hCell : pointer.family.cell pointer.aux pointer.rects 0 bit record with _ | c
  · exact ⟨false, by simp [CommittedPointer.placedWord, hCell]⟩
  · exact ⟨pointer.cell data c, by simp [CommittedPointer.placedWord, hCell]⟩

/-- **The placed word is zero from bit 64 on**: the word group has no cell there. -/
theorem placedWord_of_le (data : O.Data) (record : ℕ) {bit : ℕ} (h : 64 ≤ bit) :
    pointer.placedWord data record bit = 0 := by
  simp [CommittedPointer.placedWord,
    pointer.family.cell_word_eq_none pointer.aux pointer.rects h record]

/-- **A placed committed column holds a 64-bit word.** Each bit is a committed Boolean cell,
and the word group stops at bit 64.
`binary/descriptor.rs::BinaryRecordShape::word_layouts` -/
theorem placedWord_isWordColumn (data : O.Data) (record : ℕ) :
    IsWordColumn (pointer.placedWord data record) :=
  isWordColumn_of_bits (pointer.placedWord_bit data record)
    (fun _ h => pointer.placedWord_of_le data record h)

end CommittedPointer

namespace BinaryView

variable {O : OracleBundle} (view : BinaryView O)

/-- **A live record's class is its class in the tiles.** The class tiles cover the live
records, so `classOf` returns `classAt`. -/
theorem classOf_eq_classAt {record : ℕ} (h : record < view.live) :
    view.classOf record = some (view.classAt record) := by
  have hSome := (view.classOf_isSome record).mpr h
  unfold classAt
  cases hClass : view.classOf record with
  | none => simp [hClass] at hSome
  | some c => rfl

/-- **The class part of `CarrylessColumns`**: a live record's class names the operation of the
Zbc record read from the view. -/
theorem carrylessRecordAt_class (data : O.Data) {record : ℕ} (h : record < view.live) :
    ∃ c, view.classOf record = some c ∧
      carrylessOp c = (view.carrylessRecordAt data record).op :=
  ⟨view.classAt record, view.classOf_eq_classAt h, rfl⟩

/-- **The class part of `GfColumns`**: a live record's class names the operation of the
Xgf128 record read from the view. -/
theorem gfRecordAt_class (data : O.Data) {record : ℕ} (h : record < view.live) :
    ∃ c, view.classOf record = some c ∧ gfOp c = (view.gfRecordAt data record).op :=
  ⟨view.classAt record, view.classOf_eq_classAt h, rfl⟩

/-- **The committed-word part of `CarrylessColumns`**: when a record's committed column holds a
64-bit word, it is the column of the complementary word read from the view. -/
theorem carrylessRecordAt_committed (data : O.Data) (record : ℕ)
    (h : IsWordColumn (view.committed data record)) :
    view.committed data record = bitColumn (view.carrylessRecordAt data record).complement :=
  h.eq

/-- **The committed-word part of `GfColumns`**: when a record's committed column holds a 64-bit
word, it is the column of the high increment read from the view. -/
theorem gfRecordAt_committed (data : O.Data) (record : ℕ)
    (h : IsWordColumn (view.committed data record)) :
    view.committed data record = bitColumn (view.gfRecordAt data record).highIncrement :=
  h.eq

/-- **The Zbc record and row read from the view meet `CarrylessColumns`.**

Why the premises: `hTrace` makes the `Rs1Value`, `Rs2Value` and `RdOut` columns Boolean words.
`hLive` puts the record inside the class tiles. `hCommitted` makes its committed column a word.
-/
theorem carrylessColumns_readAt (data : O.Data) (hTrace : view.SourcesBoolean data)
    {record : ℕ} (hLive : record < view.live)
    (hCommitted : IsWordColumn (view.committed data record)) :
    view.CarrylessColumns data record (view.carrylessRecordAt data record)
      (view.carrylessRowAt data record) where
  class_eq := view.carrylessRecordAt_class data hLive
  rs1 := by
    simp only [carrylessRowAt, wordAt]
    exact hTrace.source_eq (source := .rs1Value) (by simp [BinaryKind.sources]) rfl _
  rs2 := by
    simp only [carrylessRowAt, wordAt]
    exact hTrace.source_eq (source := .rs2Value) (by simp [BinaryKind.sources]) rfl _
  rdOut := by
    simp only [carrylessRowAt, wordAt]
    exact hTrace.source_eq (source := .rdOut) (by simp [BinaryKind.sources]) rfl _
  committed := view.carrylessRecordAt_committed data record hCommitted

/-- **The Xgf128 record and sources read from the view meet `GfColumns`.**

Why the premises: `hTrace` makes each role source a Boolean word and `ADVICE` a selector.
`hLive` puts the record inside the class tiles. `hCommitted` makes its committed column a word.
-/
theorem gfColumns_readAt (data : O.Data) (hTrace : view.SourcesBoolean data)
    {record : ℕ} (hLive : record < view.live)
    (hCommitted : IsWordColumn (view.committed data record)) :
    view.GfColumns data record (view.gfRecordAt data record) (view.gfSourcesAt data record) where
  class_eq := view.gfRecordAt_class data hLive
  source := by
    intro source hRole
    cases source
    case advice => exact absurd hRole (by simp [gfRoleSource])
    all_goals
      simp only [Constraints.Run.GfSources.read, gfSourcesAt, gfSourceId, wordAt]
      refine hTrace.source_eq ?_ ?_ _
      · simp [BinaryKind.sources]
      · rfl
  advice := by
    simp only [gfSourcesAt]
    exact (hTrace.advice _).eq
  committed := view.gfRecordAt_committed data record hCommitted

end BinaryView

namespace PlacedBinaryFamily

variable {O : OracleBundle} {table : O.Data → ℕ × ℕ → Bool} {gf : Bool}

/-- **The committed column of a placed family's view is the placed word.** -/
theorem decodedBy_committed (base : BinaryView O)
    (family : PlacedBinaryFamily O table base.logT gf) (digits : DigitPointer O base.logT) :
    ((base.onPlacedFamily family).decodedBy digits).committed = family.pointer.placedWord := by
  dsimp only [BinaryView.decodedBy, BinaryView.onPlacedFamily]

/-- **The committed column of a placed family's view holds a 64-bit word.** -/
theorem decodedBy_committed_isWordColumn (base : BinaryView O)
    (family : PlacedBinaryFamily O table base.logT gf) (digits : DigitPointer O base.logT)
    (data : O.Data) (record : ℕ) :
    IsWordColumn (((base.onPlacedFamily family).decodedBy digits).committed data record) := by
  rw [decodedBy_committed]
  exact family.pointer.placedWord_isWordColumn data record

/-- **The committed-word part of `CarrylessColumns` for a placed family.** The committed column
of each record is the Boolean column of the complementary word read from it.

How to read it: the view is the one of `checked_tiledZbcSegment`, with any digit pointer. Its
committed column is the family's placed word, which holds a 64-bit word
(`CommittedPointer.placedWord_isWordColumn`). -/
theorem carrylessCommitted (base : BinaryView O) (family : PlacedBinaryFamily O table base.logT gf)
    (digits : DigitPointer O base.logT) (data : O.Data) (record : ℕ) :
    ((base.onPlacedFamily family).decodedBy digits).committed data record =
      bitColumn (((base.onPlacedFamily family).decodedBy digits).carrylessRecordAt data
        record).complement :=
  ((base.onPlacedFamily family).decodedBy digits).carrylessRecordAt_committed data record
    (decodedBy_committed_isWordColumn base family digits data record)

/-- **The committed-word part of `GfColumns` for a placed family.** The committed column of
each record is the Boolean column of the high increment read from it. -/
theorem gfCommitted (base : BinaryView O) (family : PlacedBinaryFamily O table base.logT gf)
    (digits : DigitPointer O base.logT) (data : O.Data) (record : ℕ) :
    ((base.onPlacedFamily family).decodedBy digits).committed data record =
      bitColumn (((base.onPlacedFamily family).decodedBy digits).gfRecordAt data
        record).highIncrement :=
  ((base.onPlacedFamily family).decodedBy digits).gfRecordAt_committed data record
    (decodedBy_committed_isWordColumn base family digits data record)

/-- **The live count of a placed family's view is the census's.** -/
theorem decodedBy_live (base : BinaryView O)
    (family : PlacedBinaryFamily O table base.logT gf) (digits : DigitPointer O base.logT) :
    ((base.onPlacedFamily family).decodedBy digits).live = family.census.live := by
  dsimp only [BinaryView.decodedBy, BinaryView.onPlacedFamily]

/-- **A placed family's view reads the base view's trace columns**, so it inherits
`SourcesBoolean`. -/
theorem decodedBy_sourcesBoolean (base : BinaryView O)
    (family : PlacedBinaryFamily O table base.logT gf) (digits : DigitPointer O base.logT)
    {data : O.Data} (hTrace : base.SourcesBoolean data) :
    ((base.onPlacedFamily family).decodedBy digits).SourcesBoolean data := by
  have hSource : ((base.onPlacedFamily family).decodedBy digits).source = base.source := by
    dsimp only [BinaryView.decodedBy, BinaryView.onPlacedFamily]
  refine ⟨fun source hMem hShape cycle => ?_, fun cycle => ?_⟩
  · rw [hSource]
    exact hTrace.word source hMem hShape cycle
  · rw [hSource]
    exact hTrace.advice cycle

/-- **`hColumns` of `checked_tiledZbcSegment`**, for the Zbc records and rows read from the
family's view.

How to read it: pass `fun record => view.carrylessRecordAt data record` as `records` and
`fun record => view.carrylessRowAt data record` as `rows`, with `digits` the family's digit
pointer. The class part comes from the census. The committed-word part comes from the committed
table. The source parts come from `hTrace`.

Why the premise: `hTrace` says the base view's trace columns hold Boolean words. Nothing in the
placement gives it; it is a fact about the trace (`BinaryView.SourcesBoolean`).
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::register`
-/
theorem carrylessColumns (base : BinaryView O)
    (family : PlacedBinaryFamily O table base.logT gf) (digits : DigitPointer O base.logT)
    (data : O.Data) (hTrace : base.SourcesBoolean data) :
    ∀ record < family.census.live,
      ((base.onPlacedFamily family).decodedBy digits).CarrylessColumns data record
        (((base.onPlacedFamily family).decodedBy digits).carrylessRecordAt data record)
        (((base.onPlacedFamily family).decodedBy digits).carrylessRowAt data record) := by
  intro record hLive
  refine BinaryView.carrylessColumns_readAt _ data
    (decodedBy_sourcesBoolean base family digits hTrace) ?_
    (decodedBy_committed_isWordColumn base family digits data record)
  rw [decodedBy_live]
  exact hLive

/-- **`hColumns` of `checked_tiledGfSegment`**, for the Xgf128 records and sources read from the
family's view.

How to read it: pass `fun record => view.gfRecordAt data record` as `records` and
`fun record => view.gfSourcesAt data record` as `sources`, with `digits` the family's digit
pointer. The parts come from the census, the committed table and `hTrace`, as for Zbc.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::register`
-/
theorem gfColumns (base : BinaryView O)
    (family : PlacedBinaryFamily O table base.logT gf) (digits : DigitPointer O base.logT)
    (data : O.Data) (hTrace : base.SourcesBoolean data) :
    ∀ record < family.census.live,
      ((base.onPlacedFamily family).decodedBy digits).GfColumns data record
        (((base.onPlacedFamily family).decodedBy digits).gfRecordAt data record)
        (((base.onPlacedFamily family).decodedBy digits).gfSourcesAt data record) := by
  intro record hLive
  refine BinaryView.gfColumns_readAt _ data
    (decodedBy_sourcesBoolean base family digits hTrace) ?_
    (decodedBy_committed_isWordColumn base family digits data record)
  rw [decodedBy_live]
  exact hLive

end PlacedBinaryFamily

end BinaryJoltQed.Piop.Binary
