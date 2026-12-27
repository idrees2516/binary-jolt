import BinaryJoltQed.Piop.Integer.Bridge.Defs.Pointer
import BinaryJoltQed.Piop.Integer.Records.Defs.Layout

/-!
# The logical spans of a packed record table

A packed record table gives each record rank a row of cells. Rust cuts the table into aligned
spans of ranks and of cells. Each pair of a cell span and a rank span is one logical span. The
allocator's rectangles are paired with these spans in order.

## Main definitions

* `RecordSpan`: one aligned range of ranks and one aligned range of cells within each rank.
* `recordSpans`: the spans of a packed table, in Rust's order.
* `RecordSpan.place`: the physical rectangle of a logical span.
-/

namespace BinaryJoltQed.Piop.Integer.Records

/-- One power-of-two range of ranks and one of cells within each rank.
`crates/binary-jolt-arith/src/family/pointer/packed.rs::RecordSpan` -/
structure RecordSpan where
  /-- First rank in the rectangle. -/
  first : ℕ
  /-- Logarithm of the number of ranks. -/
  logRecords : ℕ
  /-- First cell within a rank. -/
  offset : ℕ
  /-- Logarithm of the cells per rank. -/
  logWidth : ℕ
  deriving DecidableEq, Repr

/-- The spans of a packed table, in decreasing width and then decreasing height.
`crates/binary-jolt-arith/src/family/pointer/packed.rs::RecordRects::new` -/
def recordSpans (ranks cells : ℕ) : List RecordSpan :=
  (dyadicExponents cells).flatMap fun logWidth =>
    (dyadicExponents ranks).map fun logRecords =>
      ⟨dyadicStart ranks logRecords, logRecords, dyadicStart cells logWidth, logWidth⟩

/-- **The physical rectangle of a logical span**, at a row, a column and a column width.

How to read it: the result keeps the span's ranks and cells. It adds the first physical row,
the first column in a sheet and the exponent of the number of columns. Both M and Xbigint place
their spans on the allocator's rectangles this way.
`crates/binary-jolt-arith/src/family/pointer/packed.rs:177` (`RecordRects::new`) -/
def RecordSpan.place (span : RecordSpan) (row column logColumns : ℕ) : Bridge.RecordSpan :=
  ⟨span.first, span.logRecords, span.offset, span.logWidth, row, column, logColumns⟩

end BinaryJoltQed.Piop.Integer.Records
