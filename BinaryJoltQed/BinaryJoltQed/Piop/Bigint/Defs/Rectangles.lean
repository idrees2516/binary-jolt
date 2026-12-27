import BinaryJoltQed.Piop.Integer.Records.Defs.Spans
import BinaryJoltQed.Spec.Full.Defs.Placement

/-!
# The rectangles of a packed record table

A packed record table gives each of $B$ record ranks a row of `width` cells. Rust cuts the table
into dyadic pieces. The cells split into aligned spans, one per set bit of `width`, widest first.
The ranks split the same way by the set bits of $B$. Each pair of a cell span and a rank span is
one piece, with the cell spans outside. The allocator's rectangles are paired with the pieces in
that order.

For an Xbigint call pointer, the ranks are the class capacity and the cells are the stored
indicators of one record.

Rust items and their Lean names:

* `RecordPiece`, `pieces`: `RecordPiece`, `recordPieces`.
* `RecordRects::new`, `Pointer::pointer_rects`: `recordRects`.

## Main definitions

* `RecordPiece`, `recordPieces`: the pieces of a packed record table, in Rust's order. They are
  the shared logical spans `Integer.Records.RecordSpan` and `Integer.Records.recordSpans`.
* `RecordPiece.Holds`: a piece holds a rank and a cell offset.
* `recordRects`: the record spans that `RecordRects::new` pairs with the allocator's rectangles.
-/

namespace BinaryJoltQed.Piop.Bigint

open Integer.Bridge (RecordSpan)

/-- **One piece of a packed record table**: an aligned span of cells and an aligned span of
ranks. It is the logical span that M uses for its packed tables.

How to read the fields: the piece holds the $2^{l}$ ranks from `first` and, for each, the
$2^{w}$ cells from `offset`, with $l$ = `logRecords` and $w$ = `logWidth`.
`crates/binary-jolt-arith/src/family/capacity/table.rs::RecordPiece` -/
abbrev RecordPiece := Integer.Records.RecordSpan

/-- **A piece holds a rank and a cell offset**: both lie in the piece's spans. -/
def RecordPiece.Holds (piece : RecordPiece) (rank offset : ℕ) : Prop :=
  piece.first ≤ rank ∧ rank < piece.first + 2 ^ piece.logRecords ∧
    piece.offset ≤ offset ∧ offset < piece.offset + 2 ^ piece.logWidth

/-- **The pieces of a table** of `ranks` records with `width` cells each, in Rust's order.

How to read it: for each aligned span of the cells, widest first, one piece per aligned span of
the ranks, widest first. These are the spans that M uses, with the arguments swapped.
`crates/binary-jolt-arith/src/family/capacity/table.rs::pieces`,
`crates/binary-jolt-arith/src/family/capacity.rs::ranges` -/
def recordPieces (width ranks : ℕ) : List RecordPiece := Integer.Records.recordSpans ranks width

/-- **A rectangle placed on a piece**: the record span with the piece's ranks and cells and the
rectangle's position in the committed table.
`crates/binary-jolt-arith/src/family/pointer/packed.rs::RecordRects::new` -/
def RecordPiece.place (piece : RecordPiece) (rect : Full.Rect) : RecordSpan :=
  Integer.Records.RecordSpan.place piece rect.row rect.column rect.logColumns

/-- **The record spans that `RecordRects::new` builds**: the allocator's rectangles, in order,
each placed on the next piece.

Why no checks: Rust rejects a rectangle list whose length is not the number of pieces. It also
rejects a rectangle whose size differs from its piece's, or that does not fit the table. Those
checks never change which piece a rectangle holds. So an accepted table has exactly these spans.
`crates/binary-jolt-arith/src/family/pointer/packed.rs::RecordRects::new`,
`crates/binary-jolt-arith/src/family/pointer/packed.rs::Pointer::pointer_rects` -/
def recordRects (rects : List Full.Rect) (ranks width : ℕ) : List RecordSpan :=
  List.zipWith RecordPiece.place (recordPieces width ranks) rects

end BinaryJoltQed.Piop.Bigint
