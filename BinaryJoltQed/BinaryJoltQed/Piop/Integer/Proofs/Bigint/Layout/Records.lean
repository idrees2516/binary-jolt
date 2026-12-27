import BinaryJoltQed.Piop.Integer.Proofs.Bigint.Layout.Apart

/-!
# The records of the Xbigint plan's slots

The honest prover writes one record into every slot of the plan. A span of class `cls` holds the
class ranks from its first rank. A rank below the class's live count holds that live record. A
rank past it holds the class's padding record. This file defines that record function,
`planRecords`, and Rust's packing loop, `packedVector`.

Rust's prover walks the blocks in slot order. A block of an Xbigint class takes the class's next
live records, as many as fit, then padding. A block of an M class starts at its rank start. Each
piece of the block copies the logical bits below the class width, column by column.

## Main definitions

* `CatalogueClass.padding`: the padding record of a class.
* `planRecords`: the record that the honest prover writes in each slot.
* `takeLive`, `packedVector`: Rust's packing loop and the vector it writes.
* `SpanRanksFollowCapacity`, `RecordsFitWidth`: the two facts that make them agree.

## Where the proofs are

`packedVector` equals the plan's `logicalVector` of `planRecords` when the records satisfy
`RecordsFitWidth`. That agreement is the named statement `PackingAgrees`. Its proof also uses
`SpanRanksFollowCapacity`, which `Layout.Ranks` proves for every capacity. `Layout.Width` proves
`RecordsFitWidth` for fitting records, and `Layout.Packing` proves `PackingAgrees`.
-/

namespace BinaryJoltQed.Piop.Integer

open Ext.Bigint (Call)

/-- **The padding record of a class**: the M padding record, or the Xbigint padding record.
`crates/binary-jolt-arith/src/integer/rv64m.rs::MOpcode::dummy`,
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::dummy` -/
def CatalogueClass.padding : (cls : CatalogueClass) → cls.Record
  | .m op => Records.dummyRecord op
  | .bigint call => Bigint.dummyRecord call

/-- **The record of a class at rank `rank`**: the live record below the class's live count, and
the padding record past it. -/
def CatalogueClass.recordAtRank (cls : CatalogueClass) (counts : CatalogueClass → ℕ)
    (live : (cls : CatalogueClass) → ℕ → cls.Record) (rank : ℕ) : cls.Record :=
  if rank < counts cls then live cls rank else cls.padding

/-- **The record that the honest prover writes in each slot of the plan.** A slot in a span
holds the class rank `firstRank + j` for its local index $j$. A slot outside every span gets
the padding record. Only the slot's own class is read. Another class gets its record at the same
rank.

Read `counts cls` as the live count of class `cls` and `live cls i` as its live record $i$.
`crates/binary-jolt-prover/src/bitz/witness/packed.rs:400` (`PackedLogical::new_bigint`) -/
def planRecords (capacities counts : CatalogueClass → ℕ)
    (live : (cls : CatalogueClass) → ℕ → cls.Record) (slot : ℕ) (cls : CatalogueClass) :
    cls.Record :=
  match (classSpans capacities).find? (ClassSpan.holds slot) with
  | none => cls.padding
  | some span => cls.recordAtRank counts live (span.firstRank + (slot - span.slotBase))

/-- **Rust's walk over the blocks**: each span with the index of its first live record. The
counter `consumed` holds the live records that each class's earlier spans took. A span takes
the fewer of the remaining live records and its $2^h$ slots.
`crates/binary-jolt-prover/src/bitz/witness/packed.rs:412` (`consumed`) -/
def takeLive (counts : CatalogueClass → ℕ) :
    (CatalogueClass → ℕ) → List ClassSpan → List (ClassSpan × ℕ)
  | _, [] => []
  | consumed, span :: rest =>
      (span, consumed span.cls) :: takeLive counts (Function.update consumed span.cls
        (consumed span.cls + min (counts span.cls - consumed span.cls) (2 ^ span.logHeight))) rest

open Classical in
/-- **The bit vector that Rust's prover packs for the plan.** Rust starts from zeros. For each
span, each piece of the span and each local slot $j$, it copies the record's logical bits from
the piece's first bit, at most the piece width and never past the class width. The copy of
column $c$ lands at `offset + c + 2^w * j`. The record of local slot $j$ is the live record
`first + j` while $j$ is below the span's live count, and the padding record after it.

Rust walks the M blocks from their rank start instead of a counter. `planRecords` uses the
span's first rank for both kinds.
`crates/binary-jolt-prover/src/bitz/witness/packed.rs:400-461` (`PackedLogical::new_bigint`) -/
noncomputable def packedVector (capacities counts : CatalogueClass → ℕ) (widenMask : ℕ)
    (live : (cls : CatalogueClass) → ℕ → cls.Record) :
    Fin (2 ^ (planLayout capacities widenMask).logBits) → Bool := fun position =>
  decide (∃ entry ∈ takeLive counts (fun _ => 0) (classSpans capacities),
    ∃ piece ∈ classPieces capacities widenMask, piece.span = entry.1 ∧
      ∃ j < 2 ^ entry.1.logHeight,
        ∃ c < min (entry.1.cls.logicalBits - piece.firstBit) (2 ^ piece.logWidth),
          position.val = piece.offset + c + 2 ^ piece.logWidth * j ∧
            entry.1.cls.recordBit
              (if j < min (counts entry.1.cls - entry.2) (2 ^ entry.1.logHeight) then
                live entry.1.cls (entry.2 + j) else entry.1.cls.padding)
              (piece.firstBit + c) = true)

/-- **Each span's first rank counts the slots of its class's earlier spans.** Rust's verifier
calls this sum the block's rank start. The sort by decreasing height places a class's spans in
rank order, so the sum is the span's first rank. `spanRanksFollowCapacity` proves it.
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs:256` (`IntegerLayout::packed`) -/
def SpanRanksFollowCapacity (capacities : CatalogueClass → ℕ) : Prop :=
  ∀ (index : ℕ) (span : ClassSpan), (classSpans capacities)[index]? = some span →
    span.firstRank = ((((classSpans capacities).take index).filter
      fun prior => prior.cls = span.cls).map fun prior => 2 ^ prior.logHeight).sum

/-- **Every record has no set bit past its class's width.** Rust copies only the bits below the
width. `logicalVector` reads every column of a widened piece, the padded ones too. Those extra
columns must read zero for the two vectors to agree. This property is a uniform way to ensure
it. -/
def RecordsFitWidth (counts : CatalogueClass → ℕ)
    (live : (cls : CatalogueClass) → ℕ → cls.Record) : Prop :=
  ∀ (cls : CatalogueClass) (rank bit : ℕ), cls.logicalBits ≤ bit →
    cls.recordBit (cls.recordAtRank counts live rank) bit = false

/-- **Rust's packed vector is the plan's honest bit vector of `planRecords`** when every record
fits its width. The proof, `packingAgrees`, uses `SpanRanksFollowCapacity`, which holds for
every capacity, so that the counter equals the smaller of the live count and the first rank.
`crates/binary-jolt-prover/src/bitz/witness/packed.rs:400-461` (`PackedLogical::new_bigint`) -/
def PackingAgrees (capacities counts : CatalogueClass → ℕ) (widenMask : ℕ)
    (live : (cls : CatalogueClass) → ℕ → cls.Record) : Prop :=
  RecordsFitWidth counts live →
    packedVector capacities counts widenMask live =
      (planLayout capacities widenMask).logicalVector (planRecords capacities counts live)

end BinaryJoltQed.Piop.Integer
