import BinaryJoltQed.Piop.Binary.Defs.Typed

/-!
# Typed records read from a view's columns

`BinaryView.CarrylessColumns` and `BinaryView.GfColumns` take a typed record and its row as
inputs. This file reads both from the view itself. The operation of a record is the one its
public class names. Its committed word and its source words are read bit by bit from the
committed column and from the trace columns at the record's cycle.

A read word is the intended one only when the column holds a Boolean 64-bit word. For the
committed column this follows from the committed table. For the trace columns it is a property
of the trace, stated here as `BinaryView.SourcesBoolean`.

## Main definitions

* `wordOfColumn`, `selectorOfColumn`: the word and the selector that a column holds.
* `IsWordColumn`, `IsSelectorColumn`: a column is that of a word, or of a selector.
* `BinaryView.SourcesBoolean`: the trace columns of the binary products hold Boolean words.
* `BinaryView.carrylessRecordAt`, `BinaryView.carrylessRowAt`: the typed Zbc record and row
  read from the view.
* `BinaryView.gfRecordAt`, `BinaryView.gfSourcesAt`: the typed Xgf128 record and sources read
  from the view.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive Verifier.Transcript
open VirtualOperands (SourceId)
open Constraints.Run (CarrylessRecord CarrylessRow GfRecord GfSources)

open Classical in
/-- **The word a column holds**: bit `b` of the word is set when the column is 1 at `b`, for
the 64 bits `b < 64`. The column is not read from bit 64 on. -/
def wordOfColumn (column : ℕ → F128) : Rv64i.Word :=
  BitVec.ofFnLE fun bit : Fin 64 => decide (column bit = 1)

open Classical in
/-- **The selector a column holds**: whether the column is 1 at bit 0. -/
def selectorOfColumn (column : ℕ → F128) : Bool :=
  decide (column 0 = 1)

/-- **A column holds a 64-bit word**: it is the Boolean column of some word. Each bit is the
field element 0 or 1, and every bit from 64 on is zero. -/
def IsWordColumn (column : ℕ → F128) : Prop :=
  ∃ w, column = bitColumn w

/-- **A column holds a selector**: it is 0 at every word bit, or 1 at every word bit. -/
def IsSelectorColumn (column : ℕ → F128) : Prop :=
  ∃ selector, column = scalarColumn selector

namespace BinaryView

variable {O : OracleBundle} (view : BinaryView O)

/-- **The trace columns of the binary products hold Boolean words.** At every cycle, each word
source that the two binary products gather is the Boolean column of a 64-bit word. The
`ADVICE` source is 0 at every word bit or 1 at every word bit.

How to read it: `BinaryKind.gf128.sources` lists every source that either product gathers. The
Zbc list is part of it. `SourceId.shape` tells word sources from scalar ones. Only `ADVICE` is
scalar among them.

Why it is a premise: the view takes the trace columns as given. They are the router's native
source tables at the cycle. The binary family's source interface fixes their shape
(`SourceId::shape`) but does not check their bits. This premise asks that each be a word of a
Boolean witness, read through the register and RAM tables. It is a premise about the trace,
not an admission fact of the binary family.
`crates/binary-jolt-verifier/src/bitz/bridge/claims.rs::SourceId::shape`,
`crates/binary-jolt-verifier/src/bitz/bridge/claims.rs::SourceId::embed_scalar` -/
structure SourcesBoolean (data : O.Data) : Prop where
  /-- Each gathered word source holds a 64-bit word at every cycle. -/
  word : ∀ source ∈ BinaryKind.gf128.sources, source.shape = .word →
    ∀ cycle, IsWordColumn (view.source data source cycle)
  /-- The `ADVICE` source holds a selector at every cycle. -/
  advice : ∀ cycle, IsSelectorColumn (view.source data .advice cycle)

/-- **The class of a record**: the class the public tiles give it, and class 0 outside the
tiles. Live records are inside the tiles (`BinaryView.classOf_isSome`). -/
def classAt (record : ℕ) : Fin 3 :=
  (view.classOf record).getD 0

/-- **The word of a source at a record's cycle**, read from the source's trace column. -/
def wordAt (data : O.Data) (source : SourceId) (record : ℕ) : Rv64i.Word :=
  wordOfColumn (view.source data source (view.pointer data record))

/-- **The typed Zbc record read from the view.** Its cycle is the record's cycle. Its operation
is the one its class names. Its complementary word is read from its committed column.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::register`,
`binary/descriptor.rs::BinaryRecordShape::word_layouts` -/
def carrylessRecordAt (data : O.Data) (record : ℕ) : CarrylessRecord where
  cycle := view.pointer data record
  op := carrylessOp (view.classAt record)
  complement := wordOfColumn (view.committed data record)

/-- **The typed Zbc row read from the view**: the `Rs1Value`, `Rs2Value` and `RdOut` words at
the record's cycle.

How to read it: the mode is `none`. The row's words come from the columns, but its bytecode
mode does not. No check on this row depends on the mode. The product equation
(`CarrylessRecord.ProductHolds`) reads only the words. Rust reads the mode once, in the binary
membership claim. That claim weights the record's `ADVICE` and `IMM` sources at its cycle with
the equality weight at a point `τ`. Their targets are weighted too. The `ADVICE` target is the
live prefix's mass `Σ_{i < live} eq(τ, i)`, which is one on a full record cube. The `IMM`
target is the sum of each tile's `Mode::Cl` code times its tile's equality weight. So the
membership claim ties the class to the bytecode, not this row. `CarrylessRecord.Holds`, which
asks for the mode, does not hold of this row.
`crates/binary-jolt-verifier/src/bitz/bridge/classes.rs::binary_membership`,
`crates/binary-jolt-verifier/src/bitz/bridge/classes.rs::membership`,
`crates/binary-jolt-verifier/src/bitz/bridge/weights.rs::prefix_mass` -/
def carrylessRowAt (data : O.Data) (record : ℕ) : CarrylessRow where
  mode := none
  rs1 := view.wordAt data .rs1Value record
  rs2 := view.wordAt data .rs2Value record
  rdOut := view.wordAt data .rdOut record

/-- **The typed Xgf128 record read from the view.** Its cycle is the record's cycle. Its
operation is the one its class names. Its high increment is read from its committed column.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::register`,
`binary/descriptor.rs::BinaryRecordShape::word_layouts` -/
def gfRecordAt (data : O.Data) (record : ℕ) : GfRecord where
  cycle := view.pointer data record
  op := gfOp (view.classAt record)
  highIncrement := wordOfColumn (view.committed data record)

/-- **The Xgf128 sources read from the view**: each word source at the record's cycle, and the
`ADVICE` selector read at bit 0. -/
def gfSourcesAt (data : O.Data) (record : ℕ) : GfSources where
  rs1 := view.wordAt data .rs1Value record
  rs2 := view.wordAt data .rs2Value record
  rdPre := view.wordAt data .rdPreValue record
  rdOut := view.wordAt data .rdOut record
  advice := selectorOfColumn (view.source data .advice (view.pointer data record))
  imm := view.wordAt data .imm record
  rs1Hi := view.wordAt data .rs1Hi record
  rs2Hi := view.wordAt data .rs2Hi record
  rdPreHi := view.wordAt data .rdPreHi record

end BinaryView

end BinaryJoltQed.Piop.Binary
