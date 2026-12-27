import BinaryJoltQed.Piop.Binary.Defs.Roles
import BinaryJoltQed.Constraints.Run.Defs.Records.Carryless
import BinaryJoltQed.Constraints.Run.Defs.Records.Gf128

/-!
# Typed records in the binary view

The record view of `Defs/Roles.lean` reads arbitrary field columns. The record relations of
`Constraints.Run` speak about typed words: `CarrylessRecord.ProductHolds` for Zbc and
`GfProductHolds` for Xgf128. This file fixes the dictionary between the two.

A typed word is a column of Boolean field elements, one per bit (`bitColumn`). A scalar source
such as the `ADVICE` selector is one value per cycle, the same at every word bit
(`scalarColumn`). A class index of the view names an operation (`carrylessOp`, `gfOp` in
`Defs/Roles.lean`), and an Xgf128 source names a gather source (`gfSourceId`).
`CarrylessColumns` and `GfColumns` say that the view's columns at one record are the columns of
a typed record and its row.

## Main definitions

* `bitColumn`, `scalarColumn`: a 64-bit word and a selector as columns over the word bits.
* `gfSourceId`, `gfTerm`: the gather source of each Xgf128 source, and of each role term.
* `gfRoleSource`: the Xgf128 sources that the product roles read.
* `gfCycleColumn`: the trace column of each Xgf128 source at an honest cycle.
* `BinaryView.CarrylessColumns`, `BinaryView.GfColumns`: the view's columns at one record are
  those of a typed record.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive Verifier.Transcript
open VirtualOperands (SourceId)
open Constraints.Run (CarrylessRecord CarrylessRow GfRecord GfSource GfSources)

/-- **A 64-bit word as a Boolean column**: bit `b` of the word as the field element 0 or 1.
Bits from 64 on are zero. -/
def bitColumn (w : Rv64i.Word) : ℕ → F128 :=
  fun bit => if w.getLsbD bit then 1 else 0

/-- **A selector as a scalar column**: the field element 0 or 1 at every word bit.

Rust stores a scalar source as one value per cycle, constant in the word-bit coordinates. The
`ADVICE` selector is such a source. It is not a word with the selector at bit 0.
`crates/binary-jolt-verifier/src/bitz/bridge/claims.rs::SourceShape::Scalar` -/
def scalarColumn (selector : Bool) : ℕ → F128 :=
  fun _ => if selector then 1 else 0

/-- **The gather source of an Xgf128 source**: the source of the same name.
`crates/binary-jolt-verifier/src/bitz/bridge/gf.rs::SOURCES` -/
def gfSourceId : GfSource → SourceId
  | .rs1Value => .rs1Value
  | .rs2Value => .rs2Value
  | .rdPreValue => .rdPreValue
  | .rdOut => .rdOut
  | .advice => .advice
  | .imm => .imm
  | .rs1Hi => .rs1Hi
  | .rs2Hi => .rs2Hi
  | .rdPreHi => .rdPreHi

/-- The role term of an Xgf128 role term: the same shift on the matching gather source. -/
def gfTerm (term : GfSource × ℕ) : RoleTerm :=
  ⟨gfSourceId term.1, term.2⟩

/-- **The Xgf128 sources that the product roles read**: all but the `ADVICE` selector and the
immediate. Those two feed only the membership claims.
`crates/binary-jolt-verifier/src/bitz/bridge/gf.rs::roles` -/
def gfRoleSource : GfSource → Bool
  | .advice | .imm => false
  | _ => true

/-- **The trace column of an Xgf128 source at an honest cycle.** A word source is the Boolean
column of its word. The `ADVICE` selector is a scalar source, so its column is the selector at
every word bit.
`crates/binary-jolt-verifier/src/bitz/bridge/claims.rs::SourceId::shape`,
`crates/binary-jolt-verifier/src/bitz/bridge/claims.rs::SourceId::native_value` -/
def gfCycleColumn (s : GfSources) : GfSource → ℕ → F128
  | .advice => scalarColumn s.advice
  | src => bitColumn (s.read src)

namespace BinaryView

variable {O : OracleBundle} (view : BinaryView O)

/-- **The view's columns at a Zbc record are those of a typed record and its row.**

* The record's public class names the record's operation.
* The `Rs1Value`, `Rs2Value` and `RdOut` columns at the record's cycle are the Boolean columns of
  the row's words.
* The record's committed column is the Boolean column of its complementary word $h$. -/
structure CarrylessColumns (data : O.Data) (record : ℕ) (r : CarrylessRecord)
    (row : CarrylessRow) : Prop where
  /-- The record's class names its operation. -/
  class_eq : ∃ c, view.classOf record = some c ∧ carrylessOp c = r.op
  /-- The `Rs1Value` column is the row's first source. -/
  rs1 : view.source data .rs1Value (view.pointer data record) = bitColumn row.rs1
  /-- The `Rs2Value` column is the row's second source. -/
  rs2 : view.source data .rs2Value (view.pointer data record) = bitColumn row.rs2
  /-- The `RdOut` column is the row's output word. -/
  rdOut : view.source data .rdOut (view.pointer data record) = bitColumn row.rdOut
  /-- The committed column is the record's complementary word. -/
  committed : view.committed data record = bitColumn r.complement

/-- **The view's columns at an Xgf128 record are those of a typed record and its sources.**

* The record's public class names the record's operation.
* Each source that a product role reads is, at the record's cycle, the Boolean column of the
  matching word.
* The `ADVICE` column at the record's cycle is the selector at every word bit.
* The record's committed column is the Boolean column of its high increment.

Why the premises take this form: the trace provides `ADVICE` as a scalar, constant across the
word bits. Asking for the word 0 or 1 there would exclude every honest row. The immediate feeds
only the membership claim, so the product relation does not constrain it.
`GfColumns.of_honest` in `Proofs/Typed.lean` shows that honest rows satisfy these premises.
`crates/binary-jolt-verifier/src/bitz/bridge/gf.rs::roles`,
`crates/binary-jolt-verifier/src/bitz/bridge/claims.rs::SourceShape` -/
structure GfColumns (data : O.Data) (record : ℕ) (r : GfRecord) (s : GfSources) : Prop where
  /-- The record's class names its operation. -/
  class_eq : ∃ c, view.classOf record = some c ∧ gfOp c = r.op
  /-- Every source of a product role is the matching word. -/
  source : ∀ src, gfRoleSource src = true →
    view.source data (gfSourceId src) (view.pointer data record) = bitColumn (s.read src)
  /-- The `ADVICE` column is the selector at every word bit. -/
  advice : view.source data .advice (view.pointer data record) = scalarColumn s.advice
  /-- The committed column is the record's high increment. -/
  committed : view.committed data record = bitColumn r.highIncrement

end BinaryView

end BinaryJoltQed.Piop.Binary
