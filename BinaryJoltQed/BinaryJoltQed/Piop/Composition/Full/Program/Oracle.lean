import BinaryJoltQed.Piop.Field
import BinaryJoltQed.Piop.Memory.Fold.Defs
import BinaryJoltQed.Piop.ScaleClaim
import BinaryJoltQed.Spec.Full.Epoch1.ProgramIndex

/-!
# The committed program as an input oracle

With a committed program the verifier holds a key, not the program rows. The prover committed to
a static bit table with two faces. The bytecode face holds the packed bytecode rows. The image
face holds the initial memory image, four 64-bit words per row. Both faces have 256 columns.

This module models that table as an input oracle. A query names a face, a row point, the last
column coordinate $\rho_7$ and a partial index $b < 128$. It returns the partial
$C_b(r) + \rho_7 (C_b(r) + C_{b+128}(r))$, where $C_c(r)$ is column $c$ at row point $r$.
The column query is the step that checks 256 claimed column values against the table. The
verifier draws a column point in $\mathbb{F}^8$. It queries the 128 partials at the last
coordinate and compares them with the partials of the claims.

`Program/Encodes.lean` says when the table encodes a given program.

## Main definitions

* `Face`, `StaticShape`, `CommittedTable`: the two faces and the table's bits.
* `columnValue`: a column at a row point. The 128 partials are `Memory.Fold.columnPartials`.
* `ColumnQuery`, `programSlot`: the oracle interface of the table.
* `ColumnClaim`, `columnQuery`, `columnClaimLanguage`: the column query and its input claims.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Program

open scoped Interactive.Choreo.ProtocolNotation
open Interactive Interaction
open BinaryJoltQed.Protocol (EvalContext)
open BinaryJoltQed.Verifier.Transcript (F128)
open BinaryJoltQed.Bytecode (Configuration)

/-! ### The static table -/

/-- The two faces of the static table: the bytecode rows and the memory image. In the committed
polynomial the face is the last coordinate, 0 for bytecode and 1 for the image.
`crates/binary-jolt-verifier/src/commitment.rs::Face` -/
inductive Face
  /-- The packed bytecode rows. -/
  | bytecode
  /-- The initial memory image, four words per row. -/
  | image
  deriving DecidableEq, Repr

/-- The number of row bits of each face. The bytecode face has $b$ row bits, for $2^b$ program
rows. The image face has $m - 2$, for $2^m$ image words in rows of four.
`crates/binary-jolt-verifier/src/commitment.rs::StaticGeometry` -/
structure StaticShape where
  /-- The bytecode exponent $b$. -/
  bytecodeBits : ℕ
  /-- The image row exponent $m - 2$. -/
  imageBits : ℕ
  deriving DecidableEq, Repr

/-- The row bits of face `face`. -/
def StaticShape.rowBits (shape : StaticShape) : Face → ℕ
  | .bytecode => shape.bytecodeBits
  | .image => shape.imageBits

/-- The shape of the static table of a validated key: $b$ bytecode row bits and $m - 2$ image row
bits. `crates/binary-jolt-verifier/src/commitment.rs::StaticGeometry::configured` -/
def StaticShape.ofKey {cfg : Configuration} (key : Spec.Full.Epoch1.ValidMetadata cfg) :
    StaticShape :=
  ⟨key.logKBytecode, key.logImageWords - BinaryJoltQed.Full.minLogImageWords⟩

/-- **The committed static table.** For each face it gives bit `c` of row `k`. The committed
polynomial pads both faces to $2^{1 + \max(b, m-2)}$ rows. The verifier's points set every padding
coordinate to zero, so it reads only these native rows. Padding rows therefore do not appear here.
`crates/binary-jolt-verifier/src/commitment.rs::StaticGeometry::embed` -/
abbrev CommittedTable (shape : StaticShape) : Type :=
  (face : Face) → Fin (2 ^ shape.rowBits face) → Fin 256 → Bool

/-- The value at row point `rowPoint` of column `column` of a face. It is the multilinear
extension of the column's bits, read as field elements 0 and 1. -/
def columnValue {shape : StaticShape} (table : CommittedTable shape) (face : Face)
    (rowPoint : Fin (shape.rowBits face) → F128) (column : Fin 256) : F128 :=
  EvalContext.mleAt rowPoint fun k => Protocol.Tables.ofBool (table face k column)

/-! ### The oracle -/

/-- A query to the committed table: a face, a row point of that face, the last column coordinate
and a partial index. -/
structure ColumnQuery (shape : StaticShape) where
  /-- The face to read. -/
  face : Face
  /-- The row point, one coordinate per row bit of the face. -/
  rowPoint : Fin (shape.rowBits face) → F128
  /-- The last coordinate $\rho_7$ of the column point. -/
  last : F128
  /-- The partial index $b < 128$. -/
  index : Fin 128

/-- **The committed table as an input oracle.** A query returns the true partial of its index at
its row point and last column coordinate. This is the ideal model of the static opening. The
opening proves the 128 partials of the claims against the commitment.
`crates/binary-jolt-verifier/src/verifier/openings.rs::verify_stream`,
`crates/binary-jolt-verifier/src/whir/bridge.rs::slice_claims` -/
@[reducible]
def programSlot (shape : StaticShape) : Choreo.OracleSlot where
  X := CommittedTable shape
  I :=
    { Query := ColumnQuery shape
      spec := ColumnQuery shape →ₒ F128
      answer table query :=
        Memory.Fold.columnPartials (columnValue table query.face query.rowPoint) query.last
          query.index }

/-! ### The column query -/

/-- The claims that the column query checks: a row point of the face and 256 claimed column
values there. For the bytecode face the row point is the address point of batch
`memory.bytecode`. For the image face it is the image row point of batch `memory.image`.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::Output::face_claim` -/
structure ColumnClaim (shape : StaticShape) (face : Face) where
  /-- The row point. -/
  rowPoint : Fin (shape.rowBits face) → F128
  /-- The claimed value of each of the 256 columns at the row point. -/
  columns : Fin 256 → F128

/-- The challenge of the column query: one column point in $\mathbb{F}^8$. -/
abbrev columnQuerySpec : OracleProtocolSpec :=
  OracleProtocolSpec.challenge (Fin 8 → F128) OracleProtocolSpec.done

/-- **The column query on face `face`.** The input is a claim about 256 columns at a row point.

1. The verifier draws a column point $\rho \in \mathbb{F}^8$.
2. It queries the table for the 128 partials at the row point and at $\rho_7$.
3. It checks each answer against the partial of the claimed columns.

The output is empty and the table passes through unchanged. Rust draws all eight coordinates. The
static opening uses the first seven to combine the 128 partials into one claim. The ideal oracle
answers each partial directly, so only $\rho_7$ appears here. The ledger charges this draw loss 1.
`crates/binary-jolt-verifier/src/transcript.rs::static_columns`,
`crates/binary-jolt-verifier/src/whir/bridge.rs::slice_claims` -/
def columnQuery (shape : StaticShape) (face : Face) :
    Choreo.OracleScript (ColumnClaim shape face) (programSlot shape).bundle Unit
      (programSlot shape).bundle columnQuerySpec Unit Unit :=
  protocol
    input claim, oracles table
    verifier sends challenge columnPoint : Fin 8 → F128
    verifier queries answers b : F128 := table ⟨face, claim.rowPoint, columnPoint 7, b⟩
      for b < 128
    verifier checks "column partials" :
      ∀ b, answers b = Memory.Fold.columnPartials claim.columns (columnPoint 7) b
    output (), oracles table

/-- **The true column claims.** Each claimed column value equals the column of the table at the
row point. This is the input language of the column query. -/
def columnClaimLanguage (shape : StaticShape) (face : Face) :
    Set (ColumnClaim shape face × (programSlot shape).bundle.Data) :=
  {input | ∀ column, input.1.columns column = columnValue input.2 face input.1.rowPoint column}

end BinaryJoltQed.Piop.Composition.Full.Program
