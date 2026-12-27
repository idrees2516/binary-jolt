import BinaryJoltQed.Piop.Hosted.Defs.Summand
import BinaryJoltQed.Piop.Integer.Bridge.Defs.Tables
import BinaryJoltQed.Piop.VirtualOperands.Weight
import BinaryJoltQed.InstructionSet.Sets.Zbc
import BinaryJoltQed.InstructionSet.Sets.Gf128

/-!
# Binary products: kinds, roles and the record view

Two extensions multiply binary polynomials. Zbc multiplies two 64-bit words without carries.
Xgf128 multiplies two elements of $\mathbb{F}_{2^{128}}$, each held in a register pair. Both
keep one record per live call, and both prove one product equation per record:
$$A_i \cdot B_i + V_i + H_i = 0 \quad\text{in } \mathbb{F}_{2^{128}}.$$
Here $A_i$ and $B_i$ are the factors, $V_i$ is the part of the product that the trace holds,
and $H_i$ is the part that the prover commits. Addition is XOR, so the equation says
$A_i B_i = V_i + H_i$.

A record reads its factors and its trace part from words of the execution trace at its cycle.
Its class fixes which words it reads and at which bit shift: these are the *roles* of the class.
A word at shift $s$ is the field element $X^s \cdot w$, where $w = \sum_b w_b X^b$ packs the bits.

This file fixes the two kinds, their gather sources, their role tables and the packing of the
committed word. It also defines the record view: the public class of every record, the cycle
pointer, the trace tables and the committed words, all read from the oracle data.

## Main definitions

* `carrylessOp`, `gfOp`: the operation of each class index.
* `BinaryKind`, `BinaryKind.sources`, `BinaryKind.modeCode`: the two kinds, their gather sources
  in wire order and the instruction code of each class.
* `RoleTerm`, `ProductRoles`, `BinaryKind.roles`: the role tables.
* `BinaryKind.packWeight`: the field weight of each bit of the committed word.
* `wordValue`, `RoleTerm.value`, `roleValue`: words and role terms as field elements.
* `BinaryView`: what the product reads of the committed data.
* `BinaryView.left`, `BinaryView.right`, `BinaryView.virtualPart`, `BinaryView.high`,
  `BinaryView.residual`, `BinaryView.RolesHold`: the record tables and the product relation.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive Verifier.Transcript
open Integer.Bridge (rawField)
open VirtualOperands (SourceId Weight)

/-! ## Kinds and roles -/

/-- **The kind of a binary product.** `carryless` is the Zbc product of two 64-bit words.
`gf128` is the Xgf128 product of two elements of $\mathbb{F}_{2^{128}}$.

Each kind has three classes, numbered 0 to 2. The kind fixes the gather sources, the role
tables and the packing of the committed word.
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::rounds` -/
inductive BinaryKind where
  /-- The Zbc product: `CLMUL`, `CLMULH` and `CLMULR`. -/
  | carryless
  /-- The Xgf128 product: multiply, multiply-accumulate and Horner. -/
  | gf128
  deriving DecidableEq, Repr

/-- **The gather sources of a kind**, in wire order. Zbc reads five sources and Xgf128 nine.

Both lists are in source-code order. The verifier rejects a registration in any other order.
The last three Xgf128 sources are the reflected high words of the register pairs.
`crates/binary-jolt-verifier/src/bitz/bridge/gf.rs::SOURCES`,
`crates/binary-jolt-verifier/src/bitz/bridge/gf.rs::ZBC_SOURCES` -/
def BinaryKind.sources : BinaryKind → List SourceId
  | .carryless => [.rs1Value, .rs2Value, .rdOut, .advice, .imm]
  | .gf128 => [.rs1Value, .rs2Value, .rdPreValue, .rdOut, .advice, .imm, .rs1Hi, .rs2Hi,
      .rdPreHi]

/-- **The Zbc operation of each class index**: `CLMUL`, `CLMULH`, then `CLMULR`.
`crates/binary-jolt-verifier/src/bitz/bridge/gf.rs::roles` -/
def carrylessOp : Fin 3 → Full.Zbc.Op :=
  ![.clmul, .clmulh, .clmulr]

/-- **The Xgf128 operation of each class index**: multiply, multiply-accumulate, then Horner.
`crates/binary-jolt-verifier/src/bitz/bridge/gf.rs::roles` -/
def gfOp : Fin 3 → Ext.Gf128.Op :=
  ![.mul, .macc, .horner]

/-- **The instruction code of a class**: the immediate word of its `ADVICE` row.

The membership claim checks that each record's row carries this code. It is the advice code
of the class's operation, as the lowering writes it: Zbc class `c` has code `13 + c`, and
Xgf128 class `c` has code `256 + 8c + 7`.
`crates/binary-jolt-arith/src/bytecode/mode.rs::Mode::code` -/
def BinaryKind.modeCode : BinaryKind → Fin 3 → ℕ
  | .carryless, c => (carrylessOp c).adviceCode.toNat
  | .gf128, c => (Full.Gf128Set.adviceCode (gfOp c)).toNat

/-- **One term of a role**: a gather source read at a bit shift.

The term contributes $X^{s} \cdot w$, where $w$ is the source word at the record's cycle and
$s$ is `shift`.
`crates/binary-jolt-verifier/src/bitz/bridge/gf.rs::Roles` -/
structure RoleTerm where
  /-- The source that the term reads. -/
  source : SourceId
  /-- The bit shift of the word inside the 128-bit product. -/
  shift : ℕ
  deriving DecidableEq, Repr

/-- **The roles of one class**: the terms of the two factors and of the trace part of the
product.

The product equation of a record is `left * right + virtualPart + high = 0`. The committed part
`high` is not a role, since no gather reads it.
`crates/binary-jolt-verifier/src/bitz/bridge/gf.rs::Roles` -/
structure ProductRoles where
  /-- The terms of the first factor $A$. -/
  left : List RoleTerm
  /-- The terms of the second factor $B$. -/
  right : List RoleTerm
  /-- The terms of the trace part $V$ of the product. -/
  virtualPart : List RoleTerm
  deriving DecidableEq, Repr

/-- **The role table of a kind**, one entry per class.

For Zbc, every class multiplies `Rs1Value` by `Rs2Value`. The output word `RdOut` sits at
shift 0, 64 or 63 for `CLMUL`, `CLMULH` and `CLMULR`.

For Xgf128, a field element is a register pair: the low word at shift 0 and the high word at
shift 64. Class 0 multiplies the two source pairs, and the old high word of the destination
joins the trace part. Class 1 does the same with the old low word. Class 2 is the Horner step:
it multiplies the old destination pair by the first source pair, and adds the second source pair.
`crates/binary-jolt-verifier/src/bitz/bridge/gf.rs::roles` -/
def BinaryKind.roles : BinaryKind → Fin 3 → ProductRoles
  | .carryless => ![
      ⟨[⟨.rs1Value, 0⟩], [⟨.rs2Value, 0⟩], [⟨.rdOut, 0⟩]⟩,
      ⟨[⟨.rs1Value, 0⟩], [⟨.rs2Value, 0⟩], [⟨.rdOut, 64⟩]⟩,
      ⟨[⟨.rs1Value, 0⟩], [⟨.rs2Value, 0⟩], [⟨.rdOut, 63⟩]⟩]
  | .gf128 => ![
      ⟨[⟨.rs1Value, 0⟩, ⟨.rs1Hi, 64⟩], [⟨.rs2Value, 0⟩, ⟨.rs2Hi, 64⟩],
        [⟨.rdOut, 0⟩, ⟨.rdPreHi, 64⟩]⟩,
      ⟨[⟨.rs1Value, 0⟩, ⟨.rs1Hi, 64⟩], [⟨.rs2Value, 0⟩, ⟨.rs2Hi, 64⟩],
        [⟨.rdOut, 0⟩, ⟨.rdPreValue, 0⟩]⟩,
      ⟨[⟨.rdPreValue, 0⟩, ⟨.rdPreHi, 64⟩], [⟨.rs1Value, 0⟩, ⟨.rs1Hi, 64⟩],
        [⟨.rdOut, 0⟩, ⟨.rdPreHi, 64⟩, ⟨.rs2Value, 0⟩, ⟨.rs2Hi, 64⟩]⟩]

/-- **The field weight of bit `bit` of a record's committed word**, for a record of class
`class` (`none` outside the class tiles).

For Zbc, the committed word is the complementary word $h$. `CLMUL` places it at bits 64 to 127.
`CLMULH` places it at bits 0 to 63. `CLMULR` places it at bits 0 to 62 and drops its top bit.
A record outside the tiles has no class, and its word has weight zero.

For Xgf128, the committed word is the high increment of the destination pair. It sits at bits
64 to 127 for every record, since the packed claim reads it over the whole record domain.
`crates/binary-jolt-verifier/src/stages/link/binary/gf.rs::pack_h`,
`crates/binary-jolt-verifier/src/stages/link/binary/gf.rs::packed_read` -/
def BinaryKind.packWeight : BinaryKind → Option (Fin 3) → ℕ → F128
  | .gf128, _, bit => rawField (2 ^ (64 + bit))
  | .carryless, none, _ => 0
  | .carryless, some c, bit =>
      ![rawField (2 ^ (64 + bit)), rawField (2 ^ bit),
        if bit < 63 then rawField (2 ^ bit) else 0] c

/-- **A 64-bit word as a field element**: $\sum_{b < 64} X^b \cdot w_b$, for the bits
$w_b$ given as field elements.

The verifier's packed word window weighs bit `b` by `F128::from_raw(1 << b)`, which is $X^b$.
`crates/binary-jolt-verifier/src/bitz/bridge/weights.rs::OmegaTensor::packed_word_window` -/
def wordValue (bits : ℕ → F128) : F128 :=
  ∑ bit ∈ Finset.range 64, rawField (2 ^ bit) * bits bit

/-- **The value of a role term**: $X^{s} \cdot w$, where `word` gives the word of each source
as a field element.
`crates/binary-jolt-verifier/src/bitz/bridge/gf.rs::register_with` -/
def RoleTerm.value (term : RoleTerm) (word : SourceId → F128) : F128 :=
  rawField (2 ^ term.shift) * word term.source

/-- The value of a list of role terms: the sum of the term values. -/
def roleValue (terms : List RoleTerm) (word : SourceId → F128) : F128 :=
  (terms.map (·.value word)).sum

/-! ## The record view -/

variable {O : OracleBundle}

/-- **What a binary product reads of the committed data.**

The records of one kind form a table of $2^m$ slots, with $m$ = `logRecords`. The first `live`
slots are live. The public class tiles give each live slot its class, and the other slots
none (`classOf_isSome`).

How to read the data fields: each is a function of the oracle data `O.Data`, so that every
protocol of the component runs over the oracles of the batch that hosts it.

* `source data s` is the trace table of source `s`, indexed by cycle and then word bit.
  Its entries are bits, given as field elements.
* `pointer data i` is the cycle that record `i` names.
* `committed data i b` is bit `b` of the committed word of record `i`.

The class census is public. The pointer and the committed words are committed by the prover.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct`,
`crates/binary-jolt-arith/src/family/binary.rs::CarrylessRecord` -/
structure BinaryView (O : OracleBundle) where
  /-- The product kind. -/
  kind : BinaryKind
  /-- The trace exponent $\log T$. -/
  logT : ℕ
  /-- The record dimension $m$: the table has $2^m$ slots. -/
  logRecords : ℕ
  /-- The number of live records. -/
  live : ℕ
  /-- The live records fit in the table. -/
  live_le : live ≤ 2 ^ logRecords
  /-- The class of each record slot, from the public class tiles. -/
  classOf : ℕ → Option (Fin 3)
  /-- The class tiles cover exactly the live records. -/
  classOf_isSome : ∀ record, (classOf record).isSome ↔ record < live
  /-- The trace table of each source, indexed by cycle and then word bit. -/
  source : O.Data → SourceId → Weight F128
  /-- The cycle that each record names. -/
  pointer : O.Data → ℕ → ℕ
  /-- The bits of each record's committed word, indexed by record and then bit. -/
  committed : O.Data → Weight F128

namespace BinaryView

variable (view : BinaryView O)

/-- **The word of source `source` for record `record`**: the source's trace word at the cycle
that the record names, as a field element. -/
def sourceWord (data : O.Data) (source : SourceId) (record : ℕ) : F128 :=
  wordValue (view.source data source (view.pointer data record))

/-- **A role of a record as a field element**: the role `pick` of the record's class, read at
the record's cycle. A record outside the tiles has value zero. -/
def roleTable (pick : ProductRoles → List RoleTerm) (data : O.Data) (record : ℕ) : F128 :=
  match view.classOf record with
  | none => 0
  | some c => roleValue (pick (view.kind.roles c)) (view.sourceWord data · record)

/-- **The first factor $A_i$** of record `i`. -/
def left (data : O.Data) (record : ℕ) : F128 :=
  view.roleTable ProductRoles.left data record

/-- **The second factor $B_i$** of record `i`. -/
def right (data : O.Data) (record : ℕ) : F128 :=
  view.roleTable ProductRoles.right data record

/-- **The trace part $V_i$** of the product of record `i`. -/
def virtualPart (data : O.Data) (record : ℕ) : F128 :=
  view.roleTable ProductRoles.virtualPart data record

/-- **The committed part $H_i$** of the product of record `i`: its committed word, packed by
the weights of its class.
`crates/binary-jolt-verifier/src/stages/link/binary/gf.rs::packed_claim` -/
def high (data : O.Data) (record : ℕ) : F128 :=
  ∑ bit ∈ Finset.range 64, view.kind.packWeight (view.classOf record) bit *
    view.committed data record bit

/-- **The product residual** of record `i`: $A_i B_i + V_i + H_i$, which the product relation
requires to vanish.
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::terminal` -/
def residual (data : O.Data) (record : ℕ) : F128 :=
  view.left data record * view.right data record + view.virtualPart data record +
    view.high data record

/-- **The product relation**: every record slot has residual zero.

How to read it: the quantifier runs over all $2^m$ slots. A slot outside the tiles has no role,
so its equation says that its committed part is zero.
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::terminal` -/
def RolesHold (data : O.Data) : Prop :=
  ∀ record < 2 ^ view.logRecords, view.residual data record = 0

end BinaryView

end BinaryJoltQed.Piop.Binary
