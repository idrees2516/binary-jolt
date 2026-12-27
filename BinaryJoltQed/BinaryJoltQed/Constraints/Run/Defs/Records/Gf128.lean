import BinaryJoltQed.InstructionSet.Sets.Gf128

/-!
# Configured whole runs: the Xgf128 records and their relation

An Xgf128 instruction computes a product in `F_{2^128}` and writes it to a register pair. The
proof does not replay the product in the base trace. Instead, each such cycle has one record in
the `GfMultiply` family. The record holds the cycle, the instruction class and one word: the
XOR increment of the high register of the destination pair. The operand words stay in the
execution trace.

The relation of a record reads nine trace sources at its cycle. Seven are register words: the
low and high words of `rs1`, `rs2` and `rd` before the cycle, and the low word of `rd` after
it. The other two are the `ADVICE` selector and the immediate, which must hold the class code.
Each class assigns the register words to three roles: the factors `A` and `B` and a sum `P`.
The relation is the field equation `A * B + P + X^64 * h = 0`, where `h` is the high
increment. For each class it says the destination pair receives the class's result.

## Main definitions

* `GfRecord`: the committed record of one Xgf128 cycle.
* `GfSource`, `gfSourceOrder`, `GfSources`: the nine trace sources and their values at a cycle.
* `GfRoles`, `gfRoles`: the multiply, multiply-accumulate and Horner role tables.
* `GfRecordHolds`, `GfRecordsHold`: the relation of one record and of a list of records.
* `GfSources.writtenPair`, `GfSources.ReadsRegisters`: the destination pair after the cycle,
  and the agreement of the sources with the registers an instruction reads.
* `GfSources.ReadsRow`: the agreement of the membership sources with a bytecode row.
* `GfStep`, `GfStep.record`, `GfStep.sources`, `honestGfRecords`: the honest encoder.
* `GfStep.productRecord`: Rust's second encoder, from the product.

## Main statements

`Constraints/Run/Proofs/Records/Gf128.lean` proves that honest records satisfy the relation
(`honestGfRecords_hold`). It also proves that a record satisfying it fixes the destination pair
as `Ext.Gf128.step` computes it (`GfRecordHolds.step_low`, `GfRecordHolds.step_high`).
-/

namespace BinaryJoltQed.Constraints.Run

open BinaryJoltQed.Rv64i (Reg Word)
open BinaryJoltQed.Ext.Gf128
open BF128Ghash

/-! ## Classes -/

/-- The one-hot class mask of an operation. Bit `funct3` is set: 1 for `fmul128`, 2 for
`fmacc128` and 4 for `fhorner128`. Rust stores this byte in every live record.
`crates/binary-jolt-arith/src/family/binary.rs::GfRecord::from_increment` -/
def gfClassMask (op : Op) : BitVec 8 :=
  1 <<< op.funct3.toNat

/-! ## Records -/

/-- **The record of one Xgf128 cycle.** It names the cycle, the instruction class and the
high increment. The high increment is the XOR of the high register of `rd` before and after
the cycle. The trace supplies everything else: the operands and the low result word.

The Lean record stores the class as the operation `op`. Rust stores it as the one-hot byte
`gfClassMask op`. Rust also pads the family table with all-zero records. They name no class,
so a list of `GfRecord` holds only the live records.
`crates/binary-jolt-arith/src/family/binary.rs::GfRecord` -/
structure GfRecord where
  /-- The cycle of the Xgf128 instruction. -/
  cycle : ℕ
  /-- The instruction class: multiply, multiply-accumulate or Horner. -/
  op : Op
  /-- The XOR of the high word of `rd` before and after the cycle. -/
  highIncrement : Word
  deriving DecidableEq, Repr

/-! ## Trace sources -/

/-- The trace sources that an Xgf128 record reads at its cycle. The `Hi` sources read the
register at the even address with bit zero set, which is the high register of a pair.
`crates/binary-jolt-verifier/src/bitz/bridge/claims.rs::SourceId` -/
inductive GfSource
  /-- The low word of `rs1` before the cycle. -/
  | rs1Value
  /-- The low word of `rs2` before the cycle. -/
  | rs2Value
  /-- The low word of `rd` before the cycle. -/
  | rdPreValue
  /-- The low word of `rd` after the cycle. -/
  | rdOut
  /-- The `ADVICE` selector of the cycle's bytecode row, as 0 or 1. -/
  | advice
  /-- The immediate of the cycle's bytecode row. -/
  | imm
  /-- The high word of `rs1` before the cycle. -/
  | rs1Hi
  /-- The high word of `rs2` before the cycle. -/
  | rs2Hi
  /-- The high word of `rd` before the cycle. -/
  | rdPreHi
  deriving DecidableEq, Repr

/-- The nine sources in wire order, whichever classes are live. The verifier gathers five
claims: the factors `A` and `B`, the sum `P`, the `ADVICE` selector and the immediate. It draws
one coefficient per claim. The gather then lists one weight per source, in this order.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::register`,
`crates/binary-jolt-verifier/src/bitz/bridge/gf.rs::SOURCES` -/
def gfSourceOrder : List GfSource :=
  [.rs1Value, .rs2Value, .rdPreValue, .rdOut, .advice, .imm, .rs1Hi, .rs2Hi, .rdPreHi]

/-- The values of the nine sources at one cycle. The honest values come from one step
(`GfStep.sources`); the relation constrains any values.
`crates/binary-jolt-verifier/src/bitz/bridge/claims.rs::SourceId::native_value` -/
structure GfSources where
  /-- The low word of `rs1` before the cycle. -/
  rs1 : Word
  /-- The low word of `rs2` before the cycle. -/
  rs2 : Word
  /-- The low word of `rd` before the cycle. -/
  rdPre : Word
  /-- The low word of `rd` after the cycle. -/
  rdOut : Word
  /-- Whether the cycle's bytecode row is an `ADVICE` row. -/
  advice : Bool
  /-- The immediate of the cycle's bytecode row. -/
  imm : Word
  /-- The high word of `rs1` before the cycle. -/
  rs1Hi : Word
  /-- The high word of `rs2` before the cycle. -/
  rs2Hi : Word
  /-- The high word of `rd` before the cycle. -/
  rdPreHi : Word
  deriving DecidableEq

/-- The word that one source holds. The `ADVICE` selector reads as the word 0 or 1. -/
def GfSources.read (s : GfSources) : GfSource → Word
  | .rs1Value => s.rs1
  | .rs2Value => s.rs2
  | .rdPreValue => s.rdPre
  | .rdOut => s.rdOut
  | .advice => if s.advice then 1 else 0
  | .imm => s.imm
  | .rs1Hi => s.rs1Hi
  | .rs2Hi => s.rs2Hi
  | .rdPreHi => s.rdPreHi

/-! ## Roles -/

/-- A word times `X^shift` in `F_{2^128}`. Bit `i` of the word is the coefficient of `X^i`
before the shift. The roles use shifts 0 and 64, so no reduction modulo the field polynomial
occurs.
`crates/binary-jolt-verifier/src/bitz/bridge/gf.rs::register_with` -/
def shiftedWord (w : Word) (shift : ℕ) : ConcreteBF128Ghash :=
  ofBitVec (1 <<< shift : BitVec 128) * ofBitVec (w.setWidth 128)

/-- The three roles of a class. Each role is a sum of terms, and each term is a source word
times `X^shift`. `left` and `right` are the factors `A` and `B`. `virtualPart` is the part of
the sum `P` that the trace supplies. The record supplies the rest of `P`, its high increment.
`crates/binary-jolt-verifier/src/bitz/bridge/gf.rs::Roles` -/
structure GfRoles where
  /-- The terms of the factor `A`. -/
  left : List (GfSource × ℕ)
  /-- The terms of the factor `B`. -/
  right : List (GfSource × ℕ)
  /-- The terms of `P` that the trace supplies. -/
  virtualPart : List (GfSource × ℕ)

/-- **The role table.** Write `a`, `b` and `d` for the pairs `rs1`, `rs2` and `rd` before the
cycle, and `out` for the low word of `rd` after it.

* Multiply: `A = a`, `B = b`, `P = out + X^64 * d_hi`.
* Multiply-accumulate: `A = a`, `B = b`, `P = out + d_lo`.
* Horner: `A = d`, `B = a`, `P = out + X^64 * d_hi + b`.

With `P` completed by `X^64 * h`, the relation `A * B + P = 0` says the new pair is `a * b`,
`d + a * b` or `d * a + b`.
`crates/binary-jolt-verifier/src/bitz/bridge/gf.rs::roles` -/
def gfRoles : Op → GfRoles
  | .mul =>
    { left := [(.rs1Value, 0), (.rs1Hi, 64)]
      right := [(.rs2Value, 0), (.rs2Hi, 64)]
      virtualPart := [(.rdOut, 0), (.rdPreHi, 64)] }
  | .macc =>
    { left := [(.rs1Value, 0), (.rs1Hi, 64)]
      right := [(.rs2Value, 0), (.rs2Hi, 64)]
      virtualPart := [(.rdOut, 0), (.rdPreValue, 0)] }
  | .horner =>
    { left := [(.rdPreValue, 0), (.rdPreHi, 64)]
      right := [(.rs1Value, 0), (.rs1Hi, 64)]
      virtualPart := [(.rdOut, 0), (.rdPreHi, 64), (.rs2Value, 0), (.rs2Hi, 64)] }

/-- The field value of a role: the sum of its terms, each a source word times `X^shift`. -/
def GfSources.roleValue (s : GfSources) (terms : List (GfSource × ℕ)) : ConcreteBF128Ghash :=
  (terms.map fun term => shiftedWord (s.read term.1) term.2).sum

/-- The part of `P` that the record supplies: `X^64` times the high increment. The record
commits the high increment in its word columns 0 to 63. The packed claim weights column `j` by
`X^(64 + j)`, so the weights run from `X^64` to `X^127`.
`crates/binary-jolt-verifier/src/stages/link/binary/descriptor.rs::word_layouts`,
`crates/binary-jolt-verifier/src/stages/link/binary/gf.rs::packed_read` -/
def GfRecord.highValue (r : GfRecord) : ConcreteBF128Ghash :=
  shiftedWord r.highIncrement 64

/-! ## The relation -/

/-- **The product equation of one record:** `A * B + P + X^64 * h = 0` with the roles of its
class. Here `s` holds the sources at the record's cycle and `h` is the record's high increment.
The product zero-check proves this equation at every record, up to its soundness error.
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::terminal` -/
def GfProductHolds (s : GfSources) (r : GfRecord) : Prop :=
  s.roleValue (gfRoles r.op).left * s.roleValue (gfRoles r.op).right +
      s.roleValue (gfRoles r.op).virtualPart + r.highValue = 0

/-- **The relation of one Xgf128 record.** `s` holds the trace sources at the record's cycle.

* `advice`: the cycle's bytecode row is an `ADVICE` row.
* `code`: its immediate is the code of the record's class.
* `product`: the product equation of the class holds (`GfProductHolds`).

The first two are the membership claims of the gather. They tie the public class of the record
to the instruction at its cycle.
`crates/binary-jolt-verifier/src/bitz/bridge/gf.rs::register`,
`crates/binary-jolt-verifier/src/bitz/bridge/classes.rs::binary_membership` -/
structure GfRecordHolds (s : GfSources) (r : GfRecord) : Prop where
  /-- The cycle's bytecode row is an `ADVICE` row. -/
  advice : s.advice = true
  /-- The immediate holds the class code. -/
  code : s.imm = Full.Gf128Set.adviceCode r.op
  /-- The product equation of the class. -/
  product : GfProductHolds s r

/-- **The relation of a record list.** Every record names a cycle of the trace, and satisfies
`GfRecordHolds` with the sources at that cycle.

How to read it: `sourcesAt j` gives the trace sources at cycle `j` of a trace of length `T`.
The premise `r.cycle < T` is the pointer check of the record reduction: the cycle pointer of a
record selects a row of the trace. This relation does not say that each Xgf128 row has a
record. The advice coverage equation counts that.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::prepare`,
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::terminal` -/
def GfRecordsHold {T : ℕ} (sourcesAt : Fin T → GfSources) (records : List GfRecord) : Prop :=
  ∀ r ∈ records, ∃ inTrace : r.cycle < T, GfRecordHolds (sourcesAt ⟨r.cycle, inTrace⟩) r

/-! ## The destination pair -/

/-- The field element in the destination pair after the cycle. Its low word is the trace
source `rdOut`. Its high word is the old high word XOR the record's high increment. The register
value check adds that increment to the high register of the pair.
`crates/binary-jolt-verifier/src/stages/memory/value/mod.rs::ValEvaluationValues::expand`
(`inc_hi`) -/
def GfSources.writtenPair (s : GfSources) (r : GfRecord) : ConcreteBF128Ghash :=
  ofBitVec (pair s.rdOut (s.rdPreHi ^^^ r.highIncrement))

/-- The register sources hold the registers `regs` that instruction `i` reads. These are the
low and high registers of its three pairs, all read before the instruction writes. -/
structure GfSources.ReadsRegisters (s : GfSources) (i : Instr) (regs : Reg → Word) : Prop where
  /-- The low word of `rs1`. -/
  rs1 : s.rs1 = regs i.rs1.low
  /-- The low word of `rs2`. -/
  rs2 : s.rs2 = regs i.rs2.low
  /-- The low word of `rd` before the instruction. -/
  rdPre : s.rdPre = regs i.rd.low
  /-- The high word of `rs1`. -/
  rs1Hi : s.rs1Hi = regs i.rs1.high
  /-- The high word of `rs2`. -/
  rs2Hi : s.rs2Hi = regs i.rs2.high
  /-- The high word of `rd` before the instruction. -/
  rdPreHi : s.rdPreHi = regs i.rd.high

/-- The membership sources hold the fields of the bytecode row `row` of the cycle. `advice` is
the row's `ADVICE` selector, and `imm` its immediate. The gather reads both at the cycle.
`crates/binary-jolt-verifier/src/bitz/bridge/claims.rs::SourceId::native_value` -/
structure GfSources.ReadsRow (s : GfSources) (row : Bytecode.BytecodeRow) : Prop where
  /-- The selector is set exactly on an `ADVICE` row. -/
  advice : s.advice = decide (row.variant = some .ADVICE)
  /-- The immediate source is the row's immediate. -/
  imm : s.imm = row.imm

/-! ## The honest encoder -/

/-- One Xgf128 step of a run: its cycle, the decoded instruction and the registers before it.
The registers after it are `Ext.Gf128.step instr regs`. -/
structure GfStep where
  /-- The cycle of the step. -/
  cycle : ℕ
  /-- The Xgf128 instruction of the step. -/
  instr : Instr
  /-- The registers before the step. -/
  regs : Reg → Word

/-- **The honest record of a step.** The high increment is the XOR of the high register of
`rd` before and after the step.
`crates/binary-jolt-arith/src/family/binary.rs::GfRecord::from_pair`,
`crates/binary-jolt-isa/src/ports.rs::GfPairWords::high_increment` -/
def GfStep.record (st : GfStep) : GfRecord where
  cycle := st.cycle
  op := st.instr.op
  highIncrement := st.regs st.instr.rd.high ^^^ step st.instr st.regs st.instr.rd.high

/-- **The honest trace sources of a step.** The register sources read the registers before
the step, and `rdOut` the low register of `rd` after it. The lowering gives the step an
`ADVICE` row whose immediate is the class code.
`crates/binary-jolt-arith/src/bytecode/mode.rs::Mode::code` -/
def GfStep.sources (st : GfStep) : GfSources where
  rs1 := st.regs st.instr.rs1.low
  rs2 := st.regs st.instr.rs2.low
  rdPre := st.regs st.instr.rd.low
  rdOut := step st.instr st.regs st.instr.rd.low
  advice := true
  imm := Full.Gf128Set.adviceCode st.instr.op
  rs1Hi := st.regs st.instr.rs1.high
  rs2Hi := st.regs st.instr.rs2.high
  rdPreHi := st.regs st.instr.rd.high

/-- The honest records of a run's Xgf128 steps, one per step. -/
def honestGfRecords (steps : List GfStep) : List GfRecord :=
  steps.map GfStep.record

/-- Rust's other encoder, from the operand pairs and the product. For the class's operands
`x` and `y`, it XORs the high word of `x * y` with a correction. The correction is the old high
word of `rd` for multiply, nothing for multiply-accumulate, and the old high words of `rd` and
`rs2` for Horner. `GfStep.productRecord_eq` proves that it agrees with `GfStep.record`.
`crates/binary-jolt-arith/src/family/binary.rs::GfRecord::from_registers`,
`crates/binary-jolt-arith/src/family/binary.rs::GfRecord::from_product` -/
def GfStep.productRecord (st : GfStep) : GfRecord :=
  let a := readPair st.regs st.instr.rs1
  let b := readPair st.regs st.instr.rs2
  let d := readPair st.regs st.instr.rd
  let dHi := st.regs st.instr.rd.high
  { cycle := st.cycle
    op := st.instr.op
    highIncrement :=
      match st.instr.op with
      | .mul => highHalf (a * b).toBitVec ^^^ dHi
      | .macc => highHalf (a * b).toBitVec
      | .horner => highHalf (d * a).toBitVec ^^^ (st.regs st.instr.rs2.high ^^^ dHi) }

end BinaryJoltQed.Constraints.Run
