import BinaryJoltQed.Bytecode.Eval
import BinaryJoltQed.InstructionSet.Sets.Zbc

/-!
# Configured whole runs: the carry-less product records

The Zbc instructions `CLMUL`, `CLMULH` and `CLMULR` multiply `x[rs1]` and `x[rs2]` without carries.
The product $P$ has 128 bits, and the instruction writes 64 of them to `rd`. When `rd` is not
`x0`, the prover adds one carry-less record for the cycle. The record holds the cycle, the
operation and the complementary word $h$. That word holds the product bits that `rd` does not get.
When `rd` is `x0`, the row is a `NOOP` and there is no record.

The record relation checks one product equation per record. The two source words multiply as
polynomials over $\mathbb{F}_2$, in the ring $\mathbb{F}_2[x]$, which is not a field. Each word
has degree at most 63, so their product has degree at most 126. The GHASH field reduces only
terms of degree 128 or more. So its product of the two words has the same coefficients.
The left side is the product of the two source words at the record's cycle.
The right side packs the destination word at the operation's shift and $h$ around it. Since
$P$ has 128 bits and every word sits at a fixed position, the equation fixes the destination word.
The relation also checks that the named row is an `ADVICE` row of the record's class.

This file defines the record, the honest encoder of a step, the row view a record reads, and the
relation. It does not count records against rows: the advice coverage equation does that.

## Main definitions

* `carrylessMode`: the row mode of an operation, from its class number `Full.Zbc.Op.flavour`.
* `carrylessShift`, `carrylessComplement`, `packComplement`: the word positions in the product.
* `CarrylessRecord`: the cycle, class and complementary word of one live Zbc call.
* `CarrylessStep`, `CarrylessRecord.ofStep`, `honestCarrylessRecords`: the honest encoder.
* `CarrylessRow`, `CarrylessRow.ofStep`: what a record reads from its row, and its honest value.
* `CarrylessRecord.ProductHolds`, `CarrylessRecord.Holds`, `CarrylessRecordsHold`: the relation.

## Main statements

None. `Constraints/Run/Proofs/Records/Carryless.lean` proves that honest records satisfy the
relation (`carrylessRecordsHold_honest`) and that the relation fixes the destination word
(`CarrylessRecordsHold.rdOut_eq_step`).
-/

namespace BinaryJoltQed.Constraints.Run

open BinaryJoltQed.Rv64i (State Word)
open BinaryJoltQed.Full.Zbc (Instr Op product)

/-! ## Classes and word positions -/

/-- The mode of the `ADVICE` row of a Zbc operation: Rust's `Mode::Cl` of its class number.
The class number is the flavour `Op.flavour` of the instruction set: 0 for `CLMUL`, 1 for
`CLMULH` and 2 for `CLMULR`. The record's class mask is the single bit at this position.
A Zbc instruction with `rd = x0` lowers to a `NOOP` row instead, which has no mode.
`crates/binary-jolt-arith/src/bytecode/lower.rs::family_row` -/
def carrylessMode (op : Op) : Bytecode.Mode :=
  .cl op.flavour

/-- The bit where the destination word starts in the product. It is 0 for `CLMUL`, 64 for
`CLMULH` and 63 for `CLMULR`. The product claim reads the output word shifted by this amount.
`crates/binary-jolt-verifier/src/bitz/bridge/gf.rs::roles` -/
def carrylessShift : Op → ℕ
  | .clmul => 0
  | .clmulh => 64
  | .clmulr => 63

/-- The complementary word $h$ of a product: the bits the register write leaves out.

* For `CLMUL` it is the high word, bits 64 to 127.
* For `CLMULH` it is the low word, bits 0 to 63.
* For `CLMULR` it is bits 0 to 62, with bit 63 cleared.

Bit 127 of a product of two words is always zero. So these bits and the written word cover
all of $P$. `crates/binary-jolt-arith/src/family/binary.rs::CarrylessRecord::from_product` -/
def carrylessComplement : Op → BitVec 128 → Word
  | .clmul, p => (p >>> 64).setWidth 64
  | .clmulh, p => p.setWidth 64
  | .clmulr, p => p.setWidth 64 &&& (BitVec.allOnes 64 >>> 1)

/-- The complementary word $h$ placed at its position in the 128-bit product.

* For `CLMUL` it is shifted to bits 64 to 127.
* For `CLMULH` it stays at bits 0 to 63.
* For `CLMULR` its top bit is cleared and it stays at bits 0 to 62.

The verifier adds this term to the packed product claim.
`crates/binary-jolt-verifier/src/stages/link/binary/gf.rs::pack_h` -/
def packComplement : Op → Word → BitVec 128
  | .clmul, h => h.setWidth 128 <<< 64
  | .clmulh, h => h.setWidth 128
  | .clmulr, h => (h &&& (BitVec.allOnes 64 >>> 1)).setWidth 128

/-! ## The record and its honest encoder -/

/-- **A carry-less record**: one live Zbc call. It names the cycle of the call, the operation and
the complementary word $h$. The operand and output words stay in the execution trace.

In epoch 1 the class is public: it is the class of the tile that holds the record. The prover
commits the cycle pointer and $h$. Rust stores the class as a one-bit mask.
`crates/binary-jolt-arith/src/family/binary.rs::CarrylessRecord` -/
structure CarrylessRecord where
  /-- The cycle of the Zbc call. -/
  cycle : ℕ
  /-- The operation, which is the record's class. -/
  op : Op
  /-- The complementary word $h$: the product bits the register write leaves out. -/
  complement : Word
  deriving DecidableEq

/-- The record of a call at `cycle` whose operation `op` produced the 128-bit product `p`. It
keeps the complementary word of `p` (`carrylessComplement`).
`crates/binary-jolt-arith/src/family/binary.rs::CarrylessRecord::from_product` -/
def CarrylessRecord.ofProduct (cycle : ℕ) (op : Op) (p : BitVec 128) : CarrylessRecord :=
  ⟨cycle, op, carrylessComplement op p⟩

/-- One executed Zbc instruction: its cycle, the instruction and the machine state before it.
Here `K` is the number of RAM words of the state. -/
structure CarrylessStep (K : ℕ) where
  /-- The cycle of the instruction in the run. -/
  cycle : ℕ
  /-- The executed Zbc instruction. -/
  instr : Instr
  /-- The machine state before the instruction. -/
  state : State K

/-- **The honest encoder.** The record of a Zbc step, or none when `rd = x0`.

The record keeps the complementary word of the product of `x[rs1]` and `x[rs2]`. The tracer
pushes no record when `rd = x0`, since the row is then a `NOOP`.
`crates/binary-jolt-tracer/src/source_trace/segment/replay/exec.rs::execute_binary_mini` -/
def CarrylessRecord.ofStep {K : ℕ} (step : CarrylessStep K) : Option CarrylessRecord :=
  if step.instr.rd = 0 then none
  else some (CarrylessRecord.ofProduct step.cycle step.instr.op
    (product (step.state.read step.instr.rs1) (step.state.read step.instr.rs2)))

/-- The honest records of a list of Zbc steps. Every step whose `rd` is not `x0` adds its
record, in the order of the steps.
`crates/binary-jolt-tracer/src/source_trace/segment/replay/exec.rs::execute_binary_mini` -/
def honestCarrylessRecords {K : ℕ} (steps : List (CarrylessStep K)) : List CarrylessRecord :=
  steps.filterMap CarrylessRecord.ofStep

/-! ## The row a record reads -/

/-- **What a carry-less record reads from its row.** It reads the row's mode and three trace
words: `Rs1Value`, `Rs2Value` and `RdOut`.

The gather also reads `Advice` and `Imm`, which carry the class. Here the mode stands for them.
`crates/binary-jolt-verifier/src/bitz/bridge/gf.rs::ZBC_SOURCES` -/
structure CarrylessRow where
  /-- The mode of the row's bytecode line: `some (.cl c)` for a Zbc `ADVICE` row of class `c`. -/
  mode : Option Bytecode.Mode
  /-- The value of `x[rs1]` before the cycle. -/
  rs1 : Word
  /-- The value of `x[rs2]` before the cycle. -/
  rs2 : Word
  /-- The value of `x[rd]` after the cycle. -/
  rdOut : Word

/-- The honest row of a Zbc step. Its mode is that of the operation unless `rd = x0`. Its
words are the two sources before the step and `x[rd]` after it.
`crates/binary-jolt-arith/src/bytecode/lower.rs::family_row`,
`crates/binary-jolt-tracer/src/source_trace/segment/replay/exec.rs::execute_binary_mini` -/
def CarrylessRow.ofStep {K : ℕ} (step : CarrylessStep K) : CarrylessRow where
  mode := if step.instr.rd = 0 then none else some (carrylessMode step.instr.op)
  rs1 := step.state.read step.instr.rs1
  rs2 := step.state.read step.instr.rs2
  rdOut := (Full.Zbc.step step.instr step.state).read step.instr.rd

/-! ## The relation -/

/-- **The product equation of one record.** Take the carry-less product of the row's two
sources. It equals the output word at the operation's shift, XOR the packed word $h$.

Rust checks `a * b + virtual + high = 0` in $\mathbb{F}_{2^{128}}$. Addition there is XOR. A
product of two words has degree at most 126, so the field product is the carry-less product.
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::terminal`,
`crates/binary-jolt-verifier/src/bitz/bridge/gf.rs::roles`,
`crates/binary-jolt-verifier/src/stages/link/binary/gf.rs::pack_h` -/
def CarrylessRecord.ProductHolds (record : CarrylessRecord) (row : CarrylessRow) : Prop :=
  product row.rs1 row.rs2 =
    (row.rdOut.setWidth 128 <<< carrylessShift record.op) ^^^
      packComplement record.op record.complement

/-- **One record holds on its row.** The row is a Zbc `ADVICE` row of the record's class. The
product equation holds as well.

The class check is the binary membership claim on the gathered row.
`crates/binary-jolt-verifier/src/bitz/bridge/classes.rs::binary_membership`,
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::terminal` -/
def CarrylessRecord.Holds (record : CarrylessRecord) (row : CarrylessRow) : Prop :=
  row.mode = some (carrylessMode record.op) ∧ record.ProductHolds row

/-- **The carry-less record relation.** Every record names a cycle of the trace, and holds on
the row of that cycle.

How to read it: `rows j` is the view of cycle `j` of a trace of length `T`. The premise
`record.cycle < T` is the pointer check of the record reduction. This relation does not say
that each Zbc row has a record. The advice coverage equation counts that.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::prepare`,
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::terminal` -/
def CarrylessRecordsHold {T : ℕ} (rows : Fin T → CarrylessRow)
    (records : List CarrylessRecord) : Prop :=
  ∀ record ∈ records, ∃ inTrace : record.cycle < T, record.Holds (rows ⟨record.cycle, inTrace⟩)

end BinaryJoltQed.Constraints.Run
