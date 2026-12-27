import BinaryJoltQed.InstructionSet.Defs
import BinaryJoltQed.Ext.Gf128.Defs

/-!
# The Xgf128 instruction set

`gf128Set` is the instruction set of the custom extension Xgf128. Its three instructions multiply,
multiply-accumulate and Horner-step elements of `F_{2^128}`. Each element lies in a register pair.
The semantics are those of `Ext/Gf128/Defs.lean`: `Ext.Gf128.decode` and `Ext.Gf128.step`.

Sail has no model of Xgf128. The set therefore supplies its own execute clause through the `sail`
field of `InstructionSet`, as `some (Gf128Set.execute i)`. The clause is written in Sail's monad. It
reads the three pairs with Sail's `rX_bits`, computes the result in the field, and writes the
destination pair with Sail's `wX_bits`. `InstructionSet.RetiresBy` wraps it in Sail's own step
prelude and finish. So the laws compare the machine step with this clause, run on a Sail state.

## Main definitions

* `Gf128Set.row`, `Gf128Set.lower`: the `ADVICE` row of an Xgf128 instruction.
* `Gf128Set.digestOpcode`: the opcode byte of the program digest.
* `Gf128Set.exec`: one machine step.
* `Gf128Set.execute`: the execute clause in Sail's monad.
* `gf128Set`: the instruction set.

`InstructionSet/Sets/Gf128Laws.lean` proves `gf128Set_lawful`.
-/

open Sail Sail.ConcurrencyInterfaceV1 LeanRV64D LeanRV64D.Functions
open BinaryJoltQed.Rv64i (State Window Word)
open BinaryJoltQed.Bytecode (Configuration BytecodeRow)
open BinaryJoltQed.Ext.Gf128 (Instr Op Pair)
open BF128Ghash

noncomputable section

namespace BinaryJoltQed.Full

namespace Gf128Set

variable {K : ℕ}

/-! ## Lowering -/

/-- The flavour of an operation: 0 for multiply, 1 for multiply-accumulate, 2 for Horner.
In Lean it is the `funct3` field, widened to a byte.
`crates/binary-jolt-isa/src/binary_multiply.rs::BinaryMultiply::flavour` -/
def flavour (op : Op) : BitVec 8 :=
  op.funct3.setWidth 8

/-- The code that the `ADVICE` row of an operation stores in its immediate. It is
`256 + 8 * flavour + 7`. Block 1 holds the field operations, and 7 marks the register-pair
operand shape.
`crates/binary-jolt-arith/src/bytecode/mode.rs::Mode::code` -/
def adviceCode (op : Op) : Word :=
  BitVec.ofNat 64 (256 + 8 * op.funct3.toNat + 7)

/-- The opcode byte that the program digest records for an Xgf128 instruction. It is
`83 + flavour`, so 83, 84 or 85.
`crates/binary-jolt-arith/src/bytecode/rv64m.rs::Mode::opcode` -/
def digestOpcode (op : Op) : UInt8 :=
  (83 + op.funct3.toNat).toUInt8

/-- The bytecode row of an Xgf128 instruction at the PC `pc`. It is an `ADVICE` row: the prover
supplies the result, and a `GfMultiply` record checks it. The immediate is the class code, and
the mode names the flavour. The three register fields hold the low registers of the pairs.

The destination is never `x0`, so Rust's `NOOP` case for `rd = x0` does not arise. Rust also sets
the flag `pair` on this row. Lean's `BytecodeRow` has no such field: the mode `.gf` marks it.
`crates/binary-jolt-arith/src/bytecode/lower.rs::Bytecode::family_row` -/
def row (pc : Word) (i : Instr) : BytecodeRow where
  exit := false
  mode := some (.gf (flavour i.op))
  tag := none
  variant := some .ADVICE
  pc := pc
  imm := adviceCode i.op
  fallThroughPc := pc + 4
  pcPlusImm := pc
  rs1 := i.rs1.low.setWidth 8
  rs2 := i.rs2.low.setWidth 8
  rd := i.rd.low.setWidth 8

/-- The row of an Xgf128 instruction in a configuration, or `none` without Xgf128. Rust checks
admission first and then the register pairs. Here the decoder has already checked the pairs.
`crates/binary-jolt-arith/src/bytecode/lower.rs::Bytecode::family_row`,
`crates/binary-jolt-arith/src/bytecode/mode.rs::Mode::admit` -/
def lower (cfg : Configuration) (pc : Word) (i : Instr) : Option BytecodeRow :=
  if cfg.xgf128 then some (row pc i) else none

/-! ## Execution -/

/-- One machine step of an Xgf128 instruction. The registers become `Ext.Gf128.step i`, which
writes the result to the pair `rd`, and the PC advances by 4. RAM does not change.
The step reads only the six pair registers, none of them `x0`. So it reads the stored values
`σ.regs` and changes no other register.
`crates/binary-jolt-tracer/src/source_trace/segment/replay/exec.rs::execute_binary_mini` -/
def exec (i : Instr) (σ : State K) : State K :=
  { σ with pc := σ.pc + 4, regs := Ext.Gf128.step i σ.regs }

/-- Sail reads a register pair as a field element. It reads the low and then the high register
with `rX_bits`. Bit `j` of the 128-bit value is the coefficient of `X^j`, as in
`Ext.Gf128.readPair`. -/
def sailReadPair (p : Pair) : SailM ConcreteBF128Ghash := do
  let low ← rX_bits (.Regidx p.low)
  let high ← rX_bits (.Regidx p.high)
  pure (ofBitVec (Ext.Gf128.pair low high))

/-- Sail writes a field element to a register pair. It writes the high and then the low register
with `wX_bits`, in the order of Rust's tracer. The two registers differ, so the order does not
change the result.
`crates/binary-jolt-tracer/src/source_trace/segment/replay/exec.rs::execute_binary_mini` -/
def sailWritePair (p : Pair) (v : ConcreteBF128Ghash) : SailM Unit := do
  wX_bits (.Regidx p.high) (Ext.Gf128.highHalf v.toBitVec)
  wX_bits (.Regidx p.low) (Ext.Gf128.lowHalf v.toBitVec)

/-- The execute clause of an Xgf128 instruction, in Sail's monad. Sail has no model of Xgf128,
so this clause stands in for one. It reads the pairs `rs1`, `rs2` and `rd`, all before any
write. It computes `Op.eval`, writes the result to `rd`, and retires. It never traps.
`InstructionSet.RetiresBy` runs Sail's step prelude before it and Sail's finish after it.
`crates/binary-jolt-tracer/src/source_trace/segment/replay/exec.rs::execute_binary_mini` -/
def execute (i : Instr) : SailM ExecutionResult := do
  let a ← sailReadPair i.rs1
  let b ← sailReadPair i.rs2
  let d ← sailReadPair i.rd
  sailWritePair i.rd (i.op.eval a b d)
  pure (.Retire_Success ())

end Gf128Set

/-- The Xgf128 instruction set: field multiply, multiply-accumulate and Horner on register pairs.

Read each field as follows.
* A word encodes an instruction when `Ext.Gf128.decode` returns it. The decoder checks the opcode
  custom-0, `funct7 = 0x60`, the operation and three nonzero even registers.
* An instruction is enabled when the configuration has Xgf128.
* Every operand is admitted, and every instruction is ordinary: none is `ECALL` or a halt.
* The instructions do not access memory, so the window condition is `True`.
* One step is `Gf128Set.exec`, the row is `Gf128Set.lower`, and the digest opcode is
  `Gf128Set.digestOpcode`.
* Sail does not decode these words, so `sail` gives the clause `Gf128Set.execute`.

`crates/binary-jolt-arith/src/bytecode/lower.rs::Bytecode::source_row`,
`crates/binary-jolt-isa/src/binary_multiply.rs::BinaryMultiply::from_key` -/
def gf128Set : InstructionSet where
  Instr := Instr
  Decodes bits i := Ext.Gf128.decode bits = some i
  Enabled cfg _ := cfg.xgf128 = true
  OperandsOk _ := True
  role _ := .ordinary
  AccessesInWindow _ _ _ := True
  exec _ i σ := some (Gf128Set.exec i σ)
  lower cfg _ pc i := Gf128Set.lower cfg pc i
  digestOpcode i _ := Gf128Set.digestOpcode i.op
  sail i := some (Gf128Set.execute i)

end BinaryJoltQed.Full
