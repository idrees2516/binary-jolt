import BinaryJoltQed.InstructionSet.Defs
import BinaryJoltQed.Ext.Bigint.Index
import BinaryJoltQed.Ext.Window

/-!
# The Xbigint instruction set

`bigintSet` is the instruction set of the ten Xbigint instructions (`Ext.Bigint.Call`). Each one
multiplies or inverts 256-bit integers modulo one of five fixed moduli. The operands and the
result are in RAM, at the addresses in `x10`, `x11` and `x12` (`Ext.Bigint.Call.ports`).

## A set outside Sail

The Sail model of RISC-V has no Xbigint, so this set carries its own execute clause,
`Bigint.execute`. Its reads and writes go through Sail's physical RAM primitives `read_ram` and
`write_ram`. It skips the permission and MMIO checks that Sail runs on an ordinary load or store.
The laws of `InstructionSet.Lawful` then say that the machine step `Bigint.exec` and this clause
agree. They say nothing about whether the clause matches some later official Sail model.

## When there is no step

An instruction has no step in two cases. A port may not be a run of aligned words. Or `INVMOD`
gets an operand with no inverse modulo the modulus. Then the machine step is `none`, and the
clause reports an illegal instruction instead of retiring. Rust's tracer refuses both cases:
`SourceTraceError::NonInvertibleBigint` for the operand without inverse.

## Main definitions

* `Bigint.exec`: one machine step.
* `Bigint.execute`: the execute clause in Sail's monad.
* `Bigint.row`, `Bigint.lower`: the bytecode row.
* `bigintSet`: the instruction set.

`Ext/Window.lean` defines the RAM view, the window condition and the access condition, shared with
the Xkeccak set. `InstructionSet/Sets/BigintLaws.lean` proves `bigintSet_lawful`.
-/

open Sail Sail.ConcurrencyInterfaceV1 LeanRV64D LeanRV64D.Functions
open BinaryJoltQed.Rv64i
open BinaryJoltQed.Bytecode (Configuration BytecodeRow)
open BinaryJoltQed.Ext (Port wordAddress PortsInWindow ramView ramWords portRegisters)
open BinaryJoltQed.Ext.Bigint (Call)

noncomputable section

namespace BinaryJoltQed.Full

namespace Bigint

variable {K : ℕ}

/-! ### The machine step -/

/-- One Xbigint step of the machine. It reads the operands from the window and writes the
result words back. Registers do not change, and the PC moves on by 4.

The step is `none` if a port leaves the window. It is also `none` where `Ext.Bigint.step` is:
an `INVMOD` operand with no inverse. Rust's tracer stops there with
`SourceTraceError::NonInvertibleBigint`.
`crates/binary-jolt-tracer/src/source_trace/bigint.rs::port_result` -/
def exec (w : Window K) (c : Call) (σ : State K) : Option (State K) :=
  if PortsInWindow w σ.read c.ports then
    (Ext.Bigint.step c σ.read (ramView w σ.ram)).map fun mem =>
      { σ with pc := σ.pc + 4, ram := ramWords w mem }
  else none

/-! ### The execute clause -/

/-- Sail reads the 64-bit word of physical RAM at `address`, least significant byte first. -/
def readWord (address : Word) : SailM Word := do
  let (value, _) ← read_ram .Read_plain (.Physaddr address) 8 false
  pure value

/-- Sail reads the 256-bit integer whose four words start at `base`, least significant word
first. -/
def readInteger (base : Word) : SailM ℕ := do
  let w0 ← readWord (wordAddress base 0)
  let w1 ← readWord (wordAddress base 1)
  let w2 ← readWord (wordAddress base 2)
  let w3 ← readWord (wordAddress base 3)
  pure (Ext.Bigint.toNat #v[w0, w1, w2, w3])

/-- Sail writes the four words of `n` from `base` upwards, least significant word first. -/
def writeInteger (base : Word) (n : ℕ) : SailM Unit := do
  let v := Ext.Bigint.ofNat n
  let _ ← write_ram .Write_plain (.Physaddr (wordAddress base 0)) 8 v[0] default_meta
  let _ ← write_ram .Write_plain (.Physaddr (wordAddress base 1)) 8 v[1] default_meta
  let _ ← write_ram .Write_plain (.Physaddr (wordAddress base 2)) 8 v[2] default_meta
  let _ ← write_ram .Write_plain (.Physaddr (wordAddress base 3)) 8 v[3] default_meta
  pure ()

/-- The Xbigint execute clause. Sail has no Xbigint, so this clause is part of the model.

It reads `x10`, `x11` and `x12`. If a port is not a run of aligned words, it reports an illegal
instruction. Otherwise it reads every operand before it writes. `MULMOD` writes the product modulo
the modulus to `x12`. `INVMOD` writes the inverse to `x11`, or reports an illegal instruction if
the operand has none.

The clause reads and writes physical RAM directly. It skips the permission and MMIO checks of an
ordinary Sail load or store.
`crates/binary-jolt-tracer/src/source_trace/bigint.rs::port_result` -/
def execute (c : Call) : SailM ExecutionResult := do
  let x10 ← rX_bits (.Regidx 10)
  let x11 ← rX_bits (.Regidx 11)
  let x12 ← rX_bits (.Regidx 12)
  let regs := portRegisters x10 x11 x12
  if ∀ p ∈ c.ports, p.Addressable regs then
    let result ← match c with
      | .mulmod m => do
        let a ← readInteger x10
        let b ← readInteger x11
        pure (some (Ext.Bigint.mulmod m.value a b))
      | .invmod m => do
        let b ← readInteger x10
        pure (Ext.Bigint.invmod m.value b)
    match result with
    | some n => do
      writeInteger (regs c.outputBase) n
      pure (.Retire_Success ())
    | none => pure (.Illegal_Instruction ())
  else pure (.Illegal_Instruction ())

/-! ### The bytecode row -/

/-- The advice code of an instruction: block 3 of the port calls, then the instruction's index.
`crates/binary-jolt-isa/src/ports.rs::PortCall::advice_code` -/
def adviceCode (c : Call) : ℕ := 256 * 3 + c.index

/-- The bytecode row of an Xbigint instruction at `pc`: the `ADVICE` row of a memory call
(`Ext.adviceRow`), whose immediate is the advice code.
`crates/binary-jolt-arith/src/bytecode/ports.rs::MemoryCall::lower_port_call` -/
def row (pc : Word) (c : Call) : BytecodeRow := Ext.adviceRow pc (BitVec.ofNat 64 (adviceCode c))

/-- The row of an instruction, or `none` if the configuration lacks Xbigint. The lowest address
does not enter.
`crates/binary-jolt-arith/src/bytecode/lower.rs::Bytecode::source_row` -/
def lower (cfg : Configuration) (_lowestAddress pc : Word) (c : Call) : Option BytecodeRow :=
  if cfg.xbigint then some (row pc c) else none

/-- The opcode byte of the program digest: 112 plus the instruction's index. It does not depend
on the lowered variant.
`crates/binary-jolt-arith/src/bytecode/call.rs::MemoryCall::opcode` -/
def digestOpcode (c : Call) (_variant : Bytecode.Variant) : UInt8 := (112 + c.index).toUInt8

end Bigint

/-- The Xbigint instruction set.

Read each field as follows:
* a word encodes an instruction when `Ext.Bigint.decode` returns it;
* an instruction is enabled when the configuration has Xbigint;
* every operand is admitted, since the register fields of the word are zero;
* every instruction is ordinary, so a run retires it;
* the accesses lie in the window when every port does (`Ext.AccessesInWindow`);
* one step is `Bigint.exec`, the row is `Bigint.lower`, and the digest opcode is
  `Bigint.digestOpcode`;
* Sail has no Xbigint, so `sail` is the clause `Bigint.execute`.

`crates/binary-jolt-arith/src/bytecode/lower.rs::Bytecode::source_row` -/
def bigintSet : InstructionSet where
  Instr := Call
  Decodes bits c := Ext.Bigint.decode bits = some c
  Enabled cfg _ := cfg.xbigint = true
  OperandsOk _ := True
  role _ := .ordinary
  AccessesInWindow w s c := Ext.AccessesInWindow w s c.ports
  exec w c σ := Bigint.exec w c σ
  lower := Bigint.lower
  digestOpcode := Bigint.digestOpcode
  sail c := some (Bigint.execute c)

end BinaryJoltQed.Full
