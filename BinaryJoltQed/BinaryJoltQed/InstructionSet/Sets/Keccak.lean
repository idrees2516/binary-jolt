import BinaryJoltQed.InstructionSet.Defs
import BinaryJoltQed.Ext.Window
import BinaryJoltQed.Ext.Keccak.Defs
import BinaryJoltQed.Hart.Misaligned

/-!
# The Xkeccak instruction set

`keccakSet` is the instruction set of the four Xkeccak instructions. Each one applies
Keccak-f[1600] once to words in RAM and changes no register. `Ext/Keccak/Defs.lean` defines the
instructions, their ports and their effect on memory (`Ext.Keccak.step`).

## How an instruction outside Sail is modelled

Sail has no model of these custom instructions. The set therefore carries its own execute clause,
`Keccak.sailExecute`, in the field `InstructionSet.sail`. The clause reads `x10`, `x11` and
`x12`. It reads the port words byte by byte from Sail memory and applies `Ext.Keccak.step`. Then
it writes the output bytes back. `InstructionSet.RetiresBy` wraps the clause in Sail's own
prelude and finish. So the laws in `InstructionSet/Sets/KeccakLaws.lean` relate the machine step to
this clause. They do not relate it to any hardware beyond what the clause states.

## The window

Every word of every port must lie in the RAM window (`Ext.PortsInWindow`). For `KECCAKF` this is
the 25 lanes of the state at `x10`. The machine step fails outside the window. The access condition
`Ext.AccessesInWindow` states the same through Sail's register reads. `Ext/Window.lean` defines
both, shared with the Xbigint set.

## Main definitions

* `Keccak.exec`: one machine step of an Xkeccak instruction.
* `Keccak.sailExecute`: the execute clause in Sail's monad.
* `Keccak.lower`: the `ADVICE` row of an Xkeccak instruction.
* `keccakSet`: the Xkeccak instruction set.
-/

open Sail Sail.ConcurrencyInterfaceV1 LeanRV64D LeanRV64D.Functions
open BinaryJoltQed.Rv64i
open BinaryJoltQed.Bytecode (Configuration BytecodeRow)
open BinaryJoltQed.Ext (PortsInWindow ramView ramWords portRegisters)

noncomputable section

namespace BinaryJoltQed.Full

namespace Keccak

variable {K : ℕ}

/-! ## The machine step -/

/-- One machine step of an Xkeccak instruction. If every port lies in the window, the step
applies `Ext.Keccak.step` to the RAM words. It keeps every register and advances the PC by 4.
Otherwise there is no step.
The registers are read with `State.read`. Only `x10`, `x11` and `x12` matter.
`crates/binary-jolt-tracer/src/source_trace/memory_call.rs::SourceProgram::execute_port_call_mode`,
`InstructionTable::execute_port_call_mode` -/
def exec (w : Window K) (c : Ext.Keccak.Call) (σ : State K) : Option (State K) :=
  if PortsInWindow w σ.read c.ports then
    (Ext.Keccak.step c σ.read (ramView w σ.ram)).map fun mem =>
      { σ with pc := σ.pc + 4, ram := ramWords w mem }
  else none

/-! ## The execute clause in Sail -/

/-- Sail's memory: a map from byte addresses to bytes. -/
abbrev SailMemory := Std.ExtHashMap ℕ (BitVec 8)

/-- The 64-bit little-endian word at `address` in Sail memory. A missing byte reads as zero.
The clause reads a word only after it checks that all its bytes are present. -/
def sailWord (mem : SailMemory) (address : Word) : Word :=
  WholeRun.PlatformMemory.leBytes (width := 8) fun i => (mem.get? (address.toNat + i.val)).getD 0

/-- Sail memory holds every byte of every port of `c`, with base addresses taken from `regs`.
The tracer also asks a written port for a readable old value.
`memory_call.rs::InstructionTable::check_port_word` -/
def PortBytesPresent (c : Ext.Keccak.Call) (regs : Reg → Word) (mem : SailMemory) : Prop :=
  ∀ p ∈ c.ports, ∀ j < 8 * p.words, (mem.get? ((regs p.base).toNat + j)).isSome

instance (c : Ext.Keccak.Call) (regs : Reg → Word) (mem : SailMemory) :
    Decidable (PortBytesPresent c regs mem) :=
  inferInstanceAs (Decidable (∀ p ∈ c.ports, _))

/-- The byte addresses that instruction `c` writes: every byte of every port that it writes. -/
def writtenAddresses (c : Ext.Keccak.Call) (regs : Reg → Word) : List ℕ :=
  (c.ports.filter (·.direction.writes)).flatMap fun p =>
    (List.range (8 * p.words)).map fun j => (regs p.base).toNat + j

/-- The byte at `address` of a word memory. It is byte `address % 8` of the word that starts at the
multiple of 8 below `address`. -/
def outputByte (out : Ext.Mem) (address : ℕ) : BitVec 8 :=
  ((out (BitVec.ofNat 64 (address / 8 * 8))) >>> (8 * (address % 8))).setWidth 8

/-- Sail memory after writing `byte a` at each address `a` of `addresses`, in order. -/
def writeBytes (mem : SailMemory) (addresses : List ℕ) (byte : ℕ → BitVec 8) : SailMemory :=
  addresses.foldl (fun m a => m.insert a (byte a)) mem

/-- The Sail memory after instruction `c`, or `none` if a port byte is missing or a port is not
`Ext.Port.Addressable`. It reads the port words, applies `Ext.Keccak.step`, and writes back the
bytes of the written ports. Bytes outside them keep their values. -/
def sailMemoryStep (c : Ext.Keccak.Call) (regs : Reg → Word) (mem : SailMemory) :
    Option SailMemory :=
  if PortBytesPresent c regs mem then
    (Ext.Keccak.step c regs (sailWord mem)).map fun out =>
      writeBytes mem (writtenAddresses c regs) (outputByte out)
  else none

/-- The execute clause of an Xkeccak instruction in Sail's monad. It reads `x10`, `x11` and `x12`.
If every port byte is present and every port is addressable, it updates memory as
`sailMemoryStep` says and retires. Otherwise it reports an illegal instruction and changes
nothing. No register changes. Sail's prelude and finish come from `InstructionSet.RetiresBy`.
`crates/binary-jolt-tracer/src/source_trace/memory_call.rs::SourceProgram::execute_port_call_mode`,
`InstructionTable::execute_port_call_mode` -/
def sailExecute (c : Ext.Keccak.Call) : SailM ExecutionResult := do
  let x10 ← rX_bits (.Regidx 10)
  let x11 ← rX_bits (.Regidx 11)
  let x12 ← rX_bits (.Regidx 12)
  let state ← (EStateM.get : SailM SailState)
  match sailMemoryStep c (portRegisters x10 x11 x12) state.mem with
  | some mem => do
    (EStateM.set { state with mem := mem } : SailM Unit)
    pure (.Retire_Success ())
  | none => pure (.Illegal_Instruction ())

/-! ## Lowering -/

/-- The advice code of an instruction: 512 plus its index. 512 is 256 times the Keccak block 2.
The row stores it as its immediate.
`crates/binary-jolt-isa/src/ports.rs::PortCall::advice_code` -/
def adviceCode : Ext.Keccak.Call → Word
  | .keccakF => 512
  | .keccakFXor => 513
  | .sha3_256_64 => 514
  | .keccak256_64 => 515

/-- The opcode byte of an instruction in the program digest: 96 plus its index.
`crates/binary-jolt-arith/src/keccak.rs::KeccakCallExt::call_opcode` -/
def callOpcode : Ext.Keccak.Call → UInt8
  | .keccakF => 96
  | .keccakFXor => 97
  | .sha3_256_64 => 98
  | .keccak256_64 => 99

/-- The bytecode row of an Xkeccak instruction at `pc`: the `ADVICE` row of a memory call
(`Ext.adviceRow`), whose immediate is the advice code. The advice code determines the call
(`PortCall::from_advice_code`).
`crates/binary-jolt-arith/src/bytecode/ports.rs::MemoryCall::lower_port_call` -/
def row (pc : Word) (c : Ext.Keccak.Call) : BytecodeRow := Ext.adviceRow pc (adviceCode c)

/-- The row of an Xkeccak instruction, or `none` when the configuration lacks Xkeccak.
`crates/binary-jolt-arith/src/bytecode/lower.rs::Bytecode::source_row` -/
def lower (cfg : Configuration) (pc : Word) (c : Ext.Keccak.Call) : Option BytecodeRow :=
  if cfg.xkeccak then some (row pc c) else none

end Keccak

/-- The Xkeccak instruction set: `KECCAKF`, `KECCAKF_XOR`, `SHA3_256_64` and `KECCAK256_64`.

Read each field as follows:
* a word encodes an instruction when `Ext.Keccak.decode` returns it;
* an instruction is enabled when the configuration has Xkeccak;
* every operand is admitted, and every instruction is ordinary;
* the accesses lie in the window when every port does (`Ext.AccessesInWindow`);
* one step is `Keccak.exec`, and the row is `Keccak.lower`;
* the digest opcode is `Keccak.callOpcode`, whatever the lowered variant;
* Sail does not decode these words, so `sail` is the clause `Keccak.sailExecute`.

`crates/binary-jolt-isa/src/keccak.rs::KeccakCall::from_word`;
`crates/binary-jolt-arith/src/bytecode/call.rs::MemoryFamily::enabled` -/
def keccakSet : InstructionSet where
  Instr := Ext.Keccak.Call
  Decodes bits c := Ext.Keccak.decode bits = some c
  Enabled cfg _ := cfg.xkeccak = true
  OperandsOk _ := True
  role _ := .ordinary
  AccessesInWindow w s c := Ext.AccessesInWindow w s c.ports
  exec w c σ := Keccak.exec w c σ
  lower cfg _ pc c := Keccak.lower cfg pc c
  digestOpcode c _ := Keccak.callOpcode c
  sail c := some (Keccak.sailExecute c)

end BinaryJoltQed.Full
