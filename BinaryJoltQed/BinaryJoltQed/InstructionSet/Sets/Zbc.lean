import BinaryJoltQed.InstructionSet.Defs
import BinaryJoltQed.Bytecode.Row
import BinaryJoltQed.Ext.Zbc

/-!
# The Zbc instruction set

`zbcSet` is the instruction set of the Zbc extension: `CLMUL`, `CLMULH` and `CLMULR`. Each
multiplies two registers without carries and writes 64 bits of the 128-bit product to `rd`.
The word semantics are `Ext/Zbc.lean`. Sail decodes and executes these instructions itself,
and `Hart/Zbc/` relates the two.

The configuration enters only through the Zbc flag. A configuration without it rejects every
Zbc instruction, whatever its destination. An admitted instruction lowers to an `ADVICE` row
that names its flavour, or to a `NOOP` row when its destination is `x0`.

## Main definitions

* `Zbc.Op.flavour`, `Zbc.Op.adviceCode`, `Zbc.Op.digestOpcode`: the three numbers that Rust
  assigns to each operation.
* `Zbc.Instr.row`: the bytecode row of an admitted Zbc instruction.
* `zbcSet`: the Zbc instruction set.

`InstructionSet/Sets/ZbcLaws.lean` proves `zbcSet_lawful`.
-/

open BinaryJoltQed.Rv64i (Reg State Window Word)
open BinaryJoltQed.Bytecode (Configuration BytecodeRow Variant)

noncomputable section

namespace BinaryJoltQed.Full

namespace Zbc

/-- The flavour of an operation: 0 for `CLMUL`, 1 for `CLMULH` and 2 for `CLMULR`. Rust's
`Mode::Cl` carries this number, and the advice code and digest opcode derive from it.
`crates/binary-jolt-isa/src/binary_multiply.rs::BinaryMultiply::flavour` -/
def Op.flavour : Op → BitVec 8
  | .clmul => 0
  | .clmulh => 1
  | .clmulr => 2

/-- The advice code of an operation: 13, 14 or 15. An `ADVICE` row stores it in `Imm`. Codes 0
to 12 belong to the M operations, so the code also tells the families apart.
`crates/binary-jolt-arith/src/bytecode/mode.rs::Mode::code` -/
def Op.adviceCode : Op → Word
  | .clmul => 13
  | .clmulh => 14
  | .clmulr => 15

/-- The program-digest opcode of an operation: 80, 81 or 82. The digest records it even when
the destination is `x0` and the row becomes a `NOOP`.
`crates/binary-jolt-arith/src/bytecode/rv64m.rs::Mode::opcode` -/
def Op.digestOpcode : Op → UInt8
  | .clmul => 80
  | .clmulh => 81
  | .clmulr => 82

/-- The bytecode row of an admitted Zbc instruction at address `pc`.

With a nonzero destination it is an `ADVICE` row. Its `Imm` is the advice code, and its mode
names the flavour. The prover supplies the result, and a carry-less record checks it. With
destination `x0` it is a `NOOP` row with `Imm` zero and no mode, so it owes no record.

Both rows keep the three register fields. The fall-through PC is `pc + 4`. The unread jump
target `PCPlusImm` is `pc`, the codec's canonical value. `Rv64i.sourceRow` builds these fields
and turns `ADVICE` into `NOOP` for destination `x0`, as for an M instruction.
`crates/binary-jolt-arith/src/bytecode/lower.rs::Bytecode::family_row` -/
def Instr.row (pc : Word) (i : Instr) : BytecodeRow :=
  { Rv64i.sourceRow pc (if i.rd = 0 then 0 else i.op.adviceCode) .ADVICE i.rs1 i.rs2 i.rd with
    mode := if i.rd = 0 then none else some (.cl i.op.flavour) }

end Zbc

/-- The Zbc instruction set: `CLMUL`, `CLMULH` and `CLMULR`.

Read each field as follows.
* A word encodes an instruction when `Zbc.decode` returns it. The decoder checks opcode
  `0x33`, `funct7 = 5` and one of three `funct3` values, and accepts every register.
* An instruction is enabled exactly when the configuration has Zbc.
* Every operand is admitted, and every instruction is ordinary: it always retires.
* The instructions read no memory, so the window condition holds trivially.
* One step is `Zbc.exec`. It writes the selected 64 bits of the product to `rd` and advances
  the PC by 4.
* Lowering returns `Zbc.Instr.row` when the configuration has Zbc, and `none` otherwise. The
  lowest address plays no part, since no Zbc row addresses memory.
* The digest opcode is the operation's own, whatever the lowered variant.
* Sail decodes these words itself (`Hart/Zbc/Decode.lean`), so `sail` is `none`. A retiring
  step is then Sail's own `try_step` (`Spec.Retires`).

`crates/binary-jolt-arith/src/bytecode/lower.rs::Bytecode::source_row`,
`crates/binary-jolt-arith/src/bytecode/mode.rs::Mode::admit` -/
def zbcSet : InstructionSet where
  Instr := Zbc.Instr
  Decodes bits i := Zbc.decode bits = some i
  Enabled cfg _ := cfg.zbc = true
  OperandsOk _ := True
  role _ := .ordinary
  AccessesInWindow _ _ _ := True
  exec _ i σ := Zbc.exec i σ
  lower cfg _ pc i := if cfg.zbc then some (i.row pc) else none
  digestOpcode i _ := i.op.digestOpcode
  sail _ := none

-- keep: (d) An admitted `CLMULH x3, x1, x2` lowers to an `ADVICE` row of flavour 1 and code 14.
example : zbcSet.lower { Configuration.rv64i with zbc := true } 0 0x104 ⟨.clmulh, 3, 1, 2⟩ =
    some { exit := false, mode := some (.cl 1), tag := none, variant := some .ADVICE,
           pc := 0x104, imm := 14, fallThroughPc := 0x108, pcPlusImm := 0x104,
           rs1 := 1, rs2 := 2, rd := 3 } :=
  rfl

-- keep: (d) With destination `x0` the row is a `NOOP` with no mode and keeps its sources.
example : zbcSet.lower { Configuration.rv64i with zbc := true } 0 0x108 ⟨.clmulr, 0, 1, 2⟩ =
    some { exit := false, mode := none, tag := none, variant := some .NOOP,
           pc := 0x108, imm := 0, fallThroughPc := 0x10c, pcPlusImm := 0x108,
           rs1 := 1, rs2 := 2, rd := 0 } :=
  rfl

-- keep: (e) A discarded result cannot bypass admission when Zbc is disabled.
example : zbcSet.lower { Configuration.rv64i with m := true } 0 0x108 ⟨.clmul, 0, 1, 2⟩ =
    none :=
  rfl

end BinaryJoltQed.Full
