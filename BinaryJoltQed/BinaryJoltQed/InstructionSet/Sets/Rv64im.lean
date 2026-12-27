import BinaryJoltQed.InstructionSet.Defs
import BinaryJoltQed.Machine.Run.Defs
import BinaryJoltQed.Spec.Defs.Program

/-!
# The base instruction set RV64IM

`rv64im` is the instruction set that every configuration contains: RV64I, the M instructions,
`EBREAK` and the private halt `jolt.success`. It wraps the closed type `Rv64i.Instr`, which
today's machine, runs and relation use. Each field is the existing definition for that type, so
nothing about the base instructions changes when the program layer reads them through the
interface.

The configuration enters in two places only. `Enabled` asks for the M flag on an M
instruction, as `Rv64i.Configured.lower` does. Zicclsm is not a property of an instruction: it
is the flag `Window.zicclsm` that decides whether `exec` and `AccessesInWindow` accept a
misaligned access. The laws tie that flag to the configuration (`Lawful.sound`).

## Main definitions

* `Rv64im.role`: `ECALL`, the two halts, and every other instruction.
* `rv64im`: the base instruction set.

`InstructionSet/Sets/Rv64imLaws.lean` proves `rv64im_lawful`, and
`InstructionSet/Sets/Embedding.lean` shows that its step and representation are today's.
-/

open Sail Sail.ConcurrencyInterfaceV1 LeanRV64D LeanRV64D.Functions
open BinaryJoltQed.Rv64i
open BinaryJoltQed.Bytecode (Configuration)

noncomputable section

namespace BinaryJoltQed.Full

namespace Rv64im

/-- How a run treats a base instruction. `ECALL` is never retired. `EBREAK` and `jolt.success`
are the two halts, which end a run. Every other base instruction retires as an ordinary step.
In Lean this is `Instr.isHalt` and the test for `ECALL`, as a `Role`.
`crates/binary-jolt-arith/src/bytecode/lower.rs::Bytecode::source_row` lowers the halts to rows of
their own variants. -/
def role : Instr → Role
  | .ecall => .ecall
  | .ebreak | .success => .halt
  | _ => .ordinary

/-- An instruction is ordinary exactly when it is neither `ECALL` nor a halt. This is the
condition that today's runs state for every fetched step (`AdmissibleSailRun.fetches`). -/
theorem role_eq_ordinary_iff (i : Instr) :
    role i = .ordinary ↔ i ≠ .ecall ∧ i.isHalt = false := by
  cases i <;> simp [role, Instr.isHalt]

/-- An instruction has the halt role exactly when `Instr.isHalt` holds for it. -/
theorem role_eq_halt_iff (i : Instr) : role i = .halt ↔ i.isHalt = true := by
  cases i <;> simp [role, Instr.isHalt]

end Rv64im

/-- The base instruction set: RV64I with M, `EBREAK` and `jolt.success`.

Read each field as the existing definition for the closed type `Rv64i.Instr`:
* a word encodes an instruction as `Rv64i.SourceDecodes` says: Jolt's decoder, or the fixed
  word of `jolt.success`;
* an instruction is enabled unless it is an M instruction and the configuration lacks M;
* operands are admitted when branch and `JAL` offsets are even (`Run.evenOffset`);
* the data access lies in the window by `Machine.Run.AccessInWindow`;
* one step is `Rv64i.exec`, the row is `Rv64i.Configured.lower`, and the digest opcode is
  `Spec.ConfiguredProgram.digestOpcode`;
* Sail decodes every base instruction itself, so `sail` is `none`. The halt `jolt.success` has
  no Sail decoding, but a run never retires a halt, so its value is never read.

`crates/binary-jolt-arith/src/bytecode/lower.rs::Bytecode::source_row`,
`crates/binary-jolt-arith/src/bytecode/rv64m.rs::Mode::opcode` -/
def rv64im : InstructionSet where
  Instr := Instr
  Decodes := SourceDecodes
  Enabled cfg i := i.inM = true → cfg.m = true
  OperandsOk i := Run.evenOffset i = true
  role := Rv64im.role
  AccessesInWindow w s i := Machine.Run.AccessInWindow w s i
  exec w i σ := Rv64i.exec w i σ
  lower := Rv64i.Configured.lower
  digestOpcode := Spec.ConfiguredProgram.digestOpcode
  sail _ := none

end BinaryJoltQed.Full
