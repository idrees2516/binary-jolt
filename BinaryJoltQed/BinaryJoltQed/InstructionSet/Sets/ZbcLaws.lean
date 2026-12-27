import BinaryJoltQed.InstructionSet.Sets.Zbc
import BinaryJoltQed.InstructionSet.Laws
import BinaryJoltQed.Hart.Zbc.Step

/-!
# The laws of the Zbc instruction set

`zbcSet_lawful` proves the five laws of `InstructionSet.Lawful` for `zbcSet`.

* A word encodes at most one Zbc instruction, since `Zbc.decode` is a function.
* Lowering accepts exactly the configurations with Zbc and never sets `Exit`.
* Sail retires a fetched Zbc word from every agreeing state, and its next state agrees with
  `Zbc.step`. Both directions come from `Hart/Zbc/Step.lean` (`Zbc.retires`,
  `Zbc.stateAgrees_step`).

`Zbc.retires` and `Zbc.stateAgrees_step` assume no PC alignment. They need agreement, a fetched
word (`FetchesWord`) and its decoding. `FetchesWord` holds at any PC where Sail fetches a full
word. The laws carry more premises than these two theorems use. In particular,
`Lawful.complete` requires both PCs to be word-aligned, and the proof ignores that premise.
-/

open Sail Sail.ConcurrencyInterfaceV1 LeanRV64D LeanRV64D.Functions
open BinaryJoltQed.Rv64i (State Window Word)
open BinaryJoltQed.Bytecode (Configuration BytecodeRow)

noncomputable section

namespace BinaryJoltQed.Full

namespace Zbc

/-- The row of a Zbc instruction never sets `Exit`: only the halts of the base set end a run.
`crates/binary-jolt-arith/src/bytecode/lower.rs::Bytecode::family_row` -/
theorem Instr.row_exit (pc : Word) (i : Instr) : (i.row pc).exit = false :=
  rfl

end Zbc

/-- The Zbc instruction set satisfies the laws of an instruction set. Decoding is unique.
Lowering accepts exactly the configurations with Zbc and sets no `Exit`. One machine step of a
Zbc instruction is one retiring Sail step, and the two next states agree.
`crates/binary-jolt-arith/src/bytecode/lower.rs::Bytecode::family_row` -/
theorem zbcSet_lawful : zbcSet.Lawful where
  unique {bits i j} first second := by
    change Zbc.decode bits = some i at first
    change Zbc.decode bits = some j at second
    exact Option.some.inj (first.symm.trans second)
  lower_isSome cfg _ pc i := by
    change (if cfg.zbc then some (i.row pc) else none).isSome ↔ cfg.zbc = true
    cases cfg.zbc <;> simp
  lower_exit {cfg _ pc i row} lowered := by
    change (if cfg.zbc then some (i.row pc) else none) = some row at lowered
    split at lowered
    · obtain rfl := Option.some.inj lowered
      exact Zbc.Instr.row_exit pc i
    · cases lowered
  sound {_ _ w σ s s' bits i} agrees fetches decodes _ _ _ _ retired := by
    change Spec.Retires s s' at retired
    exact ⟨Zbc.step i σ, rfl, Zbc.stateAgrees_step agrees fetches decodes retired⟩
  complete {_ _ w σ τ s bits i} agrees fetches decodes _ _ _ _ _ _ := by
    obtain ⟨t, retired⟩ := Zbc.retires agrees fetches decodes
    exact ⟨trivial, t, retired⟩

end BinaryJoltQed.Full
