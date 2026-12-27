import BinaryJoltQed.InstructionSet.Sets.Rv64im

/-!
# The base instruction set is today's machine

Read through the interface, `rv64im` gives back today's definitions for the closed type
`Rv64i.Instr`. Its machine step is `Rv64i.step`, its code condition is `Rv64i.CodeAt`, its
representation of a machine state by a Sail state is `Rv64i.Represents`, and its admission is
`Rv64i.Program.AdmittedBy`. A retiring Sail step of `rv64im` is a fetch followed by
`Spec.Retires`.

So a theorem stated over any instruction set, applied to `rv64im`, is a theorem about today's
machine. `InstructionSet.step_lift` extends the step equality to a union that contains
`rv64im`.
-/

open Sail Sail.ConcurrencyInterfaceV1 LeanRV64D LeanRV64D.Functions
open BinaryJoltQed.Rv64i
open BinaryJoltQed.Bytecode (Configuration)

noncomputable section

namespace BinaryJoltQed.Full

variable {K : ℕ}

/-- One machine step of a base program through the interface is today's machine step.
In Lean the two sides are equal by definition: `rv64im.exec` is `Rv64i.exec`, and both steps
check the same PC alignment and successor. -/
theorem rv64im_step (prog : Program) (w : Window K) (σ : State K) :
    rv64im.step prog w σ = Rv64i.step prog w σ :=
  rfl

/-- The code condition through the interface is today's `Rv64i.CodeAt`: four image bytes at
the PC form an uncompressed word that `SourceDecodes` reads as the instruction. -/
theorem rv64im_codeAt_iff (image : Bytes) (pc : Word) (i : Instr) :
    rv64im.CodeAt image pc i ↔ Rv64i.CodeAt image pc i :=
  Iff.rfl

/-- A Sail state represents a machine state through the interface exactly when it does so
today. Read `Represents prog image w σ s` as: the Sail state `s` has the PC, registers and
window bytes of `σ`, and the code image of `prog` lies intact in Sail memory. -/
theorem rv64im_represents_iff (prog : Program) (image : Bytes) (w : Window K) (σ : State K)
    (s : SailState) :
    rv64im.Represents prog image w σ s ↔ Rv64i.Represents prog image w σ s :=
  ⟨fun h => represents_iff_stateAgrees.mpr ⟨h.state, h.code, h.intact⟩, fun h =>
    let ⟨state, code, intact⟩ := represents_iff_stateAgrees.mp h
    ⟨state, code, intact⟩⟩

/-- A program is admitted through the interface exactly when today's configured admission
accepts it: it lists an M instruction only if the configuration has M.
`crates/binary-jolt-arith/src/bytecode/lower.rs::Bytecode::family_row` -/
theorem rv64im_admits_iff (cfg : Configuration) (prog : Program) :
    InstructionSet.Program.Admits (I := rv64im) cfg prog ↔ prog.AdmittedBy cfg :=
  Iff.rfl

/-- Sail retires a base instruction through the interface exactly when it fetches some word
and takes a retiring step (`Spec.Retires`). The base set leaves every word to Sail's own step,
so the decoded and undecoded paths of `InstructionSet.Retires` agree. -/
theorem rv64im_retires_iff (s s' : SailState) :
    rv64im.Retires s s' ↔ (∃ pc bits, FetchesWord s pc bits) ∧ Spec.Retires s s' := by
  constructor
  · rintro ⟨pc, bits, fetches, ⟨_, _, retired⟩ | ⟨_, retired⟩⟩ <;>
      exact ⟨⟨pc, bits, fetches⟩, retired⟩
  · rintro ⟨⟨pc, bits, fetches⟩, retired⟩
    by_cases decoded : ∃ i, SourceDecodes bits i
    · obtain ⟨i, decodes⟩ := decoded
      exact ⟨pc, bits, fetches, Or.inl ⟨i, decodes, retired⟩⟩
    · exact ⟨pc, bits, fetches, Or.inr ⟨fun i decodes => decoded ⟨i, decodes⟩, retired⟩⟩

end BinaryJoltQed.Full
