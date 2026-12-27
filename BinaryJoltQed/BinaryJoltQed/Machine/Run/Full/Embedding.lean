import BinaryJoltQed.Machine.Run.Full.Rv64imRun

/-!
# A set that renames `rv64im` has today's runs

`MatchesBaseSet I` says that the instruction set `I` is `rv64im` up to renaming its
instructions. Each field compares one field of `I` with that of `rv64im` through the renaming.
`rv64imMatchesBaseSet` gives the identity renaming of `rv64im` itself.

A renaming changes no run: `MatchesBaseSet.admissibleRun_iff` shows that `AdmissibleRun I` of a
renamed program is `AdmissibleRun rv64im` of the program. Together with
`rv64im_admissibleRun_iff_admissibleSailRun`, an admissible run of `I` is today's
`Machine.Run.AdmissibleSailRun` (`MatchesBaseSet.admissibleRun_iff_admissibleSailRun`).

## Main definitions

* `MatchesBaseSet`: the hypotheses under which an instruction set renames `rv64im`.
* `rv64imMatchesBaseSet`: `rv64im` renames itself.
* `MatchesBaseSet.program`: a base program, as a program of the set.
* `MatchesBaseSet.haltSelector`: the base halts, as instructions of the set.

## Main statements

* `MatchesBaseSet.represents_iff`: the representation of a state is that of `rv64im`.
* `MatchesBaseSet.retires_iff`: a retiring step of the set is one of `rv64im`.
* `MatchesBaseSet.admissibleRun_iff`: a run of the set is a run of `rv64im`.
* `MatchesBaseSet.admissibleRun_iff_admissibleSailRun`: a run of the set is today's run.
-/

open Sail Sail.ConcurrencyInterfaceV1 LeanRV64D LeanRV64D.Functions

noncomputable section

namespace BinaryJoltQed.Full

open BinaryJoltQed.Rv64i
open BinaryJoltQed.Machine.Run (AdmissibleSailRun)
open BinaryJoltQed.Protocol.Tables (PublicRows)

/-- The instruction set `I` is the base set `rv64im`, up to renaming its instructions.

* `toBase` renames the instructions of `I` as those of `rv64im`, one to one.
* `decodes_iff`: a word encodes an instruction as in `rv64im`. This keeps the code image.
* `role_eq`: each instruction has the role of its base name. This keeps the fetch condition
  and the halts.
* `accesses_iff`: the window condition is that of `rv64im`.
* `sail_eq`: Sail executes every instruction itself, as in `rv64im`. This keeps retirement.

`rv64imMatchesBaseSet` is the identity renaming.
`crates/binary-jolt-arith/src/bytecode/lower.rs::Bytecode::source_row` -/
structure MatchesBaseSet (I : InstructionSet) where
  /-- The instructions of the set, renamed as base instructions. -/
  toBase : I.Instr ≃ rv64im.Instr
  /-- A word encodes an instruction as in `rv64im`. -/
  decodes_iff : ∀ bits i, I.Decodes bits i ↔ rv64im.Decodes bits (toBase i)
  /-- Each instruction has the role of its base name. -/
  role_eq : ∀ i, I.role i = rv64im.role (toBase i)
  /-- The window condition is that of `rv64im`. -/
  accesses_iff : ∀ {K : ℕ} (w : Window K) (s : SailState) (i : I.Instr),
    I.AccessesInWindow w s i ↔ rv64im.AccessesInWindow w s (toBase i)
  /-- Sail executes every instruction itself, as in `rv64im`. -/
  sail_eq : ∀ i, I.sail i = rv64im.sail (toBase i)

/-- The base set renames itself by the identity. -/
def rv64imMatchesBaseSet : MatchesBaseSet rv64im where
  toBase := Equiv.refl _
  decodes_iff _ _ := Iff.rfl
  role_eq _ := rfl
  accesses_iff _ _ _ := Iff.rfl
  sail_eq _ := rfl

namespace MatchesBaseSet

variable {I : InstructionSet} (base : MatchesBaseSet I)

/-- A base program, read as a program of the set: each listed instruction is renamed. -/
def program (prog : rv64im.Program) : I.Program := fun pc => (prog pc).map base.toBase.symm

/-- The base halts, as instructions of the set: `EBREAK` on a panic, `jolt.success`
otherwise, renamed. Each has the halt role because its base name does. -/
def haltSelector : HaltSelector I where
  instr panic := base.toBase.symm (Rv64im.haltSelector.instr panic)
  isHalt panic := by
    rw [base.role_eq, Equiv.apply_symm_apply]
    exact Rv64im.haltSelector.isHalt panic

/-- The renamed program lists an instruction exactly where the base program lists its base
name. -/
theorem program_eq_some {prog : rv64im.Program} {pc : Word} {i : I.Instr} :
    base.program prog pc = some i ↔ prog pc = some (base.toBase i) := by
  unfold program
  cases prog pc with
  | none => simp
  | some j =>
    show some (base.toBase.symm j) = some i ↔ some j = some (base.toBase i)
    rw [Option.some.injEq, Option.some.injEq, Equiv.symm_apply_eq]

/-- A Sail state represents a machine state through the set exactly when it does so through
`rv64im`. Read `Represents prog image w σ s` as follows. The Sail state `s` has the PC,
registers and window bytes of `σ`. It also still holds the code image of `prog`. -/
theorem represents_iff {K : ℕ} (prog : rv64im.Program) (image : Bytes) (w : Window K)
    (σ : State K) (s : SailState) :
    InstructionSet.Represents (base.program prog) image w σ s ↔
      InstructionSet.Represents prog image w σ s := by
  have code (pc : Word) (i : I.Instr) : InstructionSet.CodeAt image pc i ↔
      InstructionSet.CodeAt (I := rv64im) image pc (base.toBase i) := by
    simp only [InstructionSet.CodeAt, base.decodes_iff]
  constructor
  · intro represented
    refine ⟨represented.state, fun pc j listed => ?_, fun pc j listed => ?_⟩
    · have held := represented.code pc (base.toBase.symm j)
        (base.program_eq_some.mpr (by simpa using listed))
      simpa using (code pc _).mp held
    · exact represented.intact pc (base.toBase.symm j)
        (base.program_eq_some.mpr (by simpa using listed))
  · intro represented
    exact ⟨represented.state,
      fun pc i listed => (code pc i).mpr (represented.code pc _ (base.program_eq_some.mp listed)),
      fun pc i listed => represented.intact pc _ (base.program_eq_some.mp listed)⟩

include base in
/-- A step of the set retires its instruction exactly when a step of `rv64im` does. Both
fetch the same word, decode it to corresponding instructions and let Sail execute it. -/
theorem retires_iff (s t : SailState) :
    InstructionSet.Retires I s t ↔ InstructionSet.Retires rv64im s t := by
  unfold InstructionSet.Retires
  constructor
  · rintro ⟨pc, bits, fetched, ⟨i, decodes, path⟩ | ⟨undecoded, path⟩⟩
    · refine ⟨pc, bits, fetched, .inl ⟨base.toBase i, (base.decodes_iff bits i).mp decodes, ?_⟩⟩
      rw [← base.sail_eq]
      exact path
    · refine ⟨pc, bits, fetched, .inr ⟨fun j decodes => undecoded (base.toBase.symm j) ?_, path⟩⟩
      exact (base.decodes_iff bits _).mpr (by simpa using decodes)
  · rintro ⟨pc, bits, fetched, ⟨j, decodes, path⟩ | ⟨undecoded, path⟩⟩
    · refine ⟨pc, bits, fetched, .inl ⟨base.toBase.symm j,
        (base.decodes_iff bits _).mpr (by simpa using decodes), ?_⟩⟩
      rw [base.sail_eq, Equiv.apply_symm_apply]
      exact path
    · exact ⟨pc, bits, fetched, .inr ⟨fun i decodes =>
        undecoded (base.toBase i) ((base.decodes_iff bits i).mp decodes), path⟩⟩

/-- An admissible run of the renamed program is an admissible run of the base program, with
the base halts. Renaming the instructions changes no condition of the run. -/
theorem admissibleRun_iff {a b : ℕ} {prog : rv64im.Program} {image : Bytes}
    {w : Window (2 ^ a)} {pub : PublicRows a b} {panic : Bool}
    {isProtected : Fin (2 ^ a) → Prop} {n : ℕ} {s : Fin (n + 1) → SailState} :
    AdmissibleRun I (base.program prog) image w pub base.haltSelector panic isProtected n s ↔
      AdmissibleRun rv64im prog image w pub Rv64im.haltSelector panic isProtected n s := by
  constructor
  · intro run
    refine ⟨(base.represents_iff _ _ _ _ _).mp run.initial,
      fun m => (base.retires_iff _ _).mp (run.steps m), fun m => ?_, run.keeps, ?_, run.outputs⟩
    · obtain ⟨pc, i, at_pc, aligned, listed, ordinary, access⟩ := run.fetches m
      refine ⟨pc, base.toBase i, at_pc, aligned, base.program_eq_some.mp listed, ?_,
        (base.accesses_iff w _ i).mp access⟩
      rw [← base.role_eq]
      exact ordinary
    · obtain ⟨at_pc, aligned, listed⟩ := run.halts
      refine ⟨at_pc, aligned, ?_⟩
      simpa [haltSelector] using base.program_eq_some.mp listed
  · intro run
    refine ⟨(base.represents_iff _ _ _ _ _).mpr run.initial,
      fun m => (base.retires_iff _ _).mpr (run.steps m), fun m => ?_, run.keeps, ?_, run.outputs⟩
    · obtain ⟨pc, i, at_pc, aligned, listed, ordinary, access⟩ := run.fetches m
      refine ⟨pc, base.toBase.symm i, at_pc, aligned,
        base.program_eq_some.mpr (by simpa using listed), ?_,
        (base.accesses_iff w _ _).mpr (by simpa using access)⟩
      rw [base.role_eq, Equiv.apply_symm_apply]
      exact ordinary
    · obtain ⟨at_pc, aligned, listed⟩ := run.halts
      exact ⟨at_pc, aligned, base.program_eq_some.mpr (by simpa [haltSelector] using listed)⟩

/-- **A set that renames `rv64im` has today's admissible Sail runs.** Take an aligned program
whose code words are protected. Then the Sail states `s` form a run of the renamed program
exactly when they form today's run. The premises are those of
`rv64im_admissibleRun_of_admissibleSailRun`. -/
theorem admissibleRun_iff_admissibleSailRun {a b : ℕ} {prog : Program} {image : Bytes}
    {w : Window (2 ^ a)} {pub : PublicRows a b} {panic : Bool}
    {isProtected : Fin (2 ^ a) → Prop} {n : ℕ} {s : Fin (n + 1) → SailState}
    (aligned : prog.Aligned) (covered : ∀ k, CodeWord prog w k → isProtected k) :
    AdmissibleRun I (base.program prog) image w pub base.haltSelector panic isProtected n s ↔
      AdmissibleSailRun prog image w pub panic isProtected n s :=
  base.admissibleRun_iff.trans (rv64im_admissibleRun_iff_admissibleSailRun aligned covered)

end MatchesBaseSet

end BinaryJoltQed.Full
