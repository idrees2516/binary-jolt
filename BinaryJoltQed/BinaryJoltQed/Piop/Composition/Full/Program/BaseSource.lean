import BinaryJoltQed.Piop.Composition.Full.Program.FrameRows
import BinaryJoltQed.InstructionSet.Full.BaseRun

/-!
# Committed sources that list only base instructions

The epoch-1 replay `Constraints.Run.Epoch1.replayOfRows` replays a base program
(`Rv64i.Program`). A committed source lists instructions of `fullSet`, the union of the base set
and the extensions. The base part `baseProgram` drops each extension instruction. So at the PC of
an extension instruction, the base part lists nothing, though the row there is valid. The
replay's premise "each valid row has a listed instruction" then fails for the base part.

The rows alone do not separate the two sets. An admitted MUL and an admitted CLMUL with
`rd = x0` and the same sources both lower to the same NOOP row. Only the source, and the
program digest, record which instruction it was.

This module names the premise under which the base replay applies: every listed instruction is a
base instruction (`BaseInstructionsOnly`). Under it the source's rows are the lowered rows of its
base part `baseProgram`. The premise restricts only this lemma for the base family. It restricts
no top-level definition. The extension rows belong to the replays of the add-on families.

## Main definitions

* `BaseInstructionsOnly`: every instruction that a program lists is a base instruction.

## Main statements

* `baseProgram_eq_some`: the base part lists `i` at `pc` exactly when the program lists the base
  instruction `i` there.
* `ReadRowsLower.toBaseProgram`: rows that list a base-only source list its base part.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Program

open BinaryJoltQed.Bytecode (Configuration)
open BinaryJoltQed.Full (fullSet baseProgram baseInstr?)
open BinaryJoltQed.Protocol.Tables (PublicRows)

variable {cfg : Configuration}

/-- **Every listed instruction is a base instruction.** Read `BaseInstructionsOnly code` as:
each instruction that `code` lists belongs to the base member RV64IM, not to Zbc, Xgf128,
Xkeccak or Xbigint.

Why a premise: the base replay lists the program's base part. It needs each valid row to have a
listed base instruction. An extension row has none. This premise is for the base family's
replay lemma only. `FullRelation` and `Instance` do not carry it.
`crates/binary-jolt-isa/src/decode.rs::decode_instruction` -/
def BaseInstructionsOnly (code : (fullSet cfg).Program) : Prop :=
  ∀ pc i, code pc = some i → i.1.1 = .base

/-- **The base part lists exactly the base instructions.** The base part of `code` lists `i` at
`pc` exactly when `code` lists the base instruction `i` there. -/
theorem baseProgram_eq_some {code : (fullSet cfg).Program} {pc : BitVec 64}
    {i : Rv64i.Instr} :
    baseProgram code pc = some i ↔ code pc = some ⟨⟨.base, rfl⟩, i⟩ := by
  constructor
  · intro h
    simp only [baseProgram] at h
    cases hc : code pc with
    | none =>
      rw [hc] at h
      cases h
    | some j =>
      rw [hc] at h
      obtain ⟨⟨m, present⟩, j⟩ := j
      cases m
      · cases h
        rfl
      all_goals cases h
  · intro h
    exact (congrArg (fun o => o.bind baseInstr?) h).trans rfl

/-- **Under the premise, the base part lists an instruction wherever the program does.** -/
theorem BaseInstructionsOnly.isSome {code : (fullSet cfg).Program}
    (only : BaseInstructionsOnly code) {pc : BitVec 64} (listed : (code pc).isSome = true) :
    (baseProgram code pc).isSome = true := by
  obtain ⟨⟨⟨m, present⟩, i⟩, hc⟩ := Option.isSome_iff_exists.mp listed
  have hm : m = .base := only pc _ hc
  subst hm
  exact Option.isSome_iff_exists.mpr ⟨i, baseProgram_eq_some.mpr hc⟩

/-- **Rows that list a base-only source list its base part.** Let `pub` be the lowered rows of
`code`, a program of `fullSet`. If every instruction of `code` is a base instruction, then `pub`
is also the lowered rows of `baseProgram code`, a base program.

Read it as: the lowering, the code bytes and the codec facts of a base instruction are the same
in the union and in RV64IM. The premise supplies, for each valid row, a base instruction.
`crates/binary-jolt-arith/src/bytecode/lower.rs::Bytecode::source_row` -/
theorem ReadRowsLower.toBaseProgram {lowestAddress : UInt64} {a b : ℕ} {pub : PublicRows a b}
    {image : ℕ → Option (BitVec 8)} {code : (fullSet cfg).Program}
    (rows : ReadRowsLower (fullSet cfg) cfg lowestAddress pub image code)
    (only : BaseInstructionsOnly code) :
    ReadRowsLower BinaryJoltQed.Full.rv64im cfg lowestAddress pub image (baseProgram code) :=
  ⟨⟨fun pc _ listed => rows.program.lowers pc _ (baseProgram_eq_some.mp listed),
      fun pc k index valid => only.isSome (rows.program.listed pc k index valid),
      fun pc _ listed => rows.program.decodes pc _ (baseProgram_eq_some.mp listed)⟩,
    rows.encoded, rows.range⟩

end BinaryJoltQed.Piop.Composition.Full.Program
