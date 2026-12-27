import BinaryJoltQed.InstructionSet.Full.Union
import BinaryJoltQed.Machine.Run.Full.Embedding

/-!
# Under a base configuration, a run of the full set is today's run

Under masks 0 to 3 a configuration has none of Zbc, Xgf128, Xkeccak and Xbigint. Then the base
set is the only member of `fullSet cfg`, so `fullSet cfg` renames `rv64im`
(`BaseConfiguration.matchesBaseSet`). `MatchesBaseSet.admissibleRun_iff` then turns a run of
`fullSet cfg` into a run of `rv64im`, and `rv64im_admissibleRun_iff_admissibleSailRun` into
today's admissible Sail run. This module proves no run equivalence of its own.

A run of a union ends at the halt of its base member (`fullHaltSelector`).

## Main definitions

* `fullHaltSelector`: the base halts, as instructions of `fullSet cfg`.
* `baseProgram`: the base instructions that a program of `fullSet cfg` lists.
* `BaseConfiguration.matchesBaseSet`: under a base configuration, `fullSet cfg` renames `rv64im`.

## Main statements

* `admissibleRun_iff_rv64im_of_base`: a run of `fullSet cfg` is a run of `rv64im`.
* `admissibleRun_iff_admissibleSailRun_of_base`: a run of `fullSet cfg` is today's Sail run.
-/

open BinaryJoltQed.Bytecode (Configuration)

noncomputable section

namespace BinaryJoltQed.Full

open BinaryJoltQed.Rv64i
open BinaryJoltQed.Machine.Run (AdmissibleSailRun)
open BinaryJoltQed.Protocol.Tables (PublicRows)

variable {cfg : Configuration}

/-- The halts of `fullSet cfg`: those of the base member, `EBREAK` on a panic and `jolt.success`
otherwise. It is the lift of `Rv64im.haltSelector`.
`crates/binary-jolt-verifier/src/public/bytecode/halt.rs::HaltSuccessor::variant` -/
def fullHaltSelector (cfg : Configuration) : HaltSelector (fullSet cfg) :=
  HaltSelector.lift (sets := fun m : PresentMember cfg => m.1.set) ⟨.base, rfl⟩
    Rv64im.haltSelector

/-- The base instruction of an instruction of `fullSet cfg`, if it belongs to the base member. -/
def baseInstr? : (fullSet cfg).Instr → Option Instr
  | ⟨⟨.base, _⟩, i⟩ => some i
  | _ => none

/-- The base part of a program of `fullSet cfg`: the base instructions that it lists, at their
PCs. Under a base configuration it is the whole program (`program_baseProgram`). -/
def baseProgram (prog : (fullSet cfg).Program) : Program := fun pc => (prog pc).bind baseInstr?

namespace BaseConfiguration

/-- Under a base configuration, a member other than the base set is absent. -/
theorem not_present (base : BaseConfiguration cfg) {m : Member} (other : m ≠ .base)
    (present : m.present cfg = true) : False :=
  other ((base.present_iff m).mp present)

/-- Under a base configuration, a fact about every instruction of `fullSet cfg` follows from the
fact about every base instruction. -/
theorem instr_cases (base : BaseConfiguration cfg) {motive : (fullSet cfg).Instr → Prop}
    (onBase : ∀ i : Instr, motive ⟨⟨.base, rfl⟩, i⟩) (i : (fullSet cfg).Instr) : motive i := by
  obtain ⟨⟨m, present⟩, i⟩ := i
  cases m
  · exact onBase i
  all_goals exact (base.not_present (by decide) present).elim

/-- Under a base configuration, the base name of an instruction of `fullSet cfg`. -/
def toBase (base : BaseConfiguration cfg) : (fullSet cfg).Instr → Instr
  | ⟨⟨.base, _⟩, i⟩ => i
  | ⟨⟨.zbc, present⟩, _⟩ => (base.not_present (by decide) present).elim
  | ⟨⟨.gf128, present⟩, _⟩ => (base.not_present (by decide) present).elim
  | ⟨⟨.keccak, present⟩, _⟩ => (base.not_present (by decide) present).elim
  | ⟨⟨.bigint, present⟩, _⟩ => (base.not_present (by decide) present).elim

/-- **Under a base configuration, `fullSet cfg` renames `rv64im`.** Its only member is the base
set, so each instruction is a base instruction with the member tag. Every field of the set is
then the field of `rv64im`.

Why `base` is a premise: with any of Zbc, Xgf128, Xkeccak or Xbigint on, `fullSet cfg` has
instructions with no base name. Xgf128, Xkeccak and Xbigint also have execute clauses of their
own, which `MatchesBaseSet.sail_eq` rules out.
`crates/binary-jolt-isa/src/decode.rs::decode_instruction` -/
def matchesBaseSet (base : BaseConfiguration cfg) : MatchesBaseSet (fullSet cfg) where
  toBase :=
    { toFun := base.toBase
      invFun := fun i => ⟨⟨.base, rfl⟩, i⟩
      left_inv := base.instr_cases fun _ => rfl
      right_inv := fun _ => rfl }
  decodes_iff _ := base.instr_cases fun _ => Iff.rfl
  role_eq := base.instr_cases fun _ => rfl
  accesses_iff _ _ := base.instr_cases fun _ => Iff.rfl
  sail_eq := base.instr_cases fun _ => rfl

/-- The renamed base halts are the halts of `fullSet cfg`. -/
theorem haltSelector_eq (base : BaseConfiguration cfg) :
    base.matchesBaseSet.haltSelector = fullHaltSelector cfg :=
  rfl

/-- Under a base configuration, a program of `fullSet cfg` is the renaming of its base part. -/
theorem program_baseProgram (base : BaseConfiguration cfg) (prog : (fullSet cfg).Program) :
    base.matchesBaseSet.program (baseProgram prog) = prog := by
  funext pc
  show ((prog pc).bind baseInstr?).map base.matchesBaseSet.toBase.symm = prog pc
  cases prog pc with
  | none => rfl
  | some i =>
    exact base.instr_cases
      (motive := fun i => ((some i).bind baseInstr?).map base.matchesBaseSet.toBase.symm = some i)
      (fun _ => rfl) i

end BaseConfiguration

/-- **Under a base configuration, a run of `fullSet cfg` is a run of `rv64im`.** The Sail states
`s` form an admissible run of `prog` exactly when they form an admissible run of its base part.
The halts are the base halts in both. No premise on the program is needed.

Why `base` is a premise: with an extension on, `fullSet cfg` decodes words that `rv64im` leaves
to Sail, and runs some of them by clauses of its own. -/
theorem admissibleRun_iff_rv64im_of_base {a b : ℕ} (base : BaseConfiguration cfg)
    {prog : (fullSet cfg).Program} {image : Bytes} {w : Window (2 ^ a)} {pub : PublicRows a b}
    {panic : Bool} {isProtected : Fin (2 ^ a) → Prop} {n : ℕ} {s : Fin (n + 1) → SailState} :
    AdmissibleRun (fullSet cfg) prog image w pub (fullHaltSelector cfg) panic isProtected n s ↔
      AdmissibleRun rv64im (baseProgram prog) image w pub Rv64im.haltSelector panic isProtected
        n s := by
  have renamed := base.matchesBaseSet.admissibleRun_iff (prog := baseProgram prog)
    (image := image) (w := w) (pub := pub) (panic := panic) (isProtected := isProtected) (s := s)
  rw [base.program_baseProgram, base.haltSelector_eq] at renamed
  exact renamed

/-- **Under a base configuration, a run of `fullSet cfg` is today's Sail run.** Take a
configuration without Zbc, Xgf128, Xkeccak and Xbigint, and a program of `fullSet cfg`. If its
base part is aligned and its code words are protected, its admissible runs are today's
admissible Sail runs of the base part.

Why each premise is there:
* `base` makes `fullSet cfg` a renaming of `rv64im` (`BaseConfiguration.matchesBaseSet`).
* `aligned` and `covered` are the premises of `rv64im_admissibleRun_iff_admissibleSailRun`.
  Only the step from today's run back to a run of `rv64im` uses them.
`crates/binary-jolt-tracer/src/source_trace.rs::SourceTracerBackend::trace` -/
theorem admissibleRun_iff_admissibleSailRun_of_base {a b : ℕ} (base : BaseConfiguration cfg)
    {prog : (fullSet cfg).Program} {image : Bytes} {w : Window (2 ^ a)} {pub : PublicRows a b}
    {panic : Bool} {isProtected : Fin (2 ^ a) → Prop} {n : ℕ} {s : Fin (n + 1) → SailState}
    (aligned : (baseProgram prog).Aligned)
    (covered : ∀ k, CodeWord (baseProgram prog) w k → isProtected k) :
    AdmissibleRun (fullSet cfg) prog image w pub (fullHaltSelector cfg) panic isProtected n s ↔
      AdmissibleSailRun (baseProgram prog) image w pub panic isProtected n s :=
  (admissibleRun_iff_rv64im_of_base base).trans
    (rv64im_admissibleRun_iff_admissibleSailRun aligned covered)

end BinaryJoltQed.Full
