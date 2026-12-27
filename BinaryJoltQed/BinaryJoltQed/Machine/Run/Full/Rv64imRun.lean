import BinaryJoltQed.InstructionSet.Preservation
import BinaryJoltQed.InstructionSet.Sets.Embedding
import BinaryJoltQed.Machine.Run.Full.Defs
import BinaryJoltQed.Machine.Run.Proofs.Statements

/-!
# At the base set `rv64im`, a run is today's Sail run

`rv64im_admissibleRun_iff_admissibleSailRun` shows that `AdmissibleRun rv64im` is today's
`Machine.Run.AdmissibleSailRun`, with the halt selector `Rv64im.haltSelector`. A run of
`rv64im` implies today's run with no further premise. The converse needs today's two premises
of `Machine.Run.MachineRunOfSailRun`: an aligned program whose code words are protected. A step
of `rv64im` names the fetched word, and Sail fetches that word only while the code stays in
memory.

The proof reads the representation and retirement of `rv64im` through
`InstructionSet/Sets/Embedding.lean`. Two Sail definitions of a retiring step remain to
compare: `Machine.Run.SailRetires` and `Spec.Retires`. `sailRetires_iff_retires` shows that
they agree on every state.

## Main definitions

* `Rv64im.haltSelector`: `EBREAK` on a panic and `jolt.success` otherwise.

## Main statements

* `sailRetires_iff_retires`: the two Sail definitions of a retiring step agree.
* `rv64im_admissibleSailRun_of_admissibleRun`: a run of `rv64im` is today's run.
* `rv64im_admissibleRun_of_admissibleSailRun`: the converse, for protected code.
* `rv64im_admissibleRun_iff_admissibleSailRun`: the two runs agree.
-/

open Sail Sail.ConcurrencyInterfaceV1 LeanRV64D LeanRV64D.Functions

noncomputable section

namespace BinaryJoltQed.Full

open BinaryJoltQed.Rv64i
open BinaryJoltQed.Machine.Run (SailRetires AdmissibleSailRun)
open BinaryJoltQed.Protocol.Tables (PublicRows)

/-- The halts of the base set: `EBREAK` for a panic and `jolt.success` otherwise
(`Run.haltInstr`). Both have the halt role of `rv64im`.
`crates/binary-jolt-verifier/src/public/bytecode/halt.rs::HaltSuccessor::variant` -/
def Rv64im.haltSelector : HaltSelector rv64im where
  instr := BinaryJoltQed.Run.haltInstr
  isHalt panic := by cases panic <;> rfl

/-! ## Retirement in Sail -/

/-- Sail's check of the retirement counter changes no state. `should_inc_minstret` only reads
two registers. -/
theorem should_inc_minstret_state {priv : Privilege} {s t : SailState} {inc : Bool}
    (ran : should_inc_minstret priv s = .ok inc t) : t = s := by
  unfold should_inc_minstret at ran
  cases h1 : s.regs.get? Register.mcountinhibit with
  | none =>
    simp only [bind, EStateM.bind, Step.readReg_eq_of_get?_none _ _ h1] at ran
    cases ran
  | some a =>
    simp only [andM, bind, EStateM.bind, pure, EStateM.pure, readReg_eq_of_get? _ s _ h1] at ran
    revert ran
    cases toBool (_get_Counterin_IR a == 0#1)
    all_goals
      first
      | (intro same; cases same; rfl)
      | (cases h2 : s.regs.get? Register.minstretcfg with
          | none => simp [EStateM.bind, Step.readReg_eq_of_get?_none _ _ h2]
          | some c =>
            simp only [EStateM.bind, EStateM.pure, readReg_eq_of_get? _ s _ h2]
            intro same
            cases same
            rfl)

/-- Sail's retirement prelude, if it succeeds, reads the privilege and decides the counter flag.
Deciding the flag changes no state. The prelude then writes the flag, as `try_step` does.
`third-party/sail-riscv-lean/LeanRV64D/Step.lean::try_step` -/
theorem prepareRetirement_ok {s t : SailState} (ran : Spec.prepareRetirement s = .ok () t) :
    ∃ (priv : Privilege) (inc : Bool),
      s.regs.get? Register.cur_privilege = some priv ∧ should_inc_minstret priv s = .ok inc s ∧
      t = Step.setReg s Register.minstret_increment inc := by
  cases hpriv : s.regs.get? Register.cur_privilege with
  | none =>
    simp only [Spec.prepareRetirement, bind, EStateM.bind,
      Step.readReg_eq_of_get?_none _ _ hpriv] at ran
    cases ran
  | some priv =>
    simp only [Spec.prepareRetirement, bind, EStateM.bind, readReg_eq_of_get? _ s _ hpriv] at ran
    revert ran
    cases hinc : should_inc_minstret priv s with
    | ok inc s' =>
      obtain rfl := should_inc_minstret_state hinc
      intro ran
      have same : EStateM.Result.ok () (Step.setReg s' Register.minstret_increment inc) =
          EStateM.Result.ok () t := ran
      injection same with _ same
      exact ⟨priv, inc, rfl, hinc, same.symm⟩
    | error e s' =>
      intro ran
      cases ran

/-- The two Sail definitions of a step that retires its instruction agree. `SailRetires` names
the privilege and the counter flag. `Spec.Retires` runs the prelude that computes them. No
premise on the state is needed. `third-party/sail-riscv-lean/LeanRV64D/Step.lean::try_step` -/
theorem sailRetires_iff_retires (s t : SailState) : SailRetires s t ↔ Spec.Retires s t := by
  constructor
  · rintro ⟨stepped, priv, inc, bits, retired, hpriv, active, hinc, ran⟩
    refine ⟨active, ⟨_, bits, retired, ?_, ran⟩, stepped⟩
    simp only [Spec.prepareRetirement, bind, EStateM.bind, readReg_eq_of_get? _ s _ hpriv, hinc,
      Step.writeReg_run]
  · rintro ⟨active, ⟨prepared, bits, retired, prepare, ran⟩, stepped⟩
    obtain ⟨priv, inc, hpriv, hinc, rfl⟩ := prepareRetirement_ok prepare
    exact ⟨stepped, priv, inc, bits, retired, hpriv, active, hinc, ran⟩

/-- **A run of `rv64im` is today's admissible Sail run.** The two runs have the same states,
program, image, window, outputs, panic bit and protected words. No premise is needed: each
condition of the run implies today's. -/
theorem rv64im_admissibleSailRun_of_admissibleRun {a b : ℕ} {prog : Program} {image : Bytes}
    {w : Window (2 ^ a)} {pub : PublicRows a b} {panic : Bool}
    {isProtected : Fin (2 ^ a) → Prop} {n : ℕ} {s : Fin (n + 1) → SailState}
    (run : AdmissibleRun rv64im prog image w pub Rv64im.haltSelector panic isProtected n s) :
    AdmissibleSailRun prog image w pub panic isProtected n s := by
  refine ⟨(rv64im_represents_iff _ _ _ _ _).mp run.initial,
    fun m => (sailRetires_iff_retires _ _).mpr ((rv64im_retires_iff _ _).mp (run.steps m)).2,
    fun m => ?_, run.keeps, run.halts, run.outputs⟩
  obtain ⟨pc, i, at_pc, aligned, listed, ordinary, access⟩ := run.fetches m
  obtain ⟨other, running⟩ := (Rv64im.role_eq_ordinary_iff i).mp ordinary
  exact ⟨pc, i, at_pc, aligned, listed, other, running, access⟩

/-- **Today's admissible Sail run is a run of `rv64im`,** if the program is aligned and its
code words are protected.

Why the premises are there: a step of `rv64im` names the word that Sail fetches. Sail fetches
the listed word only if the code bytes are still in memory. Protection keeps them there.
Alignment lets the state be tracked as a machine run. These are the premises of
`Machine.Run.MachineRunOfSailRun`, which the proof uses. -/
theorem rv64im_admissibleRun_of_admissibleSailRun {a b : ℕ} {prog : Program} {image : Bytes}
    {w : Window (2 ^ a)} {pub : PublicRows a b} {panic : Bool}
    {isProtected : Fin (2 ^ a) → Prop} {n : ℕ} {s : Fin (n + 1) → SailState}
    (aligned : prog.Aligned) (covered : ∀ k, CodeWord prog w k → isProtected k)
    (run : AdmissibleSailRun prog image w pub panic isProtected n s) :
    AdmissibleRun rv64im prog image w pub Rv64im.haltSelector panic isProtected n s := by
  obtain ⟨σ, -, -, reps, -, -, -⟩ :=
    Machine.Run.machineRun_of_sailRun a b prog image w pub panic isProtected n s aligned covered run
  refine ⟨(rv64im_represents_iff _ _ _ _ _).mpr run.initial, fun m => ?_, fun m => ?_, run.keeps,
    run.halts, run.outputs⟩
  · obtain ⟨pc, i, at_pc, onWord, listed, -⟩ := run.fetches m
    have represented := (rv64im_represents_iff _ _ _ _ _).mpr (reps m.castSucc)
    obtain rfl : (σ m.castSucc).pc = pc := Option.some.inj (represented.state.pc.symm.trans at_pc)
    obtain ⟨bits, fetched, -⟩ := represented.fetches listed onWord
    exact (rv64im_retires_iff _ _).mpr
      ⟨⟨_, bits, fetched⟩, (sailRetires_iff_retires _ _).mp (run.steps m)⟩
  · obtain ⟨pc, i, at_pc, onWord, listed, other, running, access⟩ := run.fetches m
    exact ⟨pc, i, at_pc, onWord, listed, (Rv64im.role_eq_ordinary_iff i).mpr ⟨other, running⟩,
      access⟩

/-- **At the base set, an admissible run is today's admissible Sail run.** Take an aligned
program whose code words are protected. Then the Sail states `s` form a run of `rv64im` with
the base halts exactly when they form today's run. The premises are those of
`rv64im_admissibleRun_of_admissibleSailRun`. -/
theorem rv64im_admissibleRun_iff_admissibleSailRun {a b : ℕ} {prog : Program} {image : Bytes}
    {w : Window (2 ^ a)} {pub : PublicRows a b} {panic : Bool}
    {isProtected : Fin (2 ^ a) → Prop} {n : ℕ} {s : Fin (n + 1) → SailState}
    (aligned : prog.Aligned) (covered : ∀ k, CodeWord prog w k → isProtected k) :
    AdmissibleRun rv64im prog image w pub Rv64im.haltSelector panic isProtected n s ↔
      AdmissibleSailRun prog image w pub panic isProtected n s :=
  ⟨rv64im_admissibleSailRun_of_admissibleRun,
    rv64im_admissibleRun_of_admissibleSailRun aligned covered⟩

end BinaryJoltQed.Full
