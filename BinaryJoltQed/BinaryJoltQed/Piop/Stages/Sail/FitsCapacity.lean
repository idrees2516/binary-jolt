import BinaryJoltQed.Spec.Defs.Relation.Epoch1
import BinaryJoltQed.Machine.Run.Defs

/-!
# A plain RV64I run fits every record capacity

The epoch-1 relation asks that a run fit the record tables the header declares
(`Spec.Epoch1.FitsCapacity`): each record class has at least as many live records as the run has
steps of that class, and the M classes fit the BitZ slots. A run of a plain RV64I program in a
window without Zicclsm has no step of any class. The program lists no M instruction, so no step
needs an M record. Every access that the window accepts is aligned to its width, so no access
crosses a word and no step needs a crossing record. The relation therefore holds for every
header and every BitZ plan.

The run it applies to is the one that `rv64iPre_admissibleSailRun`
(`Piop/Stages/Sail/CoreLift.lean`) gives, moved to the instance by
`AdmittedMatchesInstance.admissibleSailRun_iff`. There the window has Zicclsm off because the
configuration is `RV64I`, and `instanceSourceFacts` (`Piop/Stages/Sail/InstanceLink.lean`) shows
that the program lists no M instruction.

## Main statements

* `integerCount_eq_zero_of_admits`: a program without M has no M step.
* `straddlePairOf_eq_none`: an access that a window without Zicclsm accepts does not cross a
  word.
* `fitsCapacity_of_admissibleRv64i`: an admissible Sail run of a program without M, in a window
  without Zicclsm, fits every header and BitZ plan.
-/

open Sail Sail.ConcurrencyInterfaceV1 LeanRV64D LeanRV64D.Functions

namespace BinaryJoltQed.Piop.Stages

open BinaryJoltQed.Rv64i (Instr LoadOp Program Reg StoreOp Window Word)
open BinaryJoltQed.Machine.Run (AccessInWindow AdmissibleSailRun SailPcIs)

/-- An instruction outside M has no M class. -/
private theorem mClass_eq_none {i : Instr} (h : i.inM = false) : Spec.Instr.mClass i = none := by
  cases i <;> first | rfl | cases h

/-- **A program without M has no M step.** If the program lists no M instruction, then no
step of any sequence of Sail states fetches an instruction of any M class.
`crates/binary-jolt-prover/src/family/counts.rs::FamilyCallCounts::declarations` -/
theorem integerCount_eq_zero_of_admits {prog : Program} (admits : prog.Admits false) {n : ℕ}
    (states : Fin (n + 1) → SailState) (mClass : Fin Verifier.mClassCount) :
    Spec.integerCount prog states mClass = 0 := by
  refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun step _ h => ?_)
  obtain ⟨i, hi, hm⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨pc, -, hp⟩ := Option.bind_eq_some_iff.mp hi
  rw [mClass_eq_none (admits.inM_eq_false hp)] at hm
  cases hm

/-- The model reads register `r` as the value that Sail's register read returns: Sail reads
`x0` as zero. -/
private theorem sailRegister_eq {state : SailState} {r : Reg} {v : Word}
    (h : rX_bits (.Regidx r) state = .ok v state) : Spec.sailRegister state r = v := by
  unfold Spec.sailRegister
  split
  · rename_i zero
    subst zero
    have read : rX_bits (.Regidx 0) state = .ok 0 state := rfl
    rw [read] at h
    cases h
    rfl
  · rw [h]

/-- An access that a window without Zicclsm accepts is aligned to its width, so its byte offset
in the word plus its width is at most 8. -/
private theorem contained_of_locate {K : ℕ} {w : Window K} (flag : w.zicclsm = false)
    {address : Word} {width : ℕ} (hw : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8)
    (hl : (w.locate address width).isSome) : ¬8 < address.toNat % 8 + width := by
  obtain ⟨⟨index, offset⟩, hl⟩ := Option.isSome_iff_exists.mp hl
  obtain ⟨-, aligned⟩ := Rv64i.locate_contained w address width index offset hw flag hl
  rcases hw with rfl | rfl | rfl | rfl <;> omega

/-- **An accepted access does not cross a word.** If the state's PC holds instruction `i` and a
window with Zicclsm off accepts the access of `i` from this state, then the state has no crossing
pair: a load or store reads the same base register value as the window check, and the window
keeps it inside one word.
`crates/binary-jolt-prover/src/stages/link/ports/straddle.rs::straddle_class` -/
theorem straddlePairOf_eq_none {K : ℕ} {w : Window K} {prog : Program} {state : SailState}
    {pc : Word} {i : Instr} (flag : w.zicclsm = false) (at_pc : SailPcIs state pc)
    (fetch : prog pc = some i) (access : AccessInWindow w state i) :
    Spec.Epoch1.straddlePairOf prog state = none := by
  have hf : Spec.fetchedInstruction prog state = some i := by
    unfold Spec.fetchedInstruction Spec.sailPc
    rw [at_pc]
    exact fetch
  cases i with
  | load op rd rs1 imm =>
    obtain ⟨v, hv, hl⟩ := access
    have hle := contained_of_locate flag (by cases op <;> decide) hl
    simp only [Spec.Epoch1.straddlePairOf, hf, Spec.accessOf, sailRegister_eq hv,
      Option.bind_eq_bind, Option.bind_some, hle, ↓reduceIte]
    cases (Instr.load op rd rs1 imm).accessKind <;> rfl
  | store op rs2 rs1 imm =>
    obtain ⟨v, hv, hl⟩ := access
    have hle := contained_of_locate flag (by cases op <;> decide) hl
    simp only [Spec.Epoch1.straddlePairOf, hf, Spec.accessOf, sailRegister_eq hv,
      Option.bind_eq_bind, Option.bind_some, hle, ↓reduceIte]
    cases (Instr.store op rs2 rs1 imm).accessKind <;> rfl
  | _ => simp only [Spec.Epoch1.straddlePairOf, hf, Spec.accessOf, Option.bind_eq_bind,
      Option.bind_some, Option.bind_none]

variable {a b n : ℕ} {prog : Program} {image : ℕ → Option (BitVec 8)} {w : Window (2 ^ a)}
  {pub : Protocol.Tables.PublicRows a b} {panic : Bool} {keep : Fin (2 ^ a) → Prop}
  {st : Fin (n + 1) → SailState}

/-- **A plain RV64I run fits every record capacity.** An admissible Sail run of a program that
lists no M instruction, in a window without Zicclsm, has no step of any record class, so it fits
the record tables of every epoch-1 header and every BitZ plan.

Why it matters: this is the capacity conjunct of `Spec.Epoch1.PublicRun` for the plain RV64I
PIOP, whose checks constrain no record table.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs::check_coverage` -/
theorem fitsCapacity_of_admissibleRv64i {cfg : Bytecode.Configuration} {logT : ℕ}
    (header : Spec.Epoch1.Header cfg logT) (bitzPlan : Option Spec.BitzPlan)
    (admits : prog.Admits false) (flag : w.zicclsm = false)
    (run : AdmissibleSailRun prog image w pub panic keep n st) :
    Spec.Epoch1.FitsCapacity header bitzPlan prog st := by
  have none (step : Fin n) : Spec.Epoch1.straddleClassOf prog (st step.castSucc) = none := by
    obtain ⟨pc, i, at_pc, -, fetch, -, -, access⟩ := run.fetches step
    simp only [Spec.Epoch1.straddleClassOf, straddlePairOf_eq_none flag at_pc fetch access,
      Option.bind_none]
  have zero (type : Full.Epoch1.RecordType) : Spec.Epoch1.classCount prog st type = 0 := by
    cases type
    case m mClass => exact integerCount_eq_zero_of_admits admits st mClass
    all_goals first
      | rfl
      | exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun step _ h =>
          by simp only [none step, reduceCtorEq] at h)
  refine ⟨fun type => (zero type).trans_le (Nat.zero_le _), fun _ _ => ?_⟩
  simp only [integerCount_eq_zero_of_admits admits, Finset.sum_const_zero, Nat.zero_le]

end BinaryJoltQed.Piop.Stages
