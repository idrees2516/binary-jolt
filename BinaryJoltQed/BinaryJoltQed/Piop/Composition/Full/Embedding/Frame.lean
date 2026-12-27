import BinaryJoltQed.Piop.Composition.Full.Embedding.BaseWidths
import BinaryJoltQed.Spec.Full.Epoch1.Instance
import BinaryJoltQed.Spec.Defs.Instance.Admission
import BinaryJoltQed.Spec.Proofs.PublicRows

/-!
# Today's admission passes the checks of the full frame

The full frame records every statement check that Rust makes before it reads the proof body.
`BaseAdmitted` records only some of them. This module reads the others off a successful
`admitBase`, so that the frame of today's instance needs no added premise.

## Main results

* `admitBase_finishChecks`: a successful `admitBase` passed the code range, advice region and
  image floor checks.
* `baseChecks_of_admitBase`: every admitted `base` passes `BaseChecks`.
* `ap_eq_false_of_inScope`: a configuration in today's scope has no `ap`.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open Bytecode Verifier

/-- An `Except.mapError` that succeeds had a successful argument with the same value. -/
private theorem ok_of_mapError_ok {ε ε' α : Type} {f : ε → ε'} {x : Except ε α} {a : α}
    (h : x.mapError f = .ok a) : x = .ok a := by
  cases x <;> simp_all [Except.mapError]

/-- A successful `admitBase` passed three checks of `check_finish` that `BaseAdmitted` does not
record. The code starts at or above the lowest address and ends inside RAM. Both advice regions
are aligned and end inside RAM. The image starts at or above the word of `RAM_START_ADDRESS`.
`crates/binary-jolt-verifier/src/statement.rs::CheckedInputs::check_finish` -/
theorem admitBase_finishChecks {configuration : Configuration}
    {statement : ConfiguredStatement configuration} {logT logKRam : ℕ} {finalPc : UInt64}
    {base : BaseAdmitted configuration}
    (accepted : admitBase statement logT logKRam finalPc = .ok base) :
    (codeRamEnd statement.memoryLayout.lowestAddress statement.program.pcBase.toNat
        statement.program.extent).any (· ≤ 2 ^ logKRam) = true ∧
      adviceRegionsCheck statement.memoryLayout (2 ^ logKRam) = none ∧
      ∃ floor, statement.memoryLayout.remapped ramStart = .ok floor ∧
        floor ≤ statement.program.imageStart := by
  unfold admitBase checkFinish at accepted
  cases layout : admitLayout logT statement.program.logKBytecode logKRam
      statement.program.lowestAddress.toNat <;>
    simp only [layout, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at accepted
  case error => repeat' first | contradiction | split at accepted
  case ok widths =>
    cases memory : checkMemoryBounds statement logKRam <;> rw [memory] at accepted <;>
      repeat' first | contradiction | split at accepted
    cases accepted
    obtain ⟨floor, hfloor, himage⟩ : ∃ floor,
        (statement.memoryLayout.remapped ramStart).mapError AdmissionError.publicIo =
          .ok floor ∧ ¬statement.program.imageStart < floor :=
      ⟨_, by assumption, by assumption⟩
    have code : ¬(statement.program.pcBase.toNat < statement.memoryLayout.lowestAddress ∨
        2 ^ logKRam < (statement.program.pcBase.toNat - statement.memoryLayout.lowestAddress +
          4 * statement.program.extent + 7) / 8) := by assumption
    simp only [not_or, not_lt] at code
    refine ⟨?_, by assumption, floor, ok_of_mapError_ok hfloor, Nat.le_of_not_lt himage⟩
    simp only [codeRamEnd, code.1, ↓reduceIte, Option.any_some, decide_eq_true_eq]
    exact code.2

/-- Every admitted `base` passes the checks of `BaseChecks`. -/
theorem baseChecks_of_admitBase {configuration : Configuration}
    {statement : ConfiguredStatement configuration} {logT logKRam : ℕ} {finalPc : UInt64}
    {base : BaseAdmitted configuration}
    (accepted : admitBase statement logT logKRam finalPc = .ok base) : BaseChecks base := by
  have finish := admitBase_finishChecks accepted
  obtain ⟨⟨same, -, ram, -, memory⟩, mask, -⟩ := admitBase_checks accepted
  subst same ram
  exact ⟨(admitBase_widths accepted).1, memory, mask, finish.1, finish.2.1⟩

/-- A configuration in today's scope has no `ap`: Xgf128, Xkeccak and Xbigint are off. -/
theorem ap_eq_false_of_inScope {c : Configuration} (h : c.InScope = true) : c.ap = false := by
  rw [Configuration.ap_eq]
  obtain ⟨m, z, b, g, k, x⟩ := c
  cases b <;> cases g <;> cases k <;> cases x <;> simp_all [Configuration.InScope]

end BinaryJoltQed.Spec.Full.Epoch1
