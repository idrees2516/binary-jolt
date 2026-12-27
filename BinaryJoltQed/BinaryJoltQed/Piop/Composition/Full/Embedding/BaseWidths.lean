import BinaryJoltQed.Spec.Defs.Program

/-!
# Today's admission uses the native layout of its exponents

`admitLayout` models `check_layout`: it builds the chunk widths from the two exponents with
`layoutOf` and then checks them. So a successful `admitBase` holds the widths of `layoutOf` and
the trace exponent it was given. The full frame records the same check, and these lemmas supply
it for the frame of today's admission.

## Main results

* `admitLayout_widths`: the widths that `admitLayout` returns are those of `layoutOf`.
* `admitBase_widths`: a successful `admitBase` holds the widths of `layoutOf`.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open Bytecode Verifier
open Protocol (ExponentRange)
open Protocol.Layout (ChunkWidths)

/-- The widths that `admitLayout` returns are those of `layoutOf`.
`crates/binary-jolt-verifier/src/statement.rs::check_layout` -/
theorem admitLayout_widths {logT logKBytecode logKRam lowestAddress : ℕ}
    {w : {w : ChunkWidths // ExponentRange logT w ∧ LayoutFacts logKBytecode logKRam w ∧
      lowestAddress % 8 = 0 ∧ lowestAddress + 8 * 2 ^ logKRam ≤ 2 ^ 64}}
    (accepted : admitLayout logT logKBytecode logKRam lowestAddress = .ok w) :
    layoutOf logKBytecode logKRam = some w.1 := by
  unfold admitLayout at accepted
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at accepted
  repeat' first | contradiction | split at accepted
  cases accepted
  assumption

/-- A successful `admitBase` uses the trace exponent it is given and the widths of `layoutOf`. -/
theorem admitBase_widths {configuration : Configuration}
    {statement : ConfiguredStatement configuration} {logT logKRam : ℕ} {finalPc : UInt64}
    {base : BaseAdmitted configuration}
    (accepted : admitBase statement logT logKRam finalPc = .ok base) :
    layoutOf statement.program.logKBytecode logKRam = some base.widths ∧
      base.traceExponent = logT := by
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
    exact ⟨admitLayout_widths layout, rfl⟩

end BinaryJoltQed.Spec.Full.Epoch1
