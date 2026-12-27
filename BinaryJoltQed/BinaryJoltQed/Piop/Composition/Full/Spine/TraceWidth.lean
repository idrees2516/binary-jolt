import BinaryJoltQed.Piop.Composition.Full.Spine.Exports
import BinaryJoltQed.Piop.Reduce.Cycles.Defs.Table

/-!
# The full shape's trace width against a committed table's column counts

`traceWidth s` is the width of the column claims that the host reads after `router.cycles`:
256 columns per native sheet of the shape. A committed table has two column counts: its trace
columns and its committed columns. This file says when each count equals `traceWidth s`.

The answer: the trace count equals it exactly when the table's trace sheets are the native
sheets, as in Rust, where the hosted member takes the layout's sheets as its trace sheets. A
table that grows, with more committed sheets than trace sheets, then has more committed columns
than `traceWidth s`. So the column claims cover the trace columns and not the committed ones.

## Main statements

* `traceWidth_eq_traceColumns_iff`: the trace count equals the trace width.
* `traceWidth_eq_committedColumns_iff`: the committed count equals the trace width.
* `traceWidth_lt_committedColumns`: a growing table has more committed columns.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Spine

open Interactive
open Spec.Full.Epoch1 (Shape)

/-- `256 * 2 ^ a = 256 * 2 ^ b` exactly when `a = b`. -/
private theorem sheetColumns_eq_iff (a b : ℕ) : 256 * 2 ^ a = 256 * 2 ^ b ↔ a = b := by
  constructor
  · intro h
    exact Nat.pow_right_injective (le_refl 2) (Nat.eq_of_mul_eq_mul_left (by norm_num) h)
  · rintro rfl
    rfl

/-- **The trace columns of a table are the trace width** exactly when the table's trace sheet
exponent is the shape's native sheet exponent.

How to read it: `view.traceColumns` is $256 \cdot 2^{\log P_T}$, and `traceWidth s` is
$256 \cdot 2^{\text{nativeLogSheets}}$. Rust passes the layout's sheets as $\log P_T$.
`stages/reduce/cycles/family/hosted.rs::FamilyMember::trace_columns`,
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs:314` (`layout().log_sheets()`) -/
theorem traceWidth_eq_traceColumns_iff (s : Shape) {admitted : Verifier.Admitted}
    {O : OracleBundle} (view : Reduce.Cycles.TableView admitted O) :
    view.traceColumns = traceWidth s ↔
      view.logTraceSheets =
        s.core.placement.nativeLogSheets s.core.logKBytecode s.core.logKRam.toNat :=
  sheetColumns_eq_iff _ _

/-- **The committed columns of a table are the trace width** exactly when the table's committed
sheet exponent is the shape's native sheet exponent, that is, when the table does not grow.
`stages/reduce/cycles/family/hosted.rs::FamilyMember::committed_columns` -/
theorem traceWidth_eq_committedColumns_iff (s : Shape) {admitted : Verifier.Admitted}
    {O : OracleBundle} (view : Reduce.Cycles.TableView admitted O) :
    view.committedColumns = traceWidth s ↔
      view.logCommittedSheets =
        s.core.placement.nativeLogSheets s.core.logKBytecode s.core.logKRam.toNat :=
  sheetColumns_eq_iff _ _

/-- **A growing table has more committed columns than the trace width.** Suppose the table's
trace sheets are the native ones and its committed sheets are more. Then its committed columns
are strictly more than `traceWidth s`.

Why each premise is there: `hTrace` fixes the trace sheets to the shape's native sheets, as
Rust does. `hGrows` says the table grows, which Rust's `grows` tests.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/hosted.rs::FamilyMember::grows` -/
theorem traceWidth_lt_committedColumns (s : Shape) {admitted : Verifier.Admitted}
    {O : OracleBundle} (view : Reduce.Cycles.TableView admitted O)
    (hTrace : view.logTraceSheets =
      s.core.placement.nativeLogSheets s.core.logKBytecode s.core.logKRam.toNat)
    (hGrows : view.logTraceSheets < view.logCommittedSheets) :
    traceWidth s < view.committedColumns := by
  have h := Nat.pow_lt_pow_right (by norm_num : 1 < 2) (hTrace ▸ hGrows)
  show 256 * 2 ^ _ < 256 * 2 ^ view.logCommittedSheets
  omega

end BinaryJoltQed.Piop.Composition.Full.Spine
