import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Derived
import BinaryJoltQed.Piop.Composition.Full.Spine.CycleTable
import BinaryJoltQed.Spec.Full.Proofs.Registration

/-!
# The ledger's cycle dimensions are those of the full table

The full configuration builds two objects that fix the cycle dimensions of a shape `s`: the
committed table `Spine.fullTable s`, which the cycle stages read, and the ledger shape
`s.ledgerShape inputs`, which prices them. This file proves that the two agree.

* The trace exponent: the ledger's is `s.logT`, the exponent of the full table. A cycle stage or
  a table view over an admitted statement prices at the ledger exactly when the statement's
  $\log T$ is the shape's. Rust reads both from the one header: the rounds of the cycle batch are
  `checked.log_T()`.
* The committed sheets are equal, and the ledger grows exactly when the table does, at every
  shape.
* The trace sheets are equal exactly when the native sheets fit in the committed sheets. Header
  admission gives that inclusion. The shape's index checks alone (`Shape.Admitted`) do not
  contain it: Rust checks it in the placement and again when the cycle reduction draws.

## Main statements

* `admitted_logT_eq`: an admitted statement at the shape's trace exponent has the ledger's.
* `ledgerShape_logCommittedSheets`, `ledgerShape_grows`: the committed sheets and the growth
  test are the full table's.
* `fullTable_logTraceSheets_eq_iff`: the exact condition for the trace sheets.
* `ledgerShape_logSheets_of_headerAdmitted`: under header admission the trace sheets are the
  full table's.
-/

namespace BinaryJoltQed.Piop.Composition.Full

open Spec.Full.Epoch1 (Shape LedgerInputs)
open Spine (fullTable)

variable (s : Shape) (inputs : LedgerInputs)

/-! ### The trace exponent -/

/-- **The ledger's trace exponent is the full table's.** The full table is indexed by
`s.core.logT`, and the ledger base takes `s.logT`, the same number.
`verifier/lanes.rs::RouterSession::cycle_batch` (`read_cycles` through `cycle_batch`:
one round per bit of `checked.log_T()`) -/
theorem ledgerShape_logT : (s.ledgerShape inputs).base.logT = s.core.logT :=
  rfl

/-- **An admitted statement at the shape's trace exponent has the ledger's.** This is the
premise `admitted.logT = full.base.logT` of the cycle pricing at `full := s.ledgerShape inputs`.
The premise `logT` is the weakest that gives it, and it is also the condition under which the
full table, indexed by `s.core.logT`, is a table view at `admitted`. For a cycle stage, take
`admitted := stage.admitted`.
`crates/binary-jolt-verifier/src/statement.rs::CheckedInputs::log_T` (the header's
exponent), `crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::cycle_batch`, `:669`
(the cycle rounds) -/
theorem admitted_logT_eq {admitted : Verifier.Admitted} (logT : admitted.logT = s.logT) :
    admitted.logT = (s.ledgerShape inputs).base.logT :=
  logT

/-! ### The sheets -/

/-- **The ledger's committed sheets are the full table's**, the placement's exponent.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs:313`
(`placement().log_committed_sheets()`) -/
theorem ledgerShape_logCommittedSheets :
    (s.ledgerShape inputs).base.logCommittedSheets = (fullTable s).logCommittedSheets :=
  rfl

/-- **The ledger grows exactly when the full table does**, given a family member. This holds at
every shape: the ledger compares the native sheets with the committed ones, and so does the
table's growth test (`Spine.fullTable_grows`).
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/hosted.rs::FamilyMember::grows` -/
theorem ledgerShape_grows :
    (s.ledgerShape inputs).grows =
      ((s.ledgerShape inputs).familyReduction && (fullTable s).grows) := by
  rw [Spine.fullTable_grows]
  rfl

/-- **The full table's trace sheets are the native sheets exactly when these fit** in the
committed sheets. Otherwise the table caps them at the committed sheets, and the ledger, which
takes the native sheets, differs from the table.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/hosted.rs::FamilyMember::draw_admitted`
(the rejection) -/
theorem fullTable_logTraceSheets_eq_iff :
    (fullTable s).logTraceSheets =
        s.core.placement.nativeLogSheets s.logKBytecode s.logKRam.toNat ↔
      s.core.placement.nativeLogSheets s.logKBytecode s.logKRam.toNat ≤ s.placement.logSheets :=
  min_eq_left_iff

/-- **The ledger's trace sheets are the full table's when the native sheets fit.** -/
theorem ledgerShape_logSheets
    (fits : s.core.placement.nativeLogSheets s.logKBytecode s.logKRam.toNat ≤
      s.placement.logSheets) :
    (s.ledgerShape inputs).base.logSheets = (fullTable s).logTraceSheets :=
  (Spine.fullTable_logTraceSheets s fits).symm

/-- The projected placement has the full placement's native sheets: both count the columns of
the same chunk widths. -/
theorem core_nativeLogSheets :
    s.core.placement.nativeLogSheets s.logKBytecode s.logKRam.toNat =
      s.placement.native.logSheets s.logKBytecode s.logKRam.toNat := by
  simp only [Shape.core, Spec.Placement.nativeLogSheets, BinaryJoltQed.Full.NativeLayout.logSheets,
    BinaryJoltQed.Full.clog2_eq_clog, BinaryJoltQed.Full.NativeLayout.usedColumns,
    BinaryJoltQed.Full.NativeLayout.widths, Spec.Placement.widths, Spec.Full.Epoch1.basePlacement,
    Protocol.Layout.width]
  rfl

/-- **Header admission fits the native sheets in the committed sheets.** The admitted placement
holds the native sheets (`PlacementAdmitted.sheets`): Rust's allocation starts at the layout's
sheets and only adds sheets.
`crates/binary-jolt-arith/src/family/segments.rs:377` (`Placement::allocate_until`),
`crates/binary-jolt-arith/src/family/segments.rs:425` (the added sheet) -/
theorem nativeLogSheets_le_of_headerAdmitted {mirrors : BinaryJoltQed.Full.Epoch1.Mirrors}
    (admitted : s.HeaderAdmitted mirrors) :
    s.core.placement.nativeLogSheets s.logKBytecode s.logKRam.toNat ≤ s.placement.logSheets :=
  (core_nativeLogSheets s).trans_le admitted.placementValid.sheets

/-- **Under header admission the ledger's trace sheets are the full table's.** -/
theorem ledgerShape_logSheets_of_headerAdmitted {mirrors : BinaryJoltQed.Full.Epoch1.Mirrors}
    (admitted : s.HeaderAdmitted mirrors) :
    (s.ledgerShape inputs).base.logSheets = (fullTable s).logTraceSheets :=
  ledgerShape_logSheets s inputs (nativeLogSheets_le_of_headerAdmitted s admitted)

end BinaryJoltQed.Piop.Composition.Full
