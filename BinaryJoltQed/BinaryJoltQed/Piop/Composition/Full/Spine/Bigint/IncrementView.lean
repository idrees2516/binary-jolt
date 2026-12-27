import BinaryJoltQed.Piop.Binary.Proofs.ScatteredHigh
import BinaryJoltQed.Piop.Composition.Full.Spine.Bigint.Increment
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Columns

/-!
# The Xbigint increment read from one bridge view

The increment read of the record phase (`BigintParts.incrementColumns`) reads sheet zero of the
committed `Bits` table through a pointer layout. Every Xbigint class's pointer reads the one
commitment of the host, which the bits reduction sees through the bridge's view
(`Integer.Bridge.BridgeView`): its committed table `Integer.Bridge.committedTable` holds the
trace columns on sheet zero
(`crates/binary-jolt-verifier/src/stages/reduce/cycles/family.rs::TensorRead::lifted`). This file
states that a layout reads the view's cells, and shows that the bits reduction's check of the
increment's column claim (`bridge_columns`) gives the record phase's end claim on the increment
(`incrementClaim_holds_iff`) at the cycle stage's point.

## Main definitions

* `BigintParts.ReadsView`: a pointer layout reads the trace cells of the view's commitment.

## Main results

* `BigintParts.incrementColumns_eq_of_readsView`: two layouts that read the view give the same
  increment read, so any class's layout serves.
* `BigintParts.increment_of_bridge`: the bits reduction's check of the increment's column claim
  gives $\gamma \cdot \mathrm{inc} = \gamma \cdot \mathrm{inc}^*$ at the cycle point $r_3$.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Spine.BigintParts

open Interactive Verifier.Transcript
open Integer (multilinearAt)
open Integer.Bridge (wordBits PointerLayout BridgeRead BridgeView bridgeColumnClaim
  committedTable)
open Reduce.Cycles (StageInput termsSum addedClaimTerms sheetZero pointOf)

variable {O : OracleBundle} {logRecords : ℕ}

/-- **The layout reads the trace cells of the view's commitment**: on every data its sheet-zero
cells are those of the view's pointer layout, which the bits reduction checks. Every Xbigint
class's pointer reads the host's one commitment.
`crates/binary-jolt-verifier/src/bitz/bridge/reads.rs::ReadPlan::column_claim`
(its `Read::Inc` arm) -/
def ReadsView (view : BridgeView O) (layout : PointerLayout O view.logT logRecords) : Prop :=
  ∀ data, traceBit layout data = traceBit view.pointer data

/-- The view's own pointer layout reads its cells. -/
theorem readsView_pointer (view : BridgeView O) : ReadsView view view.pointer :=
  fun _ => rfl

/-- **Two layouts that read the view give the same increment read**: the read depends on the
trace cells alone. -/
theorem incrementColumns_eq_of_readsView {view : BridgeView O} {logRecords' : ℕ}
    {layout : PointerLayout O view.logT logRecords}
    {layout' : PointerLayout O view.logT logRecords'} (reads : ReadsView view layout)
    (reads' : ReadsView view layout') (data : O.Data) (bitPoint : Fin wordBits → F128)
    (cycle : Fin view.logT → F128) :
    incrementColumns layout data bitPoint cycle = incrementColumns layout' data bitPoint cycle := by
  simp only [incrementColumns, reads data, reads' data]

/-- The view's committed trace row is its pointer's trace cells, on sheet zero. -/
theorem sheetZero_traceRow (view : BridgeView O) (data : O.Data) (j : Fin (2 ^ view.logT))
    (y : Fin 256) :
    sheetZero ((committedTable view).traceRow data j) y = traceBit view.pointer data j y := by
  have first (row : Fin 256 → F128) (column : Fin 256) : sheetZero row column = row column := by
    simp only [sheetZero, dite_eq_left column.isLt]
  exact first _ y

/-- **A column functional at the cycle point, read through a layout of the view, is the bits
reduction's sum over the committed trace rows.** -/
theorem multilinearAt_eq_rows {view : BridgeView O} {layout : PointerLayout O view.logT logRecords}
    (reads : ReadsView view layout) (data : O.Data) (weight : Fin 256 → F128)
    (cycle : Fin view.logT → F128) :
    (multilinearAt cycle fun j => ∑ y, weight y * traceBit layout data j y) =
      ∑ j, Protocol.eq cycle (Protocol.bits j) *
        ∑ y, weight y * sheetZero ((committedTable view).traceRow data j) y := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Binary.eq_bits_eq_cubeWeight, reads data]
  simp only [sheetZero_traceRow]

/-- **The bits reduction's check of the increment's column claim gives the record phase's end
claim on the increment.** If the bits reduction accepts the increment's column claim
(`bridgeColumnClaim` of the one increment read at coefficient $\gamma$ and value
$\mathrm{inc}$) on the committed trace rows at the cycle point $r_3$ (`bridge_columns`), then
$\gamma \cdot \mathrm{inc} = \gamma \cdot \mathrm{inc}^*$ for the true read $\mathrm{inc}^*$
through any layout that reads the view (`incrementClaim_holds_iff`): the end claim of
`records_checkedAt_increment`.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles`, `:746`
(`increment_claim`), `crates/binary-jolt-verifier/src/bitz/bridge/reads.rs::ReadPlan::column_claim`
-/
theorem increment_of_bridge (view : BridgeView O) (record : StageInput view.admitted)
    (data : O.Data) {layout : PointerLayout O view.logT logRecords}
    (reads : ReadsView view layout) (bitPoint : Fin wordBits → F128) (gamma inc : F128)
    (checked : ∀ claim ∈ bridgeColumnClaim ![BridgeRead.increment] bitPoint ![gamma] ![inc],
      termsSum ((committedTable view).traceRow data) (addedClaimTerms record ![claim] ![1]) =
        claim.value) :
    gamma * inc = gamma * incrementColumns layout data bitPoint (pointOf record.r₃) :=
  (incrementClaim_holds_iff layout data bitPoint _ gamma inc).mp fun claim mem =>
    (bridge_columns view record data claim (checked claim mem)).trans
      (multilinearAt_eq_rows reads data claim.columnWeight _).symm

end BinaryJoltQed.Piop.Composition.Full.Spine.BigintParts
