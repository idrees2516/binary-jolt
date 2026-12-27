import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.ShapeAddons

/-!
# The M record member of a shape's reserved table

The M add-on hosts one record member at a reserved M table: the record check of the M bridge.
Its degrees are those of the ledger's bridge plan, whose record dimension is the logarithm of the
reserved ranks, rounded up, and whose pointer digits are the balanced widths of the reservation's
pointer chunks over the trace bits (`Shape.mWindows`).

This file builds the member from a bridge view registered on the shape's M reservation
(`ReservedBridge`): its record table has the reservation's ranks and its pointer has the
reservation's digit widths. The ledger's dimensions then follow (`ReservedBridge.records`,
`ReservedBridge.digitCount`), and the member is a member of the shape's table
(`ReservedBridge.tableMember`) with no premise on its dimensions.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::register_integer`

## Main definitions

* `ReservedBridge`: a bridge view and pointer certificate registered on an M reservation.
* `ReservedBridge.member`, `ReservedBridge.tableMember`: the M record member it gives.

## Main results

* `ReservedBridge.records`, `ReservedBridge.digitCount`: the bridge has the ledger's dimensions.
* `ledgerBase_reserved`: the reserved bridge plan of the shape.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Verifier.Transcript
open Integer.Bridge (BridgeView PointerCertificateView)
open Spec.Full.Epoch1 (Shape)
open Protocol.Layout (balancedWidths)
open Epoch1.CrossingRegistration.AdmittedShape (bridgeOf)

variable {O : OracleBundle} {S : Type}

/-- **A bridge view registered on an M reservation.** The coverage registration reads the record
table from the reservation, so the table has its ranks. The pointer of the M records has one
digit per pointer chunk of the reservation, balanced over the `logT` trace bits.

How to read it: `ranks` and `widths` are what Rust's registration fixes for the M placement.
Lean builds no bridge view from a full shape yet: `Integer.Bridge.BridgeView` admits only RV64I
with M and Zicclsm (`BridgeView.configured`), while Rust registers the M bridge under every
configuration with M. The epoch-1 reader proves the same two facts for its bridge
(`IntegerReading.ranks`, `IntegerReading.digits`).
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::register_integer`,
`crates/binary-jolt-arith/src/integer/placement.rs::RecordPlacement::pointer` -/
structure ReservedBridge (O : OracleBundle) (logT : ℕ) (reservation : Spec.IntegerPlacement) where
  /-- The M table's bridge view. -/
  view : BridgeView O
  /-- The M pointer's certificate. -/
  certificate : PointerCertificateView view
  /-- The record table has the reservation's ranks. -/
  ranks : view.registration.placement.ranks = reservation.ranks
  /-- The pointer digits have the reservation's balanced widths. -/
  widths : List.ofFn view.pointer.width = balancedWidths logT reservation.pointerChunks

namespace ReservedBridge

variable {logT : ℕ} {reservation : Spec.IntegerPlacement}
  (b : ReservedBridge O logT reservation)

/-- **The bridge has the reservation's record dimension**: the logarithm of the ranks, rounded
up, as the record table rounds its ranks to a power of two. -/
theorem records : b.view.logRecords = Nat.clog 2 reservation.ranks :=
  b.view.registration.placement.height.trans (congrArg (Nat.clog 2) b.ranks)

/-- **The pointer has one digit per balanced width of the reservation.** -/
theorem digitCount :
    b.certificate.digitCount = (balancedWidths logT reservation.pointerChunks).length := by
  rw [← b.widths, List.length_ofFn]

/-- **The M record member of a registered bridge**, at the bridge plan of the shape's record
windows. The data fields are what the earlier stages hand the batch: the gather weights, the word
bit point, the cycle point, the pointer draws and the target.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (`cycles.integer`) -/
def member {s : Shape} {plan : Spec.BitzPlan} (b : ReservedBridge O s.logT reservation)
    (weights : S → Fin b.view.sourceCount → Fin (2 ^ b.view.logRecords) →
      Fin (2 ^ Integer.Bridge.wordBits) → F128)
    (bitPoint : S → Fin Integer.Bridge.wordBits → F128)
    (cyclePoint : S → Fin b.view.logT → F128)
    (draws : S → Fin (Integer.Bridge.pointerDrawCount b.view b.certificate) → F128)
    (target : S → F128) :
    MRecordMember O S (bridgeOf (s.mWindows reservation plan)) where
  view := b.view
  certificate := b.certificate
  records := b.records
  digitCount := b.digitCount
  weights := weights
  bitPoint := bitPoint
  cyclePoint := cyclePoint
  draws := draws
  target := target

end ReservedBridge

/-- **The reserved bridge plan of a shape** is that of its record windows, when the placement
reserves M records and the planner selects a plan. -/
theorem ledgerBase_reserved {s : Shape} {reservation : Spec.IntegerPlacement}
    {plan : Spec.BitzPlan} (integer : s.core.placement.integer = some reservation)
    (bitz : s.core.bitzPlan = some plan) :
    s.ledgerBase.reserved = some (bridgeOf (s.mWindows reservation plan)) := by
  simp only [Ledger.Epoch1.ReplayShape.reserved, Spec.Full.Epoch1.Shape.ledgerBase,
    Spec.Full.Epoch1.Shape.mTable, integer, bitz]

/-- **The M member of the shape's reserved table**, from a record member at the bridge plan of
its record windows. With `ReservedBridge.member` it takes no premise on dimensions. -/
def ReservedBridge.tableMember {s : Shape} {reservation : Spec.IntegerPlacement}
    {plan : Spec.BitzPlan} (integer : s.core.placement.integer = some reservation)
    (bitz : s.core.bitzPlan = some plan)
    (member : MRecordMember O S (bridgeOf (s.mWindows reservation plan))) :
    MTableMember O S s.ledgerBase.reserved :=
  cast (congrArg (MTableMember O S) (ledgerBase_reserved integer bitz).symm) member

end BinaryJoltQed.Piop.Composition.Full
