import BinaryJoltQed.Piop.Binary.Proofs.Canonical
import BinaryJoltQed.Piop.Composition.Full.Spine.CarrylessSlots

/-!
# The Xgf128 product in the add-on slots

The Xgf128 product is the binary product of kind `gf128`. It runs the same five stages as the
carry-less product (`Spine/CarrylessSlots.lean`): the outer batch, the gather draw, the cycle join,
the record draw and the bytecode batch. This file puts its parts into the four exchanges and the
member lists of `SlotContents`, as that file does for Zbc.

Two facts set Xgf128 apart, both from `RegisteredProduct::prepare`
(`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs:118`).
* The record reduction has a write term: the record draw has one more linear coefficient, and the
  input claim adds that coefficient times the high increment of `memory.value`
  (`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs:150`).
* The view is of kind `gf128`, so its residual is the field product equation of
  `Constraints.Run.GfProductHolds` (`crates/binary-jolt-verifier/src/bitz/bridge/gf.rs::roles`).

`gatedContents` empties all of it where the Xgf128 flag is off or the Xgf128 family has no
records, as for Zbc (`CarrylessParts.runs`).

## Main definitions

* `GfParts`: what the slots read from the host and the parts that no module defines.
* `GfParts.ProductsHold`: every live record of a typed reading satisfies `GfProductHolds`.
* `GfParts.contents`: the Xgf128 product's contents where its flag is on.
* `GfParts.semantics`: its identities, the relation of the binary component and its typed reading.
* `GfParts.slots`: the Xgf128 product as an `ExtensionSlots` value.

## Main results

* `GfParts.productsHold_of_relation`: the component's relation gives the typed reading.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Spine

open Interactive Interaction PFunctor
open Spec.Full.Epoch1 (Shape)
open Schedule (Addon familyOccupied)
open Router.Cycles.Join (Provider)
open Verifier.Transcript (F128)
open Constraints.Run (GfRecord GfSources GfProductHolds)
open BinaryJoltQed.Piop.Binary (BinaryView DigitPointer drawStep productMember productShape)

/-- **What the Xgf128 slots read from the host, and the parts no module defines.** The fields are
those of `CarrylessParts`, with the record draw of a reduction with a write term, and one more:
`view_kind`, the view is of kind `gf128`.

Why `view_kind`: the product roles of the view are those of the record class. Only the `gf128`
roles make the residual the field product equation.
`crates/binary-jolt-verifier/src/bitz/bridge/gf.rs::roles` -/
structure GfParts (H : HostObjects) where
  /-- The Xgf128 view on the committed data. -/
  view : (s : Shape) → BinaryView (H.Bundle s)
  /-- The view has the shape's trace exponent. -/
  view_logT : ∀ s, (view s).logT = s.core.logT
  /-- The view is of kind `gf128`. -/
  view_kind : ∀ s, (view s).kind = .gf128
  /-- The committed digits of the record pointers. -/
  digits : (s : Shape) → DigitPointer (H.Bundle s) (view s).logT
  /-- The straddle flags `load` and `store` of the native openings. -/
  straddle : Shape → Bool × Bool
  /-- **The provider's fixed record pointer**, public as in `CarrylessParts.pointer`. -/
  pointer : (s : Shape) → H.Instance s → ℕ → ℕ
  /-- The product's point $\tau$ among the host's draws of `spartan.outer`. -/
  productTau : (s : Shape) → H.Draws s .outer → Fin (view s).logRecords → F128
  /-- The product's outputs of `spartan.outer`, read before `router.slots`. -/
  outerReport : (s : Shape) → H.Draws s .beforeSlots → OuterReport (view s).logRecords
  /-- The host's transcript after the gather draw. -/
  afterGather : (s : Shape) → H.Transcript s → GatherDraw (view s).logRecords → H.Transcript s
  /-- The number of column reads after `router.cycles`. -/
  reads : Shape → ℕ
  /-- The result of the reads exchange. -/
  Counted : Shape → Type
  /-- **The reads exchange after `router.cycles`**: the count, the advice check and the read
  coefficients. No module defines it as a script. -/
  productReads : (s : Shape) → H.Instance s → H.Transcript s → H.Draws s .afterCycles →
    StageExchange (H.Bundle s) (H.Route s) (Counted s × H.Transcript s)
      (productReadsProtocolSpec (reads s))
  /-- The values that the host reads from the reads exchange. -/
  countExports : (s : Shape) → Counted s → List (H.CycleExport s)
  /-- The host's values that the record member reads, at `memory.bytecode`. Its input carries
  the high increment. -/
  joined : (s : Shape) → H.Draws s .bytecode →
    JoinedReport (view s).logT (view s).kind.sources.length
  /-- The host's transcript after the record draw. -/
  afterRecords : (s : Shape) →
    H.Transcript s → (Fin ((view s).recordDrawCount (digits s) true) → F128) → H.Transcript s
  /-- The record member's tensor claims over the table of `reduce.cycles`. -/
  cycleClaims : (s : Shape) → (i : H.Instance s) → GatherDraw (view s).logRecords →
    (Fin ((view s).recordDrawCount (digits s) true) → F128) → H.Draws s .reduce →
    List (Reduce.Cycles.TensorClaim (H.table s))
  /-- The ledger rows of the registration. -/
  gatherEvents : Shape → List Ledger.Full.Event
  /-- The ledger rows of the record preparation. -/
  recordEvents : Shape → List Ledger.Full.Event

namespace GfParts

variable {H : HostObjects} (C : GfParts H)

/-- **The record reduction of a gather draw**, with the write term. -/
abbrev records (s : Shape) (g : GatherDraw (C.view s).logRecords) :
    Binary.RecordReduction (H.Bundle s) :=
  (C.view s).records (C.digits s) true g.rho g.sigma g.lambdas

/-- **The registration exchange** (`gatherDraws`), closing when the Xgf128 gather closes the
slot inputs.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::register` -/
def gatherExchange (s : Shape) (t : H.Transcript s) (v : H.Draws s .beforeSlots) :
    StageExchange (H.Bundle s) (H.Route s) (GatherDraw (C.view s).logRecords × H.Transcript s)
      (gatherSpec (C.view s).logRecords (gatherCloses s .gf)) :=
  gatherDraws (C.outerReport s v) (C.afterGather s t) (gatherCloses s .gf)

/-- **The record preparation.** It draws the record vector, with the write coefficient. The route
plays no part.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::prepare` -/
def recordExchange (s : Shape) (t : H.Transcript s) :
    StageExchange (H.Bundle s) (H.Route s)
      ((Fin ((C.view s).recordDrawCount (C.digits s) true) → F128) × H.Transcript s)
      (recordSpec ((C.view s).recordDrawCount (C.digits s) true)) where
  uniform := inferInstance
  protocol _ :=
    (drawStep (O := H.Bundle s) (Fin ((C.view s).recordDrawCount (C.digits s) true) → F128)
      ()).bind fun draws => Choreo.done (draws, C.afterRecords s t draws) (OracleMap.id _)
  public_eq _ _ := rfl

/-- **The advice term of the Xgf128 product** at the cycle point `r`: the number of live records,
each weighted by the cube weight of its committed cycle at `r`.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::residual`,
`stages/router/cycles/ports/coverage.rs::check_port_advice_coverage` -/
def adviceCount (s : Shape) (d : (H.Bundle s).Data) (r : Fin s.core.logT → F128) : F128 :=
  ∑ record ∈ Finset.range (C.view s).live,
    Integer.cubeWeight (fun j => r (Fin.cast (C.view_logT s) j)) ((C.view s).pointer d record)

/-- **The Xgf128 provider of the cycle join**, at the gather draw `g` and the instance's fixed
pointer. -/
def provider (s : Shape) (i : H.Instance s) (g : GatherDraw (C.view s).logRecords) :
    Provider (H.Bundle s) s.core.logT :=
  C.view_logT s ▸ (C.view s).binaryProvider (C.straddle s).1 (C.straddle s).2 g.rho g.tau
    (BinaryView.gatheredValues g.values) g.lambdas (C.pointer s i)

/-- **The Xgf128 product's slot contents where its flag is on.** -/
def contents : SlotContents H where
  spec s
    | .beforeOuter => OracleProtocolSpec.done
    | .beforeSlots => gatherSpec (C.view s).logRecords (gatherCloses s .gf)
    | .afterCycles => productReadsProtocolSpec (C.reads s)
    | .beforeBytecode => recordSpec ((C.view s).recordDrawCount (C.digits s) true)
  specUniform _
    | .beforeOuter => inferInstance
    | .beforeSlots => gatherSpec_uniform _ _
    | .afterCycles => inferInstance
    | .beforeBytecode => inferInstance
  Early _ := Unit
  beforeOuter _ _ t _ := .skip ((), t)
  outerMembers s _ _ v :=
    [⟨productShape (C.view s).logRecords, productMember (C.view s) (C.productTau s v), 0⟩]
  Registered s := GatherDraw (C.view s).logRecords
  beforeSlots s _ _ t v := C.gatherExchange s t v
  closingDraw _ _ := none
  registrations s i _ g := .provider (C.provider s i g)
  adviceCount s _ d r := C.adviceCount s d r
  portIds _ := []
  Certified := C.Counted
  afterCycles s i _ _ t v := C.productReads s i t v
  cycleExports := C.countExports
  Recorded s := Fin ((C.view s).recordDrawCount (C.digits s) true) → F128
  beforeBytecode s _ _ _ _ t _ := C.recordExchange s t
  portAddresses _ _ := []
  bytecodeMembers s _ _ g _ draws v :=
    [⟨(C.records s g).shape,
      (C.records s g).member (C.joined s v).bitPoint (C.joined s v).cyclePoint
        (C.joined s v).writePoint draws,
      (C.records s g).inputClaim draws (C.joined s v).input⟩]
  cycleClaims s i _ g _ draws v := C.cycleClaims s i g draws v
  events s
    | .beforeOuter => []
    | .beforeSlots => C.gatherEvents s
    | .afterCycles => productReadsEvents .gf (C.reads s)
    | .beforeBytecode => C.recordEvents s

/-- **Every live record satisfies the field product equation**, for every typed reading of the
committed columns. A typed reading assigns each live record a typed record and its trace sources
such that the view's columns are those words (`Binary.BinaryView.GfColumns`). Then each live
record satisfies $A \cdot B + P + X^{64} h = 0$ with the roles of its class.
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::terminal` -/
def ProductsHold (s : Shape) (d : (H.Bundle s).Data) : Prop :=
  ∀ (records : ℕ → GfRecord) (sources : ℕ → GfSources),
    (∀ record < (C.view s).live,
      (C.view s).GfColumns d record (records record) (sources record)) →
      ∀ record < (C.view s).live, GfProductHolds (sources record) (records record)

/-- **The component's relation gives the typed reading.** This is
`Binary.BinaryView.gfHolds_of_relation` at the Xgf128 view. -/
theorem productsHold_of_relation {s : Shape} {d : (H.Bundle s).Data}
    (h : (C.view s).Relation (C.digits s) d) : C.ProductsHold s d := fun records sources cols =>
  (C.view s).gfHolds_of_relation (C.digits s) (C.view_kind s) d records sources cols h

/-- **Replay for Xgf128**: where Xgf128 is on, the core identities and the component's relation
make the Xgf128 steps valid on the decoded run. No module proves it yet, so the slots take it as a
premise, as the carry-less slots do. -/
abbrev Replay : Prop :=
  ∀ s, Addon.xgf128.enabled s.configuration = true → ∀ i d, H.CoreIdentities s i d →
    (C.view s).Relation (C.digits s) d →
      AddonStepValid H.sup .xgf128 (H.semantic s i d) (H.decodeRun s i d)

/-- **The identities of the Xgf128 product**: where Xgf128 is on, the relation of the binary
component holds on the committed data, and so every live record satisfies the field product
equation (`ProductsHold`). The relation says more: each live record names an advice row of its
class, and the digits encode the pointers.

Why `replay` is a premise, and why it reads only the relation: no module proves that these
identities make the Xgf128 steps valid on the decoded run, and the relation implies the product
equations (`productsHold_of_relation`).
`crates/binary-jolt-verifier/src/bitz/bridge/gf.rs::register`,
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::prepare` -/
def semantics
    (replay : C.Replay) :
    ExtensionSemantics H where
  addon := .xgf128
  Identities s _ d := Addon.xgf128.enabled s.configuration = true →
    (C.view s).Relation (C.digits s) d ∧ C.ProductsHold s d
  identities_of_disabled _ _ _ off on := absurd (off.symm.trans on) Bool.false_ne_true
  replay s on i d core ids := replay s on i d core (ids on).1

/-- **Where the Xgf128 slots run**: Xgf128 is on and the Xgf128 family has records.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`, `:210-217`,
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles`, `:751` -/
def runs (s : Shape) : Bool :=
  Addon.xgf128.enabled s.configuration && familyOccupied s .gfMultiply

/-- **The Xgf128 product as add-on slots.** Its contents are `contents` where the slots run
(`runs`) and nothing elsewhere. -/
def slots
    (replay : C.Replay) :
    ExtensionSlots H where
  semantics := C.semantics replay
  contents := gatedContents runs C.contents
  disabled_empty s off := gatedContents_empty _ C.contents s <| by
    rw [runs, show Addon.xgf128.enabled s.configuration = false from off, Bool.false_and]

end GfParts

end BinaryJoltQed.Piop.Composition.Full.Spine
