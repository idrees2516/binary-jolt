import BinaryJoltQed.Piop.Binary.Defs.Component
import BinaryJoltQed.Piop.Binary.Defs.Product
import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.LedgerBase
import BinaryJoltQed.Piop.Composition.Full.Interface.AddonPricing
import BinaryJoltQed.Piop.Composition.Full.Spine.Gated

/-!
# The carry-less product in the add-on slots

The carry-less product (Zbc) is the binary product of kind `carryless`. Its component
(`Piop/Binary`) proves it as one segment of the verifier: the outer batch, the gather draw, the
cycle join, the record draw and the bytecode batch. This file puts its parts into the four
exchanges and the member lists of `SlotContents`.

* `spartan.outer`: the product member `productMember` at the host's point $\tau$, target zero.
* Before `router.slots` (`productRegistration`): one draw of $\sigma$ and $\lambda$. When the
  carry-less gather closes the slot inputs, that draw also holds the slot lane pair, and a second
  draw holds the two slot multipliers.
* `router.slots`: one provider, `binaryProvider`, at the gather draw.
* After `router.cycles` (`productReads`): the count message and the read coefficients.
* Before `memory.bytecode` (`productPreparation`): the record draw.
* `memory.bytecode`: the record member, with target `inputClaim`.
* The advice term is the live-record count at the cycle point, as `traceLanguage` states it.

`gatedContents` empties all of it where the Zbc flag is off or the carry-less family has no
records: the verifier registers a product only for a product endpoint in the proof
(`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`, `:210-217`), and reads
its cycles only for a registered product
(`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles`, `:751`).

## What the slots cannot compute

The host objects leave the transcript, the draws and the exported values abstract. So the
parts `CarrylessParts` take the readers of the host's draws and the transcript after each draw.
Three more fields are parameters because no module defines them over the host's table.

* `pointer`: the provider's fixed record pointer. `registrations` reads no data and no route.
* `productReads`: the exchange after `router.cycles`, as a script with its advice check.
* `cycleClaims`: the record member's tensor claims over the table of `reduce.cycles`.

## Main definitions

* `gatherSpec`, `gatherDraws`: the registration's draws, shared with the Xgf128 product.
* `CarrylessParts`: what the slots read from the host and the parts that no module defines.
* `carrylessContents`: the carry-less product's contents where its flag is on.
* `carrylessSemantics`: its identities, the relation of the binary component.
* `carrylessSlots`: the carry-less product as an `ExtensionSlots` value.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Spine

open Interactive Interaction PFunctor
open Spec.Full.Epoch1 (Shape)
open Schedule (Addon familyOccupied)
open Router.Cycles.Join (Provider)
open Verifier.Transcript (F128)
open Integer.Bridge (wordBits)
open BinaryJoltQed.Piop.Binary (BinaryView DigitPointer RecordInput drawStep productMember
  productShape)

/-- **The host's outputs of `spartan.outer` that the carry-less product reads**: its zero-check
point $\tau$, its product endpoint $\rho$ and its reported values $a, b, v, h$.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::outer_stream`
(the product endpoints) -/
structure OuterReport (logRecords : ℕ) where
  /-- The zero-check point $\tau$. -/
  tau : Fin logRecords → F128
  /-- The product endpoint $\rho$. -/
  rho : Fin logRecords → F128
  /-- The reported values $a, b, v, h$. -/
  values : Fin 4 → F128

/-- **The result of the carry-less registration**: the outer report with the membership point
$\sigma$ and the five claim coefficients $\lambda$.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::register` -/
structure GatherDraw (logRecords : ℕ) extends OuterReport logRecords where
  /-- The membership point $\sigma$. -/
  sigma : Fin logRecords → F128
  /-- The claim coefficients $\lambda$. -/
  lambdas : Fin 5 → F128

/-- **The gather draw from one vector**: its first `logRecords` elements are $\sigma$, the next
five $\lambda$. -/
def GatherDraw.ofVector {logRecords : ℕ} (outer : OuterReport logRecords)
    (x : Fin (logRecords + 5) → F128) : GatherDraw logRecords :=
  { outer with sigma := fun j => x (Fin.castAdd 5 j), lambdas := fun j => x (Fin.natAdd _ j) }

/-- **The host's values that the record member reads**: the word-bit point, the cycle point
$r_3$, the write point $r_5$ and the reduced claims. -/
structure JoinedReport (logT sources : ℕ) where
  /-- The word-bit point $r_{\mathrm{bit}}$. -/
  bitPoint : Fin wordBits → F128
  /-- The cycle point $r_3$. -/
  cyclePoint : Fin logT → F128
  /-- The write point $r_5$. -/
  writePoint : Fin logT → F128
  /-- The pushed weights, the count and the high increment. -/
  input : RecordInput sources

/-- **Whether the gather of `product` closes the slot inputs** at the shape `s`: it is the last
product gather and no crossing family follows it (`Ledger.Epoch1.ReplayShape.finalProduct`).
`crates/binary-jolt-verifier/src/grinding.rs::PlanEntry::binary_gathers` -/
def gatherCloses (s : Shape) (product : Ledger.Epoch1.Product) : Bool :=
  decide (s.ledgerBase.finalProduct = some product)

/-- **The protocol spec of a binary product's registration.** Rust draws $\sigma$ and $\lambda$ in
one phase of relation 0, priced at the sum of the two groups' losses, so the model draws them as
one vector of `logRecords + 5` elements. The closing gather's phase also accounts the slot lane
pair in that group and the two slot multipliers in a second group, which the slot reader draws
right after; the model draws them here, as a vector of `logRecords + 5 + 2` and one of 2.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::register`,
`crates/binary-jolt-verifier/src/grinding/phase.rs::PhaseGroups::binary_gather`,
`crates/binary-jolt-verifier/src/grinding/vector.rs::PhaseDraws::gather_lambdas` -/
def gatherSpec (logRecords : ℕ) : Bool → OracleProtocolSpec
  | false => FreeM.append
      (OracleProtocolSpec.challenge (Fin (logRecords + 5) → F128) OracleProtocolSpec.done)
      fun _ => OracleProtocolSpec.done
  | true => FreeM.append
      (OracleProtocolSpec.challenge (Fin (logRecords + 5 + 2) → F128) OracleProtocolSpec.done)
      fun _ => FreeM.append (OracleProtocolSpec.challenge (Fin 2 → F128) OracleProtocolSpec.done)
        fun _ => OracleProtocolSpec.done

/-- Every challenge of the registration is a uniform draw. -/
@[instance_reducible]
def gatherSpec_uniform (logRecords : ℕ) :
    (closing : Bool) → Choreo.HasUniformChallenges (gatherSpec logRecords closing)
  | false => by dsimp only [gatherSpec]; exact inferInstance
  | true => by dsimp only [gatherSpec]; exact inferInstance

/-- **The protocol spec of the record preparation**: one draw of the record vector. -/
abbrev recordSpec (drawCount : ℕ) : OracleProtocolSpec :=
  FreeM.append (OracleProtocolSpec.challenge (Fin drawCount → F128) OracleProtocolSpec.done)
    fun _ => OracleProtocolSpec.done

/-- **The registration exchange of a binary product.** It draws $\sigma$ and $\lambda$ as one
vector and returns them with the outer report `outer`. The closing gather also draws the slot
lane pair at the end of that vector and the two slot multipliers after it; the gather draw does
not keep them. The route plays no part.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::register` -/
def gatherDraws {O : OracleBundle} {R T : Type} {logRecords : ℕ} (outer : OuterReport logRecords)
    (after : GatherDraw logRecords → T) :
    (closing : Bool) →
      StageExchange O R (GatherDraw logRecords × T) (gatherSpec logRecords closing)
  | false =>
    { uniform := gatherSpec_uniform logRecords false
      protocol := fun _ =>
        (drawStep (O := O) (Fin (logRecords + 5) → F128) ()).bind fun x =>
          let g := GatherDraw.ofVector outer x
          Choreo.done (g, after g) (OracleMap.id _)
      public_eq := fun _ _ => rfl }
  | true =>
    { uniform := gatherSpec_uniform logRecords true
      protocol := fun _ =>
        (drawStep (O := O) (Fin (logRecords + 5 + 2) → F128) ()).bind fun x =>
          (drawStep (O := O) (Fin 2 → F128) ()).bind fun _ =>
            let g := GatherDraw.ofVector outer fun j => x (Fin.castAdd 2 j)
            Choreo.done (g, after g) (OracleMap.id _)
      public_eq := fun _ _ => rfl }

/-- **What the carry-less slots read from the host, and the parts no module defines.**

Read the fields in four groups.
* The component: the view `view` on the committed data, its digits and the straddle flags.
* Readers of the host's draws: `productTau`, `outerReport` and `joined`.
* The transcript after each own draw: `afterGather` and `afterRecords`. The host's transcript
  type is abstract, so the slot cannot compute it.
* Parts that no module defines: `pointer`, the reads exchange, `cycleClaims` and the ledger rows.

Why `view_logT`: the provider must serve the host's trace exponent. -/
structure CarrylessParts (H : HostObjects) where
  /-- The carry-less view on the committed data. -/
  view : (s : Shape) → BinaryView (H.Bundle s)
  /-- The view has the shape's trace exponent. -/
  view_logT : ∀ s, (view s).logT = s.core.logT
  /-- The committed digits of the record pointers. -/
  digits : (s : Shape) → DigitPointer (H.Bundle s) (view s).logT
  /-- The straddle flags `load` and `store` of the native openings. -/
  straddle : Shape → Bool × Bool
  /-- **The provider's fixed record pointer.** `binaryProvider` takes a pointer `ℕ → ℕ`. The
  slot `registrations` sees neither the committed data nor the route, so it is public here. -/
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
  /-- The host's values that the record member reads, at `memory.bytecode`. -/
  joined : (s : Shape) → H.Draws s .bytecode →
    JoinedReport (view s).logT (view s).kind.sources.length
  /-- The host's transcript after the record draw. -/
  afterRecords : (s : Shape) →
    H.Transcript s → (Fin ((view s).recordDrawCount (digits s) false) → F128) → H.Transcript s
  /-- The record member's tensor claims over the table of `reduce.cycles`. -/
  cycleClaims : (s : Shape) → (i : H.Instance s) → GatherDraw (view s).logRecords →
    (Fin ((view s).recordDrawCount (digits s) false) → F128) → H.Draws s .reduce →
    List (Reduce.Cycles.TensorClaim (H.table s))
  /-- The ledger rows of the registration and of the record preparation. -/
  gatherEvents : Shape → List Ledger.Full.Event
  /-- The ledger rows of the record preparation. -/
  recordEvents : Shape → List Ledger.Full.Event

namespace CarrylessParts

variable {H : HostObjects} (C : CarrylessParts H)

/-- **The record reduction of a gather draw.** Zbc has no write term. -/
abbrev records (s : Shape) (g : GatherDraw (C.view s).logRecords) :
    Binary.RecordReduction (H.Bundle s) :=
  (C.view s).records (C.digits s) false g.rho g.sigma g.lambdas

/-- **The registration exchange** (`gatherDraws`), closing when the carry-less gather closes the
slot inputs.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::register` -/
def gatherExchange (s : Shape) (t : H.Transcript s) (v : H.Draws s .beforeSlots) :
    StageExchange (H.Bundle s) (H.Route s) (GatherDraw (C.view s).logRecords × H.Transcript s)
      (gatherSpec (C.view s).logRecords (gatherCloses s .cl)) :=
  gatherDraws (C.outerReport s v) (C.afterGather s t) (gatherCloses s .cl)

/-- **The record preparation.** It draws the record vector. The route plays no part.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::prepare` -/
def recordExchange (s : Shape) (t : H.Transcript s) :
    StageExchange (H.Bundle s) (H.Route s)
      ((Fin ((C.view s).recordDrawCount (C.digits s) false) → F128) × H.Transcript s)
      (recordSpec ((C.view s).recordDrawCount (C.digits s) false)) where
  uniform := inferInstance
  protocol _ :=
    (drawStep (O := H.Bundle s) (Fin ((C.view s).recordDrawCount (C.digits s) false) → F128)
      ()).bind fun draws => Choreo.done (draws, C.afterRecords s t draws) (OracleMap.id _)
  public_eq _ _ := rfl

/-- **The advice term of the carry-less product** at the cycle point `r`: the number of live
records, each weighted by the cube weight of its committed cycle at `r`. This is the count of
`Binary.RecordReduction.traceLanguage`.
`stages/router/cycles/ports/coverage.rs::check_port_advice_coverage` -/
def adviceCount (s : Shape) (d : (H.Bundle s).Data) (r : Fin s.core.logT → F128) : F128 :=
  ∑ record ∈ Finset.range (C.view s).live,
    Integer.cubeWeight (fun j => r (Fin.cast (C.view_logT s) j)) ((C.view s).pointer d record)

/-- **The carry-less provider of the cycle join**, at the gather draw `g` and the instance's
fixed pointer. -/
def provider (s : Shape) (i : H.Instance s) (g : GatherDraw (C.view s).logRecords) :
    Provider (H.Bundle s) s.core.logT :=
  C.view_logT s ▸ (C.view s).binaryProvider (C.straddle s).1 (C.straddle s).2 g.rho g.tau
    (BinaryView.gatheredValues g.values) g.lambdas (C.pointer s i)

/-- **The carry-less product's slot contents where its flag is on.** -/
def contents : SlotContents H where
  spec s
    | .beforeOuter => OracleProtocolSpec.done
    | .beforeSlots => gatherSpec (C.view s).logRecords (gatherCloses s .cl)
    | .afterCycles => productReadsProtocolSpec (C.reads s)
    | .beforeBytecode => recordSpec ((C.view s).recordDrawCount (C.digits s) false)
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
  Recorded s := Fin ((C.view s).recordDrawCount (C.digits s) false) → F128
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
    | .afterCycles =>
      productReadsEvents .cl (C.reads s)
    | .beforeBytecode => C.recordEvents s

/-- **The identities of the carry-less product**: where Zbc is on, the relation of the binary
component holds on the committed data. Every live record satisfies its product equation and
names an advice row of its class, and the digits encode the pointers.

Why `replay` is a premise: no module proves that these identities make the Zbc steps valid on the
decoded run.
`crates/binary-jolt-arith/src/family/binary.rs::CarrylessRecord` -/
def semantics
    (replay : ∀ s, Addon.zbc.enabled s.configuration = true → ∀ i d, H.CoreIdentities s i d →
      (C.view s).Relation (C.digits s) d →
        AddonStepValid H.sup .zbc (H.semantic s i d) (H.decodeRun s i d)) :
    ExtensionSemantics H where
  addon := .zbc
  Identities s _ d := Addon.zbc.enabled s.configuration = true → (C.view s).Relation (C.digits s) d
  identities_of_disabled _ _ _ off on := absurd (off.symm.trans on) Bool.false_ne_true
  replay s on i d core ids := replay s on i d core (ids on)

/-- **Where the carry-less slots run**: Zbc is on and the carry-less family has records. Only
there does the verifier register the product and read its cycles.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`, `:210-217`,
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles`, `:751` -/
def runs (s : Shape) : Bool :=
  Addon.zbc.enabled s.configuration && familyOccupied s .carrylessMultiply

/-- **The carry-less product as add-on slots.** Its contents are `contents` where the slots run
(`runs`) and nothing elsewhere. -/
def slots
    (replay : ∀ s, Addon.zbc.enabled s.configuration = true → ∀ i d, H.CoreIdentities s i d →
      (C.view s).Relation (C.digits s) d →
        AddonStepValid H.sup .zbc (H.semantic s i d) (H.decodeRun s i d)) :
    ExtensionSlots H where
  semantics := C.semantics replay
  contents := gatedContents runs C.contents
  disabled_empty s off := gatedContents_empty _ C.contents s <| by
    rw [runs, show Addon.zbc.enabled s.configuration = false from off, Bool.false_and]

end CarrylessParts

end BinaryJoltQed.Piop.Composition.Full.Spine
