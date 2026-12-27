import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.FrontPricing
import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.KeccakNative

/-!
# The exponent forest with the Keccak GKR in shared ticks

When Keccak is on and the exponent forest has a layer, Rust runs the forest and the Keccak GKR
as one end-aligned chain. The ledger lists these rows as `Ledger.Full.sharedExponentEvents`. This
file states the protocol of that run in Rust's order, and prices it exactly by those rows.

The order is: the forest's root (partials, column point, asserted roots, slot point); the Keccak
routing, statement, head and first scalar; the ticks; the forest's leaves and combination; the
Keccak tail and the routing finish. Tick `i` of `max L 12` runs BitZ layer `i - (T - L)` and
Keccak layer `i - (T - 12)` when these exist (`Ledger.Full.alignedLayer`). A tick with one layer
runs that layer alone, as in the lone forest or the native Keccak GKR.

A tick with both layers is a shared tick: one Sum-check batches the two layers. Its protocol is
a parameter `shared` of the spec here, and its pricing is the named premise `SharedTickPriced`.
Everything else is priced in this file. The verifier's shared tick is the merged tick
(`Chains.mergedTick`), and `mergedTicks_sharedTickPriced` discharges the premise for it.

## Main definitions

* `exponentRootProtocolSpec`: the forest's moves before its layers.
* `tickProtocolSpec`: one tick, shared or with one layer.
* `sharedForestProtocolSpec`: the forest and the Keccak GKR in tick order.
* `SharedTickPriced`: each shared tick is exactly priced by its rows.

## Main results

* `sharedExponentEvents_eq`: the rows are the rows of the run's parts in order.
* `sharedForest_exactlyPricedBy`: the run is exactly priced by its rows, given the shared ticks.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor BF128Ghash
open Verifier.Transcript (F128)
open Integer (ExponentSchedule LeafSources)
open Ledger (GroupKind group)
open Ledger.Epoch1 (FrontShape coordinates)
open Ledger.Full (KeccakShape lift keccakHeadEvents keccakTailEvents keccakFinishEvents
  keccakDepth alignedLayer tickEvents)
open Piop.Keccak (Params)
open Piop.Keccak.Link (gkrShape)

variable {bits : ℕ} (params : Params F128) (schedule : ExponentSchedule bits)
  (keccak : KeccakShape)

/-! ### The protocol -/

/-- **The forest's moves before its layers.** The prover sends the terminal partials, the
verifier draws the column point, the prover sends the asserted roots, and the verifier draws the
slot point. This is the head of `Integer.exponentArgumentProtocolSpec`.
`crates/binary-jolt-verifier/src/bitz/exponent/mod.rs::open_root` -/
abbrev exponentRootProtocolSpec : OracleProtocolSpec :=
  FreeM.append (Integer.terminalPartialsProtocolSpec schedule) fun _ =>
    FreeM.append (Integer.columnPointProtocolSpec schedule) fun _ =>
      FreeM.append (Integer.assertedRootsProtocolSpec schedule) fun _ =>
        Integer.slotPointProtocolSpec schedule

/-- **The number of ticks**: as many as the longer chain has layers. -/
abbrev tickCount : ℕ := max schedule.layerCount keccakDepth

/-- **One tick.** BitZ layer `bitz` and Keccak layer `layer`, either possibly absent.

* With both layers, the tick is the shared tick `shared bitz layer`.
* With the BitZ layer alone, it is the forest's layer `Integer.layerProtocolSpec`.
* With the Keccak layer alone, it is the GKR's layer `Piop.Keccak.layerProtocolSpec`.

Rust rejects a tick with neither layer. The end-aligned ticks never have one, so it is empty.
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::verify_chains` -/
def tickProtocolSpec (shared : ℕ → ℕ → OracleProtocolSpec) :
    Option ℕ → Option ℕ → OracleProtocolSpec
  | some bitz, some layer => shared bitz layer
  | some bitz, none => Integer.layerProtocolSpec schedule bitz
  | none, some _ => Piop.Keccak.layerProtocolSpec params (gkrShape keccak)
  | none, none => OracleProtocolSpec.done

/-- **Tick `index`**, with the layers of the end-aligned chains.
`crates/binary-jolt-verifier/src/chains.rs::Chains::ticks` -/
abbrev tickAt (shared : ℕ → ℕ → OracleProtocolSpec) (index : ℕ) : OracleProtocolSpec :=
  tickProtocolSpec params schedule keccak shared
    (alignedLayer (tickCount schedule) schedule.layerCount index)
    (alignedLayer (tickCount schedule) keccakDepth index)

/-- **The forest and the Keccak GKR in tick order.** The forest's root, the Keccak routing,
statement, head and first scalar, the ticks, the forest's leaves and combination, then the
Keccak tail and the routing finish.

`shared bitz layer` is the protocol of a shared tick. It is a parameter: its pricing is the
premise `SharedTickPriced`. The verifier's shared tick is `mergedTicks`.
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_exponent` -/
def sharedForestProtocolSpec (sources : LeafSources) (shared : ℕ → ℕ → OracleProtocolSpec) :
    OracleProtocolSpec :=
  FreeM.append (exponentRootProtocolSpec schedule) fun _ =>
    FreeM.append (keccakRoutingProtocolSpec keccak) fun _ =>
      FreeM.append (keccakStatementProtocolSpec keccak) fun _ =>
        FreeM.append (Piop.Keccak.headProtocolSpec (gkrShape keccak) F128) fun _ =>
          FreeM.append (Piop.Keccak.valuesProtocolSpec F128 (gkrShape keccak).middleCount)
            fun _ => Choreo.repeatProtocolSpec (tickAt params schedule keccak shared)
              (tickCount schedule)
              (FreeM.append (Integer.leafProtocolSpec schedule sources) fun _ =>
                FreeM.append (Piop.Keccak.tailProtocolSpec (gkrShape keccak) F128) fun _ =>
                  keccakFinishProtocolSpec keccak)

/-- **Each shared tick is exactly priced by its rows.** For each BitZ layer and each Keccak
layer, the shared tick `shared bitz layer` is exactly priced by the ledger's tick rows.

`mergedTicks_sharedTickPriced` proves it for the merged ticks. -/
def SharedTickPriced (shared : ℕ → ℕ → OracleProtocolSpec) : Prop :=
  ∀ bitz layer, bitz < schedule.layerCount → layer < keccakDepth →
    ExactlyPricedBy (tickEvents schedule keccak (some bitz) (some layer)) (shared bitz layer)

/-! ### The rows -/

/-- The forest's rows before its layers. -/
def exponentRootRows : List Ledger.Epoch1.Event :=
  [.check .exponentTarget, .absorb .exponentPartials] ++
    Ledger.Epoch1.draw .exponentColumn (.phase 1) [group (.point schedule.maxColumnLog) 0] ++
    (if 0 < schedule.nonterminalCount then [.absorb .exponentRoots] else []) ++
    Ledger.Epoch1.draw .exponentSlot (.phase 1) [group (.point schedule.slotLog) 0]

/-- The forest's rows after its layers: the leaves, the combination and the splits. -/
def exponentLeafRows : List Ledger.Epoch1.Event :=
  [.absorb .leaves, .check .leafClaim, .check .combinationGrind] ++
    Ledger.Epoch1.draw .combination (.phase 1)
      [group (.linear (3 * schedule.nonterminalCount + 2)) 0] ++
    [.absorb .splits, .check .splitSum]

/-- The rows of tick `index`. -/
abbrev tickRowsAt (index : ℕ) : List Ledger.Full.Event :=
  tickEvents schedule keccak (alignedLayer (tickCount schedule) schedule.layerCount index)
    (alignedLayer (tickCount schedule) keccakDepth index)

/-- **The rows of the shared run are the rows of its parts in order.** The forest's root, the
Keccak routing, statement and head, no row for the first scalar, the ticks, the forest's leaves,
then the Keccak tail and finish.

`forest` says that the plan's forest has the schedule `schedule`. -/
theorem sharedExponentEvents_eq (front : FrontShape)
    (schedule : ExponentSchedule front.plan.logBits)
    (forest : front.plan.toExponentSchedule = some schedule) :
    Ledger.Full.sharedExponentEvents front keccak =
      lift (exponentRootRows schedule) ++ (keccak.routingEvents ++ (keccak.statementEvents ++
        (keccakHeadEvents ++ ([] ++ ((List.range (tickCount schedule)).flatMap
          (tickRowsAt schedule keccak) ++ (lift (exponentLeafRows schedule) ++
            (keccakTailEvents ++ keccakFinishEvents))))))) := by
  simp only [Ledger.Full.sharedExponentEvents, forest, Option.toList_some, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.append_assoc, exponentRootRows,
    exponentLeafRows, Ledger.Full.tickSchedule]

/-! ### Pricing the parts -/

/-- **The forest's root is exactly priced by its rows.** One node for a column point with a
coordinate, one for a slot point with one. -/
theorem exponentRoot_exactlyPricedBy :
    ExactlyPricedBy (lift (exponentRootRows schedule)) (exponentRootProtocolSpec schedule) := by
  refine ((PricedByNodeCount.messageDone _).append fun _ =>
    (nodeCount_point schedule.maxColumnLog).append fun _ =>
      (nodeCount_fieldValues _).append fun _ => nodeCount_point schedule.slotLog) _ ?_
  have phase : (Ledger.Epoch1.Guard.phase 1).priced = true := rfl
  rw [length_ledgerNodes_lift]
  simp only [exponentRootRows, List.flatMap_append, List.length_append, Ledger.Epoch1.draw,
    length_nodes_fieldDraw _ _ phase, coordinates_group, GroupKind.len]
  split_ifs <;> simp [Ledger.Epoch1.Event.nodes] at *

/-- **The forest's leaves are exactly priced by their rows.** The combination takes the one
node. -/
theorem exponentLeaf_exactlyPricedBy (sources : LeafSources) :
    ExactlyPricedBy (lift (exponentLeafRows schedule)) (Integer.leafProtocolSpec schedule sources) :=
  nodeCount_leaf schedule sources _ (by
    have phase : (Ledger.Epoch1.Guard.phase 1).priced = true := rfl
    rw [length_ledgerNodes_lift]
    simp only [exponentLeafRows, List.flatMap_append, List.length_append, Ledger.Epoch1.draw,
      length_nodes_fieldDraw _ _ phase, coordinates_group, GroupKind.len]
    simp [Ledger.Epoch1.Event.nodes])

/-- **A BitZ layer alone is exactly priced by its rows**: one node per round and one for the
child point. `crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::verify_chains` -/
theorem loneLayer_exactlyPricedBy (layer : ℕ) :
    ExactlyPricedBy (Ledger.Full.loneLayerEvents schedule layer)
      (Integer.layerProtocolSpec schedule layer) :=
  nodeCount_layer schedule layer _ (by
    rw [Ledger.Full.loneLayerEvents, length_ledgerNodes_lift]
    exact length_nodes_layer schedule layer)

/-- **An end-aligned layer index is below its chain's length.** -/
theorem alignedLayer_lt {ticks count index layer : ℕ} (inside : index < ticks)
    (aligned : alignedLayer ticks count index = some layer) : layer < count := by
  unfold alignedLayer at aligned
  split_ifs at aligned
  cases aligned
  omega

/-- **Each tick is exactly priced by its rows.** A shared tick by the premise `priced`, a lone
layer of either chain by its own pricing.

The premises `bitzInside` and `keccakInside` say that the layers exist in their chains. The
premise `points` is needed: a product point set with one element draws nothing. -/
theorem tick_exactlyPricedBy (points : 1 < params.productPoints.card)
    {shared : ℕ → ℕ → OracleProtocolSpec} (priced : SharedTickPriced schedule keccak shared) :
    (bitz layer : Option ℕ) → (∀ b, bitz = some b → b < schedule.layerCount) →
      (∀ k, layer = some k → k < keccakDepth) →
      ExactlyPricedBy (tickEvents schedule keccak bitz layer)
        (tickProtocolSpec params schedule keccak shared bitz layer)
  | some b, some k, bitzInside, keccakInside =>
    priced b k (bitzInside b rfl) (keccakInside k rfl)
  | some b, none, _, _ => loneLayer_exactlyPricedBy schedule b
  | none, some k, _, _ => keccakLayer_exactlyPricedBy params points keccak k
  | none, none, _, _ => exactlyPricedBy_done

/-! ### The whole run -/

/-- **The forest with the Keccak GKR in shared ticks is exactly priced by its rows**, given that
each shared tick is.

* `forest` says that the plan's forest has the schedule `schedule`.
* `points` is needed: a product point set with one element draws nothing.
* `priced` prices the shared ticks, the one part this file does not price.

`crates/binary-jolt-verifier/src/bitz/front.rs::verify_exponent`,
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::verify_chains` -/
theorem sharedForest_exactlyPricedBy (front : FrontShape)
    (schedule : ExponentSchedule front.plan.logBits)
    (forest : front.plan.toExponentSchedule = some schedule) (sources : LeafSources)
    (points : 1 < params.productPoints.card) {shared : ℕ → ℕ → OracleProtocolSpec}
    (priced : SharedTickPriced schedule keccak shared) :
    ExactlyPricedBy (Ledger.Full.sharedExponentEvents front keccak)
      (sharedForestProtocolSpec params schedule keccak sources shared) := by
  have ticks := exactlyPricedBy_repeat (tickAt params schedule keccak shared)
    (tickRowsAt schedule keccak) (tickCount schedule)
    (fun index inside => tick_exactlyPricedBy params schedule keccak points priced _ _
      (fun _ aligned => alignedLayer_lt inside aligned)
      (fun _ aligned => alignedLayer_lt inside aligned))
    ((exponentLeaf_exactlyPricedBy schedule sources).append fun _ =>
      (keccakTail_exactlyPricedBy keccak).append fun _ => keccakFinish_exactlyPricedBy keccak)
  have values : ExactlyPricedBy []
      (Piop.Keccak.valuesProtocolSpec F128 (gkrShape keccak).middleCount) :=
    values_pricedByNodeCount _ [] rfl
  rw [sharedExponentEvents_eq keccak front schedule forest]
  exact (exponentRoot_exactlyPricedBy schedule).append fun _ =>
    (keccakRouting_exactlyPricedBy keccak).append fun _ =>
      (keccakStatement_exactlyPricedBy keccak).append fun _ =>
        (keccakHead_exactlyPricedBy keccak).append fun _ => values.append fun _ => ticks

end BinaryJoltQed.Piop.Composition.Full
