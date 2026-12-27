import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.OptionalForest
import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.SharedForest

/-!
# The whole BitZ front, with the Keccak GKR in shared ticks

`frontEvents_exactlyPricedBy` prices the front when its forest runs alone: no Keccak GKR, or no
forest layer. This file drops that assumption. With Keccak on and a forest layer, the forest
part of the front is the shared run `sharedForestProtocolSpec`, priced by
`sharedForest_exactlyPricedBy`. Otherwise it is the lone exponent argument, as before.

The shared ticks are a parameter `shared` with the premise `SharedTickPriced`. The verifier's
shared ticks are merged ticks (`Chains.mergedTick`); `Addon/TickPricing.lean` instantiates
`shared` with them and discharges the premise (`wholeFront_mergedTicks_exactlyPricedBy`).

## Main definitions

* `frontForestProtocolSpec`: the forest part, shared or alone.
* `wholeFrontProtocolSpec`: the prime, the front modulo $q$, the payload, then the forest part.

## Main results

* `wholeFront_lone`: without Keccak, it is the library's spec of the whole front.
* `wholeFront_exactlyPricedBy`: the whole front is exactly priced by its rows.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor
open Verifier.Transcript (F128)
open Integer (PrimeSource IntegerSystem ExponentSchedule LeafSources)
open Ledger.Full (FullShape ArithmeticFront KeccakShape lift)
open Piop.Keccak (Params)

variable {bits : ℕ} (params : Params F128) (shared : ℕ → ℕ → OracleProtocolSpec)

/-- **The forest part of the front.** With the Keccak shape `keccak` and a forest layer, the
forest and the Keccak GKR run in shared ticks. Otherwise the forest runs alone.

`shared bitz layer` is the protocol of a shared tick.
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_exponent` -/
def frontForestProtocolSpec (keccak : Option KeccakShape) (schedule : ExponentSchedule bits)
    (sources : LeafSources) : OracleProtocolSpec :=
  match keccak with
  | some shape =>
    if 0 < schedule.layerCount then sharedForestProtocolSpec params schedule shape sources shared
    else Integer.exponentArgumentProtocolSpec schedule sources
  | none => Integer.exponentArgumentProtocolSpec schedule sources

/-- **The whole front.** The prime, the front modulo $q$, the auxiliary payload, then the forest
part `frontForestProtocolSpec`.

Read `keccak` as the occupied Keccak partitions, `none` when Keccak is off.
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic_stream` -/
def wholeFrontProtocolSpec (keccak : Option KeccakShape) (source : PrimeSource)
    (system : IntegerSystem) (schedule : ExponentSchedule bits) (sources : LeafSources) :
    OracleProtocolSpec :=
  FreeM.append (Integer.bitzFrontProtocolSpec source system) fun _ =>
    FreeM.append (Integer.payloadProtocolSpec schedule schedule.hasAuxiliary) fun _ =>
      frontForestProtocolSpec params shared keccak schedule sources

/-- **Without Keccak, the whole front is the library's spec.** -/
theorem wholeFront_lone (source : PrimeSource) (system : IntegerSystem)
    (schedule : ExponentSchedule system.logBits) (sources : LeafSources) :
    wholeFrontProtocolSpec params shared none source system schedule sources =
      Integer.fullBitzFrontProtocolSpec source system schedule sources :=
  rfl

/-- **The forest part is exactly priced by the forest's rows.** With Keccak and a layer, by
`sharedForest_exactlyPricedBy`; otherwise by `forest_exactlyPricedBy`.

* `forest` says that the plan's forest has the schedule `schedule`.
* `points` is needed: a product point set with one element draws nothing.
* `priced` prices the shared ticks for the occupied Keccak shape. -/
theorem frontForest_exactlyPricedBy (full : FullShape) (front : Ledger.Epoch1.FrontShape)
    (schedule : ExponentSchedule front.plan.logBits)
    (forest : front.plan.toExponentSchedule = some schedule) (sources : LeafSources)
    (points : 1 < params.productPoints.card)
    (priced : ∀ shape, full.keccak = some shape → SharedTickPriced schedule shape shared) :
    ExactlyPricedBy (FullShape.frontForestRows full front)
      (frontForestProtocolSpec params shared full.keccak schedule sources) := by
  have lone : ExactlyPricedBy (lift front.exponentEvents)
      (Integer.exponentArgumentProtocolSpec schedule sources) :=
    forest_exactlyPricedBy front schedule sources (by rw [forest]; rfl)
  have layers : Ledger.Full.forestLayers front = schedule.layerCount := by
    simp [Ledger.Full.forestLayers, forest]
  unfold FullShape.frontForestRows frontForestProtocolSpec
  cases keccak : full.keccak with
  | none => exact lone
  | some shape =>
    rw [layers]
    split_ifs
    · exact sharedForest_exactlyPricedBy params shape front schedule forest sources points
        (priced shape keccak)
    · exact lone

/-- **The whole front under Xbigint is exactly priced by its rows.** This is
`frontEvents_exactlyPricedBy` without the assumption that the forest runs alone. With Keccak and
a forest layer, the spec's forest part is the shared run.

* `xbigint` and `occupied` say that the front exists.
* `forest` says that the plan's forest has the schedule `schedule`.
* `agrees` says that the prime source and the integer system give the ledger's dimensions.
* `points` is needed: a product point set with one element draws nothing.
* `priced` prices the shared ticks, the one part not priced here.

`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`,
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic_stream` -/
theorem wholeFront_exactlyPricedBy (full : FullShape) (arithmetic : ArithmeticFront)
    (xbigint : full.xbigint = true) (occupied : full.arithmetic = some arithmetic)
    (schedule : ExponentSchedule arithmetic.front.plan.logBits)
    (forest : arithmetic.front.plan.toExponentSchedule = some schedule)
    (source : PrimeSource) (system : IntegerSystem) (sources : LeafSources)
    (agrees : ModularAgrees arithmetic source system) (points : 1 < params.productPoints.card)
    (priced : ∀ shape, full.keccak = some shape → SharedTickPriced schedule shape shared) :
    ExactlyPricedBy full.frontEvents
      (wholeFrontProtocolSpec params shared full.keccak source system schedule sources) := by
  rw [FullShape.frontEvents_eq full arithmetic xbigint occupied,
    List.append_assoc (lift arithmetic.primeEvents ++ lift arithmetic.arithmeticEvents)]
  exact ((prime_exactlyPricedBy arithmetic source agrees.prime).append fun _ =>
    integerArgument_exactlyPricedBy arithmetic system agrees.logRecords agrees.logBits
      agrees.equations).append fun _ =>
    (auxiliaryCommit_exactlyPricedBy arithmetic.front schedule schedule.hasAuxiliary).append
      fun _ => frontForest_exactlyPricedBy params shared full arithmetic.front schedule forest
        sources points priced

end BinaryJoltQed.Piop.Composition.Full
