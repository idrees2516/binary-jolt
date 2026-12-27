import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.MergedTickDraws
import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.WholeFront

/-!
# The shared ticks of the front are merged ticks

`SharedTickPriced` asks that each shared tick take exactly as many priced draws as its ledger
rows have nodes. The verifier's shared ticks are merged ticks: `Schedule.sharedTicksStep` runs
`Chains.mergedChains`, whose shared tick draws the Keccak product point and the two batching
coefficients as one challenge (`Chains.mergedTick`). This file takes the merged tick of a BitZ
layer and a Keccak GKR layer as the shared tick (`mergedTicks`), discharges the premise for it,
and prices the whole front with it.

The shared tick `mergedTicks … index bitz layer` pairs BitZ layer `bitz` with Keccak layer
`index layer`, and the pricing holds for every pairing `index`. Both layers run on one bundle `J`,
and the Keccak layer reads its tables through `route`. At the schedule's pairing, the tick part of
`sharedForestProtocolSpec` is `Chains.mergedChainsSpec` of the verifier's two streams
(`tickPart_eq_mergedChainsSpec` in `Addon/ScheduledTicks.lean`), which therefore prices the
scheduled step `Schedule.sharedTicksStep`.

## Main definitions

* `mergedTicks`: the merged tick of BitZ layer `bitz` and Keccak layer `index layer`.

## Main results

* `mergedTicks_sharedTickPriced`: the merged ticks meet the pricing premise.
* `wholeFront_mergedTicks_exactlyPricedBy`: the whole front with merged shared ticks is exactly
  priced by its rows.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor
open Verifier.Transcript (F128)
open Integer (PrimeSource IntegerSystem ExponentSchedule LeafSources)
open Ledger.Full (FullShape ArithmeticFront KeccakShape)
open Piop.Keccak (Params)
open Piop.Keccak.Link (gkrShape)

variable {bits : ℕ} {X : Type} {J : OracleBundle} (params : Params F128) [SampleableType params.productPoints]

/-- **The merged shared ticks.** Tick `bitz layer` is the merged tick of BitZ layer `bitz`, with
its steps `steps bitz`, and Keccak layer `index layer` of the GKR at the joint statement's
shape, opened through `Piop.Keccak.layerSplitOpening`. Both layers run on the bundle `J`, and the
Keccak layer reads its tables through `route`, as in the verifier's chain.
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::Tick::verify` -/
def mergedTicks (schedule : ExponentSchedule bits) (keccak : KeccakShape)
    (route : OracleMap J (Piop.Keccak.keccakTables (gkrShape keccak) F128))
    (steps : ∀ bitz, Integer.BitzLayerSteps J X schedule bitz)
    (index : ℕ → Fin (gkrShape keccak).depth) (bitz layer : ℕ) : OracleProtocolSpec :=
  Chains.mergedTickSpec (Integer.bitzLayer schedule (steps bitz))
    ((Piop.Keccak.chainLayer params (index layer)).widen route)
    ((Piop.Keccak.layerSplitOpening params (index layer)).widen route)

/-- **The merged ticks meet the pricing premise.** Each is exactly priced by the ledger's rows of
its shared tick (`keccakMergedTick_exactlyPricedBy`). -/
theorem mergedTicks_sharedTickPriced (schedule : ExponentSchedule bits) (keccak : KeccakShape)
    (route : OracleMap J (Piop.Keccak.keccakTables (gkrShape keccak) F128))
    (steps : ∀ bitz, Integer.BitzLayerSteps J X schedule bitz)
    (index : ℕ → Fin (gkrShape keccak).depth) :
    SharedTickPriced schedule keccak (mergedTicks params schedule keccak route steps index) :=
  fun bitz layer _ _ => keccakMergedTick_exactlyPricedBy schedule keccak bitz layer route
    (steps bitz) params (index layer)

/-- **The whole front with merged shared ticks is exactly priced by its rows.** This is
`wholeFront_exactlyPricedBy` with the shared ticks `mergedTicks` of the occupied Keccak shape
`keccak`, which discharge its premise `SharedTickPriced`.

* `points` is needed: a product point set with one element draws nothing, so a Keccak layer
  that runs alone would draw less than its rows.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`,
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic_stream` -/
theorem wholeFront_mergedTicks_exactlyPricedBy (full : FullShape) (arithmetic : ArithmeticFront)
    (xbigint : full.xbigint = true) (occupied : full.arithmetic = some arithmetic)
    (schedule : ExponentSchedule arithmetic.front.plan.logBits)
    (forest : arithmetic.front.plan.toExponentSchedule = some schedule)
    (source : PrimeSource) (system : IntegerSystem) (sources : LeafSources)
    (agrees : ModularAgrees arithmetic source system) (points : 1 < params.productPoints.card)
    (keccak : KeccakShape) (keccakOn : full.keccak = some keccak)
    (route : OracleMap J (Piop.Keccak.keccakTables (gkrShape keccak) F128))
    (steps : ∀ bitz, Integer.BitzLayerSteps J X schedule bitz)
    (index : ℕ → Fin (gkrShape keccak).depth) :
    ExactlyPricedBy full.frontEvents
      (wholeFrontProtocolSpec params (mergedTicks params schedule keccak route steps index)
        full.keccak source system schedule sources) :=
  wholeFront_exactlyPricedBy params _ full arithmetic xbigint occupied schedule forest source
    system sources agrees points fun shape on => by
      obtain rfl := Option.some.inj (on.symm.trans keccakOn)
      exact mergedTicks_sharedTickPriced params schedule _ route steps index

end BinaryJoltQed.Piop.Composition.Full
