import BinaryJoltQed.Piop.Chains.Defs.MergedTick
import BinaryJoltQed.Piop.Chains.Defs.SplitWiden
import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.SharedTickDraws
import BinaryJoltQed.Piop.Keccak.Chains.SplitOpening

/-!
# The priced draws of the shared tick with a merged draw

Rust draws the Keccak product point and then the two batching coefficients, with no message
between them, and its grinding schedule lists one product row for the three field elements. The
merged tick (`Chains.mergedTick`) draws them as one challenge. The verifier's shared ticks are
merged ticks: `Schedule.sharedTicksStep` runs `Chains.mergedChains`. This file shows that the
merged tick takes, on every path, one priced draw per node of the ledger's rows of a shared tick
(`mergedTickSpec_exactlyPricedBy`), and so for the layers of the BitZ forest and the Keccak GKR
(`keccakMergedTick_exactlyPricedBy`).

Exact pricing compares counts and positions of draws and nodes. It does not compare a node's
charge with the error of the draw at its position. Rust prices the product row in `keccak_rows`
(`crates/binary-jolt-verifier/src/grinding/coverage.rs::keccak_rows`); no theorem here compares that
charge with the merged draw's error in `Chains.mergedTickError`.

## Main results

* `productRow_exactlyPricedBy`: the product row has one node, at the merged draw's position.
* `mergedTickSpec_exactlyPricedBy`: the ledger's rows of a shared tick price the merged tick.
* `keccakMergedTick_exactlyPricedBy`: the same for a BitZ layer and a Keccak GKR layer.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor Interaction.TwoParty.Lens
open Verifier.Transcript (F128)
open Chains (Layer SplitOpening MergedChallenge mergedTickSpec oneDrawSpec)
open Ledger.Full (KeccakShape tickEvents keccakProductEvents)
open Piop.Keccak (Params)
open Piop.Keccak.Link (gkrShape)

variable {O : OracleBundle} {X Y : Type}

/-- **The merged challenge has more than one value.** The two coefficients alone take many
values, and a point exists because it is drawn. -/
theorem not_subsingleton_mergedChallenge {C : Type} (w : SplitOpening O Y C) :
    ¬ Subsingleton (MergedChallenge w) := by
  intro single
  obtain ⟨point⟩ := (inferInstance : Nonempty w.Point)
  have many : ¬ Subsingleton (Fin 2 → F128) := fun s =>
    absurd ((subsingleton_vector_iff F128 2).1 s) (by decide)
  exact many ⟨fun a b => congrArg Prod.snd (Subsingleton.elim (point, a) (point, b))⟩

/-- **The product row has one node, at the merged draw's position.** The row
`keccakProductEvents layer true` has one node, and the merged draw is one challenge with more
than one value. This compares counts only, not the row's charge with the draw's error.
`crates/binary-jolt-keccak-gkr/src/schedule.rs::gkr_phases_with_ticks` -/
theorem productRow_exactlyPricedBy (layer : ℕ) {C : Type} (w : SplitOpening O Y C) :
    ExactlyPricedBy (keccakProductEvents layer true) (oneDrawSpec (MergedChallenge w)) :=
  PricedByNodeCount.challenge (not_subsingleton_mergedChallenge w) PricedByNodeCount.done _ rfl

/-- **The ledger's rows of a shared tick price the merged tick exactly.** The first opening and
the body of the second take no node. The merged draw takes the product row's node. The batched
rounds,
the reports and the closings take the rows after it (`sharedTickRoundRows_exactlyPricedBy`).

The premises fix the shape of the two layers:
* the BitZ layer has `parentVars bitz` rounds, and the Keccak layer `layerRounds`;
* the BitZ opening and the Keccak body draw nothing;
* each closing draws one priced challenge, the BitZ child selector and `β`.
`crates/binary-jolt-keccak-gkr/src/schedule.rs::gkr_phases_with_ticks`,
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::Tick::verify` -/
theorem mergedTickSpec_exactlyPricedBy {bits : ℕ} (schedule : Integer.ExponentSchedule bits)
    (keccak : KeccakShape) (bitz layer : ℕ) {u : Layer O X} {v : Layer O Y}
    (w : SplitOpening O Y v.Claim)
    (roundsFirst : u.rounds = schedule.parentVars bitz) (roundsSecond : v.rounds = keccak.layerRounds)
    (openFirst : PricedByNodeCount 0 u.openSpec) (body : PricedByNodeCount 0 w.bodySpec)
    (closeFirst : PricedByNodeCount 1 u.closeSpec) (closeSecond : PricedByNodeCount 1 v.closeSpec) :
    ExactlyPricedBy (tickEvents schedule keccak (some bitz) (some layer)) (mergedTickSpec u v w) := by
  have whole := ExactlyPricedBy.append (openFirst [] rfl) fun _ =>
    ExactlyPricedBy.append (body [] rfl) fun _ =>
      ExactlyPricedBy.append (productRow_exactlyPricedBy layer w) fun _ =>
        sharedTickRoundRows_exactlyPricedBy schedule keccak bitz layer roundsFirst roundsSecond
          closeFirst closeSecond
  rwa [List.nil_append, List.nil_append, ← tickEvents_shared_eq] at whole

/-- **The merged tick of a BitZ layer and a Keccak GKR layer is exactly priced by its rows.** The
two layers run on one bundle `J`, and the Keccak layer reads its tables through `route`
(`Chains.Layer.widen`). The BitZ layer `bitz` has its steps `steps`. The Keccak layer `k` of the
GKR at the joint statement's shape opens through `Piop.Keccak.layerSplitOpening`: its body sends
the product coefficients and draws nothing. Each closing draws one priced challenge.
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::Tick::verify` -/
theorem keccakMergedTick_exactlyPricedBy {bits : ℕ} (schedule : Integer.ExponentSchedule bits)
    (keccak : KeccakShape) (bitz layer : ℕ) {J : OracleBundle}
    (route : OracleMap J (Piop.Keccak.keccakTables (gkrShape keccak) F128))
    (steps : Integer.BitzLayerSteps J X schedule bitz)
    (params : Params F128) [SampleableType params.productPoints] (k : Fin (gkrShape keccak).depth) :
    ExactlyPricedBy (tickEvents schedule keccak (some bitz) (some layer))
      (mergedTickSpec (Integer.bitzLayer schedule steps)
        ((Piop.Keccak.chainLayer params k).widen route)
        ((Piop.Keccak.layerSplitOpening params k).widen route)) :=
  mergedTickSpec_exactlyPricedBy schedule keccak bitz layer _ rfl
    (gkrShape_yVars_add_localVars keccak) PricedByNodeCount.done
    (PricedByNodeCount.message fun _ => PricedByNodeCount.done)
    (PricedByNodeCount.challenge (fun single => absurd ((subsingleton_vector_iff F128 2).1 single)
      (by decide)) PricedByNodeCount.done)
    (PricedByNodeCount.challenge (not_subsingleton F128) PricedByNodeCount.done)

end BinaryJoltQed.Piop.Composition.Full
