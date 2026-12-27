import BinaryJoltQed.Piop.Chains.Proofs.TickOrder
import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.SharedTicks
import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.TickPricing
import BinaryJoltQed.Piop.Ledger.Defs.Full.KeccakSplitStream

/-!
# The priced ticks are the ticks the schedule runs

`Schedule.sharedTicksStep` runs `Chains.mergedChainsSpec integer keccak` of the BitZ stream and
the Keccak split stream. `sharedForestProtocolSpec` lists the same ticks one by one, as
`Choreo.repeatProtocolSpec` of `tickAt`, and `TickPricing.lean` prices them. This file shows that
the two are one protocol, and so prices the scheduled step.

The streams are a first stream `first` whose layers are the BitZ layers `bitzLayer schedule
(steps b)`, such as `Integer.bitzStream schedule steps …`, and the Keccak split stream on the same
bundle, `Piop.Keccak.widenedKeccakSplitStream params hcorrect route`. The protocol reads only the
layers of `first`, so its claims and their soundness are free. The full
configuration's stream `Ledger.Full.fullKeccakSplitStream` is one of them. The shared ticks of
the forest are `mergedTicks params schedule keccak route steps index`, for any pairing `index` of
ticks with GKR layers: no merged tick's protocol reads which Keccak layer it opens
(`mergedTickSpec_chainLayer`).

The equation is one of protocol specs (`tickPart_eq_mergedChainsSpec`). It follows Rust's tick
order: the longer chain runs its extra layers alone first, then the two chains share their last
ticks (`crates/binary-jolt-verifier/src/chains.rs::Chains::ticks`).

## Main results

* `mergedTickSpec_chainLayer`: a merged tick's protocol is the same at every Keccak layer.
* `tickPart_eq_mergedChainsSpec`: the ticks of the forest followed by `q` are the merged chain
  followed by `q`.
* `mergedChainsSpec_exactlyPricedBy`: the ledger's tick rows price the merged chain exactly.
* `sharedTicksStep_wire_exactlyPricedBy`: they price the scheduled step's wire, before the rest.
* `ghash_points`: Rust's parameters have more than one product point.
* `fullKeccak_mergedChainsSpec_exactlyPricedBy`: the same at the full configuration's stream.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor
open Verifier.Transcript (F128)
open Integer (ExponentSchedule BitzLayerSteps bitzLayer)
open Ledger.Full (KeccakShape keccakDepth alignedLayer tickSchedule fullKeccakSplitStream)
open Piop.Keccak (Params keccakSplitLayer widenedKeccakSplitStream
  widenedKeccakSplitStream_layers widenedKeccakSplitStream_length)
open Piop.Keccak.Link (gkrShape)
open Chains (LayerStream mergedChainsSpec tickSpecOf)

variable {bits : ℕ} {X : Type} {J : OracleBundle} (params : Params F128)
  [SampleableType params.productPoints] (hcorrect : params.rmfe.Correct)
  (schedule : ExponentSchedule bits) (keccak : KeccakShape)
  (route : OracleMap J (Piop.Keccak.keccakTables (gkrShape keccak) F128))
  (steps : ∀ bitz, BitzLayerSteps J X schedule bitz)

/-- **Layer `j` from the end of a chain of `n` layers is its end-aligned layer at tick
`ticks - 1 - j`.** The chain has `n = count` layers and there are `ticks ≥ count` ticks. -/
theorem getElem?_reverse_ofFn {α : Type*} {n count ticks j : ℕ} (f : Fin n → α)
    (eq : n = count) (fits : count ≤ ticks) (inside : j < ticks) :
    (List.ofFn f).reverse[j]? =
      (alignedLayer ticks count (ticks - 1 - j)).bind fun i => (List.ofFn f)[i]? := by
  subst eq
  unfold alignedLayer
  by_cases h : j < n
  · rw [ite_eq_left (by omega), Option.bind_some, List.getElem?_reverse (by simpa using h),
      List.length_ofFn]
    congr 1
    omega
  · rw [ite_eq_right (by omega), Option.bind_none, List.getElem?_eq_none (by simpa using h)]

/-- **The merged tick of `u` and Keccak layer `i`, written out**: `u`'s opening, the product
message, the merged draw of the product point and the two coefficients, the batched rounds, the
two reports and the two closings. The right side does not mention `i`. -/
theorem mergedTickSpec_chainLayer_eq {shape : Piop.Keccak.Shape} (u : Chains.Layer J X)
    (route : OracleMap J (Piop.Keccak.keccakTables shape F128)) (i : Fin shape.depth) :
    Chains.mergedTickSpec u ((Piop.Keccak.chainLayer params i).widen route)
        ((Piop.Keccak.layerSplitOpening params i).widen route) =
      FreeM.append u.openSpec fun _ =>
        FreeM.append (Piop.Keccak.layerBodySpec params) fun _ =>
          FreeM.append (Chains.oneDrawSpec (params.productPoints × (Fin 2 → F128))) fun _ =>
            FreeM.append
              (Hosted.scheduledSumcheckProtocolSpec
                (Finset.univ.sup fun j : Fin (max u.rounds (shape.yVars + Piop.Keccak.localVars)) =>
                  max (Chains.headDegree u.degrees j)
                    (Chains.headDegree (n := shape.yVars + Piop.Keccak.localVars) (fun _ => 3) j))
                (Hosted.degreeLeftOf
                  fun j : Fin (max u.rounds (shape.yVars + Piop.Keccak.localVars)) =>
                    max (Chains.headDegree u.degrees j)
                      (Chains.headDegree (n := shape.yVars + Piop.Keccak.localVars) (fun _ => 3) j))
                (max u.rounds (shape.yVars + Piop.Keccak.localVars))) fun _ =>
              FreeM.append
                (OracleProtocolSpec.message u.Report fun _ =>
                  OracleProtocolSpec.message (Fin 3 → F128) fun _ => OracleProtocolSpec.done)
                fun _ => FreeM.append u.closeSpec fun _ => Piop.Keccak.drawProtocolSpec F128 :=
  rfl

/-- **A merged tick's protocol is the same at every Keccak layer.** The merged tick of `u` and
Keccak layer `i` reads the layer's messages, challenges, rounds, degrees and product points,
which do not depend on `i` (`mergedTickSpec_chainLayer_eq`). -/
theorem mergedTickSpec_chainLayer {shape : Piop.Keccak.Shape} (u : Chains.Layer J X)
    (route : OracleMap J (Piop.Keccak.keccakTables shape F128)) (i j : Fin shape.depth) :
    Chains.mergedTickSpec u ((Piop.Keccak.chainLayer params i).widen route)
        ((Piop.Keccak.layerSplitOpening params i).widen route) =
      Chains.mergedTickSpec u ((Piop.Keccak.chainLayer params j).widen route)
        ((Piop.Keccak.layerSplitOpening params j).widen route) :=
  (mergedTickSpec_chainLayer_eq params u route i).trans
    (mergedTickSpec_chainLayer_eq params u route j).symm

/-- **A shared tick of the forest is the merged tick of the streams' layers** `b` and `k`, for
every pairing `index`. -/
theorem mergedTicks_eq_tickSpecOf (index : ℕ → Fin (gkrShape keccak).depth) {b k : ℕ}
    (inside : k < (gkrShape keccak).depth) :
    mergedTicks params schedule keccak route steps index b k =
      tickSpecOf (some (bitzLayer schedule (steps b)))
        (some ((keccakSplitLayer params ⟨k, inside⟩).widen route)) :=
  mergedTickSpec_chainLayer params _ route (index k) ⟨k, inside⟩

/-- **One tick of the forest is the tick of the streams' layers.** With both layers it is the
merged tick, with one it is that layer alone. -/
theorem tickProtocolSpec_eq_tickSpecOf (index : ℕ → Fin (gkrShape keccak).depth) :
    (bitz layer : Option ℕ) → (∀ b, bitz = some b → b < schedule.layerCount) →
      (∀ k, layer = some k → k < keccakDepth) →
      tickProtocolSpec params schedule keccak
          (mergedTicks params schedule keccak route steps index) bitz layer =
        tickSpecOf
          (bitz.bind fun i =>
            (List.ofFn fun b : Fin schedule.layerCount => bitzLayer schedule (steps b))[i]?)
          (layer.bind fun i =>
            (List.ofFn fun k => (keccakSplitLayer params (shape := gkrShape keccak) k).widen
              route)[i]?)
  | some b, some k, bitzInside, keccakInside => by
    have depth : k < (gkrShape keccak).depth := keccakInside k rfl
    simp only [Option.bind_some, List.getElem?_ofFn, bitzInside b rfl, depth, ↓reduceDIte]
    exact mergedTicks_eq_tickSpecOf params schedule keccak route steps index depth
  | some b, none, bitzInside, _ => by
    simp only [Option.bind_some, Option.bind_none, List.getElem?_ofFn, bitzInside b rfl,
      ↓reduceDIte]
    rfl
  | none, some k, _, keccakInside => by
    have depth : k < (gkrShape keccak).depth := keccakInside k rfl
    simp only [Option.bind_some, Option.bind_none, List.getElem?_ofFn, depth, ↓reduceDIte]
    rfl
  | none, none, _, _ => rfl

/-- **The ticks of the forest are the merged chain the schedule runs.** The ticks of
`sharedForestProtocolSpec`, with the merged shared ticks and followed by `q`, are
`mergedChainsSpec` of the first stream and the Keccak split stream, followed by `q`. This holds
for every pairing `index` of ticks with Keccak layers.

* `layers` says the first stream's layers are the BitZ layers, in protocol order; `bitzStream`
  meets it by `rfl`. The protocol reads nothing else of `first`.
* `hcorrect` says the packing is correct, which the Keccak split stream carries.
`crates/binary-jolt-verifier/src/chains.rs::Chains::ticks`,
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::verify_chains` -/
theorem tickPart_eq_mergedChainsSpec (index : ℕ → Fin (gkrShape keccak).depth)
    (first : LayerStream J X)
    (layers : first.layers = List.ofFn fun b : Fin schedule.layerCount =>
      bitzLayer schedule (steps b))
    (q : OracleProtocolSpec) :
    Choreo.repeatProtocolSpec
        (tickAt params schedule keccak (mergedTicks params schedule keccak route steps index))
        (tickCount schedule) q =
      FreeM.append
        (mergedChainsSpec (some first) (some (widenedKeccakSplitStream params hcorrect route)))
        fun _ => q := by
  refine (Chains.mergedChainsSpec_append _ _ ?_ _ q fun j inside => ?_).symm
  · rw [layers, List.length_ofFn, widenedKeccakSplitStream_length]
    rfl
  · have tick : tickCount schedule - 1 - j < tickCount schedule := by omega
    rw [widenedKeccakSplitStream_layers, layers,
      getElem?_reverse_ofFn _ rfl (le_max_left _ _) inside,
      getElem?_reverse_ofFn (n := (gkrShape keccak).depth) (count := keccakDepth) _ rfl
        (le_max_right _ _) inside]
    exact tickProtocolSpec_eq_tickSpecOf params schedule keccak route steps index _ _
      (fun _ aligned => alignedLayer_lt tick aligned) fun _ aligned => alignedLayer_lt tick aligned

/-- **The ledger's tick rows price the merged chain exactly.** The rows `tickSchedule` price
every challenge of `mergedChainsSpec` of the first stream and the Keccak split stream, on every
path, when the first stream's layers are the BitZ layers (`layers`). Each shared tick is priced
by `mergedTicks_sharedTickPriced`, each lone layer by its own rows, and
`tickPart_eq_mergedChainsSpec` moves the pricing to the chain.

* `points` is needed: a product point set with one element draws nothing.
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::verify_chains` -/
theorem mergedChainsSpec_exactlyPricedBy (points : 1 < params.productPoints.card)
    (first : LayerStream J X)
    (layers : first.layers = List.ofFn fun b : Fin schedule.layerCount =>
      bitzLayer schedule (steps b)) :
    ExactlyPricedBy (tickSchedule schedule keccak)
      (mergedChainsSpec (some first) (some (widenedKeccakSplitStream params hcorrect route))) := by
  let index : ℕ → Fin (gkrShape keccak).depth := fun _ => ⟨0, (gkrShape keccak).depth_pos⟩
  have ticks := exactlyPricedBy_repeat
    (tickAt params schedule keccak (mergedTicks params schedule keccak route steps index))
    (tickRowsAt schedule keccak) (tickCount schedule)
    (fun _ inside => tick_exactlyPricedBy params schedule keccak points
      (mergedTicks_sharedTickPriced params schedule keccak route steps _) _ _
      (fun _ aligned => alignedLayer_lt inside aligned)
      fun _ aligned => alignedLayer_lt inside aligned)
    exactlyPricedBy_done
  rw [tickPart_eq_mergedChainsSpec params hcorrect schedule keccak route steps index first layers,
    Chains.append_done, List.append_nil] at ticks
  exact ticks

/-- **The ledger's tick rows price the scheduled step.** The wire of `Schedule.sharedTicksStep`
with the first stream and the Keccak split stream is the merged chain, then `q`. When the first
stream's layers are the BitZ layers (`layers`), the tick rows followed by rows `e` that price `q`
price it exactly. -/
theorem sharedTicksStep_wire_exactlyPricedBy {I σ : Type} (points : 1 < params.productPoints.card)
    (first : LayerStream J X)
    (layers : first.layers = List.ofFn fun b : Fin schedule.layerCount =>
      bitzLayer schedule (steps b))
    (get : σ → X × Piop.Keccak.LayerState (gkrShape keccak) F128)
    (put : σ → X × Piop.Keccak.LayerState (gkrShape keccak) F128 → σ)
    {e : List Ledger.Full.Event} {q : OracleProtocolSpec} (rest : ExactlyPricedBy e q) :
    ExactlyPricedBy (tickSchedule schedule keccak ++ e)
      ((Schedule.sharedTicksStep (I := I) (some first)
        (some (widenedKeccakSplitStream params hcorrect route)) get put).wire q) := by
  rw [Schedule.sharedTicksStep_wire]
  exact (mergedChainsSpec_exactlyPricedBy params hcorrect schedule keccak route steps points
    first layers).append fun _ => rest

/-- **Rust's parameters have more than one product point**: at least $2^{128} - 2^{64}$
(`Piop.Keccak.Concrete.productPoints_card`).
`crates/binary-jolt-keccak-gkr/src/transcript.rs::product_point` -/
theorem ghash_points : 1 < Piop.Keccak.Concrete.ghashParams.productPoints.card :=
  lt_of_lt_of_le (by norm_num) Piop.Keccak.Concrete.productPoints_card

/-- **The ledger's tick rows price the merged chain at the full configuration's Keccak stream.**
The Keccak stream is `fullKeccakSplitStream s a keccak`, with Rust's parameters, and the first
stream runs on the joint oracles, with the BitZ layers (`layers`).
`crates/binary-jolt-verifier/src/stages/link/keccak.rs::Routing::work_shape` -/
theorem fullKeccak_mergedChainsSpec_exactlyPricedBy (s : Integer.LeafSources)
    (a : ExponentSchedule s.system.logBits)
    (steps : ∀ bitz, BitzLayerSteps (Integer.jointOracles s a (gkrShape keccak)) X a bitz)
    (first : LayerStream (Integer.jointOracles s a (gkrShape keccak)) X)
    (layers : first.layers = List.ofFn fun b : Fin a.layerCount => bitzLayer a (steps b)) :
    ExactlyPricedBy (tickSchedule a keccak)
      (mergedChainsSpec (some first) (some (fullKeccakSplitStream s a keccak))) :=
  mergedChainsSpec_exactlyPricedBy _ Piop.Keccak.Concrete.packing_correct a keccak
    (Integer.keccakRoute s a (gkrShape keccak)) steps ghash_points first layers

end BinaryJoltQed.Piop.Composition.Full
