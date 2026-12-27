import BinaryJoltQed.Piop.Composition.Full.Interface.Host.Peel.Closing

/-!
# The closing block from the registered split

With a closing gather, the registrations, the closing gather and the slot rounds are certified as
one block at the slot section's rows (`StateBatch.closingBlock_checkedAt`), given a keyed closing
gather with its own bound. This file builds that gather from the registered split and the
closing provider's draw, for each kind of closing provider, at the ledger's width and loss:

* the last occupied crossing family: three coefficients, one loss
  (`StateBatch.crossingClosingBlock_checkedAt`, with `ClosingDraw.ofCrossing`);
* a closing product registered after the certified one: its record point and five coefficients,
  $m + 1$ losses (`StateBatch.laterProductClosingBlock_checkedAt`, with
  `ClosingDraw.ofLaterProduct`);
* the certified product closing its own registration: the router's $(\sigma, \lambda)$, $m + 1$
  losses (`StateBatch.certifiedClosingBlock_checkedAt`, with `RegisteredSplit.ProductDraw`).

`crates/binary-jolt-verifier/src/grinding/phase.rs::PhaseGroups::binary_gather`,
`crates/binary-jolt-verifier/src/grinding/phase.rs::PhaseGroups::straddle_gather`

## Main results

* `SlotHandoff.KeyedClosing.ofLaterProductSplit`: the keyed closing gather of a later product.
* `SlotHandoff.StateBatch.pointClosingBlock_checkedAt`: the closing block for a closing product
  of any record bits.
* `SlotHandoff.StateBatch.crossingClosingBlock_checkedAt`,
  `SlotHandoff.StateBatch.laterProductClosingBlock_checkedAt`,
  `SlotHandoff.StateBatch.certifiedClosingBlock_checkedAt`: the closing block at the ledger's
  rows, with the keyed closing gather built from the split.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive OracleComp
open Verifier.Transcript (F128)
open Piop.Binary (BinaryView DigitPointer)
open Router.Slots.Virtual (Weights RoutedGather RegisteredSum jointValue)
open Schedule.SlotHandoff (productSigma productLambdas)
open Ledger.Full (FullShape)
open BinaryJoltQed.Spec (StraddleFamily)
open scoped ENNReal

namespace Schedule.SlotHandoff

variable {I : Type} {B : OracleBundle} {σ : Type}

section Keyed

variable {d : CycleJoinStage I B σ} {i : I} {data : B.Data} {encoded : Prop}
  {gathersOf : σ → List (RoutedGather B)} {lanesOf : σ → Fin 2 → F128}
  {mixOf : σ → Weights} {keyOf : σ → σ} {native : σ → Prop}

/-- **The keyed closing gather of a product registered after the certified one, with its bound
from the split.** The state after registration is a value; its gathered part is the registered
sum of the gathers there, and the gather's start is "under the encoding, the residual before the
later product is zero and its claims hold". The bound is
`RegisteredSplit.laterProduct_coefficients`, at the loss `loss` of the ledger's phase, the
record bits plus one (`price`, `product_phaseLoss`).
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::register` -/
def KeyedClosing.ofLaterProductSplit (split : d.RegisteredSplit i data encoded gathersOf)
    (view : BinaryView B) {loss : ℕ} (price : loss = view.logRecords + 1)
    (store : σ → (Fin (view.logRecords + 5 + 2) → F128) × Weights → σ)
    (stateOf : σ → (Fin (view.logRecords + 5) → F128) → σ)
    (lanes_store : ∀ v z mix, lanesOf (store v (z, mix)) = gatherLanes z)
    (mix_store : ∀ v z mix, mixOf (store v (z, mix)) = mix)
    (key_store : ∀ v z mix, keyOf (store v (z, mix)) = stateOf v (gatherCoefficients z))
    (native_const : ∀ v c c', native (stateOf v c) → native (stateOf v c'))
    (rhoOf : σ → Fin view.logRecords → F128) (valuesOf : σ → Fin 4 → F128)
    (claims : σ → Prop)
    (draw : split.ClosingDraw stateOf fun v c => view.gatherResidual (rhoOf v)
      (productSigma view c) (valuesOf v) (productLambdas view c) data)
    (membership : ∀ v, ¬ claims v → Pr{let sigma ← $ᵗ (Fin view.logRecords → F128)}[
      view.GatherClaims (rhoOf v) sigma (valuesOf v) data] ≤ Ledger.nodeError view.logRecords) :
    KeyedClosing lanesOf mixOf keyOf (view.logRecords + 5)
      (fun t => RegisteredSum d.view.logT (gathersOf t) (jointValue (gathersOf t)) data) native
      (fun v => encoded → d.residualThrough i data v + draw.rest v = 0 ∧ claims v) loss where
  store := store
  stateOf := stateOf
  lanes_store := lanes_store
  mix_store := mix_store
  key_store := key_store
  native_const := native_const
  coefficients v false_start _ := by
    rw [price]
    exact split.laterProduct_coefficients view stateOf rhoOf valuesOf claims draw membership v
      false_start

end Keyed

/-- **The ledger's loss of a crossing gather's first part is one**: the three coefficients
widened by the lane pair enter one linear relation.
`crates/binary-jolt-verifier/src/grinding/phase.rs::PhaseGroups::straddle_gather` -/
theorem crossing_phaseLoss : Ledger.phaseLoss ([] ++ Ledger.group (.linear (3 + 2)) 0) = 1 := by
  decide

namespace StateBatch

variable {d : CycleJoinStage I B σ} (q : StateBatch d σ)

/-- **With a closing product of `bits` record bits, the registrations, its closing gather and
the slot rounds are certified as one block at the slot section's rows.** This is
`closingBlock_checkedAt` with the closing gather at width $m + 5$ and loss $m + 1$ for $m$ =
`bits`, which are the ledger's (`productClosing_width`, `product_phaseLoss`); at the certified
product's record bits it is `productClosingBlock_checkedAt`.
`crates/binary-jolt-verifier/src/grinding/phase.rs::PhaseGroups::binary_gather` -/
theorem pointClosingBlock_checkedAt {τ : Type} (q : StateBatch d τ) (full : FullShape)
    (keyOf : I → σ → τ) (pre : Step I B σ) (setPre : σ → d.link.Pre → σ) {data : B.Data}
    {gathered native : τ → Prop} {post : d.link.Pre → B.Data → Prop} {finish : σ → Prop}
    (finish_post : ∀ v u, finish (setPre v u) → post u data)
    (sound : q.Sound data gathered native post
      (ledgerError (FullShape.routerSlotsRows full) (slotRoundsSpec q.exit)))
    (closing : full.base.gathered = true) (bits : ℕ) {site : Ledger.Epoch1.Site}
    {guard : Ledger.Epoch1.Guard}
    (phase : FullShape.closingPhase full = some (site, guard, Ledger.group (.point bits) 0, 5))
    {i : I} {gatherStart : σ → Prop}
    (g : q.ClosingGather keyOf i (bits + 5) gathered native gatherStart (bits + 1)) :
    ∃ preRows, FullShape.slotRegistrationRows full = preRows ++
        Ledger.Full.lift (Ledger.Epoch1.draw site guard
          (Ledger.Epoch1.gatherParts (Ledger.group (.point bits) 0) 5 true)) ∧
      ∀ {regStart : σ → Prop}, pre.CheckedAt preRows i data regStart gatherStart →
        ((pre.andThen g.step).andThen (q.roundsStep keyOf setPre)).CheckedAt full.slotEvents
          i data regStart finish := by
  have block := q.closingBlock_checkedAt full keyOf pre setPre finish_post sound closing phase
    (g.cast (productClosing_width bits).symm (product_phaseLoss bits).symm)
  rwa [KeyedClosing.step_cast] at block

/-- **With a closing crossing family, the closing block from the split.** The registrations,
the family's gather and the slot rounds are certified as one block at the slot section's rows
(`closingBlock_checkedAt`, at the ledger's width three, with no head group, and loss one,
`crossing_phaseLoss`), with the keyed closing gather `KeyedClosing.ofCrossingSplit` at the
family's errors. The draw is `ClosingDraw.ofCrossing` at the family's crossing gather `base v`
for the router's trace and RAM gathers; any `ClosingDraw` with that share serves.

Why each premise is there:
* `finish_post`, `sound`, `closing`, `phase`: as in `closingBlock_checkedAt`, with the last
  occupied crossing family `family` closing.
* `split`: the registered sum at a state is the residual through the binary product plus the
  later gathers' residuals.
* `store`, `stateOf`, `lanes_store`, `mix_store`, `key_store`, `native_const`: how the host's
  value stores the gather's draws (`KeyedClosing`).
* `draw`: the family's gather keeps the residual through the product and adds its share.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` (the last
crossing family's registration) -/
theorem crossingClosingBlock_checkedAt (full : FullShape) (keyOf : I → σ → σ)
    (pre : Step I B σ) (setPre : σ → d.link.Pre → σ) {data : B.Data}
    {native : σ → Prop} {post : d.link.Pre → B.Data → Prop} {finish : σ → Prop}
    (finish_post : ∀ v u, finish (setPre v u) → post u data)
    (sound : q.Sound data (q.Gathered data) native post
      (ledgerError (FullShape.routerSlotsRows full) (slotRoundsSpec q.exit)))
    (closing : full.base.gathered = true) {family : StraddleFamily}
    (phase : FullShape.closingPhase full = some (.straddleGather family, .phase 1, [], 3))
    {i : I} {encoded : Prop} (split : d.RegisteredSplit i data encoded q.gathersOf)
    (store : σ → (Fin (3 + 2) → F128) × Weights → σ) (stateOf : σ → (Fin 3 → F128) → σ)
    (lanes_store : ∀ v z mix, q.lanesOf i (store v (z, mix)) = gatherLanes z)
    (mix_store : ∀ v z mix, q.mixOf i (store v (z, mix)) = mix)
    (key_store : ∀ v z mix, keyOf i (store v (z, mix)) = stateOf v (gatherCoefficients z))
    (native_const : ∀ v c c', native (stateOf v c) → native (stateOf v c'))
    (errors : σ → Fin 3 → F128)
    (draw : split.ClosingDraw stateOf fun v c => dotProduct c (errors v)) :
    ∃ preRows, FullShape.slotRegistrationRows full = preRows ++
        Ledger.Full.lift (Ledger.Epoch1.draw (.straddleGather family) (.phase 1)
          (Ledger.Epoch1.gatherParts [] 3 true)) ∧
      ∀ {regStart : σ → Prop}, pre.CheckedAt preRows i data regStart
          (fun v => encoded → d.residualThrough i data v + draw.rest v = 0 ∧ errors v = 0) →
        ((pre.andThen (KeyedClosing.ofCrossingSplit split crossing_phaseLoss store stateOf
            lanes_store mix_store key_store native_const errors draw).step).andThen
          (q.roundsStep keyOf setPre)).CheckedAt full.slotEvents i data regStart finish :=
  q.closingBlock_checkedAt full keyOf pre setPre finish_post sound closing phase
    (KeyedClosing.ofCrossingSplit split crossing_phaseLoss store stateOf lanes_store mix_store
      key_store native_const errors draw)

/-- **With a closing product registered after the certified one, the closing block from the
split.** The registrations, the later product's gather and the slot rounds are certified as one
block at the slot section's rows (`closingBlock_checkedAt`, at the ledger's width $m + 5$ and
loss $m + 1$ for the later product's record bits $m$, `productClosing_width`,
`product_phaseLoss`), with the keyed closing gather `KeyedClosing.ofLaterProductSplit`. The draw
is `ClosingDraw.ofLaterProduct` for the later product's binary gathers. The premises are those
of `crossingClosingBlock_checkedAt`, with the later product `view` closing, its claims `claims`
and `membership`, its record point's bound (`productMembership`).
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::register` -/
theorem laterProductClosingBlock_checkedAt (full : FullShape) (keyOf : I → σ → σ)
    (pre : Step I B σ) (setPre : σ → d.link.Pre → σ) {data : B.Data}
    {native : σ → Prop} {post : d.link.Pre → B.Data → Prop} {finish : σ → Prop}
    (finish_post : ∀ v u, finish (setPre v u) → post u data)
    (sound : q.Sound data (q.Gathered data) native post
      (ledgerError (FullShape.routerSlotsRows full) (slotRoundsSpec q.exit)))
    (closing : full.base.gathered = true) (view : BinaryView B) {site : Ledger.Epoch1.Site}
    {guard : Ledger.Epoch1.Guard}
    (phase : FullShape.closingPhase full =
      some (site, guard, Ledger.group (.point view.logRecords) 0, 5))
    {i : I} {encoded : Prop} (split : d.RegisteredSplit i data encoded q.gathersOf)
    (store : σ → (Fin (view.logRecords + 5 + 2) → F128) × Weights → σ)
    (stateOf : σ → (Fin (view.logRecords + 5) → F128) → σ)
    (lanes_store : ∀ v z mix, q.lanesOf i (store v (z, mix)) = gatherLanes z)
    (mix_store : ∀ v z mix, q.mixOf i (store v (z, mix)) = mix)
    (key_store : ∀ v z mix, keyOf i (store v (z, mix)) = stateOf v (gatherCoefficients z))
    (native_const : ∀ v c c', native (stateOf v c) → native (stateOf v c'))
    (rhoOf : σ → Fin view.logRecords → F128) (valuesOf : σ → Fin 4 → F128)
    (claims : σ → Prop)
    (draw : split.ClosingDraw stateOf fun v c => view.gatherResidual (rhoOf v)
      (productSigma view c) (valuesOf v) (productLambdas view c) data)
    (membership : ∀ v, ¬ claims v → Pr{let sigma ← $ᵗ (Fin view.logRecords → F128)}[
      view.GatherClaims (rhoOf v) sigma (valuesOf v) data] ≤ Ledger.nodeError view.logRecords) :
    ∃ preRows, FullShape.slotRegistrationRows full = preRows ++
        Ledger.Full.lift (Ledger.Epoch1.draw site guard
          (Ledger.Epoch1.gatherParts (Ledger.group (.point view.logRecords) 0) 5 true)) ∧
      ∀ {regStart : σ → Prop}, pre.CheckedAt preRows i data regStart
          (fun v => encoded → d.residualThrough i data v + draw.rest v = 0 ∧ claims v) →
        ((pre.andThen (KeyedClosing.ofLaterProductSplit split view rfl store stateOf lanes_store
            mix_store key_store native_const rhoOf valuesOf claims draw membership).step).andThen
          (q.roundsStep keyOf setPre)).CheckedAt full.slotEvents i data regStart finish :=
  q.pointClosingBlock_checkedAt full keyOf pre setPre finish_post sound closing view.logRecords
    phase (KeyedClosing.ofLaterProductSplit split view rfl store stateOf lanes_store mix_store
      key_store native_const rhoOf valuesOf claims draw membership)

/-- **With the certified product closing its own registration, the closing block from the
split.** This is `productClosingBlock_checkedAt` with the keyed closing gather
`KeyedClosing.ofProductSplit`, whose draw sets the router's $(\sigma, \lambda)$ with no gather
after it (`draw`). Beyond the premises of `crossingClosingBlock_checkedAt`, the digits encode
the view's pointers under `encoded` (`encodes`).
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::register` -/
theorem certifiedClosingBlock_checkedAt (full : FullShape) (keyOf : I → σ → σ)
    (pre : Step I B σ) (setPre : σ → d.link.Pre → σ) {data : B.Data}
    {native : σ → Prop} {post : d.link.Pre → B.Data → Prop} {finish : σ → Prop}
    (finish_post : ∀ v u, finish (setPre v u) → post u data)
    (sound : q.Sound data (q.Gathered data) native post
      (ledgerError (FullShape.routerSlotsRows full) (slotRoundsSpec q.exit)))
    (closing : full.base.gathered = true) {site : Ledger.Epoch1.Site}
    {guard : Ledger.Epoch1.Guard}
    (phase : FullShape.closingPhase full =
      some (site, guard, Ledger.group (.point d.view.logRecords) 0, 5))
    {i : I} {encoded : Prop} (split : d.RegisteredSplit i data encoded q.gathersOf)
    (digits : DigitPointer B d.view.logT)
    (encodes : encoded → digits.Encodes data d.view.logRecords (d.view.pointer data))
    (store : σ → (Fin (d.view.logRecords + 5 + 2) → F128) × Weights → σ)
    (stateOf : σ → (Fin (d.view.logRecords + 5) → F128) → σ)
    (lanes_store : ∀ v z mix, q.lanesOf i (store v (z, mix)) = gatherLanes z)
    (mix_store : ∀ v z mix, q.mixOf i (store v (z, mix)) = mix)
    (key_store : ∀ v z mix, keyOf i (store v (z, mix)) = stateOf v (gatherCoefficients z))
    (native_const : ∀ v c c', native (stateOf v c) → native (stateOf v c'))
    (draw : split.ProductDraw stateOf) :
    ∃ preRows, FullShape.slotRegistrationRows full = preRows ++
        Ledger.Full.lift (Ledger.Epoch1.draw site guard
          (Ledger.Epoch1.gatherParts (Ledger.group (.point d.view.logRecords) 0) 5 true)) ∧
      ∀ {regStart : σ → Prop}, pre.CheckedAt preRows i data regStart
          (fun v => encoded → (d.view.PackedClaim (d.host.endpoint (d.outerOf i v))
            (d.host.values (d.outerOf i v)) data → d.view.EndpointClaim
              (d.host.endpoint (d.outerOf i v)) (d.host.values (d.outerOf i v)) data ∧
                d.view.MembershipHolds data)) →
        ((pre.andThen (KeyedClosing.ofProductSplit split digits encodes rfl store stateOf
            lanes_store mix_store key_store native_const draw).step).andThen
          (q.roundsStep keyOf setPre)).CheckedAt full.slotEvents i data regStart finish :=
  q.productClosingBlock_checkedAt full keyOf pre setPre finish_post sound closing phase
    (KeyedClosing.ofProductSplit split digits encodes rfl store stateOf lanes_store mix_store
      key_store native_const draw)

end StateBatch

end Schedule.SlotHandoff

end BinaryJoltQed.Piop.Composition.Full
