import BinaryJoltQed.Piop.Composition.Full.Interface.Host.Peel.Later
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.StraddleShare

/-!
# The closing gather's coefficients at the state after registration

With a closing gather the slot batch is read at the state after registration, and its gathered
part there is the registered sum of the gathers (`StateBatch.Gathered`). The closing gather's
own bound (`SlotHandoff.KeyedClosing.coefficients`) says: from a false start, uniform
coefficients make that registered sum hold rarely. Where the registered gathers split in the
order of the transcript (`CycleJoinStage.RegisteredSplit`), the registered sum is the residual
through the binary product plus the later gathers' residuals, and the bound follows from the
closing provider's own draw:

* a closing crossing family: its share is $\lambda e_0 + \ell e_1 + h e_2$ over the errors of its
  three claims, fixed before its coefficients (`ClosingDraw.ofCrossing`, from
  `CrossingGather.share_withCoefficients`), so the bound is one loss
  (`RegisteredSplit.crossing_coefficients`, from `prEvent_affine_eq_zero_le`);
* a closing product registered after the certified one (Zbc after Xgf128): its record point and
  coefficients peel it off at $m + 1$ losses (`RegisteredSplit.laterProduct_coefficients`, from
  `productPeel_bound`);
* the certified product closing itself, with no later gather: its record point and coefficients
  are the router's $(\sigma, \lambda)$, at $m + 1$ losses
  (`RegisteredSplit.product_coefficients`, from `SlotHandoff.product_coefficients`).

The keyed closing gathers built from these (`KeyedClosing.ofCrossingSplit`,
`KeyedClosing.ofProductSplit`) carry the bound as a proved field, so
`KeyedClosing.step_checkedAt` needs no bound of its own there. The state type is the value type:
the state after registration at coefficients `c` is a value `stateOf v c`.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` (the
registrations), `crates/binary-jolt-verifier/src/stages/engine/prefix.rs::reduce` (the gathers' sum)

## Main results

* `CycleJoinStage.RegisteredSplit.registeredSum_iff`: the registered sum at a state, split.
* `RegisteredSplit.ClosingDraw.through_state`, `RegisteredSplit.ClosingDraw.after_residual`: the
  closing provider's draw keeps the residual through the binary product and adds exactly its
  share; for a closing product its share is its gather residual
  (`RegisteredSplit.ClosingDraw.ofLaterProduct`), for a closing crossing family
  $\lambda e_0 + \ell e_1 + h e_2$ (`RegisteredSplit.ClosingDraw.ofCrossing`).
* `RegisteredSplit.ProductDraw`: the certified product's own draw, which sets the router's
  $(\sigma, \lambda)$ with no gather after it; `RegisteredSplit.ProductDraw.ofStore` builds it
  from the laws of how the value stores the draw (`CycleJoinStage.DrawStore`).
* `RegisteredSplit.crossing_coefficients`, `RegisteredSplit.laterProduct_coefficients`,
  `RegisteredSplit.product_coefficients`: the closing gather's bound from the split.
* `SlotHandoff.KeyedClosing.ofCrossingSplit`, `SlotHandoff.KeyedClosing.ofProductSplit`: the
  keyed closing gather with that bound.
* `SlotHandoff.StateBatch.productClosingBlock_checkedAt`: the closing block for a closing
  product at the gather's width $m + 5$ and loss $m + 1$, which are the ledger's
  (`SlotHandoff.productClosing_width`).
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive OracleComp
open Verifier.Transcript (F128)
open Piop.Binary (BinaryView DigitPointer)
open Router.Slots.Virtual (Weights RoutedGather RegisteredSum jointValue)
open Schedule.SlotHandoff (productSigma productLambdas)
open Ledger.Full (FullShape)
open scoped ENNReal

namespace Schedule

variable {I : Type} {B : OracleBundle} {σ : Type}

namespace CycleJoinStage

variable {d : CycleJoinStage I B σ} {i : I} {data : B.Data} {encoded : Prop}
  {gathersOf : σ → List (RoutedGather B)}

/-- **The registered sum at a state, split**: under `encoded`, the gathers' joint value is their
registered sum exactly when the residual through the binary product plus the later gathers'
residuals vanishes (`Router.Slots.Virtual.registeredSum_iff`). -/
theorem RegisteredSplit.registeredSum_iff (split : d.RegisteredSplit i data encoded gathersOf)
    (held : encoded) (w : σ) :
    RegisteredSum d.view.logT (gathersOf w) (jointValue (gathersOf w)) data ↔
      d.residualThrough i data w +
        ((split.after w).map fun g => g.residual d.view.logT data).sum = 0 := by
  rw [Router.Slots.Virtual.registeredSum_iff, split.total_eq w held]

/-- **The closing provider's draw at the state after it.** Let `stateOf v c` be the state after
the closing provider draws its coefficients `c` from the value `v`. The draw stores only its own
coefficients: the outer output and the certified product's gather draw stay as they were
(`outer_state`, `sigma_state`, `lambdas_state`). The gathers registered after the certified
product's coefficients are `earlier v`, fixed before the draw, then the closing provider's own
gathers `own v c` (`after_state`), and the residual sum of its own gathers is its share
`share v c` (`own_residual`).
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` (the
registrations in order) -/
structure RegisteredSplit.ClosingDraw (split : d.RegisteredSplit i data encoded gathersOf)
    {n : ℕ} (stateOf : σ → (Fin n → F128) → σ) (share : σ → (Fin n → F128) → F128) where
  /-- The later gathers registered before the closing provider's draw. -/
  earlier : σ → List (RoutedGather B)
  /-- The closing provider's own gathers at its coefficients. -/
  own : σ → (Fin n → F128) → List (RoutedGather B)
  /-- The later gathers at the state after the draw. -/
  after_state : ∀ v c, split.after (stateOf v c) = earlier v ++ own v c
  /-- The closing provider's residual is its share. -/
  own_residual : ∀ v c, ((own v c).map fun g => g.residual d.view.logT data).sum = share v c
  /-- The draw keeps the outer output. -/
  outer_state : ∀ v c, d.outerOf i (stateOf v c) = d.outerOf i v
  /-- The draw keeps the certified product's record point. -/
  sigma_state : ∀ v c, d.sigmaOf i (stateOf v c) = d.sigmaOf i v
  /-- The draw keeps the certified product's coefficients. -/
  lambdas_state : ∀ v c, d.lambdasOf i (stateOf v c) = d.lambdasOf i v

namespace RegisteredSplit.ClosingDraw

variable {split : d.RegisteredSplit i data encoded gathersOf} {n : ℕ}
  {stateOf : σ → (Fin n → F128) → σ} {share : σ → (Fin n → F128) → F128}

/-- The residual of the later gathers registered before the closing provider's draw. -/
def rest (draw : split.ClosingDraw stateOf share) (v : σ) : F128 :=
  ((draw.earlier v).map fun g => g.residual d.view.logT data).sum

/-- **The draw leaves the residual through the certified product as it was.** -/
theorem through_state (draw : split.ClosingDraw stateOf share) (v : σ) (c : Fin n → F128) :
    d.residualThrough i data (stateOf v c) = d.residualThrough i data v := by
  unfold residualThrough
  rw [draw.outer_state, draw.sigma_state, draw.lambdas_state]

/-- **The draw adds exactly its share to the later gathers' residual.** -/
theorem after_residual (draw : split.ClosingDraw stateOf share) (v : σ) (c : Fin n → F128) :
    ((split.after (stateOf v c)).map fun g => g.residual d.view.logT data).sum =
      draw.rest v + share v c := by
  rw [draw.after_state, List.map_append, List.sum_append, draw.own_residual]
  rfl

/-- **A closing product registered after the certified one, as a closing draw.** Its own gathers
are the binary gathers of its view at its record point and coefficients
(`BinaryView.binaryGathers`), whose residual sum is its gather residual by definition
(`BinaryView.gatherResidual`). Both products read the same trace (`sameT`).
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::register` -/
def ofLaterProduct (view : BinaryView B) (sameT : view.logT = d.view.logT)
    {stateOf : σ → (Fin (view.logRecords + 5) → F128) → σ}
    (earlier : σ → List (RoutedGather B))
    (rhoOf : σ → Fin view.logRecords → F128) (valuesOf : σ → Fin 4 → F128)
    (after_state : ∀ v c, split.after (stateOf v c) = earlier v ++
      view.binaryGathers (rhoOf v) (productSigma view c) (BinaryView.gatheredValues (valuesOf v))
        (productLambdas view c) (view.pointer data))
    (outer_state : ∀ v c, d.outerOf i (stateOf v c) = d.outerOf i v)
    (sigma_state : ∀ v c, d.sigmaOf i (stateOf v c) = d.sigmaOf i v)
    (lambdas_state : ∀ v c, d.lambdasOf i (stateOf v c) = d.lambdasOf i v) :
    split.ClosingDraw stateOf fun v c => view.gatherResidual (rhoOf v) (productSigma view c)
      (valuesOf v) (productLambdas view c) data where
  earlier := earlier
  own v c := view.binaryGathers (rhoOf v) (productSigma view c)
    (BinaryView.gatheredValues (valuesOf v)) (productLambdas view c) (view.pointer data)
  after_state := after_state
  own_residual _ _ := by
    rw [← sameT]
    rfl
  outer_state := outer_state
  sigma_state := sigma_state
  lambdas_state := lambdas_state

/-- **A closing crossing family, as a closing draw.** The family's values, record point and
weights are fixed at the value `v` before its gather draw (`base v`); its own gathers are its
trace gather and its RAM gather at the drawn coefficients $(\lambda, \ell, h)$, trace first, and
their residual sum is $\lambda e_0 + \ell e_1 + h e_2$ over the errors of its three values
(`CrossingGather.share_withCoefficients`), so the share needs no premise.
`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs::ValuePoint::register`,
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` (the trace
and RAM gathers of the last crossing family) -/
def ofCrossing (base : σ → Router.Cycles.Join.CrossingGather B)
    {stateOf : σ → (Fin 3 → F128) → σ} (earlier : σ → List (RoutedGather B))
    (after_state : ∀ v c, split.after (stateOf v c) = earlier v ++
      [((base v).withCoefficients c).gather, ((base v).withCoefficients c).ram])
    (outer_state : ∀ v c, d.outerOf i (stateOf v c) = d.outerOf i v)
    (sigma_state : ∀ v c, d.sigmaOf i (stateOf v c) = d.sigmaOf i v)
    (lambdas_state : ∀ v c, d.lambdasOf i (stateOf v c) = d.lambdasOf i v) :
    split.ClosingDraw stateOf fun v c => dotProduct c ((base v).errors d.view.logT data) where
  earlier := earlier
  own v c := [((base v).withCoefficients c).gather, ((base v).withCoefficients c).ram]
  after_state := after_state
  own_residual v c := (base v).share_withCoefficients d.view.logT data c
  outer_state := outer_state
  sigma_state := sigma_state
  lambdas_state := lambdas_state

end RegisteredSplit.ClosingDraw

/-- **The certified product's own closing draw.** Let `stateOf v c` be the state after the
certified product draws its record point and five coefficients `c` from the value `v`. No gather
registers after it (`none_after`), and the state carries the same outer output with the drawn
vector as the router's $(\sigma, \lambda)$ (`outer_state`, `sigma_state`, `lambdas_state`).
Unlike a `ClosingDraw`, this draw changes the record point and coefficients that the residual
through the product reads, so its share is that residual itself (`through_state`).
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::register` -/
structure RegisteredSplit.ProductDraw (split : d.RegisteredSplit i data encoded gathersOf)
    (stateOf : σ → (Fin (d.view.logRecords + 5) → F128) → σ) : Prop where
  /-- No gather registers after the product's coefficients. -/
  none_after : ∀ v c, split.after (stateOf v c) = []
  /-- The draw keeps the outer output. -/
  outer_state : ∀ v c, d.outerOf i (stateOf v c) = d.outerOf i v
  /-- The router's record point is the drawn one. -/
  sigma_state : ∀ v c, d.sigmaOf i (stateOf v c) = productSigma d.view c
  /-- The router's coefficients are the drawn ones. -/
  lambdas_state : ∀ v c, d.lambdasOf i (stateOf v c) = productLambdas d.view c

/-- **The certified product's draw sets the residual through the product** to the prior term
plus the product's gather residual at the drawn record point and coefficients. -/
theorem RegisteredSplit.ProductDraw.through_state
    {split : d.RegisteredSplit i data encoded gathersOf}
    {stateOf : σ → (Fin (d.view.logRecords + 5) → F128) → σ} (draw : split.ProductDraw stateOf)
    (v : σ) (c : Fin (d.view.logRecords + 5) → F128) :
    d.residualThrough i data (stateOf v c) =
      d.host.prior (d.outerOf i v) (productSigma d.view c) data +
        d.view.gatherResidual (d.host.endpoint (d.outerOf i v)) (productSigma d.view c)
          (d.host.values (d.outerOf i v)) (productLambdas d.view c) data := by
  unfold residualThrough
  rw [draw.outer_state, draw.sigma_state, draw.lambdas_state]

/-- **How the host's value stores the router's gather draw.** `set v sigma lambdas` is the value
`v` with the record point `sigma` and the five coefficients `lambdas` stored where the router
reads them. Storing the draw keeps the outer output (`outer_set`), and reading the stored record
point and coefficients gives them back (`sigma_set`, `lambdas_set`).
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::register`
(the drawn record point and coefficients) -/
structure DrawStore (d : CycleJoinStage I B σ) (i : I) where
  /-- The value with the router's gather draw stored. -/
  set : σ → (Fin d.view.logRecords → F128) → (Fin 5 → F128) → σ
  /-- Storing the draw keeps the outer output. -/
  outer_set : ∀ v sigma lambdas, d.outerOf i (set v sigma lambdas) = d.outerOf i v
  /-- Reading the stored record point gives it back. -/
  sigma_set : ∀ v sigma lambdas, d.sigmaOf i (set v sigma lambdas) = sigma
  /-- Reading the stored coefficients gives them back. -/
  lambdas_set : ∀ v sigma lambdas, d.lambdasOf i (set v sigma lambdas) = lambdas

/-- The state after the certified product's draw of the vector `c`: its first $m$ coordinates
stored as the record point and its last five as the coefficients. -/
def DrawStore.stateOf (store : d.DrawStore i) (v : σ) (c : Fin (d.view.logRecords + 5) → F128) :
    σ :=
  store.set v (productSigma d.view c) (productLambdas d.view c)

/-- **The certified product's draw from the laws of the value.** If the value stores the draw
as `store` says, and the split has no gather after the certified product (it registers last, so
`split.after` is empty at every value), then storing the drawn vector is a `ProductDraw`. -/
theorem RegisteredSplit.ProductDraw.ofStore (split : d.RegisteredSplit i data encoded gathersOf)
    (store : d.DrawStore i) (none_after : ∀ v, split.after v = []) :
    split.ProductDraw store.stateOf where
  none_after _ _ := none_after _
  outer_state v _ := store.outer_set v _ _
  sigma_state v _ := store.sigma_set v _ _
  lambdas_state v _ := store.lambdas_set v _ _

/-- **A closing crossing family's bound from the split.** Let `stateOf v c` be the state after
the family's gather draws the coefficients `c` from the value `v`. The draw keeps the residual
through the binary product and adds the family's share $\sum_k c_k e_k$ over the errors
`errors v` of its claims to `draw.rest v`, the residual of the later gathers fixed before it
(`draw`, `ClosingDraw.through_state`, `ClosingDraw.after_residual`). For the router's trace and
RAM gathers of the family, `ClosingDraw.ofCrossing` builds `draw` with `errors v` the errors of
its three values (`CrossingGather.errors`). Then from a false start, the encoding holding while
the residual before the family or some claim is not zero, the registered sum holds at the state
with chance at most one loss.
`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs:188-191` (`gather_lambdas::<3>`) -/
theorem RegisteredSplit.crossing_coefficients (split : d.RegisteredSplit i data encoded gathersOf)
    {n : ℕ} (stateOf : σ → (Fin n → F128) → σ)
    (errors : σ → Fin n → F128)
    (draw : split.ClosingDraw stateOf fun v c => dotProduct c (errors v))
    (v : σ)
    (false_start : ¬ (encoded → d.residualThrough i data v + draw.rest v = 0 ∧ errors v = 0)) :
    Pr{let c ← $ᵗ (Fin n → F128)}[RegisteredSum d.view.logT (gathersOf (stateOf v c))
      (jointValue (gathersOf (stateOf v c))) data] ≤ Ledger.nodeError 1 := by
  obtain ⟨held, false_pair⟩ := not_imp.mp false_start
  refine (prEvent_mono _ _ (fun c => d.residualThrough i data v + draw.rest v +
    dotProduct c (errors v) = 0) fun c sum => ?_).trans (prEvent_affine_eq_zero_le _ _ ?_)
  · rw [split.registeredSum_iff held, draw.through_state, draw.after_residual, ← add_assoc]
      at sum
    exact sum
  · by_contra both
    exact false_pair ⟨not_not.mp (not_or.mp both).1, not_not.mp (not_or.mp both).2⟩

/-- **A closing product registered after the certified one: its bound from the split.** Let
`stateOf v c` be the state after the later product `view` draws its record point and five
coefficients `c` from the value `v`. The draw keeps the residual through the certified product
and adds the later product's gather residual at the drawn record point and coefficients to
`draw.rest v`, the residual of the later gathers fixed before it (`draw`, built by
`ClosingDraw.ofLaterProduct` from the later product's binary gathers). Then from a false
start, the encoding holding while the residual before the later product is not zero or its
claims fail, the registered sum holds at the state with chance at most $m + 1$ losses
(`productPeel_bound`, with `membership` its record point's bound, `productMembership`).
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::register` -/
theorem RegisteredSplit.laterProduct_coefficients
    (split : d.RegisteredSplit i data encoded gathersOf) (view : BinaryView B)
    (stateOf : σ → (Fin (view.logRecords + 5) → F128) → σ)
    (rhoOf : σ → Fin view.logRecords → F128) (valuesOf : σ → Fin 4 → F128)
    (claims : σ → Prop)
    (draw : split.ClosingDraw stateOf fun v c => view.gatherResidual (rhoOf v)
      (productSigma view c) (valuesOf v) (productLambdas view c) data)
    (membership : ∀ v, ¬ claims v → Pr{let sigma ← $ᵗ (Fin view.logRecords → F128)}[
      view.GatherClaims (rhoOf v) sigma (valuesOf v) data] ≤ Ledger.nodeError view.logRecords)
    (v : σ)
    (false_start : ¬ (encoded → d.residualThrough i data v + draw.rest v = 0 ∧ claims v)) :
    Pr{let c ← $ᵗ (Fin (view.logRecords + 5) → F128)}[RegisteredSum d.view.logT
      (gathersOf (stateOf v c)) (jointValue (gathersOf (stateOf v c))) data] ≤
      Ledger.nodeError (view.logRecords + 1) := by
  obtain ⟨held, false_pair⟩ := not_imp.mp false_start
  refine (prEvent_mono _ _ (fun c => d.residualThrough i data v + draw.rest v +
    view.gatherResidual (rhoOf v) (productSigma view c) (valuesOf v) (productLambdas view c)
      data = 0) fun c sum => ?_).trans
    (productPeel_bound view data _ (rhoOf v) (valuesOf v) (membership v) false_pair)
  rw [split.registeredSum_iff held, draw.through_state, draw.after_residual, ← add_assoc] at sum
  exact sum

/-- **The certified product closing the slot inputs: its bound from the split.** Let
`stateOf v c` be the state after the product draws its record point and five coefficients `c`,
which become the router's $(\sigma, \lambda)$ with no gather after them (`draw`). Then from a false
start, the encoding holding (`encodes`) and the packed claim holding while the endpoint claim or
the membership relation fails, the registered sum holds at the state with chance at most
$m + 1$ losses (`SlotHandoff.product_coefficients`). The prior term may depend on $\sigma$.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::register` -/
theorem RegisteredSplit.product_coefficients (split : d.RegisteredSplit i data encoded gathersOf)
    (digits : DigitPointer B d.view.logT)
    (encodes : encoded → digits.Encodes data d.view.logRecords (d.view.pointer data))
    (stateOf : σ → (Fin (d.view.logRecords + 5) → F128) → σ)
    (draw : split.ProductDraw stateOf) (v : σ)
    (false_start : ¬ (encoded → (d.view.PackedClaim (d.host.endpoint (d.outerOf i v))
      (d.host.values (d.outerOf i v)) data →
        d.view.EndpointClaim (d.host.endpoint (d.outerOf i v)) (d.host.values (d.outerOf i v))
          data ∧ d.view.MembershipHolds data))) :
    Pr{let c ← $ᵗ (Fin (d.view.logRecords + 5) → F128)}[RegisteredSum d.view.logT
      (gathersOf (stateOf v c)) (jointValue (gathersOf (stateOf v c))) data] ≤
      Ledger.nodeError (d.view.logRecords + 1) := by
  obtain ⟨held, false_imp⟩ := not_imp.mp false_start
  obtain ⟨packed, false_pair⟩ := not_imp.mp false_imp
  refine (prEvent_mono _ _ (fun c => d.host.prior (d.outerOf i v) (productSigma d.view c) data +
    d.view.gatherResidual (d.host.endpoint (d.outerOf i v)) (productSigma d.view c)
      (d.host.values (d.outerOf i v)) (productLambdas d.view c) data = 0) fun c sum => ?_).trans
    (SlotHandoff.product_coefficients d.view digits data _ _
      (fun sigma => d.host.prior (d.outerOf i v) sigma data) (encodes held) packed false_pair)
  rw [split.registeredSum_iff held, draw.none_after, List.map_nil, List.sum_nil, add_zero,
    draw.through_state] at sum
  exact sum

end CycleJoinStage

namespace SlotHandoff

variable {d : CycleJoinStage I B σ} {i : I} {data : B.Data} {encoded : Prop}
  {gathersOf : σ → List (RoutedGather B)} {lanesOf : σ → Fin 2 → F128}
  {mixOf : σ → Weights} {keyOf : σ → σ} {native : σ → Prop}

/-- **The keyed closing gather of a closing crossing family, with its bound from the split.**
The state after registration is a value; its gathered part is the registered sum of the gathers
there, and the gather's start is "under the encoding, the residual before the family is zero and
its claims are true". The bound is `RegisteredSplit.crossing_coefficients`, at the loss `loss`
of the ledger's phase, one (`price`). -/
def KeyedClosing.ofCrossingSplit (split : d.RegisteredSplit i data encoded gathersOf) {n : ℕ}
    {loss : ℕ} (price : loss = 1) (store : σ → (Fin (n + 2) → F128) × Weights → σ)
    (stateOf : σ → (Fin n → F128) → σ)
    (lanes_store : ∀ v z mix, lanesOf (store v (z, mix)) = gatherLanes z)
    (mix_store : ∀ v z mix, mixOf (store v (z, mix)) = mix)
    (key_store : ∀ v z mix, keyOf (store v (z, mix)) = stateOf v (gatherCoefficients z))
    (native_const : ∀ v c c', native (stateOf v c) → native (stateOf v c'))
    (errors : σ → Fin n → F128)
    (draw : split.ClosingDraw stateOf fun v c => dotProduct c (errors v)) :
    KeyedClosing lanesOf mixOf keyOf n
      (fun t => RegisteredSum d.view.logT (gathersOf t) (jointValue (gathersOf t)) data) native
      (fun v => encoded → d.residualThrough i data v + draw.rest v = 0 ∧ errors v = 0)
      loss where
  store := store
  stateOf := stateOf
  lanes_store := lanes_store
  mix_store := mix_store
  key_store := key_store
  native_const := native_const
  coefficients v false_start _ := by
    rw [price]
    exact split.crossing_coefficients stateOf errors draw v false_start

/-- **The keyed closing gather of the certified product closing the slot inputs, with its bound
from the split.** The state after registration is a value; its gathered part is the registered
sum of the gathers there, and the gather's start is "under the encoding, the packed claim gives
the endpoint claim and the membership relation". The bound is
`RegisteredSplit.product_coefficients`, at the loss `loss` of the ledger's phase, the record
bits plus one (`price`, `product_phaseLoss`). -/
def KeyedClosing.ofProductSplit (split : d.RegisteredSplit i data encoded gathersOf)
    (digits : DigitPointer B d.view.logT)
    (encodes : encoded → digits.Encodes data d.view.logRecords (d.view.pointer data))
    {loss : ℕ} (price : loss = d.view.logRecords + 1)
    (store : σ → (Fin (d.view.logRecords + 5 + 2) → F128) × Weights → σ)
    (stateOf : σ → (Fin (d.view.logRecords + 5) → F128) → σ)
    (lanes_store : ∀ v z mix, lanesOf (store v (z, mix)) = gatherLanes z)
    (mix_store : ∀ v z mix, mixOf (store v (z, mix)) = mix)
    (key_store : ∀ v z mix, keyOf (store v (z, mix)) = stateOf v (gatherCoefficients z))
    (native_const : ∀ v c c', native (stateOf v c) → native (stateOf v c'))
    (draw : split.ProductDraw stateOf) :
    KeyedClosing lanesOf mixOf keyOf (d.view.logRecords + 5)
      (fun t => RegisteredSum d.view.logT (gathersOf t) (jointValue (gathersOf t)) data) native
      (fun v => encoded → (d.view.PackedClaim (d.host.endpoint (d.outerOf i v))
        (d.host.values (d.outerOf i v)) data → d.view.EndpointClaim
          (d.host.endpoint (d.outerOf i v)) (d.host.values (d.outerOf i v)) data ∧
            d.view.MembershipHolds data)) loss where
  store := store
  stateOf := stateOf
  lanes_store := lanes_store
  mix_store := mix_store
  key_store := key_store
  native_const := native_const
  coefficients v false_start _ := by
    rw [price]
    exact split.product_coefficients digits encodes stateOf draw v false_start

variable {τ : Type} {keyAt : σ → τ} {gatheredAt nativeAt : τ → Prop}
  {gatherStart : σ → Prop}

/-- **A keyed closing gather at an equal width and loss.** The closing gather's draws do not
change when its width or loss is written another way. -/
def KeyedClosing.cast {n n' loss loss' : ℕ}
    (g : KeyedClosing lanesOf mixOf keyAt n gatheredAt nativeAt gatherStart loss)
    (width : n = n') (price : loss = loss') :
    KeyedClosing lanesOf mixOf keyAt n' gatheredAt nativeAt gatherStart loss' :=
  width ▸ price ▸ g

/-- The cast closing gather is the same schedule step. -/
theorem KeyedClosing.step_cast {n n' loss loss' : ℕ}
    (g : KeyedClosing lanesOf mixOf keyAt n gatheredAt nativeAt gatherStart loss)
    (width : n = n') (price : loss = loss') :
    (g.cast width price).step (I := I) (B := B) = g.step := by
  subst width price
  rfl

/-- **The width of a closing product gather's first vector** is the record bits plus its five
coefficients: the ledger's record point group draws the record bits.
`crates/binary-jolt-verifier/src/grinding/phase.rs::PhaseGroups::binary_gather` -/
theorem productClosing_width (bits : ℕ) :
    Ledger.Epoch1.coordinates (Ledger.group (.point bits) 0) + 5 = bits + 5 := by
  rw [coordinates_group]
  rfl

namespace StateBatch

variable (q : StateBatch d τ)

/-- **With a closing product, the registrations, its closing gather and the slot rounds are
certified as one block at the slot section's rows.** This is `closingBlock_checkedAt` at a
closing product whose record bits are the view's (`phase`), with the closing gather at width
$m + 5$ and loss $m + 1$, as `KeyedClosing.ofProductSplit` builds it; the ledger's width and loss
are those (`productClosing_width`, `product_phaseLoss`).
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` (the
registrations, and line 251, the slot batch) -/
theorem productClosingBlock_checkedAt (full : FullShape) (keyOf : I → σ → τ)
    (pre : Step I B σ) (setPre : σ → d.link.Pre → σ) {data : B.Data}
    {gathered native : τ → Prop} {post : d.link.Pre → B.Data → Prop} {finish : σ → Prop}
    (finish_post : ∀ v u, finish (setPre v u) → post u data)
    (sound : q.Sound data gathered native post
      (ledgerError (FullShape.routerSlotsRows full) (slotRoundsSpec q.exit)))
    (closing : full.base.gathered = true) {site : Ledger.Epoch1.Site}
    {guard : Ledger.Epoch1.Guard}
    (phase : FullShape.closingPhase full =
      some (site, guard, Ledger.group (.point d.view.logRecords) 0, 5))
    {i : I} {gatherStart : σ → Prop}
    (g : q.ClosingGather keyOf i (d.view.logRecords + 5) gathered native gatherStart
      (d.view.logRecords + 1)) :
    ∃ preRows, FullShape.slotRegistrationRows full = preRows ++
        Ledger.Full.lift (Ledger.Epoch1.draw site guard
          (Ledger.Epoch1.gatherParts (Ledger.group (.point d.view.logRecords) 0) 5 true)) ∧
      ∀ {regStart : σ → Prop}, pre.CheckedAt preRows i data regStart gatherStart →
        ((pre.andThen g.step).andThen (q.roundsStep keyOf setPre)).CheckedAt full.slotEvents
          i data regStart finish := by
  have block := q.closingBlock_checkedAt full keyOf pre setPre finish_post sound closing phase
    (g.cast (productClosing_width d.view.logRecords).symm
      (product_phaseLoss d.view.logRecords).symm)
  rwa [KeyedClosing.step_cast] at block

end StateBatch

end SlotHandoff

end Schedule

end BinaryJoltQed.Piop.Composition.Full
