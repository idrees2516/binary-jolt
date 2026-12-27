import BinaryJoltQed.Piop.Composition.Full.Interface.Host.Slot.GatherPricing
import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.CycleJoinStep

/-!
# The slot step after a closing gather

When a product or crossing registration closes the slot inputs with a gather, Rust's slot batch
draws the native lane pair and the slot mix right after that gather's coefficients
(`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream`, the lane pair;
`crates/binary-jolt-verifier/src/stages/engine.rs::verify` and
`crates/binary-jolt-verifier/src/stages/engine/prefix.rs::reduce`, the mix). The grinding phase of
the gather accounts for both draws: one group for the gather's coefficients widened by the lane
pair, one for the mix (`crates/binary-jolt-verifier/src/grinding/phase.rs::PhaseGroups::gather`),
and the gather itself squeezes only its coefficients
(`grinding/vector.rs::PhaseDraws::gather_lambdas`). The ledger charges the two draws among the
registration rows (`FullShape.slotRegistrationRows`), so the rows of `router.slots` are the 17
rounds alone (`routerSlotsRows_exactlyPricedBy_rounds`).

The step at `router.slots` is then the 17 rounds (`slotRoundsSpec`) on a lane pair and a mix
carried in the value passed between stages (`SlotHandoff`). The closing registration draws
them: the lane pair is the last two coordinates of its first gather vector, and the mix is its
second vector (`FullShape.slotRegistrationSpec`).

## Where the rounds' start condition comes from

The slot batch with gathers draws the lane pair, the mix, then the rounds. Its soundness
(`SlotHandoff.BatchSound`) is its round-by-round tree at the first two draws: the states after
the lane pair and after the mix (`afterLanes`, `afterMix`), the bounds at the two draws, and the
rounds' soundness from `afterMix`. The start condition is split into the part that the gathers'
sum carries and the part that the lane pair tests. The closing gather's first vector draws its
coefficients and the lane pair together, and this split is what lets that vector err at one loss
in total (`Schedule.SlotHandoff.closingGather_checked`). So the step's certificate starts from
`afterMix` at the carried values, and the closing registration's certificate must end there.

The epoch-1 closing block (`FinalGather.AtHistory`, `BudgetSlots.closing`) certifies the same
order of draws for one concrete crossing registration and the epoch-1 slot batch. It does not
apply here as stated: the full configuration's step before the join is an abstract script
(`BinaryHost.CycleJoin.pre`) whose wire alone is fixed (`SlotBatchHasShape`), and the closing
gather may be a product gather, whose first vector has the record point and five coefficients
before the lane pair (`productGatherParts`), not the three coefficients of `FinalGather`. So
the certificate here is proved directly from the batch's tree.

## Main definitions

* `Schedule.SlotHandoff`: the rounds, with the lane pair and the mix read from the value.
* `Schedule.SlotHandoff.BatchSound`: the slot batch's soundness, with its lane check stated.
* `Schedule.SlotHandoff.roundsStep`: the step at `router.slots` after a closing gather.

## Main results

* `checked_of_errors_le`: a certificate stays a certificate at larger errors.
* `Schedule.SlotHandoff.roundsStep_hasShape`: the step's wire is the slot rounds'.
* `Schedule.SlotHandoff.roundsStep_checkedAt`: the step's certificate at its rows.
* `Schedule.SlotHandoff.append_append_const`: appending wires is associative.
* `Schedule.SlotHandoff.block_wire`, `block_exactlyPricedBy`, `block_checkedAt`: a registration
  step followed by the rounds step has the wire that the slot section prices, and their
  certificates compose at the slot section's rows.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor OracleComp
open Router.Slots (Checked Errors)
open Verifier.Transcript (F128)
open Ledger.Full (FullShape)
open VirtualOperands (ExitShape)
open Router.Slots.Virtual (Weights)
open scoped ENNReal

/-! ### Certificates at larger errors -/

section Errors

open FreeM Interaction.TwoParty.Lens

/-- **A round-by-round soundness tree stays a tree at larger errors.** Each challenge node's
bound holds at any error at least as large. -/
theorem rbrSoundnessTree_of_le.{u} {P : PFunctor.{u, 0}} {roles : PFunctor.Lens P rolePoly0}
    {p : FreeM P Unit} {state : Prop} {accepts : Generic.Transcript roles p → Prop}
    {draw : QueryImpl (challengeSpec roles p) ProbComp} {ε : ChallengeNode roles p → ℝ≥0∞}
    (tree : RBRSoundnessTree roles p state accepts draw ε) :
    ∀ {ε' : ChallengeNode roles p → ℝ≥0∞}, (∀ c, ε c ≤ ε' c) →
      Nonempty (RBRSoundnessTree roles p state accepts draw ε') := by
  induction tree with
  | done h => exact fun _ => ⟨.done h⟩
  | proverMove hs next hmove _ ih =>
    exact fun le => ⟨.proverMove hs next hmove fun x => Classical.choice (ih x fun _ => le _)⟩
  | challenge hr next hbound _ ih =>
    exact fun le => ⟨.challenge hr next (fun h => (hbound h).trans (le _))
      fun x => Classical.choice (ih x fun _ => le _)⟩

/-- **A certificate stays a certificate at larger errors.** -/
theorem checked_of_errors_le {O M : OracleBundle} {A : Type} {p : OracleProtocolSpec}
    [Choreo.HasUniformChallenges p] {s : Choreo .oracle (.base O) M Unit Unit A p}
    {d : O.Data} {state : Prop} {post : A → M.Data → Prop} {err err' : Router.Slots.Errors p}
    (cert : Checked s d state post err) (le : ∀ c, err c ≤ err' c) :
    Checked s d state post err' := by
  obtain ⟨tree⟩ := cert
  exact rbrSoundnessTree_of_le tree le

end Errors

namespace Schedule

variable {I : Type} {B : OracleBundle} {σ : Type}

/-- **The slot step after a closing gather.** The step before the join runs the 17 rounds of
the slot batch on a lane pair and a mix that the closing registration drew.

* `exit` is the batch's exit shape.
* `lanesOf i v` is the carried lane pair: the last two coordinates of the closing gather's first
  vector, which draws the gather's coefficients and then $(c_A, c_B)$.
* `mixOf i v` is the carried mix: the closing gather's second vector, the slot coefficient and
  the multiplier $\alpha$ that every gather takes.
* `rounds y sigma lambdas lanes mix` is the batch after its lane pair and mix, at the outer
  output `y` and the gather draw $(\sigma, \lambda)$. It returns the output of the step before
  the join and keeps the committed data (`rounds_keeps`).
* `routing` fixes the true values of the lane factors $\tilde A, \tilde B, \tilde C$ at a point,
  and `inputOf y` is the batch's native input at the outer output `y`: the outer point
  $(\rho_1, r_1)$ and the three claims $v_A, v_B, v_C$ there.

`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream`,
`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::Slots::inputs` (the native input
claims `inputs`), `crates/binary-jolt-verifier/src/stages/engine.rs::verify`,
`crates/binary-jolt-verifier/src/stages/engine/prefix.rs::reduce`,
`crates/binary-jolt-verifier/src/grinding/phase.rs::PhaseGroups::gather` -/
structure SlotHandoff (d : CycleJoinStage I B σ) where
  /-- The exit shape of the slot batch. -/
  exit : ExitShape
  /-- The carried lane pair. -/
  lanesOf : I → σ → Fin 2 → F128
  /-- The carried mix. -/
  mixOf : I → σ → Weights
  /-- The slot batch after its lane pair and mix. -/
  rounds : d.host.Outer → (Fin d.view.logRecords → F128) → (Fin 5 → F128) → (Fin 2 → F128) →
    Weights → Choreo .oracle (.base B) B Unit Unit d.link.Pre (slotRoundsSpec exit)
  /-- The rounds keep the committed data. -/
  rounds_keeps : ∀ y sigma lambdas lanes mix (data : B.Data) tr,
    ((rounds y sigma lambdas lanes mix).eval data tr).2.2 = data
  /-- The slot batch's routing: the true lane factor values at a point. -/
  routing : Router.Slots.NativeRouting ⟨d.view.logT⟩ B
  /-- The slot batch's native input at the outer output: the outer point and the three claims. -/
  inputOf : d.host.Outer → Router.Slots.Input ⟨d.view.logT⟩

namespace SlotHandoff

variable {d : CycleJoinStage I B σ} (h : SlotHandoff d)

/-- **The native slot claims hold** at the outer output `y` on the committed data `data`: the
three claims $v_A, v_B, v_C$ are the true values of $\tilde A, \tilde B, \tilde C$ at the outer
point. This is the native part of the slot batch's start, the part that the lane pair tests.
`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::Slots::inputs` -/
def NativeClaimsHold (data : B.Data) (y : d.host.Outer) : Prop :=
  (h.inputOf y, data) ∈ Router.Slots.inputLanguage h.routing

/-- **The native input with its three claims replaced by their true values** at the outer point. -/
def trueInputOf (data : B.Data) (y : d.host.Outer) : Router.Slots.Input ⟨d.view.logT⟩ :=
  let values := h.routing.factorTriple (h.inputOf y).outerPoint data
  { h.inputOf y with valueA := values.1, valueB := values.2.1, valueC := values.2.2 }

/-- **The lane test** at the outer output `y` and the lane pair $(c_A, c_B)$: the batch's input
claim $c_A v_A + c_B v_B + v_C + \mathrm{ControlOne}(c_A, c_B)$ equals the same combination of
the true values. By the batch's identity (`Router.Slots.NativeRouting.SumsToClaim`) the right
side is the true sum of the slot summand, so this is the claim that the rounds test.
`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::Slots::inputs`,
`crates/binary-jolt-verifier/src/public/routes/lane.rs::LaneWeights::input_claim` -/
def LaneTest (data : B.Data) (y : d.host.Outer) (lanes : Fin 2 → F128) : Prop :=
  Router.Slots.slotClaim (h.inputOf y) lanes = Router.Slots.slotClaim (h.trueInputOf data y) lanes

/-- **The slot batch with gathers is sound, with its lane check stated.** This is the batch's
round-by-round tree at its first two draws, with the start condition split in two parts, at every
outer output `y` and gather draw $(\sigma, \lambda)$.

* `gathered y sigma lambdas` is the part that the gathers' sum carries: the prior term plus the
  closing gather's residual vanishes. The lane pair does not test it, and the batch's state after
  the lane pair keeps it (`lanes_gathered`).
* `native y sigma lambdas` is the part that the lane pair tests: the native slot input claims.
  The lane pair combines the three native claims affinely ($c_A v_A + c_B v_B + v_C$), so from a
  false `native` a uniform lane pair makes the state after it true with chance at most one loss
  (`lanes_bound`).
* The mix is one linear group: from a false state after the lane pair, a uniform mix makes the
  state after it true with chance at most one loss (`mix_bound`).
* From the state after the mix, the 17 rounds are sound at `roundsErr` (`rounds_checked`).

Read as a tree, these give the batch's soundness from `gathered ∧ native`. The split is what the
closing gather needs: its coefficients test `gathered` and the lane pair tests `native`, so the
one vector that draws both errs at one loss, not at the sum of two.
`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream` (the lane pair),
`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::Slots::inputs`,
`crates/binary-jolt-verifier/src/stages/engine.rs::verify`,
`crates/binary-jolt-verifier/src/stages/engine/prefix.rs::reduce`,
`crates/binary-jolt-verifier/src/sumcheck/stream.rs::Channel::reduce_prefix_in` -/
structure BatchSound (data : B.Data)
    (gathered native : d.host.Outer → (Fin d.view.logRecords → F128) → (Fin 5 → F128) → Prop)
    (post : d.link.Pre → B.Data → Prop) (roundsErr : Errors (slotRoundsSpec h.exit)) where
  /-- The batch's state after the lane pair. -/
  afterLanes : d.host.Outer → (Fin d.view.logRecords → F128) → (Fin 5 → F128) →
    (Fin 2 → F128) → Prop
  /-- The batch's state after the lane pair and the mix: the start condition of the rounds. -/
  afterMix : d.host.Outer → (Fin d.view.logRecords → F128) → (Fin 5 → F128) →
    (Fin 2 → F128) → Weights → Prop
  /-- The state after the lane pair keeps the gathered part of the start. -/
  lanes_gathered : ∀ y sigma lambdas lanes, afterLanes y sigma lambdas lanes →
    gathered y sigma lambdas
  /-- From a false native part, a uniform lane pair errs at one loss. -/
  lanes_bound : ∀ y sigma lambdas, ¬ native y sigma lambdas →
    Pr{let c ← $ᵗ (Fin 2 → F128)}[afterLanes y sigma lambdas c] ≤ Ledger.nodeError 1
  /-- From a false state after the lane pair, a uniform mix errs at one loss. -/
  mix_bound : ∀ y sigma lambdas lanes, ¬ afterLanes y sigma lambdas lanes →
    Pr{let c ← $ᵗ Weights}[afterMix y sigma lambdas lanes c] ≤ Ledger.nodeError 1
  /-- The rounds are sound from the state after the mix. -/
  rounds_checked : ∀ y sigma lambdas lanes mix,
    Checked (h.rounds y sigma lambdas lanes mix) data (afterMix y sigma lambdas lanes mix) post
      roundsErr

end SlotHandoff

/-! ### The step -/

namespace SlotHandoff

variable {d : CycleJoinStage I B σ} (h : SlotHandoff d)

/-- **The step at `router.slots` after a closing gather.** It runs the rounds at the outer
output, the gather draw, the lane pair and the mix read from the value, and stores its output
with `setPre`.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` (the call of
`slots::verify_stream`),
`crates/binary-jolt-verifier/src/sumcheck/stream.rs::Channel::reduce_prefix_in` -/
def roundsStep (setPre : σ → d.link.Pre → σ) : Step I B σ :=
  Step.ofScript (slotRoundsSpec h.exit)
    (fun i v => h.rounds (d.outerOf i v) (d.sigmaOf i v) (d.lambdasOf i v) (h.lanesOf i v)
      (h.mixOf i v)) setPre

/-- **The rounds step has the slot rounds' wire**, the counterpart of `SlotBatchHasShape` at
shapes with a closing gather. -/
theorem roundsStep_hasShape : SlotRoundsHaveShape (slotRoundsSpec h.exit) :=
  ⟨h.exit, rfl⟩

/-- **The rounds step is certified at its rows**, from the batch's state after the carried lane
pair and mix to any condition `finish` on the value that gives the batch's end condition at the
stored output.

Why each premise is there:
* `finish_post`: `finish` on the value after the step gives the batch's end condition.
* `sound`: the slot batch with gathers is sound, with the rounds at the errors of the rows.
* `exact`: the rows price the 17 rounds exactly (`routerSlotsRows_exactlyPricedBy_rounds`).
`crates/binary-jolt-verifier/src/sumcheck/stream.rs::Channel::reduce_prefix_in` -/
theorem roundsStep_checkedAt (setPre : σ → d.link.Pre → σ) (data : B.Data)
    {gathered native : d.host.Outer → (Fin d.view.logRecords → F128) → (Fin 5 → F128) → Prop}
    {post : d.link.Pre → B.Data → Prop} {finish : σ → Prop}
    (finish_post : ∀ v u, finish (setPre v u) → post u data) (rows : List Ledger.Full.Event)
    (sound : h.BatchSound data gathered native post (ledgerError rows (slotRoundsSpec h.exit)))
    (exact : ExactlyPricedBy rows (slotRoundsSpec h.exit)) (i : I) :
    (h.roundsStep setPre).CheckedAt rows i data
      (fun v => sound.afterMix (d.outerOf i v) (d.sigmaOf i v) (d.lambdasOf i v)
        (h.lanesOf i v) (h.mixOf i v))
      finish :=
  Step.checkedAt_ofScript _ _ setPre rows i data exact (mid := fun _ u e => post u e)
    (fun _ => h.rounds_keeps _ _ _ _ _ data) (fun _ => sound.rounds_checked _ _ _ _ _) finish_post

/-! ### The registrations and the rounds as one block -/

/-- Running `p`, then `r`, then `q` gives the same wire however the three are grouped. -/
theorem append_append_const.{u, v} {P : PFunctor.{u, v}} :
    (p r q : FreeM P Unit) →
      FreeM.append (FreeM.append p fun _ => r) (fun _ => q) =
        FreeM.append p fun _ => FreeM.append r fun _ => q
  | .pure _, _, _ => rfl
  | .liftBind a rest, r, q => congrArg (FreeM.liftBind a) (funext fun b =>
      append_append_const (rest b) r q)

variable (full : FullShape)

/-- **A registration step followed by the rounds step has the slot section's wire.** If the
registration step runs a script on `FullShape.slotRegistrationSpec`, the two steps followed by
any rest `q` run the wire that `slotEvents_exactlyPricedBy_closing` prices, followed by `q`. -/
theorem block_wire (reg : Step I B σ)
    (regWire : ∀ q, reg.wire q = FreeM.append (FullShape.slotRegistrationSpec full) fun _ => q)
    (setPre : σ → d.link.Pre → σ) (q : OracleProtocolSpec) :
    (reg.andThen (h.roundsStep setPre)).wire q =
      FreeM.append ((FullShape.slotRegistrationSpec full).append fun _ => slotRoundsSpec h.exit)
        fun _ => q := by
  change reg.wire (FreeM.append (slotRoundsSpec h.exit) fun _ => q) = _
  rw [regWire]
  exact (append_append_const _ _ q).symm

/-- **With a closing gather the slot section prices the block exactly**: the registrations, then
the rounds. -/
theorem block_exactlyPricedBy (closing : full.base.gathered = true) :
    ExactlyPricedBy full.slotEvents
      ((FullShape.slotRegistrationSpec full).append fun _ => slotRoundsSpec h.exit) :=
  slotEvents_exactlyPricedBy_closing full closing h.exit

/-- **The registrations and the rounds are certified as one block at the slot section's rows.**
The registration step must end in the batch's state after the lane pair and the mix that it
stored (`BatchSound.afterMix`): it draws them, and its closing gather's two vectors carry the
batch's bounds at those draws. The rounds step then ends in the batch's end condition.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` (the
registrations, and line 251, the slot batch) -/
theorem block_checkedAt (reg : Step I B σ) (setPre : σ → d.link.Pre → σ) (data : B.Data)
    {gathered native : d.host.Outer → (Fin d.view.logRecords → F128) → (Fin 5 → F128) → Prop}
    {post : d.link.Pre → B.Data → Prop} {finish : σ → Prop}
    (finish_post : ∀ v u, finish (setPre v u) → post u data)
    (sound : h.BatchSound data gathered native post
      (ledgerError (FullShape.routerSlotsRows full) (slotRoundsSpec h.exit)))
    (closing : full.base.gathered = true) (i : I) {regStart : σ → Prop}
    (regChecked : reg.CheckedAt (FullShape.slotRegistrationRows full) i data regStart
      fun v => sound.afterMix (d.outerOf i v) (d.sigmaOf i v) (d.lambdasOf i v)
        (h.lanesOf i v) (h.mixOf i v)) :
    (reg.andThen (h.roundsStep setPre)).CheckedAt full.slotEvents i data regStart finish := by
  rw [FullShape.slotEvents_eq]
  exact regChecked.andThen (h.roundsStep_checkedAt setPre data finish_post _ sound
    (routerSlotsRows_exactlyPricedBy_rounds full closing h.exit) i)

end SlotHandoff

end Schedule

end BinaryJoltQed.Piop.Composition.Full
