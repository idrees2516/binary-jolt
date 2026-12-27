import BinaryJoltQed.Piop.Composition.Full.Interface.Host.Slot.PrefixHandoff
import BinaryJoltQed.Piop.Composition.Full.Interface.Host.Slot.Registration

/-!
# The epoch-1 slot batch read at the state after registration

`PrefixHandoff` reads the slot batch's gathers and stored output at the outer output and the
binary product's gather draw $(\sigma, \lambda)$. A provider registered after the product's
coefficients draws its own coefficients later
(`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`), and its
gathers enter the sum that the slot batch tests
(`crates/binary-jolt-verifier/src/stages/engine/prefix.rs::reduce`). Those gathers are a
function of the whole state after registration, not of $(\sigma, \lambda)$. This file states the
slot batch over any state type: its gathers, stored output, rounds, registered sum, output
language and split soundness are read at a state `t`. `PrefixHandoff` is the instance at the
triple (`PrefixHandoff.atTriple`), with the same rounds, registered sum and output language.

## Main definitions

* `Schedule.SlotHandoff.StateBatch`: the slot batch read at a state.
* `StateBatch.rounds`, `StateBatch.Gathered`, `StateBatch.BatchOutputHolds`: its rounds after
  the mix, the gathers' registered sum and the batch's output language at a state.
* `StateBatch.Sound`: the batch's split soundness at every state.
* `StateBatch.roundsStep`: the rounds as a schedule step, at the state the value carries.
* `StateBatch.ClosingGather`: the closing gather keyed by the state after registration.
* `SlotRounds`, `SlotHandoff.slotRounds`, `StateBatch.slotRounds`: the slot rounds at the value,
  for the triple-indexed handoff and for the batch read at a state.

## Main results

* `StateBatch.batchSound`: the batch is sound at rows that charge each round two losses, from
  the registered sum at the state and the native slot claims.
* `PrefixHandoff.atTriple`, `rounds_atTriple`, `gathered_atTriple`,
  `batchOutputHolds_atTriple`, `soundAtTriple`: the triple-indexed handoff is the instance at
  the triple.
* `StateBatch.roundsStep_checkedAt`: the rounds step is certified at its rows.
* `StateBatch.closingStep_checkedAt`, `StateBatch.closingBlock_checkedAt`: the closing gather
  keyed by the state ends where the rounds start, and the registrations, the closing gather and
  the rounds are certified as one block at the slot section's rows.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor OracleComp
open Router.Slots (Checked Errors)
open Verifier.Transcript (F128)
open VirtualOperands (ExitShape)
open Router.Slots.Virtual (Weights RoutedGather VirtualOutput)
open Ledger.Full (FullShape)
open scoped ENNReal

namespace Schedule

variable {I : Type} {B : OracleBundle} {σ : Type} {d : CycleJoinStage I B σ}

namespace SlotHandoff

/-- **The epoch-1 slot batch read at a state of type `τ`.** The exit shape, the carried lane
pair and mix, the routing with its two facts and the native input at an outer output, as in
`PrefixHandoff`; the outer output at a state; and the gathers and the stored output at a state.
For a provider registered after the binary product's coefficients, the state is the one after
its registration, so the gathers include its own at its drawn coefficients.
`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream`,
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` (the slot
batch after every registration) -/
structure StateBatch (d : CycleJoinStage I B σ) (τ : Type) where
  /-- The exit shape of the slot batch. -/
  exit : ExitShape
  /-- The carried lane pair. -/
  lanesOf : I → σ → Fin 2 → F128
  /-- The carried mix. -/
  mixOf : I → σ → Weights
  /-- The slot batch's routing: the true lane factor values at a point. -/
  routing : Router.Slots.NativeRouting ⟨d.view.logT⟩ B
  /-- The slot batch's native input at an outer output. -/
  inputOf : d.host.Outer → Router.Slots.Input ⟨d.view.logT⟩
  /-- The outer output at a state. -/
  outerOf : τ → d.host.Outer
  /-- The gathers that the slot batch reads at a state. -/
  gathersOf : τ → List (RoutedGather B)
  /-- The output of the step before the join, from the batch's output at a state. -/
  toPre : τ → VirtualOutput ⟨d.view.logT⟩ exit → d.link.Pre
  /-- The batch's identity under the routing. -/
  sums : routing.SumsToClaim
  /-- The batch's final check under the routing. -/
  terminal : routing.FinalValueMatches

/-- **The slot rounds after a closing gather, read at the value**: the rounds' exit shape, the
17 rounds at each value, and that they keep the committed data. The triple-indexed handoff reads
them at the outer output and the gather draw (`SlotHandoff.slotRounds`); the batch read at a
state reads them at the state after registration (`StateBatch.slotRounds`).
`crates/binary-jolt-verifier/src/sumcheck/stream.rs::Channel::reduce_prefix_in` -/
structure SlotRounds (d : CycleJoinStage I B σ) where
  /-- The exit shape of the slot batch. -/
  exit : ExitShape
  /-- The rounds at a value. -/
  rounds : I → σ → Choreo .oracle (.base B) B Unit Unit d.link.Pre (slotRoundsSpec exit)
  /-- The rounds keep the committed data. -/
  rounds_keeps : ∀ i v (data : B.Data) tr, ((rounds i v).eval data tr).2.2 = data

/-- **The triple-indexed handoff's rounds, at the value**: at the outer output, the gather draw,
the lane pair and the mix that the value carries (`SlotHandoff.roundsStep`). -/
def slotRounds (h : SlotHandoff d) : SlotRounds d where
  exit := h.exit
  rounds i v := h.rounds (d.outerOf i v) (d.sigmaOf i v) (d.lambdasOf i v) (h.lanesOf i v)
    (h.mixOf i v)
  rounds_keeps i v := h.rounds_keeps (d.outerOf i v) (d.sigmaOf i v) (d.lambdasOf i v)
    (h.lanesOf i v) (h.mixOf i v)

namespace StateBatch

variable {τ : Type} (q : StateBatch d τ)

/-- **The handoff at one state**: the triple-indexed handoff whose gathers and stored output are
those at `t`, whatever the triple. -/
def atState (t : τ) : PrefixHandoff d where
  exit := q.exit
  lanesOf := q.lanesOf
  mixOf := q.mixOf
  routing := q.routing
  inputOf := q.inputOf
  gathersOf _ _ _ := q.gathersOf t
  toPre _ _ _ := q.toPre t
  sums := q.sums
  terminal := q.terminal

/-- **The slot batch after its lane pair and mix, at a state**: the epoch-1 prefix after its mix
on the native input at the state's outer output and the state's gathers. -/
def rounds (t : τ) (lanes : Fin 2 → F128) (mix : Weights) :
    Choreo .oracle (.base B) B Unit Unit d.link.Pre (slotRoundsSpec q.exit) :=
  (q.atState t).handoff.rounds (q.outerOf t) 0 0 lanes mix

/-- The rounds keep the committed data. -/
theorem rounds_keeps (t : τ) (lanes : Fin 2 → F128) (mix : Weights) (data : B.Data)
    (tr : Generic.Transcript oracleRoles (slotRoundsSpec q.exit)) :
    ((q.rounds t lanes mix).eval data tr).2.2 = data := by
  rw [show q.rounds t lanes mix = prefixRounds q.routing q.inputOf q.exit
    (fun _ _ _ => q.gathersOf t) (fun _ _ _ => q.toPre t) (q.outerOf t) 0 0 lanes mix from rfl]
  exact prefixRounds_keeps q.routing q.inputOf q.exit (fun _ _ _ => q.gathersOf t)
    (fun _ _ _ => q.toPre t) (q.outerOf t) 0 0 lanes mix data tr

/-- **The gathers' registered sum at a state**: their joint value is the sum of the joint gather
polynomial over the word-bit cube. -/
def Gathered (data : B.Data) (t : τ) : Prop :=
  Router.Slots.Virtual.RegisteredSum d.view.logT (q.gathersOf t)
    (Router.Slots.Virtual.jointValue (q.gathersOf t)) data

/-- **The batch's output is true at the stored output `u`**: every batch output that some state
stores as `u` is in the batch's output language, at that state's gathers. -/
def BatchOutputHolds (u : d.link.Pre) (data : B.Data) : Prop :=
  ∀ t out, q.toPre t out = u →
    (out, data) ∈ Router.Slots.Virtual.outputLanguage q.routing (q.gathersOf t) q.exit

/-- **The native slot claims hold at a state**: those at its outer output. -/
def NativeClaimsHold (data : B.Data) (t : τ) : Prop :=
  (q.atState t).handoff.NativeClaimsHold data (q.outerOf t)

/-- **The slot batch is sound at every state, with its lane check stated**: the split soundness
of `SlotHandoff.BatchSound`, read at a state. `gathered` is the part that the gathers carry,
`native` the part that the lane pair tests.
`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream` -/
structure Sound (data : B.Data) (gathered native : τ → Prop)
    (post : d.link.Pre → B.Data → Prop)
    (roundsErr : Errors (slotRoundsSpec q.exit)) extends LaneMixSound τ gathered native where
  /-- The rounds are sound from the state after the mix. -/
  rounds_checked : ∀ t lanes mix,
    Checked (q.rounds t lanes mix) data (afterMix t lanes mix) post roundsErr

/-- **The slot batch read at a state is sound at rows that charge each round two losses**, from
the gathers' registered sum at the state and the native slot claims to any end condition `post`
that gives a true batch output (`output`). Each state's batch is the handoff at that state
(`atState`), sound by `BatchSound.ofPrefixRoundsAt`.
`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream` -/
def batchSound {rows : List Ledger.Full.Event}
    (errors : (ledgerNodes rows).map (·.charge.error) = List.replicate 17 (Ledger.nodeError 2))
    (data : B.Data) {post : d.link.Pre → B.Data → Prop}
    (output : ∀ u data', post u data' → q.BatchOutputHolds u data') :
    q.Sound data (q.Gathered data) (q.NativeClaimsHold data) post
      (ledgerError rows (slotRoundsSpec q.exit)) :=
  let each (t : τ) := BatchSound.ofPrefixRoundsAt (h := (q.atState t).handoff)
    (gathersOf := fun _ _ _ => q.gathersOf t) (toPre := fun _ _ _ => q.toPre t)
    (gathered := fun _ _ _ => q.Gathered data t) (post := post) errors rfl
    q.sums q.terminal (fun _ _ _ held => held) fun _ _ _ out data' held =>
      output _ data' held t out rfl
  { afterLanes := fun t => (each t).afterLanes (q.outerOf t) 0 0
    afterMix := fun t => (each t).afterMix (q.outerOf t) 0 0
    lanes_gathered := fun t => (each t).lanes_gathered (q.outerOf t) 0 0
    lanes_bound := fun t => (each t).lanes_bound (q.outerOf t) 0 0
    mix_bound := fun t => (each t).mix_bound (q.outerOf t) 0 0
    rounds_checked := fun t => (each t).rounds_checked (q.outerOf t) 0 0 }

/-- **The rounds as a schedule step, at the state the value carries.** It runs the rounds at the
state `keyOf i v` and the carried lane pair and mix, and stores its output with `setPre`.
`crates/binary-jolt-verifier/src/sumcheck/stream.rs::Channel::reduce_prefix_in` -/
def roundsStep (keyOf : I → σ → τ) (setPre : σ → d.link.Pre → σ) : Step I B σ :=
  Step.ofScript (slotRoundsSpec q.exit)
    (fun i v => q.rounds (keyOf i v) (q.lanesOf i v) (q.mixOf i v)) setPre

/-- **The rounds step is certified at its rows**, from the batch's state after the carried lane
pair and mix at the carried state, to any condition `finish` that gives the batch's end
condition at the stored output. -/
theorem roundsStep_checkedAt (keyOf : I → σ → τ) (setPre : σ → d.link.Pre → σ)
    (data : B.Data)
    {gathered native : τ → Prop} {post : d.link.Pre → B.Data → Prop} {finish : σ → Prop}
    (finish_post : ∀ v u, finish (setPre v u) → post u data) (rows : List Ledger.Full.Event)
    (sound : q.Sound data gathered native post (ledgerError rows (slotRoundsSpec q.exit)))
    (exact : ExactlyPricedBy rows (slotRoundsSpec q.exit)) (i : I) :
    (q.roundsStep keyOf setPre).CheckedAt rows i data
      (fun v => sound.afterMix (keyOf i v) (q.lanesOf i v) (q.mixOf i v)) finish :=
  Step.checkedAt_ofScript (slotRoundsSpec q.exit)
    (fun i v => q.rounds (keyOf i v) (q.lanesOf i v) (q.mixOf i v)) setPre rows i data exact
    (mid := fun _ u e => post u e)
    (fun v => q.rounds_keeps (keyOf i v) (q.lanesOf i v) (q.mixOf i v) data)
    (fun v => sound.rounds_checked (keyOf i v) (q.lanesOf i v) (q.mixOf i v)) finish_post

/-- **The closing gather keyed by the state after registration**, with the batch's lane pair and
mix. -/
abbrev ClosingGather (keyOf : I → σ → τ) (i : I) (n : ℕ) (gathered native : τ → Prop)
    (gatherStart : σ → Prop) (loss : ℕ) : Type :=
  KeyedClosing (q.lanesOf i) (q.mixOf i) (keyOf i) n gathered native gatherStart loss

/-- **The closing gather keyed by the state ends where the rounds start**: it is certified at
its rows from the gather's start condition to the batch's state after the carried lane pair and
mix at the carried state, the start of `roundsStep_checkedAt`. The bound on the gathered part is
at the state after registration, so it covers the gathers of providers registered after the
binary product's coefficients.
`crates/binary-jolt-verifier/src/grinding/phase.rs::PhaseGroups::gather` -/
theorem closingStep_checkedAt (keyOf : I → σ → τ) {data : B.Data}
    {gathered native : τ → Prop} {post : d.link.Pre → B.Data → Prop}
    {roundsErr : Errors (slotRoundsSpec q.exit)}
    (sound : q.Sound data gathered native post roundsErr)
    {i : I} {n : ℕ} {gatherStart : σ → Prop} {loss : ℕ}
    (g : q.ClosingGather keyOf i n gathered native gatherStart loss)
    (rows : List Ledger.Full.Event) (exact : ExactlyPricedBy rows (closingGatherSpec n))
    (rootPrice : ledgerError rows (closingGatherSpec n) ⟨.inl ⟨⟩, rfl⟩ = Ledger.nodeError loss)
    (mixPrice : ∀ z, errChild oracleRoles (ledgerError rows (closingGatherSpec n)) z
      ⟨.inl ⟨⟩, rfl⟩ = Ledger.nodeError 1)
    (one : 1 ≤ loss) :
    (g.step (I := I) (B := B)).CheckedAt rows i data gatherStart
      fun w => sound.afterMix (keyOf i w) (q.lanesOf i w) (q.mixOf i w) :=
  g.step_checkedAt sound.toLaneMixSound rows exact rootPrice mixPrice one i

/-- **The registrations, the closing gather keyed by the state and the slot rounds read at a
state are certified as one block at the slot section's rows**, from the registrations' start
condition to any condition `finish` that gives the batch's end condition at the stored output.
The closing gather is the one the ledger's schedule names (`FullShape.closingPhase`); its rows
end the registration rows (`FullShape.slotRegistrationRows_closing`), and the rounds are priced
by the rows of `router.slots`.

Why each premise is there:
* `finish_post`: `finish` on the value after the rounds gives the batch's end condition.
* `sound`: the slot batch read at a state is sound, with the rounds at the errors of the rows of
  `router.slots` (`batchSound`).
* `closing`, `phase`: a gather closes the slot inputs, at the ledger's closing phase.
* `g`: the closing gather stores its draws keyed by the state after registration, leaves the
  native part as it was, and has its own bound at the loss of its first part.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` (the
registrations, and line 251, the slot batch) -/
theorem closingBlock_checkedAt (full : FullShape) (keyOf : I → σ → τ)
    (pre : Step I B σ) (setPre : σ → d.link.Pre → σ) {data : B.Data}
    {gathered native : τ → Prop} {post : d.link.Pre → B.Data → Prop} {finish : σ → Prop}
    (finish_post : ∀ v u, finish (setPre v u) → post u data)
    (sound : q.Sound data gathered native post
      (ledgerError (FullShape.routerSlotsRows full) (slotRoundsSpec q.exit)))
    (closing : full.base.gathered = true) {site : Ledger.Epoch1.Site}
    {guard : Ledger.Epoch1.Guard} {head : List Ledger.ChallengeGroup} {claims : ℕ}
    (phase : FullShape.closingPhase full = some (site, guard, head, claims))
    {i : I} {gatherStart : σ → Prop}
    (g : q.ClosingGather keyOf i (Ledger.Epoch1.coordinates head + claims) gathered native
      gatherStart (Ledger.phaseLoss (head ++ Ledger.group (.linear (claims + 2)) 0))) :
    ∃ preRows, FullShape.slotRegistrationRows full = preRows ++
        Ledger.Full.lift (Ledger.Epoch1.draw site guard
          (Ledger.Epoch1.gatherParts head claims true)) ∧
      ∀ {regStart : σ → Prop}, pre.CheckedAt preRows i data regStart gatherStart →
        ((pre.andThen g.step).andThen (q.roundsStep keyOf setPre)).CheckedAt full.slotEvents
          i data regStart finish := by
  obtain ⟨preRows, rowsEq⟩ := FullShape.slotRegistrationRows_closing full phase
  obtain ⟨priced, one⟩ := FullShape.closingPhase_spec full phase
  obtain ⟨rootPrice, mixPrice⟩ := closingRows_price site priced head claims
  refine ⟨preRows, rowsEq, fun preChecked => ?_⟩
  rw [FullShape.slotEvents_eq, rowsEq]
  exact (preChecked.andThen (q.closingStep_checkedAt keyOf sound g _
    (exactlyPricedBy_closingGather site priced head claims) rootPrice mixPrice one)).andThen
    (q.roundsStep_checkedAt keyOf setPre data finish_post _ sound
      (routerSlotsRows_exactlyPricedBy_rounds full closing q.exit) i)

/-- **The slot rounds read at a state, as the rounds at the value**: the rounds at the state
`keyOf i v` and the carried lane pair and mix. -/
def slotRounds (keyOf : I → σ → τ) : SlotRounds d where
  exit := q.exit
  rounds i v := q.rounds (keyOf i v) (q.lanesOf i v) (q.mixOf i v)
  rounds_keeps i v := q.rounds_keeps (keyOf i v) (q.lanesOf i v) (q.mixOf i v)

end StateBatch

namespace PrefixHandoff

variable (p : PrefixHandoff d)

/-- **The triple-indexed handoff as a batch read at a state**: the state is the outer output and
the gather draw $(\sigma, \lambda)$. -/
def atTriple :
    StateBatch d (d.host.Outer × (Fin d.view.logRecords → F128) × (Fin 5 → F128)) where
  exit := p.exit
  lanesOf := p.lanesOf
  mixOf := p.mixOf
  routing := p.routing
  inputOf := p.inputOf
  outerOf t := t.1
  gathersOf t := p.gathersOf t.1 t.2.1 t.2.2
  toPre t := p.toPre t.1 t.2.1 t.2.2
  sums := p.sums
  terminal := p.terminal

/-- The rounds at the triple are the handoff's. -/
theorem rounds_atTriple (y : d.host.Outer) (sigma : Fin d.view.logRecords → F128)
    (lambdas : Fin 5 → F128) (lanes : Fin 2 → F128) (mix : Weights) :
    p.atTriple.rounds (y, sigma, lambdas) lanes mix = p.handoff.rounds y sigma lambdas lanes mix :=
  rfl

/-- The registered sum at the triple is the handoff's. -/
theorem gathered_atTriple (data : B.Data) (y : d.host.Outer)
    (sigma : Fin d.view.logRecords → F128) (lambdas : Fin 5 → F128) :
    p.atTriple.Gathered data (y, sigma, lambdas) ↔ p.Gathered data y sigma lambdas :=
  Iff.rfl

/-- The output language at the triple is the handoff's. -/
theorem batchOutputHolds_atTriple (u : d.link.Pre) (data : B.Data) :
    p.atTriple.BatchOutputHolds u data ↔ p.BatchOutputHolds u data :=
  ⟨fun held y sigma lambdas out stored => held (y, sigma, lambdas) out stored,
    fun held t out stored => held t.1 t.2.1 t.2.2 out stored⟩

/-- **The triple-indexed split soundness is the split soundness at the triple.** -/
def soundAtTriple {data : B.Data}
    {gathered native :
      d.host.Outer → (Fin d.view.logRecords → F128) → (Fin 5 → F128) → Prop}
    {post : d.link.Pre → B.Data → Prop} {roundsErr : Errors (slotRoundsSpec p.exit)}
    (sound : p.handoff.BatchSound data gathered native post roundsErr) :
    p.atTriple.Sound data (fun t => gathered t.1 t.2.1 t.2.2) (fun t => native t.1 t.2.1 t.2.2)
      post roundsErr where
  afterLanes t := sound.afterLanes t.1 t.2.1 t.2.2
  afterMix t := sound.afterMix t.1 t.2.1 t.2.2
  lanes_gathered t := sound.lanes_gathered t.1 t.2.1 t.2.2
  lanes_bound t := sound.lanes_bound t.1 t.2.1 t.2.2
  mix_bound t := sound.mix_bound t.1 t.2.1 t.2.2
  rounds_checked t := sound.rounds_checked t.1 t.2.1 t.2.2

end PrefixHandoff

end SlotHandoff

end Schedule

end BinaryJoltQed.Piop.Composition.Full
