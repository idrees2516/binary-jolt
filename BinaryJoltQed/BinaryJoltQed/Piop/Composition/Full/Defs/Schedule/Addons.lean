import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Host
import BinaryJoltQed.Piop.Composition.Full.Interface.Slots
import BinaryJoltQed.Piop.Router.Slots.Proofs.GatherSoundness

/-!
# The add-ons' exchanges as schedule steps

An add-on fills its slots with exchanges at four positions: before `spartan.outer`, before
`router.slots`, after `router.cycles`, and before the batch of `memory.bytecode`. This file
turns each exchange into a step of the schedule. It then builds the verifier body from the host
stages and the enabled add-ons' exchanges, placed by position in Rust's order.

## Positions and stages

The stage table is finer than the four positions. Before `spartan.outer`, for example, Xbigint
runs its front and its registration, and Xkeccak its chain and its RAM gathers. Each pair is one
exchange of the add-on (`Addon.stagesAt`).

Rust guards each part by its own condition. So the schedule runs an exchange when its add-on is
on and some part of it runs, at the first stage whose part runs (`Addon.callsAt`). A product
stage serves both products. Its condition is the disjunction of the GF and CL parts, and the
exchange of a product whose family is empty does not run there. An exchange thus runs only at a
stage that runs, and the body is the stage-table body `fullStep` (`addonBody_eq_fullStep`).

M and Zicclsm have no exchange in this file. The host stages `mRegistration`, `crossingValues`,
`crossingWeights` and `pointerCertificate` run their registrations, crossing values and the M
pointer certificate. So the host batches own those entries, and the schedule never calls an M
or Zicclsm slot's exchange. Relating the host stages to those slot entries remains to be done.

`keccakFinish` makes no draw and has no exchange position. Its checks belong to the add-on's
members of `memory.bytecode`, so the body runs it as an empty stage.

With shared ticks the Keccak chain runs inside the integer front, and `keccakNative` draws
nothing. Xkeccak's exchange before `spartan.outer` then runs at `keccakRam`.

## What an add-on proves about its exchange

An add-on states its soundness at one exchange as a `Checked` certificate of that exchange alone
(`AddonCall.SegmentChecked`). The error of each challenge is read from the add-on's own ledger
rows. Lifting such a segment certificate to the whole verifier is a separate step. It needs the
host stages around the exchange and an equation between the two errors.

## The uniform draws

Each exchange value carries the fact that its challenges are uniform draws. The wire of a step
must not read an exchange value, so the call reads the same fact from the slot contents
(`SlotContents.specUniform`).

## Main definitions

* `AddonCall`: an exchange with its input read from, and its result merged into, the value
  passed between stages.
* `AddonCall.SegmentChecked`: a `Checked` certificate of one exchange, at its ledger rows.
* `AddonCall.KeepsData`: the exchange hands the committed data on unchanged.
* `SlotState`, `SlotAccess`: one add-on's transcript and results, and where the value passed
  between stages keeps them, with the laws that a read returns the last store.
* `SlotContents.callAt`: the call of an add-on's exchange at a position.
* `SlotContents.SlotChecked`: a slot's certificate at its own priced ledger rows.
* `ExchangePosition.addons`: the add-ons of a position, in Rust's order.
* `Stage.exchanges`, `Addon.stagesAt`: the exchanges of a stage, and the stages of an exchange.
* `Addon.partCondition`, `Addon.callsAt`: the condition of an add-on's part of a stage, and the
  stage where its exchange runs.
* `slotExtensions`, `addonBody`: the add-on stages, and the verifier body.

## Main results

* `SlotAccess.get_putEarly` and its siblings: each exchange sees the result and transcript
  stored before it, and the other results and the host's draws are kept.
* `SlotContents.callAt_beforeSlots_putEarly`: the exchange before `router.slots` reads the early
  result.
* `AddonCall.step_routeFree`, `slotExtensions_routeFree`: the route changes no public step of
  an add-on stage.
* `Addon.runs_of_callsAt`: an exchange runs only at a stage that runs.
* `addonBody_eq_fullStep`: the body is the stage-table body, at every shape.
* `addonBody_of_none`: with every add-on off, the add-on stages are empty.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Schedule

open Interactive Interaction PFunctor
open Spec.Full.Epoch1 (Shape)

variable {R J : Type} {B : OracleBundle} {σ : Type}

/-- **An exchange as a call between stages.** The verifier serves a route of type `R` paired
with an instance of type `J`, and passes values of type `σ`.

* `exchange j x` is the exchange at the instance `j`. It reads its inputs from the value `x`.
* `merge x out` stores the exchange's result in the value passed on.

`spec` is fixed before any instance, so the wire does not depend on the run.
`crates/binary-jolt-verifier/src/grinding/phase.rs::PhaseSite` -/
structure AddonCall (R J : Type) (B : OracleBundle) (σ : Type) where
  /-- The protocol spec of the exchange. -/
  spec : OracleProtocolSpec
  /-- Every challenge of `spec` is a uniform draw. -/
  uniform : Choreo.HasUniformChallenges spec
  /-- The result of the exchange. -/
  Out : Type
  /-- The exchange at an instance, reading its inputs from the incoming value. -/
  exchange : J → σ → StageExchange B R Out spec
  /-- The value passed on, given the incoming value and the result. -/
  merge : σ → Out → σ

namespace AddonCall

/-- **The call as a step.** At the route `r` and instance `j` it runs the exchange's protocol
on the route `r`, then merges the result. The committed oracles pass through unchanged. -/
def step (c : AddonCall R J B σ) : Step (R × J) B σ :=
  Step.ofScript c.spec (u := c.uniform) (fun rj x => (c.exchange rj.2 x).protocol rj.1) c.merge

/-- The wire of a call is the exchange's spec, then the rest. -/
theorem step_wire (c : AddonCall R J B σ) (q : OracleProtocolSpec) :
    c.step.wire q = FreeM.append c.spec fun _ => q :=
  rfl

/-- **The route changes no public step of a call.** The exchange has the same public part at
every route (`StageExchange.public_eq`), and the merge does not read the route. -/
theorem step_routeFree (c : AddonCall R J B σ) : c.step.RouteFree := by
  intro r r' j x q k k' h
  change (((c.exchange j x).protocol r).bind fun y => k (c.merge x y)).toPublic =
    (((c.exchange j x).protocol r').bind fun y => k' (c.merge x y)).toPublic
  rw [Choreo.toPublic_bind, Choreo.toPublic_bind, (c.exchange j x).public_eq r r']
  simp only [h]

/-- **A certificate of one exchange, at its ledger rows.** Read it as round-by-round soundness
of the exchange alone, at the route `r`, the instance `j`, the incoming value `x` and the
committed data `d`.

`state` is a claim that fails at the start, typically that the statement is false. The rare
event is that a run passes every check of the exchange and also ends with `post` true. Each
challenge may make that event possible with at most the error that `events` assign to it. So
acceptance alone does not give `post`: the certificate bounds the runs where both hold.

`events` are ledger rows, priced by position. Here they are a free parameter.
`SlotContents.SlotChecked` fixes them to the slot's own rows.
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
def SegmentChecked (c : AddonCall R J B σ) (events : List Ledger.Full.Event) (r : R) (j : J)
    (x : σ) (d : B.Data) (state : Prop) (post : c.Out → B.Data → Prop) : Prop :=
  haveI := c.uniform
  Router.Slots.Checked ((c.exchange j x).protocol r) d state post (ledgerError events c.spec)

/-- **The exchange hands the committed data on unchanged.** At every instance, incoming value,
route, data and transcript, the evaluated exchange ends with the data it started with. Then the
rest of the verifier reads the same committed oracles as the exchange. -/
def KeepsData (c : AddonCall R J B σ) : Prop :=
  ∀ j x r d tr, (((c.exchange j x).protocol r).eval d tr).2.2 = d

end AddonCall

/-- **What one add-on's exchanges read and record, as typed data.** It holds the current
transcript and the add-on's result at each of its four positions. The value passed between
stages stores one such record per add-on, through a `SlotAccess`. -/
structure SlotState (H : HostObjects) (c : SlotContents H) (s : Shape) where
  /-- The current transcript. -/
  transcript : H.Transcript s
  /-- The add-on's result before `spartan.outer`. -/
  early : c.Early s
  /-- The add-on's result before `router.slots`. -/
  registered : c.Registered s
  /-- The add-on's result after `router.cycles`. -/
  certified : c.Certified s
  /-- The add-on's result before `memory.bytecode`, which the host reads. -/
  recorded : c.Recorded s

/-- **Where the value passed between stages keeps one add-on's record.** `get` reads the
add-on's `SlotState` and `set` replaces it. `draws p` reads the host's draws at the place `p`.

* `get_set` says that `get` reads back what `set` stored. So each exchange sees the results and
  the transcript that the exchange before it recorded.
* `draws_set` says that storing an add-on's record leaves the host's draws as they were.

The four `put` operations below store one result and the new transcript, and keep the rest. -/
structure SlotAccess (H : HostObjects) (c : SlotContents H) (s : Shape) (σ : Type) where
  /-- The add-on's record in the value. -/
  get : σ → SlotState H c s
  /-- Replace the add-on's record in the value. -/
  set : σ → SlotState H c s → σ
  /-- The host's draws at each place where an exchange reads them. -/
  draws : (p : HostPosition) → σ → H.Draws s p
  /-- Reading after a store gives what was stored. -/
  get_set : ∀ x r, get (set x r) = r
  /-- A store keeps the host's draws. -/
  draws_set : ∀ p x r, draws p (set x r) = draws p x

namespace SlotAccess

variable {H : HostObjects} {c : SlotContents H} {s : Shape} (a : SlotAccess H c s σ)

/-- The current transcript. -/
def transcript (x : σ) : H.Transcript s := (a.get x).transcript

/-- Store the result before `spartan.outer` and the transcript after it. -/
def putEarly (x : σ) (v : c.Early s × H.Transcript s) : σ :=
  a.set x { a.get x with early := v.1, transcript := v.2 }

/-- Store the result before `router.slots` and the transcript after it. -/
def putRegistered (x : σ) (v : c.Registered s × H.Transcript s) : σ :=
  a.set x { a.get x with registered := v.1, transcript := v.2 }

/-- Store the result after `router.cycles` and the transcript after it. -/
def putCertified (x : σ) (v : c.Certified s × H.Transcript s) : σ :=
  a.set x { a.get x with certified := v.1, transcript := v.2 }

/-- Store the result before `memory.bytecode` and the transcript after it. -/
def putRecorded (x : σ) (v : c.Recorded s × H.Transcript s) : σ :=
  a.set x { a.get x with recorded := v.1, transcript := v.2 }

/-- **The later exchanges read the early result and its transcript.** The other results and
the host's draws are kept. -/
theorem get_putEarly (x : σ) (v : c.Early s × H.Transcript s) :
    a.get (a.putEarly x v) = { a.get x with early := v.1, transcript := v.2 } ∧
      ∀ p, a.draws p (a.putEarly x v) = a.draws p x :=
  ⟨a.get_set _ _, fun p => a.draws_set p _ _⟩

/-- **The later exchanges read the registered result and its transcript.** The other results
and the host's draws are kept. -/
theorem get_putRegistered (x : σ) (v : c.Registered s × H.Transcript s) :
    a.get (a.putRegistered x v) = { a.get x with registered := v.1, transcript := v.2 } ∧
      ∀ p, a.draws p (a.putRegistered x v) = a.draws p x :=
  ⟨a.get_set _ _, fun p => a.draws_set p _ _⟩

/-- **The later exchanges read the certified result and its transcript.** The other results and
the host's draws are kept. -/
theorem get_putCertified (x : σ) (v : c.Certified s × H.Transcript s) :
    a.get (a.putCertified x v) = { a.get x with certified := v.1, transcript := v.2 } ∧
      ∀ p, a.draws p (a.putCertified x v) = a.draws p x :=
  ⟨a.get_set _ _, fun p => a.draws_set p _ _⟩

/-- **The host reads the recorded result and its transcript.** The other results and the
host's draws are kept. -/
theorem get_putRecorded (x : σ) (v : c.Recorded s × H.Transcript s) :
    a.get (a.putRecorded x v) = { a.get x with recorded := v.1, transcript := v.2 } ∧
      ∀ p, a.draws p (a.putRecorded x v) = a.draws p x :=
  ⟨a.get_set _ _, fun p => a.draws_set p _ _⟩

end SlotAccess

end Schedule

open Interactive Interaction Schedule
open Spec.Full.Epoch1 (Shape)

namespace SlotContents

variable {H : HostObjects} {σ : Type}

/-- **The call of an add-on's exchange at a position.** The slot `c` supplies the exchange, the
access `a` its inputs. The uniform draws come from the spec (`specUniform`), not from an
exchange value, so the wire reads no instance.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
def callAt (c : SlotContents H) (s : Shape) (a : SlotAccess H c s σ) :
    ExchangePosition → AddonCall (H.Route s) (H.Instance s) (H.Bundle s) σ
  | .beforeOuter =>
    { spec := c.spec s .beforeOuter, uniform := c.specUniform s _
      Out := c.Early s × H.Transcript s
      exchange := fun i x => c.beforeOuter s i (a.transcript x) (a.draws .beforeOuter x)
      merge := a.putEarly }
  | .beforeSlots =>
    { spec := c.spec s .beforeSlots, uniform := c.specUniform s _
      Out := c.Registered s × H.Transcript s
      exchange := fun i x =>
        c.beforeSlots s i (a.get x).early (a.transcript x) (a.draws .beforeSlots x)
      merge := a.putRegistered }
  | .afterCycles =>
    { spec := c.spec s .afterCycles, uniform := c.specUniform s _
      Out := c.Certified s × H.Transcript s
      exchange := fun i x => c.afterCycles s i (a.get x).early (a.get x).registered (a.transcript x)
        (a.draws .afterCycles x)
      merge := a.putCertified }
  | .beforeBytecode =>
    { spec := c.spec s .beforeBytecode, uniform := c.specUniform s _
      Out := c.Recorded s × H.Transcript s
      exchange := fun i x => c.beforeBytecode s i (a.get x).early
        (a.get x).registered (a.get x).certified (a.transcript x) (a.draws .bytecode x)
      merge := a.putRecorded }

/-- **A slot's certificate at one position.** The events are the slot's own ledger rows there,
and they price every challenge of the exchange (`PricedBy`). The exchange is then sound at those
rows (`AddonCall.SegmentChecked`). `post` is the invariant from which the rest of the verifier
continues. It reads the exchange's result and the committed data after it.
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
def SlotChecked (c : SlotContents H) (s : Shape) (a : SlotAccess H c s σ) (p : ExchangePosition)
    (r : H.Route s) (i : H.Instance s) (x : σ) (d : (H.Bundle s).Data) (state : Prop)
    (post : (c.callAt s a p).Out → (H.Bundle s).Data → Prop) : Prop :=
  PricedBy (c.events s p) (c.callAt s a p).spec ∧
    (c.callAt s a p).SegmentChecked (c.events s p) r i x d state post

/-- **The exchange before `router.slots` reads what the early exchange stored.** It sees the
early result and the transcript after it, and the host's draws as they were. -/
theorem callAt_beforeSlots_putEarly (c : SlotContents H) (s : Shape) (a : SlotAccess H c s σ)
    (i : H.Instance s) (x : σ) (v : c.Early s × H.Transcript s) :
    (c.callAt s a .beforeSlots).exchange i (a.putEarly x v) =
      c.beforeSlots s i v.1 v.2 (a.draws .beforeSlots x) := by
  simp only [callAt, SlotAccess.transcript, SlotAccess.putEarly, a.get_set, a.draws_set]

end SlotContents

namespace ExchangePosition

/-- **The add-ons with exchanges at a position, in Rust's order.** Xbigint runs before Xkeccak,
and the GF product before the CL product. M and Zicclsm have no exchange here: their
registrations, crossing values and the M pointer certificate run in host stages (`mRegistration`,
`crossingValues`, `crossingWeights`, `pointerCertificate`). The schedule never calls an M or
Zicclsm slot's exchange entry. The host batches own that work.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`,
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::outer_stream` -/
def addons : ExchangePosition → List Addon
  | .beforeOuter => [.xbigint, .xkeccak]
  | .beforeSlots => [.xgf128, .zbc]
  | .afterCycles => [.xbigint, .xgf128, .zbc]
  | .beforeBytecode => [.xkeccak, .xgf128, .zbc]

end ExchangePosition

namespace Schedule

variable {R J : Type} {B : OracleBundle} {σ : Type}

namespace Stage

/-- **The stages that the add-ons' exchanges cover.** These are the extension stages other than
the image of a committed program and the advice. -/
def addonOwned : Stage → Bool
  | bigintFront | bigintRegistration | keccakNative | keccakRam | productRegistration
  | bigintRecords | productReads | keccakRecords | productPreparation | keccakFinish => true
  | _ => false

/-- **The exchanges that may run at a stage**, in Rust's order. Each is an add-on and the
position of its exchange. A product stage serves the GF product, then the CL product.
`keccakFinish` makes no draw and has no exchange.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`,
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles`, `:743`
(`RegisteredBigint::prepare`),
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (`draw_records`) -/
def exchanges : Stage → List (Addon × ExchangePosition)
  | bigintFront | bigintRegistration => [(.xbigint, .beforeOuter)]
  | keccakNative | keccakRam => [(.xkeccak, .beforeOuter)]
  | productRegistration => [(.xgf128, .beforeSlots), (.zbc, .beforeSlots)]
  | bigintRecords => [(.xbigint, .afterCycles)]
  | productReads => [(.xgf128, .afterCycles), (.zbc, .afterCycles)]
  | keccakRecords => [(.xkeccak, .beforeBytecode)]
  | productPreparation => [(.xgf128, .beforeBytecode), (.zbc, .beforeBytecode)]
  | _ => []

end Stage

namespace Addon

/-- **The stages that the exchange of an add-on at a position covers**, in table order. Before
`spartan.outer`, one Xbigint exchange covers the front and the registration, and one Xkeccak
exchange covers the native chain and the RAM gathers.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
def stagesAt : Addon → ExchangePosition → List Stage
  | .xbigint, .beforeOuter => [.bigintFront, .bigintRegistration]
  | .xkeccak, .beforeOuter => [.keccakNative, .keccakRam]
  | .xgf128, .beforeSlots | .zbc, .beforeSlots => [.productRegistration]
  | .xbigint, .afterCycles => [.bigintRecords]
  | .xgf128, .afterCycles | .zbc, .afterCycles => [.productReads]
  | .xkeccak, .beforeBytecode => [.keccakRecords]
  | .xgf128, .beforeBytecode | .zbc, .beforeBytecode => [.productPreparation]
  | _, _ => []

/-- **Each stage of an exchange lists that exchange.** So the body places every exchange at
each of its stages, and `Addon.callsAt` picks one of them. -/
theorem mem_exchanges_of_mem_stagesAt (a : Addon) (p : ExchangePosition) :
    ∀ st ∈ a.stagesAt p, (a, p) ∈ st.exchanges := by
  cases a <;> cases p <;> decide

/-- **The condition of one add-on's part of a stage.** A product stage runs when some product
family is occupied. Its GF part runs when the GF family is, and its CL part when the CL family
is. Every other stage has one part, with the stage's own condition.
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::rounds` -/
def partCondition (a : Addon) (st : Stage) : Condition :=
  match a, st with
  | .xgf128, .productRegistration | .xgf128, .productReads
  | .xgf128, .productPreparation => .occupied .gfMultiply
  | .zbc, .productRegistration | .zbc, .productReads
  | .zbc, .productPreparation => .occupied .carrylessMultiply
  | _, st => st.condition

/-- **The stage where the exchange of `a` at `p` runs**: the first of its stages whose part runs
at the shape. Rust guards each part by its own condition, so the exchange runs where its first
active part does. With shared ticks, for example, the Keccak exchange runs at `keccakRam`. -/
def callStage? (facts : DerivedFacts) (s : Shape) (a : Addon) (p : ExchangePosition) :
    Option Stage :=
  (a.stagesAt p).find? fun st => (a.partCondition st).holds facts s

/-- **The exchange of `a` at `p` runs at the stage `st`.** The configuration enables `a`, and
`st` is the stage of the exchange (`callStage?`).
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
def callsAt (facts : DerivedFacts) (s : Shape) (a : Addon) (p : ExchangePosition) (st : Stage) :
    Bool :=
  a.enabled s.configuration && decide (a.callStage? facts s p = some st)

/-- **A part that runs lies in a stage that runs.** A product stage's condition is the
disjunction of its two parts. Every other part is its stage's condition. -/
theorem runs_of_part {facts : DerivedFacts} {s : Shape} {a : Addon} {st : Stage}
    (h : (a.partCondition st).holds facts s = true) : st.runs facts s = true := by
  unfold partCondition at h
  split at h <;> simp_all [Stage.runs, Stage.condition, anyProduct, Condition.holds]

/-- **An exchange runs only at a stage that runs.** -/
theorem runs_of_callsAt {facts : DerivedFacts} {s : Shape} {a : Addon} {p : ExchangePosition}
    {st : Stage} (h : a.callsAt facts s p st = true) : st.runs facts s = true := by
  simp only [callsAt, Bool.and_eq_true, decide_eq_true_eq] at h
  have found : (a.stagesAt p).find? (fun st => (a.partCondition st).holds facts s) = some st :=
    h.2
  have part := List.find?_some found
  exact runs_of_part part

/-- **An exchange runs at one stage at most.** -/
theorem callsAt_unique {facts : DerivedFacts} {s : Shape} {a : Addon} {p : ExchangePosition}
    {st st' : Stage} (h : a.callsAt facts s p st = true) (h' : a.callsAt facts s p st' = true) :
    st = st' := by
  simp only [callsAt, Bool.and_eq_true, decide_eq_true_eq] at h h'
  exact Option.some.inj (h.2.symm.trans h'.2)

/-- **An add-on that is off makes no call.** -/
theorem callsAt_of_off {facts : DerivedFacts} {s : Shape} {a : Addon}
    (off : a.enabled s.configuration = false) (p : ExchangePosition) (st : Stage) :
    a.callsAt facts s p st = false := by
  simp [callsAt, off]

end Addon

variable (calls : Addon → ExchangePosition → AddonCall R J B σ)

/-- **The protocols of the extension stages from the add-ons' calls.** At an add-on stage, each
exchange of the stage runs, in Rust's order, when it runs there (`Addon.callsAt`). The image
and advice stages take their steps from `other`. -/
def slotExtensions (facts : DerivedFacts) (s : Shape) (other : Extensions (R × J) B σ) :
    Extensions (R × J) B σ := fun st =>
  if st.addonOwned then
    Step.chain (st.exchanges.map fun ap => Step.when (ap.1.callsAt facts s ap.2 st)
      (calls ap.1 ap.2).step)
  else other st

/-- **At a stage that does not run, the add-ons' extension is empty.** Each exchange runs only
at a stage that runs (`Addon.runs_of_callsAt`). -/
theorem slotExtensions_of_not_runs (facts : DerivedFacts) (s : Shape)
    (other : Extensions (R × J) B σ) {st : Stage} (own : st.addonOwned = true)
    (off : st.runs facts s = false) : slotExtensions calls facts s other st = Step.pass := by
  rw [slotExtensions, ite_eq_left own]
  refine Step.chain_eq_pass _ fun x mem => ?_
  obtain ⟨⟨a, p⟩, -, rfl⟩ := List.mem_map.1 mem
  cases h : a.callsAt facts s p st
  · rfl
  · exact absurd (Addon.runs_of_callsAt h) (by rw [off]; decide)

/-- **With every add-on off, the add-ons' extension is empty.** -/
theorem slotExtensions_of_none (facts : DerivedFacts) (s : Shape)
    (other : Extensions (R × J) B σ) (none : ∀ a : Addon, a.enabled s.configuration = false)
    {st : Stage} (own : st.addonOwned = true) :
    slotExtensions calls facts s other st = Step.pass := by
  rw [slotExtensions, ite_eq_left own]
  refine Step.chain_eq_pass _ fun x mem => ?_
  obtain ⟨⟨a, p⟩, -, rfl⟩ := List.mem_map.1 mem
  simp only [Addon.callsAt_of_off (none a)]
  rfl

/-- **The add-on stages ignore the route** when the image and advice stages do. Each add-on
stage is a chain of guarded calls (`AddonCall.step_routeFree`). -/
theorem slotExtensions_routeFree (facts : DerivedFacts) (s : Shape)
    (other : Extensions (R × J) B σ) (free : ∀ st, (other st).RouteFree) (st : Stage) :
    (slotExtensions calls facts s other st).RouteFree := by
  unfold slotExtensions
  split
  · refine Step.routeFree_chain _ fun x mem => ?_
    obtain ⟨⟨a, p⟩, -, rfl⟩ := List.mem_map.1 mem
    exact Step.RouteFree.when _ (calls a p).step_routeFree
  · exact free st

/-- **One stage of the body.** An add-on stage runs its slot extension unguarded: each exchange
carries its own guard (`Addon.callsAt`). Every other stage is guarded as in the stage table. -/
def addonStage (facts : DerivedFacts) (s : Shape) (host : HostBatches (R × J) B σ)
    (other : Extensions (R × J) B σ) (st : Stage) : Step (R × J) B σ :=
  if st.addonOwned then slotExtensions calls facts s other st
  else guardedStep facts s host other st

/-- **The verifier body with the add-ons' exchanges**: every stage but `finish`, in table order.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
def addonBody (facts : DerivedFacts) (s : Shape) (host : HostBatches (R × J) B σ)
    (other : Extensions (R × J) B σ) : Step (R × J) B σ :=
  Step.chain (Stage.body.map (addonStage calls facts s host other))

/-- An add-on stage is an extension stage. -/
theorem Stage.isExtension_of_addonOwned {st : Stage} (h : st.addonOwned = true) :
    st.isExtension = true := by
  cases st <;> simp_all [Stage.addonOwned, Stage.isExtension]

/-- **The body is the stage-table body.** The guards of the exchanges and of the stages agree:
an exchange runs only at a stage that runs, so the stage table's guard changes nothing. This
holds at every shape, with any set of add-ons on. -/
theorem addonBody_eq_fullStep (facts : DerivedFacts) (s : Shape)
    (host : HostBatches (R × J) B σ) (other : Extensions (R × J) B σ) :
    addonBody calls facts s host other =
      fullStep facts s host (slotExtensions calls facts s other) := by
  unfold addonBody fullStep
  congr 1
  refine List.map_congr_left fun st _ => ?_
  unfold addonStage guardedStep stageStep
  by_cases own : st.addonOwned = true
  · rw [ite_eq_left own, ite_eq_left (Stage.isExtension_of_addonOwned own)]
    cases h : st.runs facts s
    · rw [slotExtensions_of_not_runs calls facts s other own h]
      rfl
    · rfl
  · have same : slotExtensions calls facts s other st = other st := by
      rw [slotExtensions, ite_eq_right own]
    rw [ite_eq_right own, same]

/-- **With every add-on off, the body is the stage table with empty add-on stages.** -/
theorem addonBody_of_none (facts : DerivedFacts) (s : Shape) (host : HostBatches (R × J) B σ)
    (other : Extensions (R × J) B σ) (none : ∀ a : Addon, a.enabled s.configuration = false) :
    addonBody calls facts s host other =
      fullStep facts s host fun st => if st.addonOwned then Step.pass else other st := by
  rw [addonBody_eq_fullStep]
  congr 1
  funext st
  by_cases own : st.addonOwned = true
  · rw [slotExtensions_of_none calls facts s other none own, ite_eq_left own]
  · rw [slotExtensions, ite_eq_right own, ite_eq_right own]

end BinaryJoltQed.Piop.Composition.Full.Schedule
