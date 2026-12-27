import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.RouteFree

/-!
# A stage that changes the committed oracles, at the head of the schedule

Every `Step` keeps the committed oracles: it reads the bundle `B` and hands the rest the same
bundle. The BitZ front does not. After the prime and the bit query it commits the auxiliary
payload (`crates/binary-jolt-verifier/src/bitz/front.rs:439`, `auxiliary::commit_stream`), so
every stage after it reads the host's oracles joined with that payload. This file names such a
stage, a `Handoff`: it reads `B`, and its rest reads a second bundle `B'`.

The front runs before every other stage of the body (`verify_body`,
`crates/binary-jolt-verifier/src/verifier.rs:97`). So the schedule needs one handoff, at its head,
followed by the existing body over `B'` (`fullRemainingWith`). With the empty handoff and
`B' = B` this is today's full verifier (`fullRemainingWith_pass`).

## A handoff always hands over to the rest

As for a `Step`, a handoff must not drop the rest of the verifier. It is built from four forms
only (`RawHandoff.Continues`): the empty handoff, a fixed script from `B` to `B'` followed by
the rest, the rest read along an oracle map from `B` to `B'` (no move), and a handoff followed
by a step over `B'`.

## Main definitions

* `RawHandoff`, `RawHandoff.Continues`, `Handoff`: a stage from `B` to `B'` that hands over.
* `Handoff.pass`, `Handoff.ofScript`, `Handoff.extend`, `Handoff.andThen`, `Handoff.select`: the
  forms of a handoff.
* `fullWireWith`, `fullRemainingWith`: the full verifier with a handoff at its head.
* `Handoff.RouteFree`: a handoff that the route does not change.

## Main results

* `fullRemainingWith_pass`: with the empty handoff, the full verifier is `fullRemaining`.
* `fullRemainingWith_routeFree`: the route changes no public step of the full verifier.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Schedule

open Interactive Interaction PFunctor
open Spec.Full.Epoch1 (Shape)

/-- **A stage that reads the oracles `B` and hands the rest the oracles `B'`, with no law yet.**
It serves every instance of type `I` and passes a value of type `σ` on.

* `wire q` is the wire of the stage followed by a rest with wire `q`.
* `uniform` says that the stage draws every challenge uniformly.
* `run i x q k` runs the stage at the instance `i` with incoming value `x`, then the rest `k`,
  which reads `B'`.

`crates/binary-jolt-verifier/src/bitz/front.rs:439` (the auxiliary commitment) -/
structure RawHandoff (I : Type) (B B' : OracleBundle) (σ : Type) where
  /-- The wire of the stage followed by a rest with wire `q`. -/
  wire : OracleProtocolSpec → OracleProtocolSpec
  /-- The stage draws every challenge uniformly, whenever the rest does. -/
  uniform : ∀ q, Choreo.HasUniformChallenges q → Choreo.HasUniformChallenges (wire q)
  /-- The stage at an instance, given the incoming value and the rest over `B'`. -/
  run : I → σ → ∀ q, (σ → Rest B' q) → Rest B (wire q)

namespace RawHandoff

variable {I : Type} {B B' : OracleBundle} {σ Y : Type}

/-- **The empty handoff.** It adds no move, keeps the oracles, and hands its value to the
rest. -/
def pass : RawHandoff I B B σ where
  wire q := q
  uniform _ h := h
  run _ x _ k := k x

/-- **A fixed script from `B` to `B'`, then the rest.** The script runs on the wire `p`, ends
with the oracles `B'` and returns a value of type `Y`, which the stage merges into the value it
passes on. `crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic_stream` -/
def ofScript (p : OracleProtocolSpec) [u : Choreo.HasUniformChallenges p]
    (script : I → σ → Choreo .oracle (.base B) B' Unit Unit Y p) (merge : σ → Y → σ) :
    RawHandoff I B B' σ where
  wire q := FreeM.append p fun _ => q
  uniform q h := @Choreo.HasUniformChallenges.append p (fun _ => q) u fun _ => h
  run i x _ k := (script i x).bind fun y => k (merge x y)

/-- **No move: the rest reads `B'` through `m`.** The map answers each query of `B'` from the
oracles `B`. A shape whose front commits no payload hands over this way. -/
def extend (m : OracleMap B B') : RawHandoff I B B' σ where
  wire q := q
  uniform _ h := h
  run _ x _ k := (k x).mapBundle (c' := .base B) m

/-- **A handoff, then a step over `B'`.** The step with the rest is the handoff's rest. -/
def andThen (h : RawHandoff I B B' σ) (t : RawStep I B' σ) : RawHandoff I B B' σ where
  wire q := h.wire (t.wire q)
  uniform q hq := h.uniform _ (t.uniform q hq)
  run i x q k := h.run i x (t.wire q) fun y => t.run i y q k

/-- **The handoff hands over to the rest on every branch.** It is built from the empty
handoff, a fixed script, an oracle map, and a handoff followed by a step that hands over. Each
form calls the rest after its own moves, so no handoff can skip a later check. -/
inductive Continues : {B' : OracleBundle} → RawHandoff I B B' σ → Prop
  /-- The empty handoff calls the rest at once. -/
  | pass : Continues pass
  /-- A fixed script calls the rest with its merged result. -/
  | ofScript {B' : OracleBundle} {Y : Type} (p : OracleProtocolSpec)
      [u : Choreo.HasUniformChallenges p]
      (script : I → σ → Choreo .oracle (.base B) B' Unit Unit Y p) (merge : σ → Y → σ) :
      Continues (ofScript p script merge)
  /-- An oracle map calls the rest with the incoming value. -/
  | extend {B' : OracleBundle} (m : OracleMap B B') : Continues (extend m)
  /-- A handoff that hands over, then a step that hands over. -/
  | andThen {B' : OracleBundle} {h : RawHandoff I B B' σ} {t : RawStep I B' σ} :
      Continues h → t.Continues → Continues (andThen h t)

end RawHandoff

/-- **A stage that reads the oracles `B` and hands the rest the oracles `B'`.** It is a
`RawHandoff` built from the forms of `RawHandoff.Continues`, so it calls the rest on every
branch. The schedule runs one handoff, the BitZ front, before its body.
`crates/binary-jolt-verifier/src/bitz/front.rs:439` (the auxiliary commitment) -/
structure Handoff (I : Type) (B B' : OracleBundle) (σ : Type) extends RawHandoff I B B' σ where
  /-- The handoff hands over to the rest on every branch. -/
  continues : toRawHandoff.Continues

namespace Handoff

variable {I : Type} {B B' : OracleBundle} {σ Y : Type}

/-- **The empty handoff.** It adds no move, keeps the oracles, and hands its value on. -/
def pass : Handoff I B B σ :=
  { toRawHandoff := RawHandoff.pass, continues := .pass }

/-- **A fixed script from `B` to `B'`, as a handoff.** The front's script commits the auxiliary
payload and ends with the oracles `B'`.
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic_stream` -/
def ofScript (p : OracleProtocolSpec) [u : Choreo.HasUniformChallenges p]
    (script : I → σ → Choreo .oracle (.base B) B' Unit Unit Y p) (merge : σ → Y → σ) :
    Handoff I B B' σ :=
  { toRawHandoff := RawHandoff.ofScript p script merge, continues := .ofScript p script merge }

/-- **No move: the rest reads `B'` through the oracle map `m`**, as a handoff. -/
def extend (m : OracleMap B B') : Handoff I B B' σ :=
  { toRawHandoff := RawHandoff.extend m, continues := .extend m }

/-- **A handoff, then a step over `B'`.** -/
def andThen (h : Handoff I B B' σ) (t : Step I B' σ) : Handoff I B B' σ :=
  { toRawHandoff := h.toRawHandoff.andThen t.toRawStep, continues := .andThen h.continues
      t.continues }

/-- **One of two handoffs, by a Boolean read from the shape.** A shape whose front commits a
payload runs `on`, and any other shape runs `off`. -/
def select (b : Bool) (on off : Handoff I B B' σ) : Handoff I B B' σ :=
  cond b on off

/-- A handoff selected by `true` is the first handoff. -/
theorem select_true (on off : Handoff I B B' σ) : select true on off = on :=
  rfl

/-- A handoff selected by `false` is the second handoff. -/
theorem select_false (on off : Handoff I B B' σ) : select false on off = off :=
  rfl

end Handoff

variable {I : Type} {B B' : OracleBundle} {σ : Type}

/-- **The wire of the verifier after the sheet message, with the handoff `front` first.** The
body and the closing script run over the oracles `B'`. -/
def fullWireWith (facts : DerivedFacts) (s : Shape) (front : Handoff I B B' σ)
    (host : HostBatches I B' σ) (ext : Extensions I B' σ) : OracleProtocolSpec :=
  front.wire (fullWire facts s host ext)

/-- The verifier draws every challenge of the full wire with a handoff uniformly. -/
@[reducible] instance fullWireWithUniform (facts : DerivedFacts) (s : Shape)
    (front : Handoff I B B' σ) (host : HostBatches I B' σ) (ext : Extensions I B' σ) :
    Choreo.HasUniformChallenges (fullWireWith facts s front host ext) :=
  front.uniform _ (fullWireUniform facts s host ext)

/-- **The full verifier after the sheet message, with the handoff `front` first.** At the
instance `i` the handoff runs from the host's start value over the oracles `B`. Its rest is the
body over `B'` from the handoff's value, then the closing script.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body`,
`crates/binary-jolt-verifier/src/bitz/front.rs:439` (the auxiliary commitment) -/
def fullRemainingWith (facts : DerivedFacts) (s : Shape) (front : Handoff I B B' σ)
    (host : HostBatches I B' σ) (ext : Extensions I B' σ) (i : I) :
    Rest B (fullWireWith facts s front host ext) :=
  front.run i (host.start i) _ fun x =>
    (fullStep facts s host ext).run i x host.closeWire (host.close i)

/-- **With the empty handoff, the full verifier is today's.** -/
theorem fullRemainingWith_pass (facts : DerivedFacts) (s : Shape) (host : HostBatches I B σ)
    (ext : Extensions I B σ) (i : I) :
    fullRemainingWith facts s Handoff.pass host ext i = fullRemaining facts s host ext i :=
  rfl

/-! ### The route -/

variable {R J : Type}

/-- **A handoff that the route does not change.** Take two routes, a statement, an incoming
value, and two rests over `B'` with the same public part at every value. Then the handoff at the
two routes before the two rests has the same public part. This is `Step.RouteFree` for a stage
that changes the oracles. `crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
def Handoff.RouteFree (h : Handoff (R × J) B B' σ) : Prop :=
  ∀ (r r' : R) (j : J) (x : σ) (q : OracleProtocolSpec) (k k' : σ → Rest B' q),
    (∀ y, (k y).toPublic = (k' y).toPublic) →
      (h.run (r, j) x q k).toPublic = (h.run (r', j) x q k').toPublic

/-- The empty handoff ignores the route: it hands its value to the rest. -/
theorem Handoff.routeFree_pass : (Handoff.pass : Handoff (R × J) B B σ).RouteFree :=
  fun _ _ _ x _ _ _ h => h x

/-- **A route-free handoff, then a route-free step, is route-free.** -/
theorem Handoff.RouteFree.andThen {h : Handoff (R × J) B B' σ} {t : Step (R × J) B' σ}
    (hh : h.RouteFree) (ht : t.RouteFree) : (h.andThen t).RouteFree :=
  fun r r' j x q k k' same => hh r r' j x (t.wire q) _ _ fun y => ht r r' j y q k k' same

/-- A selected handoff is route-free when both choices are. -/
theorem Handoff.RouteFree.select (b : Bool) {on off : Handoff (R × J) B B' σ}
    (hon : on.RouteFree) (hoff : off.RouteFree) : (Handoff.select b on off).RouteFree := by
  cases b
  · exact hoff
  · exact hon

/-- **The route changes no public step of the full verifier with a handoff.** When the handoff,
the host's batches and every extension stage ignore the route, the full verifier at two routes
has the same public part. -/
theorem fullRemainingWith_routeFree (facts : DerivedFacts) (s : Shape)
    {front : Handoff (R × J) B B' σ} {host : HostBatches (R × J) B' σ}
    {ext : Extensions (R × J) B' σ} (hf : front.RouteFree) (hh : host.RouteFree)
    (he : ∀ st, (ext st).RouteFree) (r r' : R) (j : J) :
    (fullRemainingWith facts s front host ext (r, j)).toPublic =
      (fullRemainingWith facts s front host ext (r', j)).toPublic := by
  unfold fullRemainingWith
  rw [hh.start r r' j]
  exact hf r r' j _ _ _ _ fun x =>
    fullStep_routeFree facts s hh he r r' j x _ _ _ (hh.close r r' j)

end BinaryJoltQed.Piop.Composition.Full.Schedule
