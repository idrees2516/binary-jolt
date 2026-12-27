import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Compose

/-!
# The route changes no public step of the full verifier

The full verifier serves a route paired with a statement. A route steers only the honest prover:
it picks the prover's messages, never a challenge, a check or a verifier result. This file states
that law for one stage, `Step.RouteFree`, and for the host's batches, `HostBatches.RouteFree`.
It then proves that the composed verifier keeps it (`fullRemaining_routeFree`).

Read "the same public part" as equality of `Choreo.toPublic`. The public part keeps the protocol
spec, the challenges, the oracle handles and the verifier's checks and computations. It drops the
prover's message functions. So two scripts with the same public part have the same verifier.

The law holds stage by stage. The composition proof uses only the definitions of `Step.andThen`,
`Step.when` and `Step.chain` and the rule `Choreo.toPublic_bind`.

## Main definitions

* `Step.RouteFree`: on rests with the same public part, a stage at two routes has the same public
  part.
* `HostBatches.RouteFree`: the host's start value, stages and closing script ignore the route.

## Main results

* `Step.RouteFree.andThen`, `Step.routeFree_chain`: sequencing keeps the law.
* `fullStep_routeFree`: the body of the verifier keeps the law.
* `fullRemaining_routeFree`: the full verifier has the same public part at every route.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Schedule

open Interactive Interaction
open Spec.Full.Epoch1 (Shape)

variable {R J : Type} {B : OracleBundle} {σ : Type}

namespace Step

/-- **A stage that the route does not change.** Take two routes `r` and `r'`, a statement `j`,
an incoming value `x`, and two rests `k` and `k'` with the same public part at every value.
Then the stage at `(r, j)` before `k` and at `(r', j)` before `k'` have the same public part.

The rests may differ in their prover messages, so the law composes: a later stage may also read
the route. `crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
def RouteFree (a : Step (R × J) B σ) : Prop :=
  ∀ (r r' : R) (j : J) (x : σ) (q : OracleProtocolSpec) (k k' : σ → Rest B q),
    (∀ y, (k y).toPublic = (k' y).toPublic) →
      (a.run (r, j) x q k).toPublic = (a.run (r', j) x q k').toPublic

/-- The empty stage ignores the route: it hands its value to the rest. -/
theorem routeFree_pass : (pass : Step (R × J) B σ).RouteFree :=
  fun _ _ _ x _ _ _ h => h x

/-- **Two route-free stages in sequence are route-free.** The second stage with the rest is a
rest of the first, and it has the same public part at both routes. -/
theorem RouteFree.andThen {a b : Step (R × J) B σ} (ha : a.RouteFree) (hb : b.RouteFree) :
    (a.andThen b).RouteFree :=
  fun r r' j x q k k' h => ha r r' j x (b.wire q) _ _ fun y => hb r r' j y q k k' h

/-- A guarded route-free stage is route-free, whatever the guard. -/
theorem RouteFree.when (c : Bool) {a : Step (R × J) B σ} (ha : a.RouteFree) :
    (Step.when c a).RouteFree := by
  cases c
  · exact routeFree_pass
  · exact ha

/-- **A list of route-free stages in sequence is route-free.** -/
theorem routeFree_chain :
    ∀ steps : List (Step (R × J) B σ), (∀ a ∈ steps, a.RouteFree) → (chain steps).RouteFree
  | [], _ => routeFree_pass
  | a :: rest, h =>
    RouteFree.andThen (h a List.mem_cons_self)
      (routeFree_chain rest fun b mem => h b (List.mem_cons_of_mem a mem))

end Step

/-- **The host's batches ignore the route.** The start value, each stage and the closing script
have the same public part at every route.

* `start` keeps the value passed to the first stage the same, so the stages see equal inputs.
* `step` is the stage law for each host stage.
* `close` is the law for the closing script, which receives no rest.

`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
structure HostBatches.RouteFree (host : HostBatches (R × J) B σ) : Prop where
  /-- The start value does not read the route. -/
  start : ∀ (r r' : R) (j : J), host.start (r, j) = host.start (r', j)
  /-- Every host stage is route-free. -/
  step : ∀ st, (host.hostStep st).RouteFree
  /-- The closing script has the same public part at every route. -/
  close : ∀ (r r' : R) (j : J) (x : σ),
    (host.close (r, j) x).toPublic = (host.close (r', j) x).toPublic

variable {host : HostBatches (R × J) B σ} {ext : Extensions (R × J) B σ}

/-- **The body of the verifier is route-free** when the host's stages and the extensions are.
Each stage is a guarded host stage or extension. -/
theorem fullStep_routeFree (facts : DerivedFacts) (s : Shape) (hh : host.RouteFree)
    (he : ∀ st, (ext st).RouteFree) : (fullStep facts s host ext).RouteFree := by
  refine Step.routeFree_chain _ fun a mem => ?_
  obtain ⟨st, -, rfl⟩ := List.mem_map.1 mem
  refine Step.RouteFree.when _ ?_
  unfold stageStep
  split
  · exact he st
  · exact hh.step st

/-- **The route changes no public step of the full verifier.** When the host's batches and every
extension stage ignore the route, the full verifier at two routes has the same public part.
Only the prover's messages differ.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem fullRemaining_routeFree (facts : DerivedFacts) (s : Shape) (hh : host.RouteFree)
    (he : ∀ st, (ext st).RouteFree) (r r' : R) (j : J) :
    (fullRemaining facts s host ext (r, j)).toPublic =
      (fullRemaining facts s host ext (r', j)).toPublic := by
  unfold fullRemaining
  rw [hh.start r r' j]
  exact fullStep_routeFree facts s hh he r r' j _ _ _ _ (hh.close r r' j)

end BinaryJoltQed.Piop.Composition.Full.Schedule
