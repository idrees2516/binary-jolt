import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Parity
import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Pullback
import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Host
import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Unreserved
import BinaryJoltQed.Piop.Composition.Full.Embedding.Relation

/-!
# The full verifier at today's instances

`Instance.ofEpoch1` turns today's epoch-1 instance into a full instance at the shape
`shapeOf core placement plan`. The full instance does not hold today's instance, so a host of the
full verifier cannot hand it to today's reader. This file compares the two verifiers along the
map instead.

Pull a host of the full verifier back along `Instance.ofEpoch1` (`HostBatches.comap`). If the
result is today's verifier as host batches, then the full verifier at `ofEpoch1 i` is today's
verifier at `i`. The theorem holds for every host with that pullback, so it constrains the host
that the full instance and relation will supply.

Two forms of today's verifier as host batches exist: `plainHost`, today's whole script as the
closing script, and `Unreserved.host`, which splits today's reader without an M reservation into
the empty-front check, the outer batch and the slot exchange. The theorem is stated for both.

## The scheduled host

The scheduled host (`Host.scheduled`) serves an instance paired with a route. Its verifier at
the route `r` is the full verifier at the pair. So the parity statements also hold for it, once
its batches pull back along `i ↦ (r, ofEpoch1 i)`. Its committed oracles and threaded value must
then be today's. The premises `hB` and `hσ` say so, and the pullback is stated as an `HEq`.

## Main definitions

* `ofEpoch1Map`: today's instances into full instances, at one admitted shape.

## Main results

* `plainShape_shapeOf`: under a base configuration an admitted `shapeOf` shape is plain.
* `fullRemaining_ofEpoch1`: a host whose pullback is `plainHost` runs today's verifier.
* `fullRemaining_ofEpoch1_unreserved`: the same for a host whose pullback is `Unreserved.host`.
* `fullRemaining_routed_ofEpoch1`: the same for batches over a route paired with an instance.
* `scheduled_remaining_ofEpoch1`, `scheduled_remaining_ofEpoch1_unreserved`: at masks 0 to 3,
  the scheduled host runs today's verifier.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Schedule

open Interactive Interaction
open Spec.Full.Epoch1 (Shape shapeOf CommittedOracle)
open BinaryJoltQed.Full (fullSet BaseConfiguration)
open BinaryJoltQed.Piop.Composition.Epoch1
open BinaryJoltQed.Piop.Composition.Epoch1.Commitment (Bundle)

variable {core : Spec.Epoch1.Shape} {placement : _root_.BinaryJoltQed.Full.Placement}
  {plan : Option _root_.BinaryJoltQed.Full.JointPlan}

/-- **Under a base configuration an admitted `shapeOf` shape is plain.** The program is public
and no advice is bound by construction. Admission gives that every record entry belongs to an
enabled family. -/
theorem plainShape_shapeOf (base : BaseConfiguration core.configuration)
    (admitted : (shapeOf core placement plan).Admitted) :
    PlainShape (shapeOf core placement plan) where
  zbc := base.1
  xgf128 := base.2.1
  xkeccak := base.2.2.1
  xbigint := base.2.2.2
  enabled := admitted.records.2
  publicProgram := rfl
  noAdvice := rfl

/-- **Today's instances as full instances**, at one admitted shape. It is `Instance.ofEpoch1`
with the committed oracle and the admission fixed. -/
def ofEpoch1Map (oracle : CommittedOracle (fullSet core.configuration))
    (admitted : (shapeOf core placement plan).Admitted) :
    Spec.Epoch1.Instance core →
      Spec.Full.Epoch1.Instance (fullSet core.configuration) oracle (shapeOf core placement plan) :=
  fun i => Spec.Full.Epoch1.Instance.ofEpoch1 oracle i admitted

variable (base : BaseConfiguration core.configuration)
  (oracle : CommittedOracle (fullSet core.configuration))
  (admitted : (shapeOf core placement plan).Admitted) (facts : DerivedFacts)
include base

/-- **A host whose pullback is today's verifier runs today's verifier at today's instances.**

Read the statement as follows. The host `host` serves full instances at `shapeOf core placement
plan`. Its pullback along `Instance.ofEpoch1` is `plainHost core cursor π ρ` (`pull`). Then for
every extension, the full verifier at `ofEpoch1 i` is `PublicVerifier.remaining` at `i`. The premise
`base` says the configuration is one of masks 0 to 3. The two wires are equal as a theorem, so
the agreement is an `HEq`.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem fullRemaining_ofEpoch1 (cursor : Integer.LaneCursor) (π : ℕ → ℕ)
    (ρ : UnreservedVerifier.Route)
    (host : HostBatches
      (Spec.Full.Epoch1.Instance (fullSet core.configuration) oracle (shapeOf core placement plan))
      (SheetBundle core) Unit)
    (pull : host.comap (ofEpoch1Map oracle admitted) = plainHost core cursor π ρ)
    (ext : Extensions
      (Spec.Full.Epoch1.Instance (fullSet core.configuration) oracle (shapeOf core placement plan))
      (SheetBundle core) Unit) :
    HEq (fun i => fullRemaining facts (shapeOf core placement plan) host ext
        (ofEpoch1Map oracle admitted i))
      (PublicVerifier.remaining (s := core) cursor π ρ) := by
  refine (fullRemaining_comap _ facts _ host ext).trans ?_
  rw [pull]
  exact fullRemaining_of_plain (plainShape_shapeOf base admitted) facts cursor π ρ _

/-- **The same for the split reader without an M reservation.** If the host pulls back to
`Unreserved.host off ρ`, the full verifier at `ofEpoch1 i` is `PublicVerifier.remaining` at `i`.
Here the host's stages `mFront` and `spartanOuter` run the empty-front check and the outer batch,
and its closing script runs the slot exchange.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
theorem fullRemaining_ofEpoch1_unreserved (cursor : Integer.LaneCursor) (π : ℕ → ℕ)
    (ρ : UnreservedVerifier.Route)
    (off : core.placement.integer = none)
    (host : HostBatches
      (Spec.Full.Epoch1.Instance (fullSet core.configuration) oracle (shapeOf core placement plan))
      (Bundle core) (Unreserved.OuterResult core))
    (pull : host.comap (ofEpoch1Map oracle admitted) = Unreserved.host off ρ)
    (ext : Extensions
      (Spec.Full.Epoch1.Instance (fullSet core.configuration) oracle (shapeOf core placement plan))
      (Bundle core) (Unreserved.OuterResult core)) :
    HEq (fun i => fullRemaining facts (shapeOf core placement plan) host ext
        (ofEpoch1Map oracle admitted i))
      (PublicVerifier.remaining (s := core) cursor π ρ) := by
  refine (fullRemaining_comap _ facts _ host ext).trans ?_
  rw [pull]
  exact Unreserved.fullRemaining_unreserved_public (plainShape_shapeOf base admitted) rfl facts off
    ρ _ cursor π

/-! ### Batches over routes, and the scheduled host -/

/-- **Batches over a route and an instance, at a fixed route, run today's verifier.** Fix the
route `r`. Read the batches along `i ↦ (r, ofEpoch1 i)`. If that pullback is `plainHost core cursor
π ρ`, the full verifier at `(r, ofEpoch1 i)` is `PublicVerifier.remaining` at `i`.

The bundle `B` and the threaded value `σ` are variables, with equations `hB` and `hσ` to today's.
A host supplies them as fields, so they are not today's by definition. The pullback is therefore
an `HEq`. `crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem fullRemaining_routed_ofEpoch1 (cursor : Integer.LaneCursor) (π : ℕ → ℕ)
    (ρ : UnreservedVerifier.Route) {R : Type}
    {B : OracleBundle} {σ : Type} (hB : B = SheetBundle core) (hσ : σ = Unit) (r : R)
    (host : HostBatches (R × Spec.Full.Epoch1.Instance (fullSet core.configuration) oracle
      (shapeOf core placement plan)) B σ)
    (pull : HEq (host.comap fun i => (r, ofEpoch1Map oracle admitted i))
      (plainHost core cursor π ρ))
    (ext : Extensions (R × Spec.Full.Epoch1.Instance (fullSet core.configuration) oracle
      (shapeOf core placement plan)) B σ) :
    HEq (fun i => fullRemaining facts (shapeOf core placement plan) host ext
        (r, ofEpoch1Map oracle admitted i))
      (PublicVerifier.remaining (s := core) cursor π ρ) := by
  subst hB hσ
  refine (fullRemaining_comap (fun i => (r, ofEpoch1Map oracle admitted i)) facts _ host
    ext).trans ?_
  rw [eq_of_heq pull]
  exact fullRemaining_of_plain (plainShape_shapeOf base admitted) facts cursor π ρ _

/-- **The same for the split reader without an M reservation**, over a route and an instance.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
theorem fullRemaining_routed_ofEpoch1_unreserved (cursor : Integer.LaneCursor) (π : ℕ → ℕ)
    (ρ : UnreservedVerifier.Route)
    (off : core.placement.integer = none) {R : Type} {B : OracleBundle} {σ : Type}
    (hB : B = Bundle core) (hσ : σ = Unreserved.OuterResult core) (r : R)
    (host : HostBatches (R × Spec.Full.Epoch1.Instance (fullSet core.configuration) oracle
      (shapeOf core placement plan)) B σ)
    (pull : HEq (host.comap fun i => (r, ofEpoch1Map oracle admitted i))
      (Unreserved.host off ρ))
    (ext : Extensions (R × Spec.Full.Epoch1.Instance (fullSet core.configuration) oracle
      (shapeOf core placement plan)) B σ) :
    HEq (fun i => fullRemaining facts (shapeOf core placement plan) host ext
        (r, ofEpoch1Map oracle admitted i))
      (PublicVerifier.remaining (s := core) cursor π ρ) := by
  subst hB hσ
  refine (fullRemaining_comap (fun i => (r, ofEpoch1Map oracle admitted i)) facts _ host
    ext).trans ?_
  rw [eq_of_heq pull]
  exact Unreserved.fullRemaining_unreserved_public (plainShape_shapeOf base admitted) rfl facts off
    ρ _ cursor π

end BinaryJoltQed.Piop.Composition.Full.Schedule

namespace BinaryJoltQed.Piop.Composition.Full.Host

open Schedule
open Spec.Full.Epoch1 (Shape shapeOf)
open BinaryJoltQed.Full (BaseConfiguration fullSet)
open BinaryJoltQed.Piop.Composition.Epoch1
open BinaryJoltQed.Piop.Composition.Epoch1.Commitment (Bundle)

variable {core : Spec.Epoch1.Shape} {placement : _root_.BinaryJoltQed.Full.Placement}
  {plan : Option _root_.BinaryJoltQed.Full.JointPlan}
  (base : BaseConfiguration core.configuration) (H : Host) (σ : Shape → Type)
  (facts : Shape → DerivedFacts)
  (batches : ∀ s, HostBatches (H.Route s × H.Instance s) (H.Bundle s) (σ s))
  (ext : ∀ s, Extensions (H.Route s × H.Instance s) (H.Bundle s) (σ s))
  (hostFree : ∀ s, (batches s).RouteFree) (extFree : ∀ s st, (ext s st).RouteFree)
  (admitted : (shapeOf core placement plan).Admitted)
include base

/-- **At masks 0 to 3 the scheduled host runs today's verifier.** Fix a route `r`. Suppose the
host's committed oracles are today's sheets (`hB`) and its threaded value at this shape is empty
(`hσ`). The value type is chosen per shape, so other shapes may pass exchange results.
Suppose its batches, read along `i ↦ (r, ofEpoch1 i)`, are today's whole script (`pull`). Then
the scheduled host's verifier at `ofEpoch1 i` is `PublicVerifier.remaining` at `i`.

The premise `base` says the configuration is one of masks 0 to 3. The instances use the committed
tables of the host's supplement.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem scheduled_remaining_ofEpoch1 (cursor : Integer.LaneCursor) (π : ℕ → ℕ)
    (ρ : UnreservedVerifier.Route)
    (hB : H.Bundle (shapeOf core placement plan) = SheetBundle core)
    (hσ : σ (shapeOf core placement plan) = Unit)
    (r : H.Route (shapeOf core placement plan))
    (pull : HEq ((batches (shapeOf core placement plan)).comap
      fun i => (r, ofEpoch1Map (tableFreeOracle (fullSet core.configuration)) admitted i))
      (plainHost core cursor π ρ)) :
    HEq (fun i => (H.scheduled σ facts batches ext hostFree extFree).remaining
        (shapeOf core placement plan) r
        (ofEpoch1Map (tableFreeOracle (fullSet core.configuration)) admitted i))
      (PublicVerifier.remaining (s := core) cursor π ρ) :=
  fullRemaining_routed_ofEpoch1 base _ admitted _ cursor π ρ hB hσ r _ pull _

/-- **The same for the split reader without an M reservation.** Here the host's stages `mFront`
and `spartanOuter` run the empty-front check and the outer batch.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
theorem scheduled_remaining_ofEpoch1_unreserved (cursor : Integer.LaneCursor) (π : ℕ → ℕ)
    (ρ : UnreservedVerifier.Route)
    (off : core.placement.integer = none)
    (hB : H.Bundle (shapeOf core placement plan) = Bundle core)
    (hσ : σ (shapeOf core placement plan) = Unreserved.OuterResult core)
    (r : H.Route (shapeOf core placement plan))
    (pull : HEq ((batches (shapeOf core placement plan)).comap
      fun i => (r, ofEpoch1Map (tableFreeOracle (fullSet core.configuration)) admitted i))
      (Unreserved.host off ρ)) :
    HEq (fun i => (H.scheduled σ facts batches ext hostFree extFree).remaining
        (shapeOf core placement plan) r
        (ofEpoch1Map (tableFreeOracle (fullSet core.configuration)) admitted i))
      (PublicVerifier.remaining (s := core) cursor π ρ) :=
  fullRemaining_routed_ofEpoch1_unreserved base _ admitted _ cursor π ρ off hB hσ r _ pull _

end BinaryJoltQed.Piop.Composition.Full.Host
