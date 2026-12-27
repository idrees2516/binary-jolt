import BinaryJoltQed.Piop.Composition.Full.Interface.ScheduledView
import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Embedding
import BinaryJoltQed.Piop.Composition.Full.Program.ScheduledSources

/-!
# The run-view host has the verifier of the scheduled host

`Host.scheduledWithRunView` is `Host.scheduled` with one field changed: the honest view. Its
objects, wire, uniform draws, verifier, ledger and slot rows are those of `Host.scheduled`, by
definition. So every result about the verifier of `Host.scheduled` holds for it unchanged.

This file states those equalities in the forms that `Defs/Schedule/Host.lean` states for
`Host.scheduled`. It then restates two results proved for the verifier of `Host.scheduled`
for the run-view host: acceptance, and parity with today's verifier at masks 0 to 3. Each proof
is the result for `Host.scheduled`, because the two verifiers are the same term.

Soundness at the host's error, `Host.scheduled_checked`, applies to the run-view host as it
stands. Its verifier and error are those of `Host.scheduled` by definition
(`Host.scheduledWithRunView_eq_scheduled`), so the proof term of `Host.scheduled_checked` checks.

## Main results

* `Host.scheduledWithRunView_wire`, `Host.scheduledWithRunView_remaining`: the wire and the
  verifier are the schedule's.
* `Host.scheduledWithRunView_objects`: the objects and the ledger are those of the host supplied.
* `Host.scheduledWithRunView_error`: the error of each challenge is read from that ledger.
* `Host.scheduledWithRunView_accepts_iff`: it accepts exactly when the scheduled verifier does.
* `Host.scheduledWithRunView_remaining_ofEpoch1` and its unreserved form: at masks 0 to 3 it
  runs today's verifier.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction Schedule
open Spec.Full.Epoch1 (Shape shapeOf)

namespace Host

section Fields

variable (H : Host) (σ : Shape → Type) (facts : Shape → DerivedFacts)
  (batches : ∀ s, HostBatches (H.Route s × H.Instance s) (H.Bundle s) (σ s))
  (ext : ∀ s, Extensions (H.Route s × H.Instance s) (H.Bundle s) (σ s))
  (hostFree : ∀ s, (batches s).RouteFree) (extFree : ∀ s st, (ext s st).RouteFree)
  (decode : (s : Shape) → PublicStatement s → List StageMoves → H.Transcript s)
  (expose : (s : Shape) → (p : HostPosition) → List StageMoves → H.Draws s p)

/-- **The wire of the run-view host is the full wire.** It is the wire of `Host.scheduled`. -/
theorem scheduledWithRunView_wire (s : Shape) :
    (H.scheduledWithRunView σ facts batches ext hostFree extFree decode expose).wire s =
      fullWire (facts s) s (batches s) (ext s) :=
  rfl

/-- **The verifier of the run-view host is the full verifier**, at the given route. It is the
verifier of `Host.scheduled`. -/
theorem scheduledWithRunView_remaining (s : Shape) (r : H.Route s) (i : H.Instance s) :
    (H.scheduledWithRunView σ facts batches ext hostFree extFree decode expose).remaining
      s r i = fullRemaining (facts s) s (batches s) (ext s) (r, i) :=
  rfl

/-- **The run-view host has the objects and the ledger of `H`.** So an add-on's slots over the
objects of `H` read the same objects in it, and its rows sit in the same ledger. -/
theorem scheduledWithRunView_objects :
    let G := H.scheduledWithRunView σ facts batches ext hostFree extFree decode expose
    G.toHostObjects = H.toHostObjects ∧ G.schedule = H.schedule ∧ G.slotEvents = H.slotEvents :=
  ⟨rfl, rfl, rfl⟩

/-- **The error of each challenge of the run-view host** is read from the ledger of `H`, by
position on the full wire: each priced challenge takes one row. It is the error of
`Host.scheduled`. -/
theorem scheduledWithRunView_error (s : Shape) :
    (H.scheduledWithRunView σ facts batches ext hostFree extFree decode expose).error s =
      ledgerError (H.schedule s) (fullWire (facts s) s (batches s) (ext s)) :=
  spanLedgerError_unitSpan

/-- **The run-view host and the scheduled host differ only in the honest view.** Their
objects, verifiers, ledgers and slot rows agree. Read `G` as the run-view host and `K` as
`Host.scheduled` with the same arguments. -/
theorem scheduledWithRunView_eq_scheduled :
    let G := H.scheduledWithRunView σ facts batches ext hostFree extFree decode expose
    let K := H.scheduled σ facts batches ext hostFree extFree
    G.toHostObjects = K.toHostObjects ∧ G.wire = K.wire ∧ G.remaining = K.remaining ∧
      G.schedule = K.schedule ∧ G.slotEvents = K.slotEvents ∧ G.error = K.error :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The run-view host accepts exactly when the scheduled verifier accepts.** The two hosts
have the same verifier at the default route. So `fullRelation_of_scheduledSourcePremises` and
`scheduledAccepts_iff` apply to the run-view host's acceptance.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem scheduledWithRunView_accepts_iff (s : Shape) (i : H.Instance s)
    (data : (H.Bundle s).Data) (tr : OracleTranscript (fullWire (facts s) s (batches s) (ext s))) :
    Program.HostAccepts
        (H.scheduledWithRunView σ facts batches ext hostFree extFree decode expose) s i
        data tr ↔
      Program.ScheduledAccepts H σ facts batches ext hostFree extFree s i data tr :=
  Iff.rfl

end Fields

section Epoch1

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
  (decode : (s : Shape) → PublicStatement s → List StageMoves → H.Transcript s)
  (expose : (s : Shape) → (p : HostPosition) → List StageMoves → H.Draws s p)
  (admitted : (shapeOf core placement plan).Admitted)
include base

/-- **At masks 0 to 3 the run-view host runs today's verifier.** This is
`Host.scheduled_remaining_ofEpoch1` for the host whose honest view is read from its run. Fix a
route `r`. The host's committed oracles are today's sheets (`hB`). Its threaded value at this
shape is empty (`hσ`). Its batches, read along `i ↦ (r, ofEpoch1 i)`, are today's whole script
(`pull`). Then its verifier at `ofEpoch1 i` is `PublicVerifier.remaining` at `i`.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem scheduledWithRunView_remaining_ofEpoch1 (cursor : Integer.LaneCursor) (π : ℕ → ℕ)
    (ρ : UnreservedVerifier.Route)
    (hB : H.Bundle (shapeOf core placement plan) = SheetBundle core)
    (hσ : σ (shapeOf core placement plan) = Unit)
    (r : H.Route (shapeOf core placement plan))
    (pull : HEq ((batches (shapeOf core placement plan)).comap
      fun i => (r, ofEpoch1Map (tableFreeOracle (fullSet core.configuration)) admitted i))
      (plainHost core cursor π ρ)) :
    HEq (fun i => (H.scheduledWithRunView σ facts batches ext hostFree extFree decode
        expose).remaining (shapeOf core placement plan) r
        (ofEpoch1Map (tableFreeOracle (fullSet core.configuration)) admitted i))
      (PublicVerifier.remaining (s := core) cursor π ρ) :=
  scheduled_remaining_ofEpoch1 base H σ facts batches ext hostFree extFree admitted cursor π ρ hB
    hσ r pull

/-- **The same for the split reader without an M reservation.** This is
`Host.scheduled_remaining_ofEpoch1_unreserved` for the run-view host. The host's stages
`mFront` and `spartanOuter` run the empty-front check and the outer batch.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
theorem scheduledWithRunView_remaining_ofEpoch1_unreserved (cursor : Integer.LaneCursor) (π : ℕ → ℕ)
    (ρ : UnreservedVerifier.Route) (off : core.placement.integer = none)
    (hB : H.Bundle (shapeOf core placement plan) = Bundle core)
    (hσ : σ (shapeOf core placement plan) = Unreserved.OuterResult core)
    (r : H.Route (shapeOf core placement plan))
    (pull : HEq ((batches (shapeOf core placement plan)).comap
      fun i => (r, ofEpoch1Map (tableFreeOracle (fullSet core.configuration)) admitted i))
      (Unreserved.host off ρ)) :
    HEq (fun i => (H.scheduledWithRunView σ facts batches ext hostFree extFree decode
        expose).remaining (shapeOf core placement plan) r
        (ofEpoch1Map (tableFreeOracle (fullSet core.configuration)) admitted i))
      (PublicVerifier.remaining (s := core) cursor π ρ) :=
  scheduled_remaining_ofEpoch1_unreserved base H σ facts batches ext hostFree extFree
    admitted cursor π ρ off hB hσ r pull

end Epoch1

end Host

end BinaryJoltQed.Piop.Composition.Full
