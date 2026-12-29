import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Handoff
import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Host

/-!
# The schedule with the front first, as the verifier of a host

`Host.scheduled` makes the full schedule the verifier of a host when every stage reads the
host's oracles. The BitZ front commits the auxiliary payload
(`crates/binary-jolt-verifier/src/bitz/front.rs:463`), so the stages after it read the host's
oracles joined with that payload. This file makes the schedule with a handoff at its head the
verifier of a host: the handoff reads the host's oracles `H.Bundle s`, and the body and the
closing script read the oracles `P s` that the handoff hands on.

The post-front oracles `P` are a parameter, not a field of the host: the host's objects, ledger
and slot rows stay those of `H`.

## Main definitions

* `Host.scheduledWithFront`: the host whose verifier is the handoff, then the full schedule.

## Main results

* `Host.scheduledWithFront_wire`, `Host.scheduledWithFront_remaining`: the wire and the verifier
  are the schedule's with the handoff.
* `Host.scheduledWithFront_error`: the error of each challenge is read from the ledger of `H`.
* `Host.scheduledWithFront_pass`: with the empty handoff it is `Host.scheduled`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor
open Spec.Full.Epoch1 (Shape)

open Schedule

namespace Host

/-- **The host whose verifier is a handoff, then the full schedule.** The objects, the ledger,
the slot rows and the honest view are those of `H`. At each shape `s` the handoff `front s`
reads the oracles `H.Bundle s` and hands on the oracles `P s`. The host batches `batches s` and
the extensions `ext s` read `P s`.

* `hostFree`, `extFree` and `frontFree` say that the batches, every extension stage and the
  handoff ignore the route, so the route changes no public step (`fullRemainingWith_routeFree`).
* `wireSpan s` gives each priced challenge one ledger row.

`crates/binary-jolt-verifier/src/verifier.rs::verify_body`,
`crates/binary-jolt-verifier/src/bitz/front.rs:463` (the auxiliary commitment) -/
def scheduledWithFront (H : Host) (P : Shape → OracleBundle) (σ : Shape → Type)
    (facts : Shape → DerivedFacts)
    (front : ∀ s, Handoff (H.Route s × H.Instance s) (H.Bundle s) (P s) (σ s))
    (batches : ∀ s, HostBatches (H.Route s × H.Instance s) (P s) (σ s))
    (ext : ∀ s, Extensions (H.Route s × H.Instance s) (P s) (σ s))
    (frontFree : ∀ s, (front s).RouteFree) (hostFree : ∀ s, (batches s).RouteFree)
    (extFree : ∀ s st, (ext s st).RouteFree) : Host where
  toHostObjects := H.toHostObjects
  wire s := fullWireWith (facts s) s (front s) (batches s) (ext s)
  wireUniform s := fullWireWithUniform (facts s) s (front s) (batches s) (ext s)
  remaining s r i := fullRemainingWith (facts s) s (front s) (batches s) (ext s) (r, i)
  remaining_public s r i :=
    fullRemainingWith_routeFree (facts s) s (frontFree s) (hostFree s) (extFree s) r
      (H.defaultRoute s) i
  schedule := H.schedule
  wireSpan s := unitSpan oracleRoles (fullWireWith (facts s) s (front s) (batches s) (ext s))
  slotEvents := H.slotEvents
  slotEvents_infix := H.slotEvents_infix
  HonestView := H.HonestView
  honestView_exists := H.honestView_exists

variable (H : Host) (P : Shape → OracleBundle) (σ : Shape → Type) (facts : Shape → DerivedFacts)
  (front : ∀ s, Handoff (H.Route s × H.Instance s) (H.Bundle s) (P s) (σ s))
  (batches : ∀ s, HostBatches (H.Route s × H.Instance s) (P s) (σ s))
  (ext : ∀ s, Extensions (H.Route s × H.Instance s) (P s) (σ s))
  (frontFree : ∀ s, (front s).RouteFree) (hostFree : ∀ s, (batches s).RouteFree)
  (extFree : ∀ s st, (ext s st).RouteFree)

/-- The wire of the host is the full wire with the handoff first. -/
theorem scheduledWithFront_wire (s : Shape) :
    (H.scheduledWithFront P σ facts front batches ext frontFree hostFree extFree).wire s =
      fullWireWith (facts s) s (front s) (batches s) (ext s) :=
  rfl

/-- The verifier of the host is the full verifier with the handoff first, at the given route. -/
theorem scheduledWithFront_remaining (s : Shape) (r : H.Route s) (i : H.Instance s) :
    (H.scheduledWithFront P σ facts front batches ext frontFree hostFree extFree).remaining s r i =
      fullRemainingWith (facts s) s (front s) (batches s) (ext s) (r, i) :=
  rfl

/-- **The error of each challenge of the host** is read from the ledger of `H`, by position on
the full wire with the handoff: each priced challenge takes one row. -/
theorem scheduledWithFront_error (s : Shape) :
    (H.scheduledWithFront P σ facts front batches ext frontFree hostFree extFree).error s =
      ledgerError (H.schedule s) (fullWireWith (facts s) s (front s) (batches s) (ext s)) :=
  spanLedgerError_unitSpan

/-- **With the empty handoff, the host is `Host.scheduled`.** Every stage then reads the host's
oracles. -/
theorem scheduledWithFront_pass
    (batches : ∀ s, HostBatches (H.Route s × H.Instance s) (H.Bundle s) (σ s))
    (ext : ∀ s, Extensions (H.Route s × H.Instance s) (H.Bundle s) (σ s))
    (hostFree : ∀ s, (batches s).RouteFree) (extFree : ∀ s st, (ext s st).RouteFree) :
    H.scheduledWithFront H.Bundle σ facts (fun _ => Handoff.pass) batches ext
        (fun _ => Handoff.routeFree_pass) hostFree extFree =
      H.scheduled σ facts batches ext hostFree extFree :=
  rfl

end Host

end BinaryJoltQed.Piop.Composition.Full
