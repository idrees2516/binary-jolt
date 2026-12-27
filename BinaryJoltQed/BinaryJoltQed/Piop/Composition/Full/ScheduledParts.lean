import BinaryJoltQed.Piop.Composition.Full.Headline
import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Host
import BinaryJoltQed.Piop.Composition.Full.Interface.ScheduledView

/-!
# The full protocol of the top statements is the scheduled host's protocol

`Headline.lean` states the top statements for the parts `FullProtocolParts`. This file shows
that the parts' verifier is the verifier of the scheduled host (`Host.scheduled`). So the top
statements speak about the host that the add-on interface uses, not a second protocol.

## Matching a host to the parts

A host matches the parts (`HostMatches`) when its committed oracles are `committedBundle`, its
routes and default route are the parts' ones, and its ledger is the parts' ledger. A concrete
host sets `Bundle := committedBundle`. A host in general holds these as fields, so they are
equations, not definitions. The parts' batches therefore reach the host's types by a transport
along those equations (`transportBatches`, `transportExtensions`). For a concrete host the
transport is the identity.

## Why the agreement is an `HEq`

The scheduled host's verifier reads the oracles `H.Bundle s`. The parts' verifier reads
`committedBundle s`. The two types are equal by the matching, not by unfolding. So the two
verifiers agree as an `HEq`, as in `Schedule/Embedding.lean`.

## Main definitions

* `FullProtocolParts.HostMatches`: a host whose oracles, routes and ledger are the parts' ones.
* `FullProtocolParts.scheduledHost`, `scheduledHostWithRunView`: the scheduled host, and its
  variant with the honest view read from the run, at the parts' batches and extensions.

## Main results

* `scheduledHost_wire`: the scheduled host's wire is `P.wire`.
* `scheduledHost_remaining`: its verifier at every route is `P.remainingAt`.
* `scheduledHost_remaining_default`: at the default route it is the verifier inside `P.verifier`.
* `scheduledHost_error`: after the witness message, its errors are `P.nodeError`.
* The same for `scheduledHostWithRunView`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction
open Spec.Full.Epoch1 (Shape)
open Schedule

namespace FullProtocolParts

variable (P : FullProtocolParts)

/-- **A host that matches the parts.** Its committed oracles are the input oracle and the witness
message, `committedBundle`. Its routes and its default route are those of the parts. Its ledger
is the parts' ledger.

Read each field as an equation between two fields. A concrete host meets each by `rfl`. The
default routes live in types that are equal only by `route`, so that field is an `HEq`.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
structure HostMatches (H : Host) : Prop where
  /-- The committed oracles are the input oracle and the witness message. -/
  bundle : H.Bundle = committedBundle
  /-- The prover's hidden choices are the parts' routes. -/
  route : H.Route = P.Route
  /-- The verifier's route is the parts' default route. -/
  defaultRoute : HEq H.defaultRoute P.defaultRoute
  /-- The ledger is the parts' ledger, shape by shape. -/
  schedule : ∀ s, H.schedule s = (P.ledger s).schedule

variable {B : Shape → OracleBundle} {R : Shape → Type}

/-- **The parts' host batches in the types of a host.** The host's oracles are `B` and its routes
are `R`. When both equal the parts' ones, the batches are the parts' batches. -/
def transportBatches (hB : B = committedBundle) (hR : R = P.Route) (s : Shape) :
    HostBatches (R s × PublicStatement s) (B s) (P.Carried s) := by
  subst hB hR
  exact P.batches s

/-- **The parts' extension stages in the types of a host**, as for `transportBatches`. -/
def transportExtensions (hB : B = committedBundle) (hR : R = P.Route) (s : Shape) :
    Extensions (R s × PublicStatement s) (B s) (P.Carried s) := by
  subst hB hR
  exact P.extensions s

/-- **The parts' span map in the types of a host**, as for `transportBatches`. -/
def transportSpan (hB : B = committedBundle) (hR : R = P.Route) (s : Shape) :
    SpanMap (fullWire s.derivedFacts s (P.transportBatches hB hR s)
      (P.transportExtensions hB hR s)) := by
  subst hB hR
  exact P.wireSpan s

/-- **Transport keeps the errors.** After the witness message, the span errors of the rows `L` on
the transported wire at the transported span map are `P.nodeError s`, when `L` is the parts'
ledger. -/
theorem transport_nodeError (hB : B = committedBundle) (hR : R = P.Route) (s : Shape)
    {L : List Ledger.Full.Event} (hL : L = (P.ledger s).schedule) :
    HEq (withMessageError s (spanLedgerError L
        (fullWire s.derivedFacts s (P.transportBatches hB hR s) (P.transportExtensions hB hR s))
        (P.transportSpan hB hR s)))
      (P.nodeError s) := by
  subst hB hR hL
  rfl

/-- **Transport keeps the wire.** The full wire of the transported batches is `P.wire s`. -/
theorem transport_wire (hB : B = committedBundle) (hR : R = P.Route) (s : Shape) :
    fullWire s.derivedFacts s (P.transportBatches hB hR s) (P.transportExtensions hB hR s) =
      P.wire s := by
  subst hB hR
  rfl

/-- **Transport keeps the verifier.** At the route `r` and the statement `i`, the full verifier
of the transported batches is `P.remainingAt` at the same route, read in the parts' type. -/
theorem transport_remaining (hB : B = committedBundle) (hR : R = P.Route) (s : Shape) (r : R s)
    (i : PublicStatement s) :
    HEq (fullRemaining s.derivedFacts s (P.transportBatches hB hR s)
        (P.transportExtensions hB hR s) (r, i))
      (P.remainingAt s (cast (congrFun hR s) r) i) := by
  subst hB hR
  rfl

/-- **Transport keeps the route laws.** If the parts' batches and stages ignore the route, so do
the transported ones. -/
theorem transport_routeFree (hB : B = committedBundle) (hR : R = P.Route)
    (hostFree : ∀ s, (P.batches s).RouteFree)
    (extFree : ∀ s st, (P.extensions s st).RouteFree) :
    (∀ s, (P.transportBatches hB hR s).RouteFree) ∧
      ∀ s st, (P.transportExtensions hB hR s st).RouteFree := by
  subst hB hR
  exact ⟨hostFree, extFree⟩

variable (H : Host) (h : P.HostMatches H)

variable (hostFree : ∀ s, (P.batches s).RouteFree) (extFree : ∀ s st, (P.extensions s st).RouteFree)

/-- **The scheduled host at the parts.** It is `Host.scheduled` for the host `H`, with the
parts' carried values, the shape's derived facts, and the parts' batches and extension stages,
at the parts' span map.

Read the premises as the laws of the parts: `hostFree` and `extFree` say that no stage reads the
route.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
def scheduledHost : Host :=
  (H.scheduled P.Carried (fun s => s.derivedFacts) (P.transportBatches h.bundle h.route)
    (P.transportExtensions h.bundle h.route)
    (P.transport_routeFree h.bundle h.route hostFree extFree).1
    (P.transport_routeFree h.bundle h.route hostFree extFree).2).respan
    (P.transportSpan h.bundle h.route)

/-- **The scheduled host's wire is the parts' wire.** -/
theorem scheduledHost_wire (s : Shape) :
    (P.scheduledHost H h hostFree extFree).wire s = P.wire s :=
  P.transport_wire h.bundle h.route s

/-- **The scheduled host's verifier is the parts' verifier.** At every route `r` and statement
`i`, it is `P.remainingAt` at the same route. The route is read in the parts' type through
`route`. -/
theorem scheduledHost_remaining (s : Shape) (r : H.Route s) (i : PublicStatement s) :
    HEq ((P.scheduledHost H h hostFree extFree).remaining s r i)
      (P.remainingAt s (cast (congrFun h.route s) r) i) :=
  P.transport_remaining h.bundle h.route s r i

/-- **Transport at a route equal to the default route.** If `d` is the parts' default route, read
in the host's type, the transported verifier at `d` is `P.remainingAt` at the default route. -/
theorem transport_remaining_default (hB : B = committedBundle) (hR : R = P.Route)
    {d : ∀ s, R s} (hD : HEq d P.defaultRoute) (s : Shape) :
    HEq (fun i => fullRemaining s.derivedFacts s (P.transportBatches hB hR s)
        (P.transportExtensions hB hR s) (d s, i))
      (P.remainingAt s (P.defaultRoute s)) := by
  subst hB hR
  obtain rfl := eq_of_heq hD
  rfl

/-- **At the default route the scheduled host runs the verifier of `P.verifier`.** The full
verifier `P.verifier s` sends the witness message, then runs `P.remainingAt` at the parts'
default route. The scheduled host runs that same script at its own default route. -/
theorem scheduledHost_remaining_default (s : Shape) :
    HEq (fun i => (P.scheduledHost H h hostFree extFree).remaining s
        ((P.scheduledHost H h hostFree extFree).defaultRoute s) i)
      (P.remainingAt s (P.defaultRoute s)) :=
  P.transport_remaining_default h.bundle h.route h.defaultRoute s

/-- **After the witness message, the scheduled host's errors are the parts' errors.** The witness
message draws nothing. Each later challenge takes the scheduled host's error, which is read from
the parts' ledger at the parts' span map. That is `P.nodeError`. -/
theorem scheduledHost_error (s : Shape) :
    HEq (withMessageError s ((P.scheduledHost H h hostFree extFree).error s))
      (P.nodeError s) :=
  P.transport_nodeError h.bundle h.route s (h.schedule s)

/-! ### The variant with the honest view read from the run -/

variable (decode : (s : Shape) → PublicStatement s → List StageMoves → H.Transcript s)
  (expose : (s : Shape) → (p : HostPosition) → List StageMoves → H.Draws s p)

/-- **The scheduled host at the parts, with the honest view read from its run.** It is
`Host.scheduledWithRunView` at the same arguments as `scheduledHost`. Only its honest view
differs, so its wire, verifier and errors are those of `scheduledHost`.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
def scheduledHostWithRunView : Host :=
  (H.scheduledWithRunView P.Carried (fun s => s.derivedFacts)
    (P.transportBatches h.bundle h.route) (P.transportExtensions h.bundle h.route)
    (P.transport_routeFree h.bundle h.route hostFree extFree).1
    (P.transport_routeFree h.bundle h.route hostFree extFree).2 decode expose).respan
    (P.transportSpan h.bundle h.route)

/-- **The run-view variant has the wire, verifier, default route and errors of
`scheduledHost`.** So `scheduledHost_wire`, `scheduledHost_remaining` and `scheduledHost_error`
hold for it too. -/
theorem scheduledHostWithRunView_eq (s : Shape) :
    let G := P.scheduledHostWithRunView H h hostFree extFree decode expose
    let F := P.scheduledHost H h hostFree extFree
    G.wire s = F.wire s ∧ G.remaining s = F.remaining s ∧ G.defaultRoute s = F.defaultRoute s ∧
      G.error s = F.error s :=
  ⟨rfl, rfl, rfl, rfl⟩

end FullProtocolParts

end BinaryJoltQed.Piop.Composition.Full
