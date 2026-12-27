import BinaryJoltQed.Piop.Composition.Full.Spine.Objects
import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Host
import BinaryJoltQed.Piop.Composition.Full.Interface.ScheduledView

/-!
# The host of the full configuration

This file extends the full host objects (`fullHostObjects`) to a `Host`. The verifier is the
stage table of the top statements, run on the protocol parts `P`.

* The wire and the verifier are `fullWire` and `fullRemaining` at the shape's derived facts, with
  the host batches `P.batches` and the extension stages `P.extensions`.
* The ledger is the full ledger of the shape, `(P.ledger s).schedule`, read at the parts' span
  map `P.wireSpan`.
* The honest view is read from the honest run of the stage table (`Host.scheduledWithRunView`).

So the verifier of the host is the verifier of the top statements (`fullHost_remaining`), and
its errors are theirs (`fullHost_error`).

## The laws that stay hypotheses

`Host` has three laws. One is proved here and two stay hypotheses, named after the law.

* `honestView_exists` holds by construction: the honest run always has an outcome.
* `slotEvents_infix`: the rows reserved for the add-ons' exchanges sit inside the ledger.
* `remaining_public` follows from two hypotheses. `batches_routeFree` says that the host's
  batches ignore the route, and `extensions_routeFree` says the same of every extension stage.

The slot rows `slotEvents` and the readers `decode` and `expose` of the stage moves are
parameters too. No module defines them for a full shape.

## Why a seed host

`Host.scheduledWithRunView` takes a host and replaces its wire, verifier and honest view. No full
host exists before this file. So `seedHost` builds one with the stage table as its verifier and
the trivial honest view. The construction then replaces that view, so it never reaches
`fullHost`. `Host.scheduledWithRunView` gives each challenge one row, so `fullHost` then sets the
parts' span map (`Host.respan`), and the reading of its honest run carries over
(`HonestViewProjects.respan`).

## Main definitions

* `seedHost`: the full host objects with the stage table and a trivial honest view.
* `HostReading.respan`: a reading of a host, read at another span map of its wire.
* `fullHost`: the host of the full configuration, with the honest view of its run.

## Main results

* `fullHost_remaining`, `fullHost_verifier`: the verifier is the one of the top statements.
* `fullHost_error`: the error of each challenge is the one of the top statements.
* `fullHost_honestViewProjects`: every reading of an honest run is an honest view.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

/-- **A reading of a host, read at another span map of its wire.** The span map changes no move,
transcript or exposed value. -/
def HostReading.respan {H : Host} (R : HostReading H) (w : ∀ s, SpanMap (H.wire s)) :
    HostReading (H.respan w) :=
  ⟨R.log, R.cut, R.decode, R.expose⟩

/-- The honest views of a host project from its reading at every span map of its wire. -/
theorem HonestViewProjects.respan {H : Host} {R : HostReading H} (h : HonestViewProjects H R)
    (w : ∀ s, SpanMap (H.wire s)) : HonestViewProjects (H.respan w) (R.respan w) :=
  ⟨⟨h.laws.log_injective, h.laws.cut_le_length, h.laws.start, h.laws.cut_mono, h.laws.chain⟩,
    h.honest⟩

end BinaryJoltQed.Piop.Composition.Full

namespace BinaryJoltQed.Piop.Composition.Full.Spine

open Interactive Interaction
open Spec.Full.Epoch1 (Shape)
open Schedule (fullWire fullRemaining)

variable (P : FullProtocolParts) (Q : HostParts)
  (slotEvents : Shape → ExchangePosition → List Ledger.Full.Event)
  (slotEvents_infix : ∀ s p, slotEvents s p <:+: (P.ledger s).schedule)
  (decode : (s : Shape) → PublicStatement s → List StageMoves → Q.Transcript s)
  (expose : (s : Shape) → (p : HostPosition) → List StageMoves → Q.Draws s p)

/-- **The full host objects with the stage table as verifier.** Its honest view is trivial: every
step is honest. It exists only as the input of `Host.scheduledWithRunView`, which replaces the
view. The view exposes `expose s p []` so that every transcript continues.

* `slotEvents_infix` says that the add-ons' rows sit inside the full ledger.
* `batches_routeFree` and `extensions_routeFree` say that the route changes no public step.

`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
def seedHost (batches_routeFree : ∀ s, (P.batches s).RouteFree)
    (extensions_routeFree : ∀ s st, (P.extensions s st).RouteFree) : Host where
  toHostObjects := fullHostObjects P Q
  wire := P.wire
  wireUniform s := Schedule.fullWireUniform s.derivedFacts s (P.batches s) (P.extensions s)
  remaining s r i := fullRemaining s.derivedFacts s (P.batches s) (P.extensions s) (r, i)
  remaining_public s r i :=
    Schedule.fullRemaining_routeFree s.derivedFacts s (batches_routeFree s)
      (extensions_routeFree s) r (P.defaultRoute s) i
  schedule s := (P.ledger s).schedule
  wireSpan := P.wireSpan
  slotEvents := slotEvents
  slotEvents_infix := slotEvents_infix
  HonestView _ _ _ _ _ _ _ := True
  honestView_exists s _ _ _ p t := ⟨expose s p [], t, trivial⟩

variable (batches_routeFree : ∀ s, (P.batches s).RouteFree)
  (extensions_routeFree : ∀ s st, (P.extensions s st).RouteFree)

/-- **The host of the full configuration.** Its objects are `fullHostObjects P Q`. Its verifier
is the stage table of `P` at the shape's derived facts. Its ledger is the full ledger of the
shape, read at the parts' span map, and its honest view is read from the honest run of the stage
table.

The hypotheses are the laws of `Host` that no module proves yet. `seedHost` says what each
means. `decode` and `expose` read the host's transcript and draws from the moves of the stages.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
def fullHost : Host :=
  (Host.scheduledWithRunView
    (seedHost P Q slotEvents slotEvents_infix expose batches_routeFree extensions_routeFree)
    P.Carried (fun s => s.derivedFacts) P.batches P.extensions batches_routeFree
    extensions_routeFree decode expose).respan P.wireSpan

/-- The objects of the full host are `fullHostObjects P Q`. -/
theorem fullHost_objects :
    (fullHost P Q slotEvents slotEvents_infix decode expose batches_routeFree
      extensions_routeFree).toHostObjects = fullHostObjects P Q :=
  rfl

/-- **The verifier of the full host is the verifier of the top statements**, at every route. -/
theorem fullHost_remaining (s : Shape) (r : P.Route s) (i : PublicStatement s) :
    (fullHost P Q slotEvents slotEvents_infix decode expose batches_routeFree
      extensions_routeFree).remaining s r i = P.remainingAt s r i :=
  rfl

/-- **The full verifier of the top statements runs the full host's verifier** after the witness
message, at the default route. -/
theorem fullHost_verifier (s : Shape) :
    P.verifier s = withMessage (fun i =>
      (fullHost P Q slotEvents slotEvents_infix decode expose batches_routeFree
        extensions_routeFree).remaining s (P.defaultRoute s) i) :=
  rfl

/-- **The error of each challenge of the full host** is read from the full ledger of the shape,
on the wire of the top statements at the parts' span map. `FullProtocolParts.nodeError` reads
the same errors after the witness message. -/
theorem fullHost_error (s : Shape) :
    (fullHost P Q slotEvents slotEvents_infix decode expose batches_routeFree
      extensions_routeFree).error s =
      spanLedgerError (P.ledger s).schedule (P.wire s) (P.wireSpan s) :=
  rfl

/-- **Every reading of an honest run of the full host is an honest view.** The premise says that
the decoder reads the start transcript from no stage moves. -/
theorem fullHost_honestViewProjects (decode_start : ∀ s i, decode s i [] = Q.start s i) :
    HonestViewProjects
      (fullHost P Q slotEvents slotEvents_infix decode expose batches_routeFree
        extensions_routeFree)
      ((scheduledRunReading
        (seedHost P Q slotEvents slotEvents_infix expose batches_routeFree extensions_routeFree)
        P.Carried (fun s => s.derivedFacts) P.batches P.extensions batches_routeFree
        extensions_routeFree decode expose).respan P.wireSpan) :=
  (scheduledWithRunView_honestViewProjects
    (seedHost P Q slotEvents slotEvents_infix expose batches_routeFree extensions_routeFree)
    P.Carried (fun s => s.derivedFacts) P.batches P.extensions batches_routeFree
    extensions_routeFree decode expose decode_start).respan P.wireSpan

end BinaryJoltQed.Piop.Composition.Full.Spine
