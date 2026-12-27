import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.SpanCertificate

/-!
# Lifting the stage certificates to the whole scheduled verifier

The verifier body runs the stages of the table in order. At an add-on stage it runs each
exchange of the stage under its own guard. This file cuts the body into pieces: one per host
stage, and one per guarded exchange. If every piece is certified at its own rows, then the
scheduled verifier is sound at the concatenation of those rows (`fullRemaining_checked`). When
the host's ledger is that concatenation, its error is the host's error (`Host.scheduled_checked`).

## The pieces

A piece is either a stage that the host or the image and advice packages supply, or the call of
one add-on's exchange at one stage. The pieces list the body's stages in table order, and the
exchanges of an add-on stage in Rust's order (`Stage.exchanges`). The body is the chain of the
pieces' steps (`addonBody_eq_chain`).

## What the user supplies

* A condition `inv n` on the value passed on, between the `n`-th piece and the next.
* For a host piece, its certificate at the rows chosen for it (`hostRows`).
* For an exchange that runs, its certificate at the slot's rows (`events`). Use
  `SlotContents.checkedAt_callAt` to get it from `SlotContents.SlotChecked`.
* For an exchange that does not run, that its end condition implies its start condition.
* For the closing script, its certificate from the last condition.

## At a span map of the wire

When a challenge takes a run of several rows, every piece before it must be certified against a
rest priced at a span map (`Step.SpanCheckedAt`), with the span maps of its segments
(`segs`). The span forms (`fullRemaining_spanChecked`, `Host.scheduled_spanChecked`) then give
soundness at the span error of a span map `w` of the full wire, when `w` is the pieces' span
maps in order, then the closing script's. The unit-span forms keep their own proof: a unit-span
certificate says nothing about a rest whose challenges take several rows, so they are no
special case of the span forms.

## Main definitions

* `BodyPiece`, `bodyPieces`: the pieces of the body, in order.
* `BodyPiece.step`, `BodyPiece.rows`: the step of a piece, and its rows.
* `bodyRows`: the rows of the whole body, piece after piece.

## Main results

* `addonBody_eq_chain`: the body is the chain of its pieces.
* `BodyPiece.checkedAt_call`: the certificate of an exchange piece, from its two cases.
* `addonBody_checkedAt`, `addonBody_spanCheckedAt`: the body is certified at `bodyRows`.
* `fullRemaining_checked`: the full verifier is sound at the body's rows and the closing rows.
* `fullRemaining_spanChecked`: the same at a span map of the full wire.
* `Host.scheduled_checked`: the scheduled host's verifier is sound at the host's error.
* `Host.scheduled_spanChecked`: the same for the host with a span map of its wire.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Schedule

open Interactive Interaction PFunctor
open Router.Slots (Checked)
open Spec.Full.Epoch1 (Shape)

/-- **One piece of the verifier body.** Either a whole stage that is not an add-on stage, or the
call of the exchange of the add-on `a` at the position `p`, at the add-on stage `st`.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
inductive BodyPiece where
  /-- A stage that the host, or the image or advice package, supplies. -/
  | stage (st : Stage)
  /-- The exchange of the add-on `a` at the position `p`, placed at the add-on stage `st`. -/
  | call (a : Addon) (p : ExchangePosition) (st : Stage)

/-- The pieces of one stage: the stage itself, or the exchanges of an add-on stage in order. -/
def Stage.pieces (st : Stage) : List BodyPiece :=
  if st.addonOwned then st.exchanges.map fun ap => .call ap.1 ap.2 st else [.stage st]

/-- **The pieces of the body, in order.** The stages of `Stage.body` in table order, each cut
into its pieces. -/
def bodyPieces : List BodyPiece :=
  Stage.body.flatMap Stage.pieces

variable {R J : Type} {B : OracleBundle} {σ : Type}
  (calls : Addon → ExchangePosition → AddonCall R J B σ)

namespace BodyPiece

/-- **The step of a piece.** A stage piece is the stage under its own guard. An exchange piece
is the call under the guard of the exchange (`Addon.callsAt`). -/
def step (facts : DerivedFacts) (s : Shape) (host : HostBatches (R × J) B σ)
    (other : Extensions (R × J) B σ) : BodyPiece → Step (R × J) B σ
  | .stage st => guardedStep facts s host other st
  | .call a p st => Step.when (a.callsAt facts s p st) (calls a p).step

/-- **The rows of a piece.** A stage piece takes the rows chosen for it. An exchange piece takes
the slot's rows when the exchange runs there, and none otherwise. -/
def rows (hostRows : Stage → List Ledger.Full.Event)
    (events : Addon → ExchangePosition → List Ledger.Full.Event) (facts : DerivedFacts)
    (s : Shape) : BodyPiece → List Ledger.Full.Event
  | .stage st => hostRows st
  | .call a p st => bif a.callsAt facts s p st then events a p else []

end BodyPiece

/-- **The rows of the whole body**: the rows of each piece, in order. -/
def bodyRows (hostRows : Stage → List Ledger.Full.Event)
    (events : Addon → ExchangePosition → List Ledger.Full.Event) (facts : DerivedFacts)
    (s : Shape) : List Ledger.Full.Event :=
  bodyPieces.flatMap (BodyPiece.rows hostRows events facts s)

/-- A stage followed by the empty stage is that stage. -/
theorem Step.andThen_pass {I : Type} (t : Step I B σ) : t.andThen Step.pass = t := by
  cases t
  rfl

/-- **One stage of the body is the chain of its pieces.** -/
theorem addonStage_eq_chain (facts : DerivedFacts) (s : Shape)
    (host : HostBatches (R × J) B σ) (other : Extensions (R × J) B σ) (st : Stage) :
    addonStage calls facts s host other st =
      Step.chain (st.pieces.map (BodyPiece.step calls facts s host other)) := by
  unfold addonStage Stage.pieces
  by_cases own : st.addonOwned = true
  · rw [ite_eq_left own, ite_eq_left own, slotExtensions, ite_eq_left own, List.map_map]
    rfl
  · rw [ite_eq_right own, ite_eq_right own, List.map_singleton, Step.chain, List.foldr_cons,
      List.foldr_nil, Step.andThen_pass]
    rfl

/-- **Stages in sequence are the chain of their pieces.** Each stage is the chain of its own
pieces, and chains of chains are one chain (`Step.chain_append`). -/
theorem chain_addonStage_eq_chain (facts : DerivedFacts) (s : Shape)
    (host : HostBatches (R × J) B σ) (other : Extensions (R × J) B σ) :
    ∀ sts : List Stage, Step.chain (sts.map (addonStage calls facts s host other)) =
      Step.chain ((sts.flatMap Stage.pieces).map (BodyPiece.step calls facts s host other))
  | [] => rfl
  | st :: sts => by
    rw [List.map_cons, Step.chain, List.foldr_cons, ← Step.chain,
      chain_addonStage_eq_chain facts s host other sts, List.flatMap_cons, List.map_append,
      Step.chain_append, addonStage_eq_chain]

/-- **The body is the chain of its pieces.** -/
theorem addonBody_eq_chain (facts : DerivedFacts) (s : Shape) (host : HostBatches (R × J) B σ)
    (other : Extensions (R × J) B σ) :
    addonBody calls facts s host other =
      Step.chain (bodyPieces.map (BodyPiece.step calls facts s host other)) :=
  chain_addonStage_eq_chain calls facts s host other Stage.body

/-- **The certificate of an exchange piece, from its two cases.** When the exchange runs at the
stage, the call is certified at the slot's rows. When it does not, the piece is empty, so its
end condition must imply its start condition. -/
theorem BodyPiece.checkedAt_call (facts : DerivedFacts) (s : Shape)
    (host : HostBatches (R × J) B σ) (other : Extensions (R × J) B σ)
    (hostRows : Stage → List Ledger.Full.Event)
    (events : Addon → ExchangePosition → List Ledger.Full.Event) (a : Addon)
    (p : ExchangePosition) (st : Stage) (i : R × J) (d : B.Data) {P Q : σ → Prop}
    (on : a.callsAt facts s p st = true → (calls a p).step.CheckedAt (events a p) i d P Q)
    (off : a.callsAt facts s p st = false → ∀ x, Q x → P x) :
    ((BodyPiece.call a p st).step calls facts s host other).CheckedAt
      ((BodyPiece.call a p st).rows hostRows events facts s) i d P Q :=
  Step.CheckedAt.when on off

/-- **The body is certified at the rows of its pieces.** Let `inv n` be the condition between
the `n`-th piece and the next. If every piece is certified at its rows between its two
conditions, the body is certified at `bodyRows`, from `inv 0` to the last condition. -/
theorem addonBody_checkedAt (facts : DerivedFacts) (s : Shape) (host : HostBatches (R × J) B σ)
    (other : Extensions (R × J) B σ) (hostRows : Stage → List Ledger.Full.Event)
    (events : Addon → ExchangePosition → List Ledger.Full.Event) (i : R × J) (d : B.Data)
    (inv : ℕ → σ → Prop)
    (cert : ∀ n (h : n < bodyPieces.length),
      (bodyPieces[n].step calls facts s host other).CheckedAt
        (bodyPieces[n].rows hostRows events facts s) i d (inv n) (inv (n + 1))) :
    (addonBody calls facts s host other).CheckedAt (bodyRows hostRows events facts s) i d
      (inv 0) (inv bodyPieces.length) := by
  rw [addonBody_eq_chain]
  exact Step.CheckedAt.chain _ _ bodyPieces inv cert

/-- **The full verifier is sound at the body's rows and the closing rows.** The extensions are
the add-ons' calls at the add-on stages and `other` elsewhere (`slotExtensions`).

Premises:
* `cert`: every piece of the body is certified at its rows, between `inv n` and `inv (n + 1)`.
* `close`: the closing script is sound at `closeRows` from the last condition, with the final
  check `fin`.

Conclusion: at the instance `i` and the data `d`, the full verifier is sound from `inv 0` at the
host's start value, at the errors of `bodyRows ++ closeRows` on the full wire.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem fullRemaining_checked (facts : DerivedFacts) (s : Shape)
    (host : HostBatches (R × J) B σ) (other : Extensions (R × J) B σ)
    (hostRows : Stage → List Ledger.Full.Event)
    (events : Addon → ExchangePosition → List Ledger.Full.Event)
    (closeRows : List Ledger.Full.Event) (i : R × J) (d : B.Data) (inv : ℕ → σ → Prop)
    (fin : Unit → OracleBundle.empty.Data → Prop)
    (cert : ∀ n (h : n < bodyPieces.length),
      (bodyPieces[n].step calls facts s host other).CheckedAt
        (bodyPieces[n].rows hostRows events facts s) i d (inv n) (inv (n + 1)))
    (close : ∀ y, haveI := host.closeUniform
      Checked (host.close i y) d (inv bodyPieces.length y) fin
        (ledgerError closeRows host.closeWire)) :
    Checked (fullRemaining facts s host (slotExtensions calls facts s other) i) d
      (inv 0 (host.start i)) fin
      (ledgerError (bodyRows hostRows events facts s ++ closeRows)
        (fullWire facts s host (slotExtensions calls facts s other))) := by
  have body := addonBody_checkedAt calls facts s host other hostRows events i d inv cert
  rw [addonBody_eq_fullStep] at body
  exact body host.closeWire host.closeUniform closeRows (host.close i) fin (host.start i) close

/-- **The body is certified at the rows of its pieces and the span maps of their segments.**
This is `addonBody_checkedAt` at span maps: the piece `x` has the segments `segs x`, and every
piece is certified against a rest priced at any span map. -/
theorem addonBody_spanCheckedAt (facts : DerivedFacts) (s : Shape)
    (host : HostBatches (R × J) B σ) (other : Extensions (R × J) B σ)
    (hostRows : Stage → List Ledger.Full.Event)
    (events : Addon → ExchangePosition → List Ledger.Full.Event)
    (segs : BodyPiece → List (Σ p : OracleProtocolSpec, SpanMap p)) (i : R × J) (d : B.Data)
    (inv : ℕ → σ → Prop)
    (cert : ∀ n (h : n < bodyPieces.length),
      (bodyPieces[n].step calls facts s host other).SpanCheckedAt
        (bodyPieces[n].rows hostRows events facts s) (segs bodyPieces[n]) i d (inv n)
        (inv (n + 1))) :
    (addonBody calls facts s host other).SpanCheckedAt (bodyRows hostRows events facts s)
      (bodyPieces.flatMap segs) i d (inv 0) (inv bodyPieces.length) := by
  rw [addonBody_eq_chain]
  exact Step.SpanCheckedAt.chain _ _ segs bodyPieces inv cert

/-- **The full verifier is sound at a span map of the full wire.** This is
`fullRemaining_checked` when a challenge may take a run of several rows, as the member
coefficients of the cycle reduction do.

Premises:
* `cert`: every piece of the body is certified at its rows and the span maps of its segments
  `segs`, between `inv n` and `inv (n + 1)`, against a rest at any span map.
* `close`: the closing script is sound at `closeRows` at the span map `closeSpan`, from the last
  condition, with the final check `fin`.
* `span_eq`: the span map `w` of the full wire is the pieces' span maps in order, then
  `closeSpan`. This fixes where each challenge's run of rows starts.

Conclusion: at the instance `i` and the data `d`, the full verifier is sound from `inv 0` at the
host's start value, at the span errors of `bodyRows ++ closeRows` at `w`. If every segment's span
map is valid, so is `w` (`validSpan_append`).
`crates/binary-jolt-verifier/src/verifier.rs::verify_body`,
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs:301`, `:306-317` (a joint draw) -/
theorem fullRemaining_spanChecked (facts : DerivedFacts) (s : Shape)
    (host : HostBatches (R × J) B σ) (other : Extensions (R × J) B σ)
    (hostRows : Stage → List Ledger.Full.Event)
    (events : Addon → ExchangePosition → List Ledger.Full.Event)
    (segs : BodyPiece → List (Σ p : OracleProtocolSpec, SpanMap p))
    (closeRows : List Ledger.Full.Event) (closeSpan : SpanMap host.closeWire) (i : R × J)
    (d : B.Data) (inv : ℕ → σ → Prop) (fin : Unit → OracleBundle.empty.Data → Prop)
    (cert : ∀ n (h : n < bodyPieces.length),
      (bodyPieces[n].step calls facts s host other).SpanCheckedAt
        (bodyPieces[n].rows hostRows events facts s) (segs bodyPieces[n]) i d (inv n)
        (inv (n + 1)))
    (close : ∀ y, haveI := host.closeUniform
      Checked (host.close i y) d (inv bodyPieces.length y) fin
        (spanLedgerError closeRows host.closeWire closeSpan))
    {w : SpanMap (fullWire facts s host (slotExtensions calls facts s other))}
    (span_eq : HEq w (appendAllSpan (bodyPieces.flatMap segs) closeSpan)) :
    Checked (fullRemaining facts s host (slotExtensions calls facts s other) i) d
      (inv 0 (host.start i)) fin
      (spanLedgerError (bodyRows hostRows events facts s ++ closeRows)
        (fullWire facts s host (slotExtensions calls facts s other)) w) := by
  have body := addonBody_spanCheckedAt calls facts s host other hostRows events segs i d inv cert
  rw [addonBody_eq_fullStep] at body
  exact body.sound host.closeWire host.closeUniform closeRows closeSpan (host.close i) fin
    (host.start i) close w span_eq

end Schedule

open Interactive Interaction Schedule
open Router.Slots (Checked)
open Spec.Full.Epoch1 (Shape)

namespace Host

/-- **The scheduled host's verifier is sound at the host's error.** The host `H` is scheduled
with the add-ons' calls at the add-on stages (`slotExtensions`). Suppose its ledger at the shape
`s` is the body's rows followed by the closing rows. Suppose every piece of the body and the
closing script are certified as in `fullRemaining_checked`. Then the verifier of the scheduled
host, at the route `r` and the instance `i`, is sound at its error `Host.error`.

This is the form `ExtensionProof.sound_of_checked` asks for, with `fin` the trivial check.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem scheduled_checked (H : Host) (σ : Shape → Type) (facts : Shape → DerivedFacts)
    (batches : ∀ s, HostBatches (H.Route s × H.Instance s) (H.Bundle s) (σ s))
    (other : ∀ s, Extensions (H.Route s × H.Instance s) (H.Bundle s) (σ s))
    (calls : ∀ s, Addon → ExchangePosition →
      AddonCall (H.Route s) (H.Instance s) (H.Bundle s) (σ s))
    (hostFree : ∀ s, (batches s).RouteFree)
    (extFree : ∀ s st, (slotExtensions (calls s) (facts s) s (other s) st).RouteFree)
    (s : Shape) (r : H.Route s) (i : H.Instance s) (d : (H.Bundle s).Data)
    (hostRows : Stage → List Ledger.Full.Event)
    (events : Addon → ExchangePosition → List Ledger.Full.Event)
    (closeRows : List Ledger.Full.Event) (inv : ℕ → σ s → Prop)
    (fin : Unit → OracleBundle.empty.Data → Prop)
    (ledger : H.schedule s = bodyRows hostRows events (facts s) s ++ closeRows)
    (cert : ∀ n (h : n < bodyPieces.length),
      (bodyPieces[n].step (calls s) (facts s) s (batches s) (other s)).CheckedAt
        (bodyPieces[n].rows hostRows events (facts s) s) (r, i) d (inv n) (inv (n + 1)))
    (close : ∀ y, haveI := (batches s).closeUniform
      Checked ((batches s).close (r, i) y) d (inv bodyPieces.length y) fin
        (ledgerError closeRows (batches s).closeWire)) :
    Checked ((H.scheduled σ facts batches (fun s => slotExtensions (calls s) (facts s) s (other s))
        hostFree extFree).remaining s r i) d
      (inv 0 ((batches s).start (r, i))) fin
      ((H.scheduled σ facts batches (fun s => slotExtensions (calls s) (facts s) s (other s))
        hostFree extFree).error s) := by
  rw [scheduled_error, ledger]
  exact fullRemaining_checked (calls s) (facts s) s (batches s) (other s) hostRows events
    closeRows (r, i) d inv fin cert close

/-- **The scheduled host with a span map of its wire is sound at its error.** This is
`Host.scheduled_checked` at the span map `w` of the full wire (`Host.respan`): each challenge
takes the errors of the run of rows that `w` gives it. The premises are those of
`fullRemaining_spanChecked`, and the host's ledger at `s` is the body's rows, then the closing
rows (`ledger`).
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem scheduled_spanChecked (H : Host) (σ : Shape → Type) (facts : Shape → DerivedFacts)
    (batches : ∀ s, HostBatches (H.Route s × H.Instance s) (H.Bundle s) (σ s))
    (other : ∀ s, Extensions (H.Route s × H.Instance s) (H.Bundle s) (σ s))
    (calls : ∀ s, Addon → ExchangePosition →
      AddonCall (H.Route s) (H.Instance s) (H.Bundle s) (σ s))
    (hostFree : ∀ s, (batches s).RouteFree)
    (extFree : ∀ s st, (slotExtensions (calls s) (facts s) s (other s) st).RouteFree)
    (w : ∀ s, SpanMap ((H.scheduled σ facts batches
      (fun s => slotExtensions (calls s) (facts s) s (other s)) hostFree extFree).wire s))
    (s : Shape) (r : H.Route s) (i : H.Instance s) (d : (H.Bundle s).Data)
    (hostRows : Stage → List Ledger.Full.Event)
    (events : Addon → ExchangePosition → List Ledger.Full.Event)
    (segs : BodyPiece → List (Σ p : OracleProtocolSpec, SpanMap p))
    (closeRows : List Ledger.Full.Event) (closeSpan : SpanMap (batches s).closeWire)
    (inv : ℕ → σ s → Prop) (fin : Unit → OracleBundle.empty.Data → Prop)
    (ledger : H.schedule s = bodyRows hostRows events (facts s) s ++ closeRows)
    (cert : ∀ n (h : n < bodyPieces.length),
      (bodyPieces[n].step (calls s) (facts s) s (batches s) (other s)).SpanCheckedAt
        (bodyPieces[n].rows hostRows events (facts s) s) (segs bodyPieces[n]) (r, i) d (inv n)
        (inv (n + 1)))
    (close : ∀ y, haveI := (batches s).closeUniform
      Checked ((batches s).close (r, i) y) d (inv bodyPieces.length y) fin
        (spanLedgerError closeRows (batches s).closeWire closeSpan))
    (span_eq : HEq (w s) (appendAllSpan (bodyPieces.flatMap segs) closeSpan)) :
    Checked ((H.scheduled σ facts batches (fun s => slotExtensions (calls s) (facts s) s (other s))
        hostFree extFree).remaining s r i) d
      (inv 0 ((batches s).start (r, i))) fin
      (((H.scheduled σ facts batches (fun s => slotExtensions (calls s) (facts s) s (other s))
        hostFree extFree).respan w).error s) := by
  show Checked _ d _ fin (spanLedgerError (H.schedule s) _ (w s))
  rw [ledger]
  exact fullRemaining_spanChecked (calls s) (facts s) s (batches s) (other s) hostRows events
    segs closeRows closeSpan (r, i) d inv fin cert close span_eq

end Host

end BinaryJoltQed.Piop.Composition.Full
