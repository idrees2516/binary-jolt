import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Handoff
import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.HostFront
import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.Lifting

/-!
# Certificates of the handoff at the head of the schedule

A handoff ends with other committed oracles than it starts with: the BitZ front commits the
auxiliary payload (`crates/binary-jolt-verifier/src/bitz/front.rs:455`). So its certificate
cannot fix the data, as `Step.CheckedAt` does. It asks for a rest that is sound at every data of
the new oracles, from an end condition that may read that data (`Handoff.CheckedAt`). A false
claim about the payload is then a false end condition, which the rest must catch.

The full verifier with a handoff first is then sound when the handoff is certified and the body
and the closing script are certified, as in `fullRemaining_checked`, at every data of the new
oracles (`fullRemainingWith_checked`). The same holds at span maps
(`fullRemainingWith_spanChecked`).

## Main definitions

* `Handoff.CheckedAt`: a handoff's certificate at its ledger rows.
* `Handoff.SpanCheckedAt`: the same at the span maps of its segments.

## Main results

* `Handoff.checkedAt_ofScript`: a script certificate at exactly priced rows certifies the
  handoff.
* `Handoff.CheckedAt.pass`, `Handoff.CheckedAt.andThen`, `Handoff.CheckedAt.select`: the forms
  of a handoff keep certificates.
* `fullRemainingWith_checked`, `fullRemainingWith_spanChecked`: the full verifier with a handoff
  first is sound at the handoff's rows, then the body's and the closing rows.
* `Host.scheduledWithFront_checked`: the scheduled host with a handoff is sound at its error.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor
open Router.Slots (Checked)
open Spec.Full.Epoch1 (Shape)

namespace Schedule

variable {I : Type} {B B' : OracleBundle} {σ Y : Type}

/-- **A handoff's certificate at its ledger rows.** Read it as: the handoff is sound from `pre`
to `post` at the rows `rows`, at the instance `i` and the committed data `d` of `B`. The end
condition `post y d'` reads the value passed on and the data `d'` of the new oracles `B'`.

Precisely: take any rest `k` over `B'` on any wire `q`, priced by any rows `rest`, sound from
each value `y` at each data `d'` with start condition `post y d'`. Then the handoff followed by
the rest is sound from `x` at `d`, with start condition `pre x`, at the errors of
`rows ++ rest`. The rest is needed at every data, since the prover chooses the new oracles.
`crates/binary-jolt-verifier/src/bitz/front.rs:455` (the auxiliary commitment) -/
def Handoff.CheckedAt (h : Handoff I B B' σ) (rows : List Ledger.Full.Event) (i : I)
    (d : B.Data) (pre : σ → Prop) (post : σ → B'.Data → Prop) : Prop :=
  ∀ (q : OracleProtocolSpec) (hq : Choreo.HasUniformChallenges q)
    (rest : List Ledger.Full.Event) (k : σ → Rest B' q)
    (fin : Unit → OracleBundle.empty.Data → Prop) (x : σ),
    (∀ y d', Checked (k y) d' (post y d') fin (ledgerError rest q)) →
    haveI := h.uniform q hq
    Checked (h.run i x q k) d (pre x) fin (ledgerError (rows ++ rest) (h.wire q))

namespace Handoff

variable {i : I} {d : B.Data}

/-- **A script from `B` to `B'` gives a certified handoff.** Take a script whose rows `rows`
price it exactly. Suppose that at each incoming value `x` the script is sound from `pre x` to
`mid x` at the errors of `rows`. Then `Handoff.ofScript` is certified at `rows` from `pre` to
`post`.

Why each premise is there:
* `exact`: the rest's challenges start right after the script's rows (`ledgerError_append`).
* `mid_of_post`: the rest's start condition on the merged value and the new data implies the
  script's end condition. So a false `mid` gives a false `post`, which the rest catches.
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic_stream` -/
theorem checkedAt_ofScript (p : OracleProtocolSpec) [Choreo.HasUniformChallenges p]
    (script : I → σ → Choreo .oracle (.base B) B' Unit Unit Y p) (merge : σ → Y → σ)
    (rows : List Ledger.Full.Event) (i : I) (d : B.Data) {pre : σ → Prop}
    {post : σ → B'.Data → Prop} {mid : σ → Y → B'.Data → Prop}
    (exact : ExactlyPricedBy rows p)
    (cert : ∀ x, Checked (script i x) d (pre x) (mid x) (ledgerError rows p))
    (mid_of_post : ∀ x y d', post (merge x y) d' → mid x y d') :
    (Handoff.ofScript p script merge).CheckedAt rows i d pre post := by
  intro q hq rest k fin x hk
  have h := Checked.bind (cert x) (k := fun y => k (merge x y))
    fun y d' => (hk (merge x y) d').weaken (mid_of_post x y d') fun _ _ h => h
  rw [ledgerError_append (fun _ => q) exact] at h
  exact h

/-- **The empty handoff is certified at no rows.** It keeps the data, so the end condition at
that data must imply the start condition. -/
theorem CheckedAt.pass {pre : σ → Prop} {post : σ → B.Data → Prop}
    (imp : ∀ x, post x d → pre x) : (Handoff.pass : Handoff I B B σ).CheckedAt [] i d pre post :=
  fun _ _ _ _ _ x hk => (hk x d).weaken (imp x) fun _ _ h => h

/-- **A certified handoff, then a step certified at every new data, is certified.** The rows
are concatenated. The step's conditions read the data of `B'`, which it keeps. -/
theorem CheckedAt.andThen {h : Handoff I B B' σ} {t : Step I B' σ}
    {ra rb : List Ledger.Full.Event} {pre : σ → Prop} {mid post : σ → B'.Data → Prop}
    (hh : h.CheckedAt ra i d pre mid)
    (ht : ∀ d', t.CheckedAt rb i d' (fun y => mid y d') fun y => post y d') :
    (h.andThen t).CheckedAt (ra ++ rb) i d pre post := by
  intro q hq rest k fin x hk
  rw [List.append_assoc]
  exact hh (t.wire q) (t.uniform q hq) (rb ++ rest) (fun y => t.run i y q k) fin x
    fun y d' => ht d' q hq rest k fin y fun y' => hk y' d'

/-- A selected handoff is certified at the rows of the choice it makes. -/
theorem CheckedAt.select (b : Bool) {on off : Handoff I B B' σ}
    {rowsOn rowsOff : List Ledger.Full.Event} {pre : σ → Prop} {post : σ → B'.Data → Prop}
    (hon : b = true → on.CheckedAt rowsOn i d pre post)
    (hoff : b = false → off.CheckedAt rowsOff i d pre post) :
    (Handoff.select b on off).CheckedAt (bif b then rowsOn else rowsOff) i d pre post := by
  cases b
  · exact hoff rfl
  · exact hon rfl

end Handoff

/-- **A handoff's certificate at its ledger rows and the span maps of its segments.** This is
`Step.SpanCheckedAt` for a handoff: the handoff's wire is the protocols of `segs`, then the rest
(`wire`), and against a rest over `B'` priced at any span map and sound at every data of `B'`,
the handoff followed by the rest is sound at the span map of `segs` then the rest's (`sound`).
`crates/binary-jolt-verifier/src/bitz/front.rs:455` (the auxiliary commitment),
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
structure Handoff.SpanCheckedAt (h : Handoff I B B' σ) (rows : List Ledger.Full.Event)
    (segs : List (Σ p : OracleProtocolSpec, SpanMap p)) (i : I) (d : B.Data)
    (pre : σ → Prop) (post : σ → B'.Data → Prop) : Prop where
  /-- The handoff's wire is its segments, then the rest. -/
  wire : ∀ q, h.wire q = appendAll (segs.map Sigma.fst) q
  /-- The handoff followed by any rest is sound at the composed span map. -/
  sound : ∀ (q : OracleProtocolSpec) (hq : Choreo.HasUniformChallenges q)
    (rest : List Ledger.Full.Event) (w : SpanMap q) (k : σ → Rest B' q)
    (fin : Unit → OracleBundle.empty.Data → Prop) (x : σ),
    (∀ y d', Checked (k y) d' (post y d') fin (spanLedgerError rest q w)) →
    ∀ w' : SpanMap (h.wire q), HEq w' (appendAllSpan segs w) →
      haveI := h.uniform q hq
      Checked (h.run i x q k) d (pre x) fin (spanLedgerError (rows ++ rest) (h.wire q) w')

variable {R J : Type} (calls : Addon → ExchangePosition → AddonCall R J B' σ)

/-- **The full verifier with a handoff first is sound at the handoff's rows, then the body's
and the closing rows.** The extensions are the add-ons' calls at the add-on stages and `other`
elsewhere (`slotExtensions`).

Premises:
* `head`: the handoff is certified at `frontRows` from `pre` to `inv · 0`, where `inv d' n` is
  the condition after the `n`-th piece of the body at the data `d'` of the new oracles.
* `cert`, `close`: the premises of `fullRemaining_checked`, at every data `d'` of `B'`.

Conclusion: at the instance `i` and the data `d`, the full verifier with the handoff is sound
from `pre` at the host's start value, at the errors of `frontRows ++ bodyRows ++ closeRows`.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem fullRemainingWith_checked (facts : DerivedFacts) (s : Shape)
    (front : Handoff (R × J) B B' σ) (host : HostBatches (R × J) B' σ)
    (other : Extensions (R × J) B' σ) (hostRows : Stage → List Ledger.Full.Event)
    (events : Addon → ExchangePosition → List Ledger.Full.Event)
    (frontRows closeRows : List Ledger.Full.Event) (i : R × J) (d : B.Data) (pre : σ → Prop)
    (inv : B'.Data → ℕ → σ → Prop) (fin : Unit → OracleBundle.empty.Data → Prop)
    (head : front.CheckedAt frontRows i d pre fun x d' => inv d' 0 x)
    (cert : ∀ d' n (h : n < bodyPieces.length),
      (bodyPieces[n].step calls facts s host other).CheckedAt
        (bodyPieces[n].rows hostRows events facts s) i d' (inv d' n) (inv d' (n + 1)))
    (close : ∀ d' y, haveI := host.closeUniform
      Checked (host.close i y) d' (inv d' bodyPieces.length y) fin
        (ledgerError closeRows host.closeWire)) :
    Checked (fullRemainingWith facts s front host (slotExtensions calls facts s other) i) d
      (pre (host.start i)) fin
      (ledgerError (frontRows ++ (bodyRows hostRows events facts s ++ closeRows))
        (fullWireWith facts s front host (slotExtensions calls facts s other))) := by
  refine head _ (fullWireUniform facts s host _) _ _ fin (host.start i) fun x d' => ?_
  have body := addonBody_checkedAt calls facts s host other hostRows events i d' (inv d')
    (cert d')
  rw [addonBody_eq_fullStep] at body
  exact body host.closeWire host.closeUniform closeRows (host.close i) fin x (close d')

/-- **The full verifier with a handoff first is sound at a span map of its wire.** This is
`fullRemainingWith_checked` when a challenge may take a run of several rows: the handoff has
the segments `frontSegs`, and the span map `w` of the full wire is the handoff's segments, the
body's pieces' span maps in order, then `closeSpan` (`span_eq`). The other premises are those of
`fullRemaining_spanChecked`, at every data of `B'`. The new oracles have some data, which
fixes the body's wire as its pieces' segments.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem fullRemainingWith_spanChecked (facts : DerivedFacts) (s : Shape)
    (front : Handoff (R × J) B B' σ) (host : HostBatches (R × J) B' σ)
    (other : Extensions (R × J) B' σ) (hostRows : Stage → List Ledger.Full.Event)
    (events : Addon → ExchangePosition → List Ledger.Full.Event)
    (frontSegs : List (Σ p : OracleProtocolSpec, SpanMap p))
    (segs : BodyPiece → List (Σ p : OracleProtocolSpec, SpanMap p))
    (frontRows closeRows : List Ledger.Full.Event) (closeSpan : SpanMap host.closeWire)
    (i : R × J) (d : B.Data) [Nonempty B'.Data] (pre : σ → Prop)
    (inv : B'.Data → ℕ → σ → Prop) (fin : Unit → OracleBundle.empty.Data → Prop)
    (head : front.SpanCheckedAt frontRows frontSegs i d pre fun x d' => inv d' 0 x)
    (cert : ∀ d' n (h : n < bodyPieces.length),
      (bodyPieces[n].step calls facts s host other).SpanCheckedAt
        (bodyPieces[n].rows hostRows events facts s) (segs bodyPieces[n]) i d' (inv d' n)
        (inv d' (n + 1)))
    (close : ∀ d' y, haveI := host.closeUniform
      Checked (host.close i y) d' (inv d' bodyPieces.length y) fin
        (spanLedgerError closeRows host.closeWire closeSpan))
    {w : SpanMap (fullWireWith facts s front host (slotExtensions calls facts s other))}
    (span_eq : HEq w (appendAllSpan (frontSegs ++ bodyPieces.flatMap segs) closeSpan)) :
    Checked (fullRemainingWith facts s front host (slotExtensions calls facts s other) i) d
      (pre (host.start i)) fin
      (spanLedgerError (frontRows ++ (bodyRows hostRows events facts s ++ closeRows))
        (fullWireWith facts s front host (slotExtensions calls facts s other)) w) := by
  have body d' := addonBody_spanCheckedAt calls facts s host other hostRows events segs i d'
    (inv d') (cert d')
  simp only [addonBody_eq_fullStep] at body
  let qs := bodyPieces.flatMap segs
  have wb : fullWire facts s host (slotExtensions calls facts s other) =
      appendAll (qs.map Sigma.fst) host.closeWire :=
    (body (Classical.arbitrary _)).wire host.closeWire
  let v : SpanMap (fullWire facts s host (slotExtensions calls facts s other)) :=
    cast (by rw [wb]) (appendAllSpan qs closeSpan)
  have hv : HEq v (appendAllSpan qs closeSpan) := cast_heq _ _
  exact head.sound _ (fullWireUniform facts s host _) (bodyRows hostRows events facts s ++
    closeRows) v _ fin (host.start i)
    (fun x d' => (body d').sound host.closeWire host.closeUniform closeRows closeSpan
      (host.close i) fin x (close d') v hv) w
    (span_eq.trans ((appendAllSpan_append_heq frontSegs qs closeSpan).trans
      (appendAllSpan_heq_of_heq frontSegs wb.symm hv.symm)))

end Schedule

open Schedule

namespace Host

/-- **The scheduled host with a handoff first is sound at the host's error.** The host `H` is
scheduled with the handoff `front s` and the add-ons' calls at the add-on stages over the
post-front oracles `P s`. Suppose its ledger at the shape `s` is the handoff's rows, then the
body's rows, then the closing rows. Suppose the handoff, every piece of the body and the closing
script are certified as in `fullRemainingWith_checked`. Then the verifier of the host at the
route `r` and the instance `i` is sound at its error `Host.error`.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem scheduledWithFront_checked (H : Host) (P : Shape → OracleBundle) (σ : Shape → Type)
    (facts : Shape → DerivedFacts)
    (front : ∀ s, Handoff (H.Route s × H.Instance s) (H.Bundle s) (P s) (σ s))
    (batches : ∀ s, HostBatches (H.Route s × H.Instance s) (P s) (σ s))
    (other : ∀ s, Extensions (H.Route s × H.Instance s) (P s) (σ s))
    (calls : ∀ s, Addon → ExchangePosition →
      AddonCall (H.Route s) (H.Instance s) (P s) (σ s))
    (frontFree : ∀ s, (front s).RouteFree) (hostFree : ∀ s, (batches s).RouteFree)
    (extFree : ∀ s st, (slotExtensions (calls s) (facts s) s (other s) st).RouteFree)
    (s : Shape) (r : H.Route s) (i : H.Instance s) (d : (H.Bundle s).Data)
    (hostRows : Stage → List Ledger.Full.Event)
    (events : Addon → ExchangePosition → List Ledger.Full.Event)
    (frontRows closeRows : List Ledger.Full.Event) (pre : σ s → Prop)
    (inv : (P s).Data → ℕ → σ s → Prop) (fin : Unit → OracleBundle.empty.Data → Prop)
    (ledger : H.schedule s = frontRows ++ (bodyRows hostRows events (facts s) s ++ closeRows))
    (head : (front s).CheckedAt frontRows (r, i) d pre fun x d' => inv d' 0 x)
    (cert : ∀ d' n (h : n < bodyPieces.length),
      (bodyPieces[n].step (calls s) (facts s) s (batches s) (other s)).CheckedAt
        (bodyPieces[n].rows hostRows events (facts s) s) (r, i) d' (inv d' n) (inv d' (n + 1)))
    (close : ∀ d' y, haveI := (batches s).closeUniform
      Checked ((batches s).close (r, i) y) d' (inv d' bodyPieces.length y) fin
        (ledgerError closeRows (batches s).closeWire)) :
    Checked ((H.scheduledWithFront P σ facts front batches
        (fun s => slotExtensions (calls s) (facts s) s (other s)) frontFree hostFree
        extFree).remaining s r i) d
      (pre ((batches s).start (r, i))) fin
      ((H.scheduledWithFront P σ facts front batches
        (fun s => slotExtensions (calls s) (facts s) s (other s)) frontFree hostFree
        extFree).error s) := by
  rw [scheduledWithFront_error, ledger]
  exact fullRemainingWith_checked (calls s) (facts s) s (front s) (batches s) (other s)
    hostRows events frontRows closeRows (r, i) d pre inv fin head cert close

end Host

end BinaryJoltQed.Piop.Composition.Full
