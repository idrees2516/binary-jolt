import BinaryJoltQed.Piop.Composition.Full.Interface.Span.Bind
import BinaryJoltQed.Piop.Composition.Full.Interface.WireChain
import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.StepCertificate

/-!
# Certificates of schedule steps at a span map

`Step.CheckedAt` certifies a step at its rows against every rest priced one row per challenge.
When a later challenge takes a run of several rows, as the member coefficients of the cycle
reduction do, the rest is priced at a span map, and every step before it must be certified
against such a rest. `Step.SpanCheckedAt` is that certificate: the step's wire is a list of
segments, each with its span map, and against a rest priced at any span map the step followed
by the rest is sound at the composed span map. The rest's runs start right after the step's
rows, whatever spans the step's own challenges take.

A unit-span certificate does not give a span certificate: `Step.CheckedAt` says nothing about a
rest whose challenges take several rows.

## Main definitions

* `Step.SpanCheckedAt`: a step's certificate at its rows and its segments' span maps.

## Main results

* `appendAllSpan_append_heq`: the span map of two lists of segments is that of the first, then
  that of the second.
* `Step.SpanCheckedAt.pass`, `.andThen`, `.when`, `.chain`: the four ways the schedule builds
  steps keep span certificates, with rows and segments concatenated.
* `AddonCall.spanCheckedAt_step`: an exchange certificate at exactly priced rows gives a span
  certificate of the call at the unit span of its exchange.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor
open Router.Slots (Checked)

/-- A span map of segments moves along an equal rest with an equal span map. -/
theorem appendAllSpan_heq_of_heq (segs : List (Σ p : OracleProtocolSpec, SpanMap p))
    {q q' : OracleProtocolSpec} (h : q = q') {w : SpanMap q} {w' : SpanMap q'}
    (hw : HEq w w') : HEq (appendAllSpan segs w) (appendAllSpan segs w') := by
  subst h
  obtain rfl := eq_of_heq hw
  rfl

/-- A protocol followed by equal rests with equal span maps has equal span maps. -/
private theorem appendSpan_const_heq (p : OracleProtocolSpec) (w₁ : SpanMap p)
    {r r' : OracleProtocolSpec} (h : r = r') {v : SpanMap r} {v' : SpanMap r'} (hv : HEq v v') :
    HEq (appendSpan p (fun _ => r) w₁ fun _ => v) (appendSpan p (fun _ => r') w₁ fun _ => v') := by
  subst h
  obtain rfl := eq_of_heq hv
  rfl

/-- **The span map of two lists of segments, then a rest, is that of the first list, then the
second, then the rest.** -/
theorem appendAllSpan_append_heq :
    (ps qs : List (Σ p : OracleProtocolSpec, SpanMap p)) → {q : OracleProtocolSpec} →
    (w : SpanMap q) → HEq (appendAllSpan (ps ++ qs) w) (appendAllSpan ps (appendAllSpan qs w))
  | [], _, _, _ => HEq.rfl
  | x :: xs, qs, q, w =>
    appendSpan_const_heq x.1 x.2 (by rw [List.append_eq, List.map_append, appendAll_append])
      (appendAllSpan_append_heq xs qs w)

namespace Schedule

variable {I : Type} {B : OracleBundle} {σ : Type}

/-- **A step's certificate at its ledger rows and the span maps of its segments.** Read it as:
the step is sound from `pre` to `post` at the rows `rows`, at the instance `i` and the committed
data `d`, when each of its challenges takes the run of rows that `segs` gives it.

Precisely: the step's wire is the protocols of `segs`, then the rest (`wire`). Take any rest `k`
on any wire `q`, priced by any rows `rest` at any span map `w`. Suppose the rest is sound from
each value `y` where it starts, with start condition `post y`, at the span errors of `rest`.
Then the step followed by the rest is sound from the value `x`, with start condition `pre x`, at
the span errors of `rows ++ rest` on the joined wire, at the span map of `segs` then `w`
(`sound`). That span map is stated up to the wire's equality, as `HEq`.

The rest may be priced at any span map. That is what a step before a joint draw needs: the
joint draw sits in its rest. `Step.CheckedAt` is the certificate against unit-span rests only.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body`,
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
structure Step.SpanCheckedAt (t : Step I B σ) (rows : List Ledger.Full.Event)
    (segs : List (Σ p : OracleProtocolSpec, SpanMap p)) (i : I) (d : B.Data)
    (pre post : σ → Prop) : Prop where
  /-- The step's wire is its segments, then the rest. -/
  wire : t.toRawStep.WireIs (segs.map Sigma.fst)
  /-- The step followed by any rest is sound at the composed span map. -/
  sound : ∀ (q : OracleProtocolSpec) (hq : Choreo.HasUniformChallenges q)
    (rest : List Ledger.Full.Event) (w : SpanMap q) (k : σ → Rest B q)
    (fin : Unit → OracleBundle.empty.Data → Prop) (x : σ),
    (∀ y, Checked (k y) d (post y) fin (spanLedgerError rest q w)) →
    ∀ w' : SpanMap (t.wire q), HEq w' (appendAllSpan segs w) →
      haveI := t.uniform q hq
      Checked (t.run i x q k) d (pre x) fin (spanLedgerError (rows ++ rest) (t.wire q) w')

namespace Step.SpanCheckedAt

variable {i : I} {d : B.Data}

/-- **The empty stage is certified at no rows and no segments.** Its end condition must imply
its start condition. -/
theorem pass {P Q : σ → Prop} (imp : ∀ x, Q x → P x) :
    (Step.pass : Step I B σ).SpanCheckedAt [] [] i d P Q where
  wire := RawStep.wireIs_pass
  sound _ _ _ _ _ _ x hk _ hw := by
    obtain rfl := eq_of_heq hw
    exact (hk x).weaken (imp x) fun _ _ h => h

/-- **Span certificates of two stages in sequence compose.** The rows and the segments are
concatenated. The second stage's span map is the rest of the first stage. -/
theorem andThen {a b : Step I B σ} {ra rb : List Ledger.Full.Event}
    {ps qs : List (Σ p : OracleProtocolSpec, SpanMap p)} {P Q R : σ → Prop}
    (ha : a.SpanCheckedAt ra ps i d P Q) (hb : b.SpanCheckedAt rb qs i d Q R) :
    (a.andThen b).SpanCheckedAt (ra ++ rb) (ps ++ qs) i d P R where
  wire := by
    rw [List.map_append]
    exact ha.wire.andThen hb.wire
  sound q hq rest w k fin x hk w' hw := by
    have wb := hb.wire q
    let v : SpanMap (b.wire q) := cast (by rw [wb]) (appendAllSpan qs w)
    have hv : HEq v (appendAllSpan qs w) := cast_heq _ _
    rw [List.append_assoc]
    exact ha.sound (b.wire q) (b.uniform q hq) (rb ++ rest) v (fun y => b.run i y q k) fin x
      (fun y => hb.sound q hq rest w k fin y hk v hv) w'
      (hw.trans ((appendAllSpan_append_heq ps qs w).trans
        (appendAllSpan_heq_of_heq ps wb.symm hv.symm)))

/-- **A guarded stage is certified at its rows and segments when it runs, and at none
otherwise.** When the guard fails the stage is empty, so the end condition must imply the start
condition. -/
theorem when {b : Bool} {t : Step I B σ} {rows : List Ledger.Full.Event}
    {segs : List (Σ p : OracleProtocolSpec, SpanMap p)} {P Q : σ → Prop}
    (on : b = true → t.SpanCheckedAt rows segs i d P Q) (off : b = false → ∀ x, Q x → P x) :
    (Step.when b t).SpanCheckedAt (bif b then rows else []) (bif b then segs else []) i d P Q := by
  cases b
  · exact pass (off rfl)
  · exact on rfl

/-- **A list of stages in sequence is certified at the concatenation of their rows and their
segments.** The condition `inv n` holds between the `n`-th stage and the next. -/
theorem chain {α : Type} (step : α → Step I B σ) (rows : α → List Ledger.Full.Event)
    (segs : α → List (Σ p : OracleProtocolSpec, SpanMap p)) :
    ∀ (as : List α) (inv : ℕ → σ → Prop),
      (∀ n (h : n < as.length),
        (step as[n]).SpanCheckedAt (rows as[n]) (segs as[n]) i d (inv n) (inv (n + 1))) →
      (Step.chain (as.map step)).SpanCheckedAt (as.flatMap rows) (as.flatMap segs) i d (inv 0)
        (inv as.length)
  | [], _, _ => pass fun _ h => h
  | a :: as, inv, h => by
    have head := h 0 (Nat.succ_pos _)
    have tail := chain step rows segs as (fun n => inv (n + 1)) fun n hn =>
      h (n + 1) (Nat.succ_lt_succ hn)
    rw [List.map_cons, Step.chain, List.foldr_cons, ← Step.chain, List.flatMap_cons,
      List.flatMap_cons]
    exact head.andThen tail

end Step.SpanCheckedAt

namespace AddonCall

variable {R J : Type}

/-- **An exchange certificate gives a span certificate of the call.** The premises are those of
`AddonCall.checkedAt_step`: the rows price the exchange exactly, the exchange keeps the
committed data, and at each incoming value it is sound at its rows. The call is then certified
against a rest at any span map, with its exchange at the unit span.
`crates/binary-jolt-verifier/src/grinding/phase.rs::PhaseSite` -/
theorem spanCheckedAt_step (c : AddonCall R J B σ) (events : List Ledger.Full.Event) (r : R)
    (j : J) (d : B.Data) {pre post : σ → Prop} (exact : ExactlyPricedBy events c.spec)
    (keeps : c.KeepsData)
    (cert : ∀ x, c.SegmentChecked events r j x d (pre x) fun out _ => post (c.merge x out)) :
    c.step.SpanCheckedAt events [⟨c.spec, unitSpan oracleRoles c.spec⟩] (r, j) d pre post where
  wire _ := rfl
  sound q _ rest w k _ x hk _ hw := by
    obtain rfl := eq_of_heq hw
    let _ := c.uniform
    have h := Router.Slots.Checked.bind_of_keeps (cert x) (fun tr => keeps j x r d tr)
      (k := fun y => k (c.merge x y)) fun y => hk (c.merge x y)
    rw [← spanLedgerError_unitSpan, spanLedgerError_append (fun _ => q) (fun _ => w)
      (spanExactlyPricedBy_unitSpan_iff.2 exact)] at h
    exact h

end AddonCall

end Schedule

end BinaryJoltQed.Piop.Composition.Full
