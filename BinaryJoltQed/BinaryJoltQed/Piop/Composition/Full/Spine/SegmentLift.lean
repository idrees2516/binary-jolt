import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.Span.Lift
import BinaryJoltQed.Piop.Composition.Full.Interface.Host

/-!
# A segment's certificate, lifted to the whole verifier

The verifier after the commitments runs its stages in order
(`crates/binary-jolt-verifier/src/verifier.rs::verify_body`). An add-on certifies one
segment of it: a script that, from a false claim `S` on the committed data, passes its checks
with a true end claim only after a bad draw. This file lifts such a certificate to the whole
verifier, with the trivial end claim that soundness asks for (`ExtensionProof.sound_of_checked`).

## What the lift needs

A segment's certificate alone does not give the whole verifier's. Its end claim is a promise
about the data that only later stages check: the Xbigint registration ends with the router's
sum over the slot gathers, which `router.slots` checks. If no later stage checked it, a false
start would pass every check of the verifier. The smallest case: a segment with no check and no
draw, whose end claim is `S` itself, is certified from `S`; the whole verifier made of that
segment alone accepts every run, so it is not certified from a false `S` at any error. So the
lift asks, besides the segment's certificate, that

* the stages before the segment keep the data and draw nothing that `S` depends on: a claim
  fixed before a script passes through it (`Step.spanCheckedAt_ofScript_const`);
* the stages after the segment, and the closing script, reject a false end claim of the segment
  after a bad draw only;
* the segment's errors are at most the ledger's at its rows, and its rows price it exactly;
* the host's verifier and error are the run of these stages and the ledger's error at the
  concatenated rows (`realizes`): for the full host both are definitional
  (`Spine.fullHost_remaining`, `Spine.fullHost_error`).

## Main results

* `Router.Slots.Checked.mono_errors`: a certificate holds at larger errors.
* `Schedule.Step.spanCheckedAt_ofScript_const`: a claim fixed before a script passes through it.
* `Schedule.Step.SpanCheckedAt.segment_checked`: three steps and a closing script are certified
  from a claim that the first keeps and the second certifies, when the third and the closing
  script reject the second's false end claim.
* `Host.checked_of_segment`: the host's verifier is certified from a segment's start claim.
-/

noncomputable section

universe uA

namespace BinaryJoltQed.Piop.Composition.Full

open scoped ENNReal
open Interactive Interaction PFunctor
open Router.Slots (Checked Errors)

/-- A round-by-round tree stays one at errors that are at least its own, challenge by challenge.
-/
private def treeMonoErrors {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0} :
    {p : FreeM P Unit} → {state : Prop} → {accepts : Generic.Transcript roles p → Prop} →
    {draw : QueryImpl (challengeSpec roles p) ProbComp} →
    {ε ε' : ChallengeNode roles p → ℝ≥0∞} → (∀ c, ε c ≤ ε' c) →
    RBRSoundnessTree roles p state accepts draw ε →
      RBRSoundnessTree roles p state accepts draw ε'
  | _, _, _, _, _, _, _, .done hfull => .done hfull
  | _, _, _, _, _, _, hle, .proverMove hsender next hmove k =>
    .proverMove hsender next hmove fun x => treeMonoErrors (fun _ => hle _) (k x)
  | _, _, _, _, _, _, hle, .challenge hrec next hbound k =>
    .challenge hrec next (fun h => (hbound h).trans (hle _)) fun ch =>
      treeMonoErrors (fun _ => hle _) (k ch)

/-- **A certificate holds at larger errors.** If each challenge's error is at most the one of
`err'`, a certificate at `err` is one at `err'`: a bad draw is no likelier. -/
theorem _root_.BinaryJoltQed.Piop.Router.Slots.Checked.mono_errors {O M : OracleBundle}
    {A : Type} {p : OracleProtocolSpec} [Choreo.HasUniformChallenges p]
    {s : Choreo .oracle (.base O) M Unit Unit A p} {d : O.Data} {state : Prop}
    {post : A → M.Data → Prop} {err err' : Errors p} (cert : Checked s d state post err)
    (le : ∀ c, err c ≤ err' c) : Checked s d state post err' :=
  let ⟨tree⟩ := cert
  ⟨treeMonoErrors le tree⟩

namespace Schedule

variable {I : Type} {B : OracleBundle} {σ : Type}

/-- **A claim fixed before a script passes through it.** A script that keeps the committed data
and is priced exactly by its rows is certified, as a step, from a claim `S` on that data to the
same claim: if `S` is false, its end claim is false too, whatever the script draws. -/
theorem Step.spanCheckedAt_ofScript_const {Y : Type} (p : OracleProtocolSpec)
    [Choreo.HasUniformChallenges p]
    (script : I → σ → Choreo .oracle (.base B) B Unit Unit Y p) (merge : σ → Y → σ)
    (rows : List Ledger.Full.Event) (i : I) (d : B.Data) (S : Prop)
    (exact : ExactlyPricedBy rows p) (keeps : ∀ x tr, ((script i x).eval d tr).2.2 = d) :
    (Step.ofScript p script merge).SpanCheckedAt rows [⟨p, unitSpan oracleRoles p⟩] i d
      (fun _ => S) fun _ => S :=
  Step.spanCheckedAt_ofScript p script merge rows i d exact keeps fun _ => by
    by_cases h : S
    · exact Checked.of_holds h
    · exact Checked.impossible fun _ hs => h hs

/-- **A segment between two runs of stages, lifted to the whole run.** The stages `before` keep
the claim `S`; the segment `seg` is certified from `S` to `mid`; the stages `after` are
certified from `mid` to `Q`, and the closing script `close` rejects a false `Q`. Then the whole
run, from any incoming value, is certified from `S` at the ledger's errors of the concatenated
rows, at the span map `w` of the pieces in order. -/
theorem Step.SpanCheckedAt.segment_checked {before seg after : Step I B σ}
    {rb rs ra : List Ledger.Full.Event} {sb ss sa : List (Σ p : OracleProtocolSpec, SpanMap p)}
    {i : I} {d : B.Data} {S : Prop} {mid Q : σ → Prop}
    (hBefore : before.SpanCheckedAt rb sb i d (fun _ => S) fun _ => S)
    (hSeg : seg.SpanCheckedAt rs ss i d (fun _ => S) mid)
    (hAfter : after.SpanCheckedAt ra sa i d mid Q)
    (q : OracleProtocolSpec) [hq : Choreo.HasUniformChallenges q] (close : σ → Rest B q)
    (closeRows : List Ledger.Full.Event) (closeSpan : SpanMap q)
    (hClose : ∀ y, Checked (close y) d (Q y) (fun _ _ => True)
      (spanLedgerError closeRows q closeSpan))
    (x : σ) (w : SpanMap ((before.andThen (seg.andThen after)).wire q))
    (hw : HEq w (appendAllSpan (sb ++ (ss ++ sa)) closeSpan)) :
    haveI := (before.andThen (seg.andThen after)).uniform q hq
    Checked ((before.andThen (seg.andThen after)).run i x q close) d S (fun _ _ => True)
      (spanLedgerError (rb ++ (rs ++ ra) ++ closeRows) _ w) :=
  (hBefore.andThen (hSeg.andThen hAfter)).sound q hq closeRows closeSpan close _ x hClose w hw

end Schedule

open Schedule (Step Rest)

/-- **The host's verifier is certified from a segment's start claim.** The host's verifier at
the shape `s`, route `r` and instance `i` is the run of the stages `before`, the script `script`
as a step, the stages `after` and the closing script (`realizes`). If the script is certified
from `S` to `mid` at errors at most the ledger's at its rows `rs`, and the rest is as in
`Schedule.Step.SpanCheckedAt.segment_checked`, the host's verifier is certified from `S` at the
host's error.

Why each premise: `exact` and `keeps` let the script's certificate compose with any rest
(`Schedule.Step.spanCheckedAt_ofScript`); `hBefore` that the stages before draw nothing that
`S` depends on; `hAfter` and `hClose` that later stages check what the segment hands on, without
which the lift is false (see the module docstring).
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem Host.checked_of_segment (H : Host) {s : Spec.Full.Epoch1.Shape} {r : H.Route s}
    {i : H.Instance s} {I σ Y : Type} (inst : I) {p : OracleProtocolSpec}
    [Choreo.HasUniformChallenges p]
    (script : I → σ → Choreo .oracle (.base (H.Bundle s)) (H.Bundle s) Unit Unit Y p)
    (merge : σ → Y → σ) {before after : Step I (H.Bundle s) σ}
    {rb rs ra closeRows : List Ledger.Full.Event}
    {sb sa : List (Σ p : OracleProtocolSpec, SpanMap p)} {q : OracleProtocolSpec}
    [hq : Choreo.HasUniformChallenges q] (close : σ → Rest (H.Bundle s) q)
    (closeSpan : SpanMap q) (x : σ)
    (w : SpanMap ((before.andThen ((Step.ofScript p script merge).andThen after)).wire q))
    (hw : HEq w (appendAllSpan (sb ++ ([⟨p, unitSpan oracleRoles p⟩] ++ sa)) closeSpan))
    {d : (H.Bundle s).Data} {S : Prop} {mid Q : σ → Prop} {err : Errors p}
    (realizes :
      haveI := (before.andThen ((Step.ofScript p script merge).andThen after)).uniform q hq
      Checked ((before.andThen ((Step.ofScript p script merge).andThen after)).run inst x q
          close) d S (fun _ _ => True) (spanLedgerError (rb ++ (rs ++ ra) ++ closeRows) _ w) →
        Checked (H.remaining s r i) d S (fun _ _ => True) (H.error s))
    (exact : ExactlyPricedBy rs p) (keeps : ∀ x tr, ((script inst x).eval d tr).2.2 = d)
    (le : ∀ c, err c ≤ ledgerError rs p c)
    (cert : ∀ x, Checked (script inst x) d S (fun y _ => mid (merge x y)) err)
    (hBefore : before.SpanCheckedAt rb sb inst d (fun _ => S) fun _ => S)
    (hAfter : after.SpanCheckedAt ra sa inst d mid Q)
    (hClose : ∀ y, Checked (close y) d (Q y) (fun _ _ => True)
      (spanLedgerError closeRows q closeSpan)) :
    Checked (H.remaining s r i) d S (fun _ _ => True) (H.error s) :=
  realizes (Schedule.Step.SpanCheckedAt.segment_checked hBefore
    (Schedule.Step.spanCheckedAt_ofScript p script merge rs inst d exact keeps fun x =>
      Router.Slots.Checked.mono_errors (cert x) le) hAfter q close closeRows closeSpan hClose x w
    hw)

end BinaryJoltQed.Piop.Composition.Full
