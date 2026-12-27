import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.SpanCertificate

/-!
# From a unit-span step certificate to a span certificate

`Step.CheckedAt` certifies a step against every rest priced one row per challenge.
`Step.SpanCheckedAt` asks the same against a rest priced at any span map, as a step before the
cycle reduction's joint draw needs. This file lifts the first to the second.

## What the lift needs

The lift holds for a step that is one script keeping the committed data, priced exactly by its
rows (`Step.spanCheckedAt_ofScript_of_checkedAt`), and for the empty step
(`Step.SpanCheckedAt.of_checkedAt_pass`). The argument runs the unit certificate against one
rest: the empty rest that checks the end condition (`claimCheck`). That rest has no challenge,
so its pricing is trivially one row per challenge. Cutting the resulting soundness tree at the
join (the inverse of grafting a rest onto a tree) gives the script's own certificate. The
script's own certificate composes with a rest at any span map (`Step.spanCheckedAt_ofScript`).

Why the two premises are needed:
* the script keeps the data: the unit certificate fixes the data `d` of the rest, so a script
  that changed the data would leave the rest at another data uncertified;
* exact pricing: the rest's runs of rows start right after the script's rows.

A sequence of steps is lifted one step at a time, and the span certificates compose
(`Step.SpanCheckedAt.andThen`, `.when`, `.chain`). A certificate of the sequence alone does not
name the condition between its steps, so it is not lifted as a whole. Every stage certificate of
the scheduled host is a certificate of one script (`Step.checkedAt_ofScript`).

## Main definitions

* `Schedule.claimCheck`: the empty rest that checks a claim.

## Main results

* `Schedule.checked_of_bind_claimCheck`: a script followed by the check of a claim on its output
  is certified only if the script is certified with that claim as its end condition.
* `Schedule.Step.spanCheckedAt_ofScript`: a script's own certificate gives a span certificate.
* `Schedule.Step.spanCheckedAt_ofScript_of_checkedAt`: the lift for one script.
* `Schedule.Step.SpanCheckedAt.of_checkedAt_pass`, `.of_checkedAt_when`: the lift for the empty
  step and a guarded script.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor OracleComp Interaction.TwoParty.Lens
open Router.Slots (Checked Errors)
open scoped ENNReal

/-- **Cut a soundness tree at the join with an empty rest.** A tree of a protocol followed by the
empty protocol is a tree of the protocol, with the same states, draws and errors. It is the
inverse of grafting the empty rest's tree onto each leaf. -/
private def cutTree {dq : Choreo.Draw OracleProtocolSpec.done}
    {cost : Errors OracleProtocolSpec.done} :
    {p : OracleProtocolSpec} → {state : Prop} →
    {result : OracleTranscript (FreeM.append p fun _ => OracleProtocolSpec.done) → Prop} →
    {draw : QueryImpl (challengeSpec oracleRoles p) ProbComp} → {err : Errors p} →
    RBRSoundnessTree oracleRoles (FreeM.append p fun _ => OracleProtocolSpec.done) state result
      ⟨combineDraw oracleRoles p (fun _ => OracleProtocolSpec.done) draw fun _ => dq⟩
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles p (fun _ => OracleProtocolSpec.done) err
        fun _ => cost) →
    RBRSoundnessTree oracleRoles p state
      (fun tr => result (Generic.Transcript.append p (fun _ => OracleProtocolSpec.done) tr ⟨⟩))
      draw err
  | .pure _, _, _, _, _, .done closing => .done closing
  | .liftBind _ _, _, result, draw, err, .proverMove hs fresh step sub =>
      .proverMove hs fresh step fun x =>
        cutTree (result := fun tr => result ⟨x, tr⟩) (draw := drawChild oracleRoles draw x)
          (err := errChild oracleRoles err x) (sub x)
  | .liftBind _ _, _, result, draw, err, .challenge hr fresh bound sub =>
      .challenge hr fresh bound fun x =>
        cutTree (result := fun tr => result ⟨x, tr⟩) (draw := drawChild oracleRoles draw x)
          (err := errChild oracleRoles err x) (sub x)

namespace Schedule

variable {B : OracleBundle}

open Classical in
/-- **The empty rest that checks a claim.** It makes no move, checks `b`, and ends. A run passes
it exactly when `b` holds. -/
def claimCheck (B : OracleBundle) (b : Prop) : Rest B OracleProtocolSpec.done :=
  Choreo.check "claim" (decide b) (Choreo.done () (OracleMap.toEmpty B))

open Classical in
/-- **The check of a claim is certified from that claim**, at any errors: it has no challenge,
and a run passes it only when the claim holds. -/
theorem claimCheck_checked (b : Prop) (d : B.Data) (err : Errors OracleProtocolSpec.done) :
    Checked (claimCheck B b) d b (fun _ _ => True) err :=
  ⟨.done fun hb acc => hb (of_decide_eq_true (acc.1 _ (List.mem_cons_self ..)))⟩

open Classical in
/-- **A certified check of a claim gives the start condition from the claim.** -/
theorem of_checked_claimCheck {b state : Prop} {d : B.Data} {err : Errors OracleProtocolSpec.done}
    (h : Checked (claimCheck B b) d state (fun _ _ => True) err) (hb : b) : state := by
  obtain ⟨tree⟩ := h
  cases tree with
  | done closing =>
    refine Classical.byContradiction fun hs => closing hs ⟨fun chk mem => ?_, trivial⟩
    simp only [claimCheck, Choreo.eval_check, Choreo.eval, Choreo.VerifierComp.eval_pure,
      List.mem_cons, List.not_mem_nil, or_false] at mem
    rw [mem]
    exact decide_eq_true hb

open Classical in
/-- **A script followed by the check of a claim on its output is certified only if the script
is.** Suppose the script `s`, then the check of `Q` at its output, is sound from `state` at the
script's errors combined with any errors of the empty rest. Then `s` alone is sound from `state`
to `Q` at its own errors. A false start then makes a passing run with a true `Q` need a bad
draw of `s` itself. -/
theorem checked_of_bind_claimCheck {Y : Type} {p : OracleProtocolSpec}
    [Choreo.HasUniformChallenges p] {s : Choreo .oracle (.base B) B Unit Unit Y p} {d : B.Data}
    {state : Prop} {Q : Y → Prop} {err : Errors p} {cost : Errors OracleProtocolSpec.done}
    (h : Checked (s.bind fun y => claimCheck B (Q y)) d state (fun _ _ => True)
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles p (fun _ => OracleProtocolSpec.done) err
        fun _ => cost)) :
    Checked s d state (fun y _ => Q y) err := by
  unfold Checked at h ⊢
  rw [Choreo.uniformDraw_append] at h
  obtain ⟨tree⟩ := h
  refine ⟨(cutTree tree).weaken id fun tr acc => ⟨fun chk mem => ?_, trivial⟩⟩
  rw [Choreo.eval_bind] at mem
  simp only [claimCheck, Choreo.eval_check, Choreo.eval, Choreo.VerifierComp.eval_pure,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with mem | mem
  · exact acc.1 chk mem
  · rw [mem]
    exact decide_eq_true acc.2

variable {I σ : Type}

/-- **A script's own certificate gives a span certificate of its step.** Take a script on the
wire `p`, priced exactly by `rows`, that keeps the committed data. Suppose that at each incoming
value `x` it is sound from `pre x`, ending in a value whose merge satisfies `post`. Then its step
is certified against a rest at any span map, with its own draws at the unit span.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem Step.spanCheckedAt_ofScript {Y : Type} (p : OracleProtocolSpec)
    [Choreo.HasUniformChallenges p]
    (script : I → σ → Choreo .oracle (.base B) B Unit Unit Y p) (merge : σ → Y → σ)
    (rows : List Ledger.Full.Event) (i : I) (d : B.Data) {pre post : σ → Prop}
    (exact : ExactlyPricedBy rows p) (keeps : ∀ x tr, ((script i x).eval d tr).2.2 = d)
    (cert : ∀ x, Checked (script i x) d (pre x) (fun y _ => post (merge x y))
      (ledgerError rows p)) :
    (Step.ofScript p script merge).SpanCheckedAt rows [⟨p, unitSpan oracleRoles p⟩] i d pre
      post where
  wire := RawStep.wireIs_ofScript p script merge
  sound q _ rest w k _ x hk _ hw := by
    obtain rfl := eq_of_heq hw
    have h := Router.Slots.Checked.bind_of_keeps (cert x) (keeps x)
      (k := fun y => k (merge x y)) fun y => hk (merge x y)
    rw [← spanLedgerError_unitSpan, spanLedgerError_append (fun _ => q) (fun _ => w)
      (spanExactlyPricedBy_unitSpan_iff.2 exact)] at h
    exact h

/-- **A unit-span certificate of a script's step gives its span certificate.** The step runs one
script on the wire `p`, priced exactly by `rows`, that keeps the committed data. If the step is
certified against every rest priced one row per challenge, it is certified against a rest at any
span map, with its own draws at the unit span. The unit certificate, run against the empty rest
that checks `post`, gives the script's own certificate (`checked_of_bind_claimCheck`).
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem Step.spanCheckedAt_ofScript_of_checkedAt {Y : Type} (p : OracleProtocolSpec)
    [u : Choreo.HasUniformChallenges p]
    (script : I → σ → Choreo .oracle (.base B) B Unit Unit Y p) (merge : σ → Y → σ)
    (rows : List Ledger.Full.Event) (i : I) (d : B.Data) {pre post : σ → Prop}
    (exact : ExactlyPricedBy rows p) (keeps : ∀ x tr, ((script i x).eval d tr).2.2 = d)
    (cert : (Step.ofScript p script merge).CheckedAt rows i d pre post) :
    (Step.ofScript p script merge).SpanCheckedAt rows [⟨p, unitSpan oracleRoles p⟩] i d pre
      post :=
  Step.spanCheckedAt_ofScript p script merge rows i d exact keeps fun x => by
    have h : Checked ((script i x).bind fun y => claimCheck B (post (merge x y))) d (pre x)
        (fun _ _ => True) (ledgerError (rows ++ []) (FreeM.append p fun _ =>
          OracleProtocolSpec.done)) :=
      cert _ Choreo.HasUniformChallenges.done [] (fun y => claimCheck B (post y))
        (fun _ _ => True) x fun y => claimCheck_checked (post y) d _
    rw [← ledgerError_append (fun _ => OracleProtocolSpec.done) exact] at h
    exact checked_of_bind_claimCheck h

namespace Step.SpanCheckedAt

variable {i : I} {d : B.Data}

/-- **A unit-span certificate of the empty step gives its span certificate.** Run against the
empty rest that checks `Q`, the certificate says that `Q` implies `P`. -/
theorem of_checkedAt_pass {P Q : σ → Prop}
    (cert : (Step.pass : Step I B σ).CheckedAt [] i d P Q) :
    (Step.pass : Step I B σ).SpanCheckedAt [] [] i d P Q :=
  pass fun x hq => of_checked_claimCheck
    (cert _ Choreo.HasUniformChallenges.done [] (fun y => claimCheck B (Q y)) (fun _ _ => True) x
      fun y => claimCheck_checked (Q y) d _) hq

/-- **A unit-span certificate of a guarded script gives its span certificate.** When the guard
holds this is `Step.spanCheckedAt_ofScript_of_checkedAt`, and otherwise `of_checkedAt_pass`. -/
theorem of_checkedAt_when {Y : Type} (b : Bool) (p : OracleProtocolSpec)
    [Choreo.HasUniformChallenges p]
    (script : I → σ → Choreo .oracle (.base B) B Unit Unit Y p) (merge : σ → Y → σ)
    (rows : List Ledger.Full.Event) {pre post : σ → Prop} (exact : ExactlyPricedBy rows p)
    (keeps : ∀ x tr, ((script i x).eval d tr).2.2 = d)
    (cert : (Step.when b (Step.ofScript p script merge)).CheckedAt (bif b then rows else []) i d
      pre post) :
    (Step.when b (Step.ofScript p script merge)).SpanCheckedAt (bif b then rows else [])
      (bif b then [⟨p, unitSpan oracleRoles p⟩] else []) i d pre post := by
  cases b
  · exact of_checkedAt_pass cert
  · exact Step.spanCheckedAt_ofScript_of_checkedAt p script merge rows i d exact keeps cert

end Step.SpanCheckedAt

end Schedule

end BinaryJoltQed.Piop.Composition.Full
