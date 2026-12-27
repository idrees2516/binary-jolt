import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.Lifting

/-!
# Lifting one stage's certificate for a fixed claim to the full verifier

Each group of the committed identities is a fixed claim about the sheets. Its stage checks it.
This module turns a certificate of that one stage into a certificate of the full verifier
(`stageCertificateLifts`).

A certificate with claim `S` says the following. If `S` is false, the script accepts only after
a bad challenge. Each challenge is bad with probability at most its error.

## How a fixed claim crosses the other stages

* A true claim needs no challenge error. Every script has a certificate for it
  (`Router.Slots.Checked.of_holds`). So the stages after the certifying stage cost nothing.
* A stage before the certifying stage must carry the claim. If the claim is false, the stage
  must not make it true. A script that keeps the committed data and is exactly priced by its
  rows does this (`Step.ofScript_carriesClaim`).

## Main definitions

* `StageCertificateLifts`: a body piece's certificate for a fixed claim, after pieces that carry
  the claim, gives the full verifier's certificate at the full ledger's error.

## Main statements

* `Step.CheckedAt.mono`: a step certificate with a weaker start and a stronger end.
* `Step.ofScript_checkedAt`: a script that keeps the data is a step certificate.
* `Step.ofScript_carriesClaim`: such a script carries every fixed claim.
* `stageCertificateLifts`: `StageCertificateLifts` holds for every schedule.

A claim that several consecutive pieces check, with conditions on the value passed between
them, lifts in the same way (`Program/StageRunLift.lean`: `fullRemaining_checked_of_run`).
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Schedule

open scoped ENNReal
open Interactive Interaction PFunctor
open Router.Slots (Checked)
open Spec.Full.Epoch1 (Shape)

variable {I : Type} {B : OracleBundle} {σ : Type}

/-- **A step certificate with a weaker start and a stronger end.** If the step is certified from
`P` to `Q`, it is certified from any `P'` that `P` implies, to any `Q'` that implies `Q`. -/
theorem Step.CheckedAt.mono {t : Step I B σ} {rows : List Ledger.Full.Event} {i : I}
    {d : B.Data} {P P' Q Q' : σ → Prop} (cert : t.CheckedAt rows i d P Q)
    (start : ∀ x, P x → P' x) (finish : ∀ y, Q' y → Q y) :
    t.CheckedAt rows i d P' Q' := by
  intro q hq rest k fin x hk
  let _ := t.uniform q hq
  exact (cert q hq rest k fin x fun y => (hk y).weaken (finish y) fun _ _ h => h).weaken
    (start x) fun _ _ h => h

/-- **Every step is certified from a true start.** A certificate with a true claim needs no
error (`Router.Slots.Checked.of_holds`). -/
theorem Step.CheckedAt.of_true (t : Step I B σ) (rows : List Ledger.Full.Event) (i : I)
    (d : B.Data) (Q : σ → Prop) : t.CheckedAt rows i d (fun _ => True) Q := by
  intro q hq _ _ _ _ _
  let _ := t.uniform q hq
  exact Checked.of_holds trivial

/-- **A script that keeps the data is a step certificate.** Take a script on the wire `p`, priced
exactly by `rows`, that returns the committed data it starts from. Suppose that at each incoming
value `x` it is sound from `P x`, ending in a value whose merge satisfies `Q`. Then the step that
runs it is certified at `rows` from `P` to `Q`.

Why each premise is there:
* `exact`: the rest's challenges start right after the script's rows (`ledgerError_append`).
* `keeps`: the rest is then needed only at the same data.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem Step.ofScript_checkedAt {Y : Type} (p : OracleProtocolSpec)
    [u : Choreo.HasUniformChallenges p]
    (script : I → σ → Choreo .oracle (.base B) B Unit Unit Y p) (merge : σ → Y → σ)
    (rows : List Ledger.Full.Event) (i : I) (d : B.Data) {P Q : σ → Prop}
    (exact : ExactlyPricedBy rows p) (keeps : ∀ x tr, ((script i x).eval d tr).2.2 = d)
    (cert : ∀ x, Checked (script i x) d (P x) (fun y _ => Q (merge x y)) (ledgerError rows p)) :
    (Step.ofScript p script merge).CheckedAt rows i d P Q := by
  intro q hq rest k fin x hk
  have h := Router.Slots.Checked.bind_of_keeps (cert x) (keeps x)
    (k := fun y => k (merge x y)) fun y => hk (merge x y)
  rw [ledgerError_append (fun _ => q) exact] at h
  exact h

/-- **A script that keeps the data carries every fixed claim.** The claim `S` does not depend
on the value passed between stages. If `S` holds there is nothing to bound. If `S` fails, the
script's own output test `S` never holds, so the script needs no error of its own.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem Step.ofScript_carriesClaim {Y : Type} (p : OracleProtocolSpec)
    [u : Choreo.HasUniformChallenges p]
    (script : I → σ → Choreo .oracle (.base B) B Unit Unit Y p) (merge : σ → Y → σ)
    (rows : List Ledger.Full.Event) (i : I) (d : B.Data) (S : Prop)
    (exact : ExactlyPricedBy rows p) (keeps : ∀ x tr, ((script i x).eval d tr).2.2 = d) :
    (Step.ofScript p script merge).CheckedAt rows i d (fun _ => S) (fun _ => S) := by
  refine Step.ofScript_checkedAt p script merge rows i d exact keeps fun _ => ?_
  by_cases holds : S
  · exact Router.Slots.Checked.of_holds holds
  · exact Router.Slots.Checked.impossible fun _ h => holds h

variable {R J : Type} (calls : Addon → ExchangePosition → AddonCall R J B σ)

/-- **A stage certificate for a fixed claim lifts to the full verifier.** Fix a claim `S` that
does not depend on the value passed between stages, such as a group of the committed
identities. Let the piece `n₀` of the body certify `S`: it is sound from `S` to a true end
condition. Let every earlier piece carry `S`. Then the full verifier at the instance `i` and the
data `d` is sound from `S`, at the errors of the full ledger.

How to read it: the pieces after `n₀` and the closing script start from a true condition, so
they cost nothing (`Step.CheckedAt.of_true`). The error is still read from the whole ledger. Only
the rows of the piece `n₀` can be nonzero where the earlier pieces carry `S` with no error of
their own, as `Step.ofScript_carriesClaim` does.

Why each premise is there:
* `before`: a false claim must stay false through the earlier pieces.
* `stage`: the piece `n₀` is the stage that checks `S`.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
def StageCertificateLifts (facts : DerivedFacts) (s : Shape) (host : HostBatches (R × J) B σ)
    (other : Extensions (R × J) B σ) (hostRows : Stage → List Ledger.Full.Event)
    (events : Addon → ExchangePosition → List Ledger.Full.Event)
    (closeRows : List Ledger.Full.Event) (i : R × J) (d : B.Data)
    (fin : Unit → OracleBundle.empty.Data → Prop) : Prop :=
  ∀ (S : Prop) (n₀ : ℕ) (h₀ : n₀ < bodyPieces.length),
    (∀ n (h : n < bodyPieces.length), n < n₀ →
      (bodyPieces[n].step calls facts s host other).CheckedAt
        (bodyPieces[n].rows hostRows events facts s) i d (fun _ => S) (fun _ => S)) →
    (bodyPieces[n₀].step calls facts s host other).CheckedAt
        (bodyPieces[n₀].rows hostRows events facts s) i d (fun _ => S) (fun _ => True) →
    Checked (fullRemaining facts s host (slotExtensions calls facts s other) i) d S fin
      (ledgerError (bodyRows hostRows events facts s ++ closeRows)
        (fullWire facts s host (slotExtensions calls facts s other)))

/-- **Every schedule lifts a stage certificate for a fixed claim.** The proof runs
`fullRemaining_checked` with the condition "`n ≤ n₀` implies `S`" between the pieces. -/
theorem stageCertificateLifts (facts : DerivedFacts) (s : Shape)
    (host : HostBatches (R × J) B σ) (other : Extensions (R × J) B σ)
    (hostRows : Stage → List Ledger.Full.Event)
    (events : Addon → ExchangePosition → List Ledger.Full.Event)
    (closeRows : List Ledger.Full.Event) (i : R × J) (d : B.Data)
    (fin : Unit → OracleBundle.empty.Data → Prop) :
    StageCertificateLifts calls facts s host other hostRows events closeRows i d fin := by
  intro S n₀ h₀ before stage
  have full := fullRemaining_checked calls facts s host other hostRows events closeRows i d
    (fun n _ => n ≤ n₀ → S) fin (fun n h => ?_) fun _ => by
      let _ := host.closeUniform
      exact Router.Slots.Checked.of_holds fun le => absurd le (by omega)
  · exact full.weaken (fun holds => holds (Nat.zero_le _)) fun _ _ h => h
  rcases Nat.lt_trichotomy n n₀ with lt | rfl | gt
  · exact (before n h lt).mono (fun _ holds _ => holds) fun _ later => later (by omega)
  · exact stage.mono (fun _ holds _ => holds) fun _ _ => trivial
  · exact (Step.CheckedAt.of_true _ _ _ _ _).mono (fun _ _ le => absurd le (by omega))
      fun _ _ => trivial

end BinaryJoltQed.Piop.Composition.Full.Schedule
