import BinaryJoltQed.Piop.Composition.Full.Program.StageLift

/-!
# Lifting a claim checked by several consecutive body pieces to the full verifier

`stageCertificateLifts` lifts a fixed claim that one piece of the verifier body checks on its
own. Many claims are checked by several stages in a row: a stage reduces the claim to claims
about the value it hands on, and later stages check those. This file lifts such a claim.

Fix a claim `S` on the committed data, which does not depend on the value passed between the
pieces. The pieces before `n₀` must carry `S`: if `S` is false, they must not make it true. From
the piece `n₀` on, the pieces are certified between conditions `mid n` on the value passed on,
and the first of these conditions implies `S`. Then the full verifier is sound from `S`, at the
errors of the full ledger.

Rust runs the body's stages in this order and rejects at the first stage that fails
(`crates/binary-jolt-verifier/src/verifier.rs::verify_body`). A rejection ends the run, so
it never makes a false claim pass.

## Main definitions

* `RunCondition`: the condition between the pieces, `S` up to the piece `n₀` and `mid n` after.

## Main statements

* `RunCondition.pieces_checkedAt`: every piece is certified between two run conditions.
* `fullRemaining_checked_of_claim`: the full verifier is sound from `S` when the pieces from
  `n₀` on and the closing script check it.
* `fullRemaining_checked_of_run`: the same when the pieces from `n₀` to `n₁` check `S` and
  nothing after them takes part. With `n₁ = n₀ + 1` this is `stageCertificateLifts`.
* `Host.scheduled_checked_of_claim`, `Host.scheduled_checked_of_run`: the scheduled host's
  verifier is sound from `S` at the host's error.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Schedule

open Interactive Interaction PFunctor
open Router.Slots (Checked)
open Spec.Full.Epoch1 (Shape)

variable {σ : Type}

/-- **The condition between the body's pieces for a claim checked from the piece `n₀` on.** Up
to the piece `n₀` it is the fixed claim `S`. After it, it is the run's own condition `mid n` on
the value passed on. -/
def RunCondition (S : Prop) (n₀ : ℕ) (mid : ℕ → σ → Prop) (n : ℕ) (x : σ) : Prop :=
  (n ≤ n₀ → S) ∧ (n₀ < n → mid n x)

variable {R J : Type} {B : OracleBundle} (calls : Addon → ExchangePosition → AddonCall R J B σ)

/-- **Every piece is certified between two run conditions.** The pieces before `n₀` carry the
fixed claim `S`. The pieces from `n₀` on are certified from `mid n` to `mid (n + 1)`, and
`mid n₀` implies `S`. Then each piece is certified from `RunCondition S n₀ mid n` to
`RunCondition S n₀ mid (n + 1)`. -/
theorem RunCondition.pieces_checkedAt (facts : DerivedFacts) (s : Shape)
    (host : HostBatches (R × J) B σ) (other : Extensions (R × J) B σ)
    (hostRows : Stage → List Ledger.Full.Event)
    (events : Addon → ExchangePosition → List Ledger.Full.Event) (i : R × J) (d : B.Data)
    (S : Prop) (n₀ : ℕ) (mid : ℕ → σ → Prop) (enter : ∀ x, mid n₀ x → S)
    (before : ∀ n (h : n < bodyPieces.length), n < n₀ →
      (bodyPieces[n].step calls facts s host other).CheckedAt
        (bodyPieces[n].rows hostRows events facts s) i d (fun _ => S) (fun _ => S))
    (after : ∀ n (h : n < bodyPieces.length), n₀ ≤ n →
      (bodyPieces[n].step calls facts s host other).CheckedAt
        (bodyPieces[n].rows hostRows events facts s) i d (mid n) (mid (n + 1)))
    (n : ℕ) (h : n < bodyPieces.length) :
    (bodyPieces[n].step calls facts s host other).CheckedAt
      (bodyPieces[n].rows hostRows events facts s) i d (RunCondition S n₀ mid n)
      (RunCondition S n₀ mid (n + 1)) := by
  rcases Nat.lt_or_ge n n₀ with lt | ge
  · exact (before n h lt).mono (fun _ holds => ⟨fun _ => holds, fun gt => absurd gt (by omega)⟩)
      fun _ later => later.1 (by omega)
  · refine (after n h ge).mono (fun x holds => ⟨fun le => ?_, fun _ => holds⟩)
      fun _ later => later.2 (by omega)
    obtain rfl : n = n₀ := by omega
    exact enter x holds

/-- **The full verifier is sound from a claim that the pieces from `n₀` on check.** Fix a claim
`S` on the committed data, such as a group of the committed identities. Suppose:
* `before`: every piece before `n₀` carries `S`. A false claim stays false through them.
* `after`: from the piece `n₀` on, each piece is certified from `mid n` to `mid (n + 1)`, where
  `mid n` is a condition on the value passed on.
* `enter`: the first of these conditions implies `S`.
* `close`: the closing script is sound from the last condition, with the final check `fin`.

Then the full verifier at the instance `i` and the data `d` is sound from `S`, at the errors of
the full ledger.

`h₀` asks that the piece `n₀` exists. Without it the closing script would have to check `S` on
its own, from a value about which `mid` says nothing.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem fullRemaining_checked_of_claim (facts : DerivedFacts) (s : Shape)
    (host : HostBatches (R × J) B σ) (other : Extensions (R × J) B σ)
    (hostRows : Stage → List Ledger.Full.Event)
    (events : Addon → ExchangePosition → List Ledger.Full.Event)
    (closeRows : List Ledger.Full.Event) (i : R × J) (d : B.Data)
    (fin : Unit → OracleBundle.empty.Data → Prop) (S : Prop) (n₀ : ℕ)
    (h₀ : n₀ < bodyPieces.length) (mid : ℕ → σ → Prop) (enter : ∀ x, mid n₀ x → S)
    (before : ∀ n (h : n < bodyPieces.length), n < n₀ →
      (bodyPieces[n].step calls facts s host other).CheckedAt
        (bodyPieces[n].rows hostRows events facts s) i d (fun _ => S) (fun _ => S))
    (after : ∀ n (h : n < bodyPieces.length), n₀ ≤ n →
      (bodyPieces[n].step calls facts s host other).CheckedAt
        (bodyPieces[n].rows hostRows events facts s) i d (mid n) (mid (n + 1)))
    (close : ∀ y, haveI := host.closeUniform
      Checked (host.close i y) d (mid bodyPieces.length y) fin
        (ledgerError closeRows host.closeWire)) :
    Checked (fullRemaining facts s host (slotExtensions calls facts s other) i) d S fin
      (ledgerError (bodyRows hostRows events facts s ++ closeRows)
        (fullWire facts s host (slotExtensions calls facts s other))) := by
  have full := fullRemaining_checked calls facts s host other hostRows events closeRows i d
    (RunCondition S n₀ mid) fin
    (RunCondition.pieces_checkedAt calls facts s host other hostRows events i d S n₀ mid enter
      before after) fun y => by
        let _ := host.closeUniform
        exact (close y).weaken (fun holds => ⟨fun le => absurd le (by omega), fun _ => holds⟩)
          fun _ _ h => h
  exact full.weaken (fun holds => holds.1 (Nat.zero_le _)) fun _ _ h => h

/-- **A run of pieces that ends at `n₁` is certified to the end of the body.** The pieces from
`n₀` to `n₁` are certified from `mid n` to the next condition, which is void after the last
piece of the run. The pieces after the run start from a void condition, so they cost nothing
(`Step.CheckedAt.of_true`). Then every piece from `n₀` on is certified between the conditions
"`n < n₁` implies `mid n`". -/
theorem run_checkedAt (facts : DerivedFacts) (s : Shape) (host : HostBatches (R × J) B σ)
    (other : Extensions (R × J) B σ) (hostRows : Stage → List Ledger.Full.Event)
    (events : Addon → ExchangePosition → List Ledger.Full.Event) (i : R × J) (d : B.Data)
    (n₀ n₁ : ℕ) (mid : ℕ → σ → Prop)
    (run : ∀ n (h : n < bodyPieces.length), n₀ ≤ n → n < n₁ →
      (bodyPieces[n].step calls facts s host other).CheckedAt
        (bodyPieces[n].rows hostRows events facts s) i d (mid n)
        (fun y => n + 1 < n₁ → mid (n + 1) y))
    (n : ℕ) (h : n < bodyPieces.length) (ge : n₀ ≤ n) :
    (bodyPieces[n].step calls facts s host other).CheckedAt
      (bodyPieces[n].rows hostRows events facts s) i d (fun x => n < n₁ → mid n x)
      (fun y => n + 1 < n₁ → mid (n + 1) y) := by
  rcases Nat.lt_or_ge n n₁ with lt | ge₁
  · exact (run n h ge lt).mono (fun _ holds _ => holds) fun _ later => later
  · exact (Step.CheckedAt.of_true _ _ _ _ _).mono (fun _ _ lt => absurd lt (by omega))
      fun _ _ => trivial

/-- **The full verifier is sound from a claim that a run of consecutive pieces checks.** Fix a
claim `S` on the committed data. Suppose:
* `before`: every piece before `n₀` carries `S`.
* `run`: each piece `n` from `n₀` to `n₁` (excluded) is certified from `mid n` to `mid (n + 1)`,
  except the last one, which is certified from `mid (n₁ - 1)` to a true end condition.
* `enter`: `mid n₀` implies `S`.

Then the full verifier at the instance `i` and the data `d` is sound from `S`, for any final
check `fin`, at the errors of the full ledger. The pieces after the run and the closing script
start from a true condition, so they cost nothing.

With `n₁ = n₀ + 1` and `mid n₀` the claim `S`, this gives `stageCertificateLifts`.

Why each premise is there:
* `h₀₁`: the run is not empty. An empty run would have to check `S` with no stage.
* `h₁`: the run lies inside the body. A run past the body's end would leave the closing script
  a condition to check.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem fullRemaining_checked_of_run (facts : DerivedFacts) (s : Shape)
    (host : HostBatches (R × J) B σ) (other : Extensions (R × J) B σ)
    (hostRows : Stage → List Ledger.Full.Event)
    (events : Addon → ExchangePosition → List Ledger.Full.Event)
    (closeRows : List Ledger.Full.Event) (i : R × J) (d : B.Data)
    (fin : Unit → OracleBundle.empty.Data → Prop) (S : Prop) (n₀ n₁ : ℕ) (h₀₁ : n₀ < n₁)
    (h₁ : n₁ ≤ bodyPieces.length) (mid : ℕ → σ → Prop) (enter : ∀ x, mid n₀ x → S)
    (before : ∀ n (h : n < bodyPieces.length), n < n₀ →
      (bodyPieces[n].step calls facts s host other).CheckedAt
        (bodyPieces[n].rows hostRows events facts s) i d (fun _ => S) (fun _ => S))
    (run : ∀ n (h : n < bodyPieces.length), n₀ ≤ n → n < n₁ →
      (bodyPieces[n].step calls facts s host other).CheckedAt
        (bodyPieces[n].rows hostRows events facts s) i d (mid n)
        (fun y => n + 1 < n₁ → mid (n + 1) y)) :
    Checked (fullRemaining facts s host (slotExtensions calls facts s other) i) d S fin
      (ledgerError (bodyRows hostRows events facts s ++ closeRows)
        (fullWire facts s host (slotExtensions calls facts s other))) :=
  fullRemaining_checked_of_claim calls facts s host other hostRows events closeRows i d fin S n₀
    (by omega) (fun n x => n < n₁ → mid n x) (fun x holds => enter x (holds h₀₁)) before
    (run_checkedAt calls facts s host other hostRows events i d n₀ n₁ mid run) fun _ => by
      let _ := host.closeUniform
      exact Checked.of_holds fun lt => absurd lt (by omega)

end Schedule

open Interactive Interaction Schedule
open Router.Slots (Checked)
open Spec.Full.Epoch1 (Shape)

namespace Host

/-- **The scheduled host's verifier is sound from a claim that the pieces from `n₀` on check.**
This is `fullRemaining_checked_of_claim` for the host `H` scheduled with the add-ons' calls at
the add-on stages, when its ledger at the shape `s` is the body's rows followed by the closing
rows. The error is the host's error `Host.error`, the form `ExtensionProof.sound_of_checked`
asks for.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem scheduled_checked_of_claim (H : Host) (σ : Shape → Type) (facts : Shape → DerivedFacts)
    (batches : ∀ s, HostBatches (H.Route s × H.Instance s) (H.Bundle s) (σ s))
    (other : ∀ s, Extensions (H.Route s × H.Instance s) (H.Bundle s) (σ s))
    (calls : ∀ s, Addon → ExchangePosition →
      AddonCall (H.Route s) (H.Instance s) (H.Bundle s) (σ s))
    (hostFree : ∀ s, (batches s).RouteFree)
    (extFree : ∀ s st, (slotExtensions (calls s) (facts s) s (other s) st).RouteFree)
    (s : Shape) (r : H.Route s) (i : H.Instance s) (d : (H.Bundle s).Data)
    (hostRows : Stage → List Ledger.Full.Event)
    (events : Addon → ExchangePosition → List Ledger.Full.Event)
    (closeRows : List Ledger.Full.Event) (fin : Unit → OracleBundle.empty.Data → Prop)
    (ledger : H.schedule s = bodyRows hostRows events (facts s) s ++ closeRows)
    (S : Prop) (n₀ : ℕ) (h₀ : n₀ < bodyPieces.length) (mid : ℕ → σ s → Prop)
    (enter : ∀ x, mid n₀ x → S)
    (before : ∀ n (h : n < bodyPieces.length), n < n₀ →
      (bodyPieces[n].step (calls s) (facts s) s (batches s) (other s)).CheckedAt
        (bodyPieces[n].rows hostRows events (facts s) s) (r, i) d (fun _ => S) (fun _ => S))
    (after : ∀ n (h : n < bodyPieces.length), n₀ ≤ n →
      (bodyPieces[n].step (calls s) (facts s) s (batches s) (other s)).CheckedAt
        (bodyPieces[n].rows hostRows events (facts s) s) (r, i) d (mid n) (mid (n + 1)))
    (close : ∀ y, haveI := (batches s).closeUniform
      Checked ((batches s).close (r, i) y) d (mid bodyPieces.length y) fin
        (ledgerError closeRows (batches s).closeWire)) :
    Checked ((H.scheduled σ facts batches (fun s => slotExtensions (calls s) (facts s) s (other s))
        hostFree extFree).remaining s r i) d S fin
      ((H.scheduled σ facts batches (fun s => slotExtensions (calls s) (facts s) s (other s))
        hostFree extFree).error s) := by
  rw [scheduled_error, ledger]
  exact fullRemaining_checked_of_claim (calls s) (facts s) s (batches s) (other s) hostRows
    events closeRows (r, i) d fin S n₀ h₀ mid enter before after close

/-- **The scheduled host's verifier is sound from a claim that a run of consecutive pieces
checks.** This is `fullRemaining_checked_of_run` for the host `H` scheduled with the add-ons'
calls, at the host's error `Host.error`, for any final check `fin`.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem scheduled_checked_of_run (H : Host) (σ : Shape → Type) (facts : Shape → DerivedFacts)
    (batches : ∀ s, HostBatches (H.Route s × H.Instance s) (H.Bundle s) (σ s))
    (other : ∀ s, Extensions (H.Route s × H.Instance s) (H.Bundle s) (σ s))
    (calls : ∀ s, Addon → ExchangePosition →
      AddonCall (H.Route s) (H.Instance s) (H.Bundle s) (σ s))
    (hostFree : ∀ s, (batches s).RouteFree)
    (extFree : ∀ s st, (slotExtensions (calls s) (facts s) s (other s) st).RouteFree)
    (s : Shape) (r : H.Route s) (i : H.Instance s) (d : (H.Bundle s).Data)
    (hostRows : Stage → List Ledger.Full.Event)
    (events : Addon → ExchangePosition → List Ledger.Full.Event)
    (closeRows : List Ledger.Full.Event) (fin : Unit → OracleBundle.empty.Data → Prop)
    (ledger : H.schedule s = bodyRows hostRows events (facts s) s ++ closeRows)
    (S : Prop) (n₀ n₁ : ℕ) (h₀₁ : n₀ < n₁) (h₁ : n₁ ≤ bodyPieces.length)
    (mid : ℕ → σ s → Prop) (enter : ∀ x, mid n₀ x → S)
    (before : ∀ n (h : n < bodyPieces.length), n < n₀ →
      (bodyPieces[n].step (calls s) (facts s) s (batches s) (other s)).CheckedAt
        (bodyPieces[n].rows hostRows events (facts s) s) (r, i) d (fun _ => S) (fun _ => S))
    (run : ∀ n (h : n < bodyPieces.length), n₀ ≤ n → n < n₁ →
      (bodyPieces[n].step (calls s) (facts s) s (batches s) (other s)).CheckedAt
        (bodyPieces[n].rows hostRows events (facts s) s) (r, i) d (mid n)
        (fun y => n + 1 < n₁ → mid (n + 1) y)) :
    Checked ((H.scheduled σ facts batches (fun s => slotExtensions (calls s) (facts s) s (other s))
        hostFree extFree).remaining s r i) d S fin
      ((H.scheduled σ facts batches (fun s => slotExtensions (calls s) (facts s) s (other s))
        hostFree extFree).error s) := by
  rw [scheduled_error, ledger]
  exact fullRemaining_checked_of_run (calls s) (facts s) s (batches s) (other s) hostRows events
    closeRows (r, i) d fin S n₀ n₁ h₀₁ h₁ mid enter before run

end Host

end BinaryJoltQed.Piop.Composition.Full
