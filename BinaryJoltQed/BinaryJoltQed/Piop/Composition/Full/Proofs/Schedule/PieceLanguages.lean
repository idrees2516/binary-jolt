import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.Lifting

/-!
# The languages between the body's pieces

`addonBody_checkedAt` takes one condition `inv n` between the `n`-th piece of the body and the
next. A certificate of a piece is stated with its own two conditions instead: the input
language, where it starts, and the output language, where it ends. This file joins them. The
body is certified when the output language of each piece is the input language of the next.

That linking fact does not follow from the pieces' certificates. Each certificate fixes its own
languages, and nothing ties two neighbours. It is a fact about the add-ons' relations: what one
exchange leaves in the value passed on is what the next exchange reads.

## Main definitions

* `PieceLanguages`: an input and an output language for each piece.
* `PieceLanguages.Linked`: the output of each piece is the input of the next.
* `PieceLanguages.boundary`: the condition between two pieces.

## Main results

* `PieceLanguages.addonBody_checkedAt`: linked certificates of the pieces certify the body.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Schedule

open Interactive Interaction PFunctor

/-- **The languages of the body's pieces.** The `n`-th piece of `bodyPieces` starts in
`input n` and ends in `output n`. Each is a condition on the value passed between stages. -/
structure PieceLanguages (σ : Type) where
  /-- The condition where the `n`-th piece starts. -/
  input : ℕ → σ → Prop
  /-- The condition where the `n`-th piece ends. -/
  output : ℕ → σ → Prop

namespace PieceLanguages

variable {σ : Type} (L : PieceLanguages σ)

/-- **The output of each piece is the input of the next.** -/
def Linked : Prop :=
  ∀ n, n + 1 < bodyPieces.length → L.output n = L.input (n + 1)

/-- **The condition between the `n`-th piece and the one before it.** Before the first piece
it is the first input. After a piece it is that piece's output. -/
def boundary (n : ℕ) : σ → Prop :=
  if n = 0 then L.input 0 else L.output (n - 1)

/-- Before a piece of the body, the boundary is that piece's input, when the languages link. -/
theorem boundary_eq_input (link : L.Linked) {n : ℕ} (h : n < bodyPieces.length) :
    L.boundary n = L.input n := by
  cases n with
  | zero => simp [boundary]
  | succ n =>
    rw [boundary, ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel]
    exact link n h

/-- After a piece, the boundary is that piece's output. -/
theorem boundary_succ (n : ℕ) : L.boundary (n + 1) = L.output n := by
  simp [boundary]

/-- The body has at least one piece. -/
theorem bodyPieces_length_pos : 0 < bodyPieces.length := by
  decide

variable {R J : Type} {B : OracleBundle}
  (calls : Addon → ExchangePosition → AddonCall R J B σ)

/-- **Linked certificates of the pieces certify the body.** Every piece is certified at its rows
from its input to its output, and the output of each piece is the input of the next. Then the
body is certified at `bodyRows`, from the first piece's input to the last piece's output.

Premises:
* `link`: neighbouring languages agree, so the condition passed on is the one the next piece
  expects.
* `cert`: each piece's certificate, between its own two languages.

How to read it: this is `addonBody_checkedAt` with `inv := L.boundary`.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem addonBody_checkedAt (facts : DerivedFacts) (s : Spec.Full.Epoch1.Shape)
    (host : HostBatches (R × J) B σ) (other : Extensions (R × J) B σ)
    (hostRows : Stage → List Ledger.Full.Event)
    (events : Addon → ExchangePosition → List Ledger.Full.Event) (i : R × J) (d : B.Data)
    (link : L.Linked)
    (cert : ∀ n (h : n < bodyPieces.length),
      (bodyPieces[n].step calls facts s host other).CheckedAt
        (bodyPieces[n].rows hostRows events facts s) i d (L.input n) (L.output n)) :
    (addonBody calls facts s host other).CheckedAt (bodyRows hostRows events facts s) i d
      (L.input 0) (L.output (bodyPieces.length - 1)) := by
  have body := Schedule.addonBody_checkedAt calls facts s host other hostRows events i d
    L.boundary fun n h => by
      rw [L.boundary_eq_input link h, L.boundary_succ]
      exact cert n h
  have last : bodyPieces.length = bodyPieces.length - 1 + 1 :=
    (Nat.sub_add_cancel bodyPieces_length_pos).symm
  have first : L.boundary 0 = L.input 0 := by simp [boundary]
  rw [last, L.boundary_succ, first] at body
  exact body

end PieceLanguages

end BinaryJoltQed.Piop.Composition.Full.Schedule
