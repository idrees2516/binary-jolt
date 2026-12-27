import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Addons
import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.PricedAppend

/-!
# Certificates of schedule steps at ledger rows

A schedule step does not know what follows it. So its certificate is a promise about every
rest: if the rest is sound from the step's end state at some rows, then the step followed by
the rest is sound from the step's start state at the step's rows followed by the rest's rows
(`Step.CheckedAt`). Certificates of this kind compose by concatenating rows, so the full
verifier's certificate reads its errors from the concatenated ledger.

## The committed data stays fixed

Every step of the schedule keeps the committed oracles. So a step certificate fixes the data
`d` and states its start and end conditions on the value passed between stages only. An
add-on's exchange meets this through `AddonCall.KeepsData`. The rest then needs its own
certificate only at the same data.

## Main definitions

* `Step.CheckedAt`: a step's certificate at its rows, between two conditions on the value.

## Main results

* `Step.CheckedAt.pass`, `.andThen`, `.when`, `.chain`: the four ways the schedule builds
  steps keep certificates, with rows concatenated.
* `AddonCall.checkedAt_step`: an exchange certificate at exactly priced rows, for an exchange
  that keeps the data, is a step certificate of the call.
* `SlotContents.checkedAt_callAt`: the same for a slot's call, from `SlotContents.SlotChecked`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Schedule

open Interactive Interaction PFunctor
open Router.Slots (Checked)
open scoped ENNReal

variable {I : Type} {B : OracleBundle} {σ : Type}

/-- **A step's certificate at its ledger rows.** Read it as: the step is sound from `pre` to
`post` at the rows `rows`, at the instance `i` and the committed data `d`.

Precisely: take any rest `k` on any wire `q`, priced by any rows `rest`. Suppose the rest is
sound from each value `y` where it starts, with start condition `post y`, at the errors of
`rest`. Then the step followed by the rest is sound from the value `x`, with start condition
`pre x`, at the errors of `rows ++ rest` on the joined wire.

How to read the conditions: as in `Router.Slots.Checked`, a condition is a claim that should
fail at a false statement. Soundness bounds the chance that a run passes every check while the
claim at the start is false. The data `d` is fixed, since every step keeps the committed oracles.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
def Step.CheckedAt (t : Step I B σ) (rows : List Ledger.Full.Event) (i : I) (d : B.Data)
    (pre post : σ → Prop) : Prop :=
  ∀ (q : OracleProtocolSpec) (hq : Choreo.HasUniformChallenges q)
    (rest : List Ledger.Full.Event) (k : σ → Rest B q)
    (fin : Unit → OracleBundle.empty.Data → Prop) (x : σ),
    (∀ y, Checked (k y) d (post y) fin (ledgerError rest q)) →
    haveI := t.uniform q hq
    Checked (t.run i x q k) d (pre x) fin (ledgerError (rows ++ rest) (t.wire q))

namespace Step.CheckedAt

variable {i : I} {d : B.Data}

/-- **The empty stage is certified at no rows.** It hands its value to the rest unchanged. So
its end condition must imply its start condition. -/
theorem pass {P Q : σ → Prop} (imp : ∀ x, Q x → P x) :
    (Step.pass : Step I B σ).CheckedAt [] i d P Q :=
  fun _ _ _ _ _ x hk => (hk x).weaken (imp x) fun _ _ h => h

/-- **Certificates of two stages in sequence compose.** The rows are concatenated, and the end
condition of the first stage is the start condition of the second. -/
theorem andThen {a b : Step I B σ} {ra rb : List Ledger.Full.Event} {P Q R : σ → Prop}
    (ha : a.CheckedAt ra i d P Q) (hb : b.CheckedAt rb i d Q R) :
    (a.andThen b).CheckedAt (ra ++ rb) i d P R := by
  intro q hq rest k fin x hk
  rw [List.append_assoc]
  exact ha (b.wire q) (b.uniform q hq) (rb ++ rest) (fun y => b.run i y q k) fin x
    fun y => hb q hq rest k fin y hk

/-- **A guarded stage is certified at its rows when it runs, and at none otherwise.** When the
guard fails the stage is empty, so the end condition must imply the start condition. -/
theorem when {b : Bool} {t : Step I B σ} {rows : List Ledger.Full.Event} {P Q : σ → Prop}
    (on : b = true → t.CheckedAt rows i d P Q) (off : b = false → ∀ x, Q x → P x) :
    (Step.when b t).CheckedAt (bif b then rows else []) i d P Q := by
  cases b
  · exact pass (off rfl)
  · exact on rfl

/-- **A list of stages in sequence is certified at the concatenation of their rows.** The
stages are `step a` for the entries `a` of a list. The condition `inv n` holds between the
`n`-th stage and the next. Each stage must be certified from its own start condition to the
next one. -/
theorem chain {α : Type} (step : α → Step I B σ) (rows : α → List Ledger.Full.Event) :
    ∀ (as : List α) (inv : ℕ → σ → Prop),
      (∀ n (h : n < as.length),
        (step as[n]).CheckedAt (rows as[n]) i d (inv n) (inv (n + 1))) →
      (Step.chain (as.map step)).CheckedAt (as.flatMap rows) i d (inv 0) (inv as.length)
  | [], _, _ => pass fun _ h => h
  | a :: as, inv, h => by
    have head := h 0 (Nat.succ_pos _)
    have tail := chain step rows as (fun n => inv (n + 1)) fun n hn =>
      h (n + 1) (Nat.succ_lt_succ hn)
    rw [List.map_cons, Step.chain, List.foldr_cons, ← Step.chain, List.flatMap_cons]
    exact head.andThen tail

end Step.CheckedAt

/-- The combined error of a protocol and a fixed rest, as `Checked.bind` writes it. -/
private theorem ledgerError_append_rest {e₁ e₂ : List Ledger.Full.Event}
    {p : OracleProtocolSpec} (q : OracleProtocolSpec) (exact : ExactlyPricedBy e₁ p) :
    combineDraw (m := fun _ => ℝ≥0∞) oracleRoles p (fun _ => q) (ledgerError e₁ p)
        (fun _ => ledgerError e₂ q) =
      ledgerError (e₁ ++ e₂) (FreeM.append p fun _ => q) :=
  ledgerError_append (fun _ => q) exact

namespace AddonCall

variable {R J : Type}

/-- **An exchange certificate gives a step certificate of the call.** Take an exchange whose
rows price it exactly and which keeps the committed data. Suppose that at each incoming value
`x` the exchange is sound at its rows from `pre x`, ending in a value whose merge satisfies
`post`. Then the call, as a step, is certified at those rows from `pre` to `post`.

Why each premise is there:
* `exact`: the rest's challenges start right after the exchange's rows (`ledgerError_append`).
* `keeps`: the rest is then needed only at the same data.
`crates/binary-jolt-verifier/src/grinding/phase.rs::PhaseSite` -/
theorem checkedAt_step (c : AddonCall R J B σ) (events : List Ledger.Full.Event) (r : R)
    (j : J) (d : B.Data) {pre post : σ → Prop} (exact : ExactlyPricedBy events c.spec)
    (keeps : c.KeepsData)
    (cert : ∀ x, c.SegmentChecked events r j x d (pre x) fun out _ => post (c.merge x out)) :
    c.step.CheckedAt events (r, j) d pre post := by
  intro q hq rest k fin x hk
  let _ := c.uniform
  have h := Router.Slots.Checked.bind_of_keeps (cert x) (fun tr => keeps j x r d tr)
    (k := fun y => k (c.merge x y)) fun y => hk (c.merge x y)
  rw [ledgerError_append_rest q exact] at h
  exact h

end AddonCall

end Schedule

open Schedule
open Spec.Full.Epoch1 (Shape)

namespace SlotContents

variable {H : HostObjects} {σ : Type}

/-- **A slot's certificate gives a step certificate of its call.** The rows are the slot's own
rows at the position. `SlotContents.SlotChecked` gives the exchange certificate at each incoming
value. The two other premises are those of `AddonCall.checkedAt_step`: the rows price the
exchange exactly, and the exchange keeps the committed data. -/
theorem checkedAt_callAt (c : SlotContents H) (s : Shape) (a : SlotAccess H c s σ)
    (p : ExchangePosition) (r : H.Route s) (i : H.Instance s) (d : (H.Bundle s).Data)
    {pre post : σ → Prop} (exact : ExactlyPricedBy (c.events s p) (c.callAt s a p).spec)
    (keeps : (c.callAt s a p).KeepsData)
    (cert : ∀ x, c.SlotChecked s a p r i x d (pre x)
      fun out _ => post ((c.callAt s a p).merge x out)) :
    (c.callAt s a p).step.CheckedAt (c.events s p) (r, i) d pre post :=
  (c.callAt s a p).checkedAt_step _ r i d exact keeps fun x => (cert x).2

end SlotContents

end BinaryJoltQed.Piop.Composition.Full
