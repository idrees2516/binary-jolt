import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Compose
import BinaryJoltQed.Piop.Integer.Proofs.CompleteBind

/-!
# Completeness of the scheduled verifier from the completeness of its stages

The verifier after the witness message runs the stages of the table in order, each as a `Step`
that hands its value to the rest of the verifier (`fullRemaining`). This file is the
completeness counterpart of `certify_all`: if each stage's honest prover passes the stage's
checks on honest inputs except with probability at most an error of the stage, the honest run of
the whole scheduled verifier accepts except with probability at most the sum of the errors.

A stage is a function of the rest of the verifier, so its completeness is stated against every
rest (`Step.CompletesUpTo`). Take a stage, an honest value `x` before it (`pre`), and a rest
whose honest run accepts with probability at least `1 - δ` from every honest value after the
stage (`post`). The stage followed by that rest accepts with probability at least
`1 - (ε + δ)`. The error of the rest enters only through `δ`, so stages compose by adding their
errors (`Step.CompletesUpTo.andThen`), and a list of stages has the sum of their errors
(`Step.chain_completesUpTo`).

The honest value before each stage may differ from stage to stage. It is indexed by the stages
that remain (`inv`), so the chain needs no single invariant of the whole run.

## Main definitions

* `Schedule.restSuccess`: the probability that the honest run of a rest accepts, under uniform
  draws.
* `Schedule.Step.CompletesUpTo`: a stage completes from `pre` to `post` up to `ε`.

## Main results

* `Schedule.Step.CompletesUpTo.andThen`: two stages in sequence add their errors.
* `Schedule.Step.chain_completesUpTo`: a chain of stages has the sum of their errors.
* `Schedule.fullRemaining_success`: the honest run of the full verifier after the witness
  message accepts except with probability at most the sum of the body stages' errors and the
  closing script's.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Schedule

open scoped ENNReal
open Interactive

variable {I : Type} {B : OracleBundle} {σ : Type}

/-- **The probability that the honest run of a rest accepts**, from the data `d`, with every
challenge drawn uniformly. The rest's prover keeps no state and returns nothing, so this is the
probability that the verifier's verdict accepts (`Integer.honestSuccess`). -/
abbrev restSuccess {q : OracleProtocolSpec} [Choreo.HasUniformChallenges q] (k : Rest B q)
    (d : B.Data) : ℝ≥0∞ :=
  Integer.honestSuccess k (Choreo.uniformDraw q) () d true Set.univ

namespace Step

/-- **The stage completes from `pre` to `post` up to `ε`.** Take an instance `i`, data `d` and
an incoming value `x` that satisfy `pre`. Take any rest `k` of the verifier whose honest run
accepts with probability at least `1 - δ` from every value `y` that satisfies `post`. Then the
stage followed by `k` accepts with probability at least `1 - (ε + δ)`, under uniform draws.

So `ε` bounds the probability that the stage's honest prover fails one of the stage's checks, or
hands on a value outside `post`. The bound holds against every rest, so it composes.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
def CompletesUpTo (a : Step I B σ) (pre post : I → B.Data → σ → Prop) (ε : ℝ≥0∞) : Prop :=
  ∀ (q : OracleProtocolSpec) (hq : Choreo.HasUniformChallenges q) (k : σ → Rest B q)
    (δ : ℝ≥0∞) (i : I) (d : B.Data) (x : σ), pre i d x →
    (∀ y, post i d y → 1 - δ ≤ restSuccess (k y) d) →
    1 - (ε + δ) ≤ @restSuccess B (a.wire q) (a.uniform q hq) (a.run i x q k) d

variable {pre post mid : I → B.Data → σ → Prop} {ε ε' : ℝ≥0∞}

/-- **The empty stage completes at error zero**: it hands its value to the rest. -/
theorem completesUpTo_pass (inv : I → B.Data → σ → Prop) :
    (pass : Step I B σ).CompletesUpTo inv inv 0 := by
  intro q hq k δ i d x hx hk
  rw [zero_add]
  exact hk x hx

/-- **A weaker condition before, a stronger one after, or a larger error keeps completeness.** -/
theorem CompletesUpTo.mono {a : Step I B σ} (h : a.CompletesUpTo pre post ε)
    {pre' post' : I → B.Data → σ → Prop} (hpre : ∀ i d x, pre' i d x → pre i d x)
    (hpost : ∀ i d y, post i d y → post' i d y) (hε : ε ≤ ε') :
    a.CompletesUpTo pre' post' ε' := by
  intro q hq k δ i d x hx hk
  exact (tsub_le_tsub_left (add_le_add hε le_rfl) 1).trans
    (h q hq k δ i d x (hpre i d x hx) fun y hy => hk y (hpost i d y hy))

/-- **Two stages in sequence add their errors.** The first stage's rest is the second stage
followed by the rest of the verifier, which accepts up to `ε' + δ` from every value after the
first stage. -/
theorem CompletesUpTo.andThen {a b : Step I B σ} (ha : a.CompletesUpTo pre mid ε)
    (hb : b.CompletesUpTo mid post ε') : (a.andThen b).CompletesUpTo pre post (ε + ε') := by
  intro q hq k δ i d x hx hk
  rw [add_assoc]
  exact ha (b.wire q) (b.uniform q hq) (fun y => b.run i y q k) (ε' + δ) i d x hx
    fun y hy => hb q hq k δ i d y hy hk

/-- **A stage whose condition fails is the empty stage**, so a guarded stage completes when the
stage does and its conditions before and after agree where it does not run. -/
theorem CompletesUpTo.when {a : Step I B σ} (h : a.CompletesUpTo pre post ε) (c : Bool)
    (off : c = false → ∀ i d x, pre i d x → post i d x) :
    (when c a).CompletesUpTo pre post ε := by
  cases c
  · exact (completesUpTo_pass pre).mono (fun _ _ _ hx => hx) (off rfl) bot_le
  · exact h

/-- **A chain of stages has the sum of their errors.** The honest value before each stage is
indexed by the stages that remain: the stage `f a` of the suffix `a :: rest` goes from
`inv (a :: rest)` to `inv rest`. The chain goes from `inv l` to `inv []`. -/
theorem chain_completesUpTo {α : Type} (f : α → Step I B σ)
    (inv : List α → I → B.Data → σ → Prop) (err : α → ℝ≥0∞) :
    ∀ l : List α, (∀ a rest, a :: rest <:+ l → (f a).CompletesUpTo (inv (a :: rest)) (inv rest)
      (err a)) → (chain (l.map f)).CompletesUpTo (inv l) (inv []) (l.map err).sum
  | [], _ => completesUpTo_pass (inv [])
  | a :: rest, h => by
    rw [List.map_cons, List.map_cons, List.sum_cons]
    exact (h a rest (List.suffix_refl _)).andThen
      (chain_completesUpTo f inv err rest fun b more suffix =>
        h b more (suffix.trans (List.suffix_cons a rest)))

end Step

/-- **The full verifier after the witness message accepts up to the sum of its stages' errors.**
At the instance `i` and data `d`: the host's start value satisfies the condition before the
body (`start`); each body stage, guarded by its condition at the shape, completes from the
condition before it to the condition before the next one up to `err` (`steps`); and the closing
script accepts up to `closeErr` from every value after the body (`close`). Then the honest run of
the full verifier accepts except with probability at most the sum of the stages' errors and
`closeErr`.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body`,
`crates/binary-jolt-verifier/src/verifier/openings.rs::finish` -/
theorem fullRemaining_success (facts : DerivedFacts) (s : Spec.Full.Epoch1.Shape)
    (host : HostBatches I B σ) (ext : Extensions I B σ)
    (inv : List Stage → I → B.Data → σ → Prop) (err : Stage → ℝ≥0∞) (closeErr : ℝ≥0∞)
    (i : I) (d : B.Data)
    (steps : ∀ st rest, st :: rest <:+ Stage.body →
      (guardedStep facts s host ext st).CompletesUpTo (inv (st :: rest)) (inv rest) (err st))
    (start : inv Stage.body i d (host.start i))
    (close : ∀ y, inv [] i d y →
      1 - closeErr ≤ @restSuccess B host.closeWire host.closeUniform (host.close i y) d) :
    1 - ((Stage.body.map err).sum + closeErr) ≤
      restSuccess (fullRemaining facts s host ext i) d :=
  Step.chain_completesUpTo (guardedStep facts s host ext) inv err Stage.body steps
    host.closeWire host.closeUniform (host.close i) closeErr i d (host.start i) start close

end BinaryJoltQed.Piop.Composition.Full.Schedule
