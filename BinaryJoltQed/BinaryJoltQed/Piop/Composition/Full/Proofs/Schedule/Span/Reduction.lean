import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.Span.Lift
import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.JoinSteps
import BinaryJoltQed.Piop.Composition.Full.Interface.Host.ReductionSpan
import BinaryJoltQed.Piop.Composition.Full.Interface.Span.Reduction
import BinaryJoltQed.Piop.Composition.Configured.Proofs.Zicclsm.Reduction
import BinaryJoltQed.Piop.Reduce.Cycles.Proofs.Security

/-!
# The cycle reduction's span certificate at its joint draw

The cycle reduction draws the member coefficients as one challenge that takes $1 + f$ ledger
rows: the native row and one row per family group with a claim
(`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs:310`, `:315-326`,
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/hosted.rs:124-131`). Its certificate is
therefore stated at the joint span (`jointSpan`): the member coefficients take the run of those
rows, and each later draw one row.

The span error of the joint draw is the sum of the errors of its rows
(`JointlyPricedBy.spanLedgerError_eq`): it is the error of one compressed row that charges the
summed error. So a certificate at the compressed rows is the span certificate at the joint span,
with the same total error per draw.

## Main definitions

* `ReductionHostRowsPriced`: the host batch's draws cost at most their ledger rows (unproved).
* `Schedule.ReductionBatchRuns`: the host's stage runs the cycle reduction (unproved).

## Main results

* `Schedule.Step.spanCheckedAt_ofScript_joint`: a script with a joint first draw, certified at
  errors no larger than the joint errors of its rows, is certified against a rest at any span
  map, at the joint span.
* `reduceCyclesRoundError_le_jointError`: the reduction's round errors are at most the joint
  errors of its rows.
* `Schedule.Step.spanCheckedAt_reduceCycles`: the cycle reduction's step, from the reduction's
  round-by-round soundness (`Reduce.Cycles.reduceCycles_round_by_round_sound`).
* `Schedule.HostBatches.reduceCycles_spanCheckedAt`: the host's stage `reduce.cycles`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor
open Router.Slots (Checked Errors)
open Ledger.Full (FullShape)
open Reduce.Cycles (TableView BatchShape MemberCoefficients reduceCycles reduceCyclesProtocolSpec
  reduceCyclesRoundError nativeShape familyShapes ConfiguredInput CyclesOutput inputLanguage
  outputLanguage)
open scoped ENNReal

variable {I : Type} {B : OracleBundle} {σ : Type} {admitted : Verifier.Admitted}

/-- **The host batch's draws cost at most their ledger rows.** After the member coefficients, the
cycle reduction runs the host batch: the batching coefficients and one challenge per Sum-check
round. This says that each of these draws has round error at most the error of its row of
`reductionHostEvents`.

This is not proved against the full ledger. The configured composition proves the same
pricing, as an equality, against its own ledger of `reduce.cycles`. Rust's draws:
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::verify_stream` (the
batching and the rounds). -/
def ReductionHostRowsPriced (view : TableView admitted B) (shape : BatchShape admitted)
    (full : FullShape) : Prop :=
  ∀ c : ChallengeNode oracleRoles
      ((Hosted.hostProtocolSpec (nativeShape view shape) (familyShapes view shape)).append
        fun _ => OracleProtocolSpec.done),
    reduceCyclesRoundError view shape ⟨.inr ⟨(), c.1⟩, c.2⟩ ≤
      ledgerError (reductionHostEvents full) _ c

/-- **The reduction's round errors are at most the joint errors of its rows.** The member
coefficients cost $1/|\mathbb{F}|$, at most the sum of the errors of the native and family rows
(`reduceCyclesRoundError_root_le`). The host batch's draws are bounded by `host`. -/
theorem reduceCyclesRoundError_le_jointError (view : TableView admitted B)
    (shape : BatchShape admitted) (full : FullShape)
    (host : ReductionHostRowsPriced view shape full) :
    ∀ c, reduceCyclesRoundError view shape c ≤
      jointError (reductionLeadEvents full) (reductionHostEvents full) (MemberCoefficients shape)
        ((Hosted.hostProtocolSpec (nativeShape view shape) (familyShapes view shape)).append
          fun _ => OracleProtocolSpec.done) c
  | ⟨.inl _, _⟩ => reduceCyclesRoundError_root_le view shape full
  | ⟨.inr ⟨_, m⟩, own⟩ => host ⟨m, own⟩

namespace Schedule

/-- **A script with a joint first draw gives a span certificate at the joint span.** The script's
first challenge takes all the rows of `lead`, and `rest` prices the rest exactly (`priced`). The
script keeps the committed data and is sound at errors no larger than the joint errors of its
rows (`cert`, `le`). Then its step is certified against a rest at any span map, with the first
challenge at the span of `lead`'s rows and every later draw at one row.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs:310`, `:315-326` (a joint draw) -/
theorem Step.spanCheckedAt_ofScript_joint {Y A : Type} {q : OracleProtocolSpec}
    [Choreo.HasUniformChallenges (OracleProtocolSpec.challenge A q)]
    (script : I → σ → Choreo .oracle (.base B) B Unit Unit Y (OracleProtocolSpec.challenge A q))
    (merge : σ → Y → σ) {lead rest : List Ledger.Full.Event} (i : I) (d : B.Data)
    {pre post : σ → Prop} {err : Errors (OracleProtocolSpec.challenge A q)}
    (priced : JointlyPricedBy lead rest A q) (keeps : ∀ x tr, ((script i x).eval d tr).2.2 = d)
    (cert : ∀ x, Checked (script i x) d (pre x) (fun y _ => post (merge x y)) err)
    (le : ∀ c, err c ≤ jointError lead rest A q c) :
    (Step.ofScript _ script merge).SpanCheckedAt (lead ++ rest)
      [⟨OracleProtocolSpec.challenge A q, jointSpan (ledgerNodes lead).length A q⟩] i d pre
      post where
  wire := RawStep.wireIs_ofScript _ script merge
  sound q' _ after w k _ x hk _ hw := by
    obtain rfl := eq_of_heq hw
    have own := checked_of_errors_le (cert x) fun c =>
      (le c).trans_eq (congrFun priced.spanLedgerError_eq c).symm
    have h := Router.Slots.Checked.bind_of_keeps own (keeps x)
      (k := fun y => k (merge x y)) fun y => hk (merge x y)
    rw [spanLedgerError_append (fun _ => q') (fun _ => w) priced.spanExactlyPricedBy] at h
    exact h

/-- **The cycle reduction's step is certified at its joint draw.** The step runs the reduction
on the input `inputOf i x` and merges its output. Its rows are `full.reductionEvents`, and the
member coefficients take $1 + f$ of them. Against a rest at any span map, the step is sound from
the reduction's input language to an end condition that gives its output language.

Why each premise is there:
* `logT`: the ledger shape has the admitted trace length, so the rows price the stage.
* `host`: the host batch's draws cost at most their rows.
* `start`, `finish`: the start condition follows from the input language, and the end condition
  gives the output language.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::draw_family`, `:310` (the native
draw), `:315-326` (the family call), `:380` (`verify_in`: the native draw with no family),
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/hosted.rs:124-131`
(the family draws) -/
theorem Step.spanCheckedAt_reduceCycles (view : TableView admitted B)
    (shape : BatchShape admitted) (full : FullShape) (inputOf : I → σ → ConfiguredInput view shape)
    (merge : σ → CyclesOutput view shape → σ) (i : I) (d : B.Data) {pre post : σ → Prop}
    (logT : admitted.logT = full.base.logT) (host : ReductionHostRowsPriced view shape full)
    (start : ∀ x, (inputOf i x, d) ∈ inputLanguage view shape → pre x)
    (finish : ∀ x y, post (merge x y) → (y, d) ∈ outputLanguage view shape) :
    (Step.ofScript (reduceCyclesProtocolSpec view shape)
        (fun i x => reduceCycles view shape (inputOf i x)) merge).SpanCheckedAt
      full.reductionEvents [⟨reduceCyclesProtocolSpec view shape,
        jointSpan (1 + (reductionFamilyCounts full).countP (· ≠ 0)) _ _⟩] i d pre post := by
  have sound := Reduce.Cycles.reduceCycles_round_by_round_sound view shape
  rw [Choreo.rbrSoundness_iff_uniformDraw] at sound
  have keeps x tr := Configured.reduceCycles_keeps_data (inputOf i x) d tr
  rw [← length_ledgerNodes_reductionLeadEvents]
  refine Step.spanCheckedAt_ofScript_joint _ merge i d
    (reductionEvents_jointlyPricedBy view shape full logT) keeps (fun x => ?_)
    (reduceCyclesRoundError_le_jointError view shape full host)
  refine Checked.of_sound sound (start x) fun tr h => ?_
  rw [← Prod.mk.eta (p := ((reduceCycles view shape (inputOf i x)).eval d tr).2), keeps x tr]
  exact finish x _ h

/-- **The host's stage runs the cycle reduction.** The stage `reduce.cycles` of the host's
batches is the reduction's script on the input `inputOf i x`, with its output merged by `merge`.

This is not proved: the host's batches are a field of the parts, and no module builds the stage
from the shape yet (as for `ReductionBatchHasShape`). Rust's stage:
`crates/binary-jolt-verifier/src/verifier/openings.rs:114` (`reduce::verify_stream`). -/
def ReductionBatchRuns (host : HostBatches I B σ) (view : TableView admitted B)
    (shape : BatchShape admitted) (inputOf : I → σ → ConfiguredInput view shape)
    (merge : σ → CyclesOutput view shape → σ) : Prop :=
  host.step .reduceCycles = Step.ofScript (reduceCyclesProtocolSpec view shape)
    (fun i x => reduceCycles view shape (inputOf i x)) merge

/-- **The host's stage `reduce.cycles` is certified at its joint draw.** Under
`ReductionBatchHasShape` and `ReductionBatchRuns`, this is `Step.spanCheckedAt_reduceCycles`.
The stage's one segment is that of `reductionRowSegments` at `reduce.cycles`: the reduction's
protocol at the joint span of $1 + f$ rows.
`crates/binary-jolt-verifier/src/verifier/openings.rs:114` (`reduce::verify_stream`) -/
theorem HostBatches.reduceCycles_spanCheckedAt (view : TableView admitted B)
    (shape : BatchShape admitted) (full : FullShape) (host : HostBatches I B σ)
    (inputOf : I → σ → ConfiguredInput view shape) (merge : σ → CyclesOutput view shape → σ)
    (i : I) (d : B.Data) {pre post : σ → Prop}
    (shaped : ReductionBatchHasShape view shape full host)
    (runs : ReductionBatchRuns host view shape inputOf merge)
    (priced : ReductionHostRowsPriced view shape full)
    (start : ∀ x, (inputOf i x, d) ∈ inputLanguage view shape → pre x)
    (finish : ∀ x y, post (merge x y) → (y, d) ∈ outputLanguage view shape) :
    (host.step .reduceCycles).SpanCheckedAt full.reductionEvents
      [⟨reduceCyclesProtocolSpec view shape,
        jointSpan (1 + (reductionFamilyCounts full).countP (· ≠ 0)) _ _⟩] i d pre post := by
  rw [runs]
  exact Step.spanCheckedAt_reduceCycles view shape full inputOf merge i d shaped.logT priced
    start finish

end Schedule

end BinaryJoltQed.Piop.Composition.Full
