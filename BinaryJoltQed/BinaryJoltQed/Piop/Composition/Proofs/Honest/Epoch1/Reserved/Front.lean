import BinaryJoltQed.Piop.Composition.Epoch1.Complete.Reserved
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Arithmetic
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.PrefixData

/-!
# The honest BitZ front and the sparse draw with an M reservation

The reserved branch reuses the epoch-5 fronts and the epoch-5 sparse draw. The front draws its
prime with Rust's sampler, so its honest run succeeds except when the sampler aborts. The front
proof composes the modular prefix of `sampled_prefix_within` with the perfectly complete epoch-5
tails. The sparse draw is `DrawProof.complete`.

## Main results

* `front_within`: `FrontWithin`.
* `sparsePrologue_passes`: `SparseProloguePasses`.
-/

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness

open Interactive Interaction OracleComp Integer
open CrossingRegistration.IntegerHost
open private Integer.terminal_complete from BinaryJoltQed.Piop.Integer.Proofs.Single

/-- **Success for a weaker output relation.** If every accepted run of `s` whose output lies in
`rel` also has its output in `rel'`, the honest success probability for `rel'` is at least the one
for `rel`. -/
theorem honestSuccess_mono {Mid : OracleBundle} {c : Choreo.OracleScope} {P Q B : Type}
    {p : OracleProtocolSpec} (s : Choreo .oracle c Mid P Q B p) (draw : Choreo.Draw p) (w : P)
    (d : c.bundle.Data) (ok : Bool) {rel rel' : Set ((B × Mid.Data) × Q)}
    (h : ∀ obs ∈ support (s.jointRunAux w d ok), obs.2.2 = some obs.2.1.1 →
      obs.2.1 ∈ rel → obs.2.1 ∈ rel') :
    honestSuccess s draw w d ok rel ≤ honestSuccess s draw w d ok rel' := by
  unfold honestSuccess
  exact prEvent_mono_of_support _ _ _ fun o ho accepted =>
    ⟨accepted.1, h o (support_simulateQ_subset _ _ ho) accepted.1 accepted.2⟩

section Prefix

variable (stage : IntegerStage) (source : PrimeSource) {err : ENNReal}
    (within : PrefixWithin stage (stage.modularPrefix source) err)
    (earlier : stage.Stage) (data : stage.bundle.Data)
    (valid : (earlier, data) ∈ stage.inputLanguage)

include within valid in
/-- A one-level front succeeds unless its prefix fails, with true claims for the split. -/
private theorem single_within (one : stage.levels.nonterminalCount = 0)
    (u : Choreo.UniformChallenges
      (stage.singleProtocolSpec (bitzFrontProtocolSpec source stage.plan.system))) :
    1 - err ≤ honestSuccess (stage.singleFront one source earlier) u.draw () data true
      {y | (y.1.1, (FrontOracles.single stage one).extend y.1.2) ∈ stage.outputLanguage} := by
  have complete := complete_bind_perfect within.within (Integer.terminal_complete stage one)
  calc 1 - err ≤ honestSuccess (stage.singleFront one source earlier) (Choreo.uniformDraw _) ()
        data true {o | o.1 ∈ stage.singleLanguage} :=
      (complete_iff_honestSuccess _ _ _ _ _).mp complete (earlier, data) () valid
    _ = honestSuccess (stage.singleFront one source earlier) u.draw () data true
        {o | o.1 ∈ stage.singleLanguage} := honestSuccess_uniform _ _ _ _ _ _ _
    _ ≤ _ := honestSuccess_mono _ _ _ _ _ fun obs _ _ reported => by
      simp only [Set.mem_ofPred_eq, FrontOracles.single_extend]
      exact (single_language_exact stage one _ _ _).mpr reported

include within valid in
/-- A multilevel front succeeds unless its prefix fails, checked on the auxiliary payload. -/
private theorem multiple_within (many : stage.levels.nonterminalCount ≠ 0)
    (u : Choreo.UniformChallenges (configuredProtocolSpec stage.levels stage.sources
      (bitzFrontProtocolSpec source stage.plan.system))) :
    1 - err ≤ honestSuccess (stage.bitzFront source earlier) u.draw () data true
      {y | (y.1.1, (FrontOracles.multiple stage).extend y.1.2) ∈ stage.outputLanguage} := by
  have finish : Choreo.PerfectlyComplete stage.finishFront
      {i | i.1 ∈ stage.queryLanguage} {o | o.1 ∈ stage.outputLanguage} :=
    (partials_complete stage).bind (exponentChecks_complete stage)
  have complete := complete_bind_perfect within.within finish
  calc 1 - err ≤ honestSuccess (stage.bitzFront source earlier) (Choreo.uniformDraw _) ()
        data true {o | o.1 ∈ stage.outputLanguage} :=
      (complete_iff_honestSuccess _ _ _ _ _).mp complete (earlier, data) () valid
    _ = honestSuccess (stage.bitzFront source earlier) u.draw () data true
        {o | o.1 ∈ stage.outputLanguage} := honestSuccess_uniform _ _ _ _ _ _ _
    _ ≤ _ := honestSuccess_mono _ _ _ _ _ fun obs _ _ reported => by
      simp only [Set.mem_ofPred_eq, FrontOracles.multiple_extend many]
      exact reported

end Prefix

/-- **The honest BitZ front succeeds unless the prime sampler aborts.** Under uniform
challenges the selected front, on sheets in its input language, accepts, keeps the sheets and
returns true split claims, except with the abort probability of the plan's prime source.

The proof splits on the level count, as `SparseReport.selected` does. Each branch composes the
modular prefix of `sampled_prefix_within`, whose error is the abort probability, with a
perfectly complete epoch-5 tail:
* `Integer.terminal_complete` and `single_language_exact` finish a single level.
* `partials_complete` and `exponentChecks_complete` finish several levels.
`sampled_prefix_within` needs `levels.maxRowLog = plan.rank + 1`, which
`Admission.selected_rank` derives from `arithmetic.recovered` and the admitted plan. The kept
sheets come from `SparseReport.first_original`, which holds on every transcript.
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic_stream` -/
theorem front_within : FrontWithin := by
  intro input valid arithmetic data honest
  dsimp only
  let stage := (input.front valid arithmetic).stage
  let succeeds := fun (err : ENNReal) (reader : SparseReport.Reader stage) =>
    1 - err ≤ honestSuccess reader.first reader.moves.uniform.draw () data true
      {y | (y.1.1, reader.queries.extend y.1.2) ∈ stage.outputLanguage}
  suffices output : succeeds (primeAbortProbability
      (sampledSource arithmetic.plan stage.plan.system input.cursor))
      (SparseReport.selected input valid arithmetic) by
    refine le_trans output (honestSuccess_mono _ _ _ _ _ fun obs ho _ reported => ⟨?_, reported⟩)
    rw [Choreo.jointRunAux_claim_eq_evalClaim (SparseReport.selected input valid arithmetic).first
      () data true obs ho]
    exact SparseReport.first_original (input := input) (valid := valid)
      (arithmetic := arithmetic) data obs.1
  have admitted : Spec.bitzPlanAdmitted input.frame.header.integerCapacity (some arithmetic.plan) :=
    decide_eq_true arithmetic.chosen
  have rows : stage.levels.maxRowLog = arithmetic.plan.rank.val + 1 :=
    Records.Admission.selected_rank admitted arithmetic.recovered
  have within := sampled_prefix_within stage arithmetic.plan input.cursor rows
  have fixed (prime : arithmetic.plan.prime = .fixed) :
      sampledSource arithmetic.plan stage.plan.system input.cursor =
        fixedSource arithmetic.plan.rank := by
    simp only [sampledSource, prime]
  have sampled (choice : Fin 5) (prime : arithmetic.plan.prime = .sampled choice) :
      sampledSource arithmetic.plan stage.plan.system input.cursor =
        .sampled (idealInterval arithmetic.plan.rank choice)
          (sampledWork arithmetic.plan stage.plan.system input.cursor) := by
    simp only [sampledSource, prime]
  by_cases one : arithmetic.levels.nonterminalCount = 0
  · simp only [SparseReport.selected, dite_eq_left one]
    cases prime : arithmetic.plan.prime with
    | fixed =>
      rw [fixed prime] at within ⊢
      exact single_within stage _ within () data honest one _
    | sampled choice =>
      rw [sampled choice prime] at within ⊢
      exact single_within stage _ within () data honest one _
  · simp only [SparseReport.selected, dite_eq_right one]
    cases prime : arithmetic.plan.prime with
    | fixed =>
      rw [fixed prime] at within ⊢
      exact multiple_within stage _ within () data honest one _
    | sampled choice =>
      rw [sampled choice prime] at within ⊢
      exact multiple_within stage _ within () data honest one _

/-- **The sparse draw passes.** It accepts every draw and keeps the oracle data. This is the
epoch-5 lemma `DrawProof.complete` at a single input pair.
`crates/binary-jolt-verifier/src/bitz/sparse.rs::SparsePrologue::verify` -/
theorem sparsePrologue_passes : SparseProloguePasses := by
  intro Stage B count earlier data
  refine Integer.Records.DrawProof.complete (Stage := Stage) (bundle := B) (n := count)
    (L := {x | x = (earlier, data)})
    (K := {y | ∃ draws, y = (Integer.Records.updateOutput earlier count draws, data)}) ?_
  intro stage oracles input draws
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj input
  exact ⟨draws, rfl⟩

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness
