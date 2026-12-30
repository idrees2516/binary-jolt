import BinaryJoltQed.Piop.Composition.Configured.Defs.Arithmetic
import BinaryJoltQed.Piop.Composition.Defs.Arithmetic
import BinaryJoltQed.Piop.Composition.Defs.SampledArithmetic
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Batches
import BinaryJoltQed.Piop.Integer.Proofs.Single
import BinaryJoltQed.Piop.Integer.Records.Proofs.Admission.Plan
import BinaryJoltQed.Piop.Integer.Records.Proofs.DrawTests

/-!
# The honest BitZ front and the sparse draw

Each prime source supplies a fitting modular query on the committed sheets.
The one-level argument has an empty auxiliary family. A longer argument appends
the actual auxiliary message, retaining the sheets as the first component.
-/

namespace BinaryJoltQed.Piop.Composition

open Interactive Interaction OracleComp Integer Integer.Records Spec
open private Integer.terminal_complete Integer.finish_eval
  from BinaryJoltQed.Piop.Integer.Proofs.Single
open private Integer.Records.acceptedPlan
  from BinaryJoltQed.Piop.Integer.Records.Proofs.Selected.Packing

variable {spec : OracleProtocolSpec} {stage : IntegerStage}

/-- The modular query fits every level and the original data remains available. -/
private structure PrefixCorrect (stage : IntegerStage)
    (first : Choreo.OracleScript stage.Stage stage.bundle
      (stage.Stage × BitQuery stage.plan.system) stage.bundle spec) : Prop where
  /-- The query is true on the returned data. -/
  perfect : Choreo.PerfectlyComplete first
    {i | i.1 ∈ stage.inputLanguage} {o | o.1 ∈ stage.queryLanguage}
  /-- The returned data is the input commitment. -/
  kept : ∀ earlier data tr, ((first earlier).eval data tr).2.2 = data

/-- The fixed prime of a rank fits every level whose largest row exponent is one more than it. -/
private theorem fixed_admits (stage : IntegerStage) (rank : Fin 12)
    (rows : stage.levels.maxRowLog = rank.val + 1) :
    stage.levels.AdmitsSource (fixedSource rank) := by
  change fixedPrimeAt rank < 2 ^ (128 - stage.levels.maxRowLog)
  rw [rows]
  exact (show ∀ r, fixedPrimeAt r < modulusHighAt r by decide) rank

/-- The fixed source has zero abort probability. -/
private theorem fixed_prefix (stage : IntegerStage) (rank : Fin 12)
    (rows : stage.levels.maxRowLog = rank.val + 1) :
    PrefixCorrect stage (stage.modularPrefix (fixedSource rank)) := by
  refine ⟨perfect_of_uniform _ _ _
    (prefix_complete stage (fixedSource rank) (fixed_admits stage rank rows)), ?_⟩
  intro earlier data tr
  exact (frontContext_bitzFront_preserves _ (StageProof.context stage)
    (fixedSource rank) earlier data tr).1

/-- The ideal draw only ranges over primes below the row-dependent modulus threshold. -/
private theorem sampled_prefix (stage : IntegerStage) (rank : Fin 12) (choice : Fin 5)
    (rows : stage.levels.maxRowLog = rank.val + 1) :
    PrefixCorrect stage ((StageProof.context stage).idealBitzFront (idealInterval rank choice)) := by
  have fit : stage.levels.AdmitsInterval (idealInterval rank choice) := by
    change modulusHighAt rank ≤ 2 ^ (128 - stage.levels.maxRowLog)
    rw [rows]
    exact le_rfl
  refine ⟨StageProof.ideal_complete stage _ fit, ?_⟩
  intro earlier data tr
  exact (frontContext_idealBitzFront_preserves _ (StageProof.context stage)
    (idealInterval rank choice) earlier data tr).1

/-- **The modular prefix is complete up to an error and keeps the committed data.** Under
uniformly random verifier challenges, an honest run of `first` from a statement and data in the
stage's input language ends in the query language, except with probability at most `err`; and
every run returns the input commitment unchanged. With `err = 0` this is the completeness part
of `PrefixCorrect`. -/
structure PrefixWithin (stage : IntegerStage) [Choreo.HasUniformChallenges spec]
    (first : Choreo.OracleScript stage.Stage stage.bundle
      (stage.Stage × BitQuery stage.plan.system) stage.bundle spec) (err : ENNReal) : Prop where
  /-- The query is true on the returned data, except with probability at most `err`. -/
  within : (Choreo.oracleReduction first).completeness
    (.ofStateless ⟨Choreo.uniformDraw spec⟩)
    {input | input.1 ∈ stage.inputLanguage} {output | output.1 ∈ stage.queryLanguage} err
  /-- The returned data is the input commitment. -/
  kept : ∀ earlier data tr, ((first earlier).eval data tr).2.2 = data

/-- **The modular prefix with Rust's prime sampler fails only when the sampler aborts.** For a
plan whose largest row exponent is one more than its rank, and for every lane cursor at which
the prime phase starts, the prefix with the plan's prime source `sampledSource` is complete with
error the probability that one run of the sampler aborts (`primeAbortProbability`; zero for a
fixed prime), and keeps the committed data. The meter enters only through that probability, so
no bound on the cursor or on the meter's allowance is assumed.
`crates/binary-jolt-verifier/src/bitz/prime/sampler.rs::sample` -/
theorem sampled_prefix_within (stage : IntegerStage) (plan : Spec.BitzPlan) (cursor : LaneCursor)
    (rows : stage.levels.maxRowLog = plan.rank.val + 1) :
    PrefixWithin stage (stage.modularPrefix (sampledSource plan stage.plan.system cursor))
      (primeAbortProbability (sampledSource plan stage.plan.system cursor)) := by
  have fit : stage.levels.AdmitsSource (sampledSource plan stage.plan.system cursor) := by
    unfold sampledSource
    split
    · exact fixed_admits stage plan.rank rows
    · change modulusHighAt plan.rank ≤ 2 ^ (128 - stage.levels.maxRowLog)
      rw [rows]
      exact le_rfl
  refine ⟨prefix_complete stage _ fit, fun earlier data tr => ?_⟩
  exact (frontContext_bitzFront_preserves _ (StageProof.context stage) _ earlier data tr).1

variable {first : Choreo.OracleScript stage.Stage stage.bundle
    (stage.Stage × BitQuery stage.plan.system) stage.bundle spec}

/-- A one-level front returns the same sheets and true claims for the empty auxiliary family. -/
private theorem single_complete (correct : PrefixCorrect stage first)
    (single : stage.levels.nonterminalCount = 0) (earlier : stage.Stage)
    (data : stage.bundle.Data) (valid : (earlier, data) ∈ stage.inputLanguage)
    {phases : PhaseMap (stage.singleProtocolSpec spec)}
    {next : stage.Stage × stage.Split → Batches stage.bundle}
    (continueWith : ∀ out, (out, data, fun _ => false) ∈ stage.outputLanguage →
      (next out).CompleteAt data) :
    (Batches.step ((first earlier).bind (stage.singleChecks single)) phases next).CompleteAt data := by
  refine Batches.complete_step fun o ho => ?_
  obtain ⟨accepted, reported⟩ :=
    (correct.perfect.bind (Integer.terminal_complete stage single)) (earlier, data) () valid o ho
  have preserved (tr : OracleTranscript (stage.singleProtocolSpec spec)) :
      (((first earlier).bind (stage.singleChecks single)).eval data tr).2.2 = data := by
    obtain ⟨left, right, rfl⟩ : ∃ l r, Generic.Transcript.append spec
        (fun _ => logicalArgumentProtocolSpec stage.levels stage.sources) l r = tr :=
      ⟨_, _, Generic.Transcript.append_split _ _ tr⟩
    rw [Choreo.eval_bind]
    exact (single_checks_erase stage single _ _ (fun _ => false) right).2.2.trans
      (correct.kept earlier data left)
  have same : o.2.1.1.2 = data :=
    (congrArg Prod.snd (Choreo.jointRunAux_claim_eq_evalClaim
      ((first earlier).bind (stage.singleChecks single)) () data true o ho)).trans (preserved o.1)
  change (o.2.1.1.1, o.2.1.1.2) ∈ stage.singleLanguage at reported
  refine ⟨accepted, ?_⟩
  rw [same] at reported ⊢
  exact continueWith _ ((single_language_exact stage single _ data _).mpr reported)

/-- A multilevel front returns the original commitment with its new auxiliary payload. -/
private theorem multiple_complete (correct : PrefixCorrect stage first) (earlier : stage.Stage)
    (data : stage.bundle.Data) (valid : (earlier, data) ∈ stage.inputLanguage)
    {phases : PhaseMap (configuredProtocolSpec stage.levels stage.sources spec)}
    {next : stage.Stage × stage.Split → Batches stage.extended}
    (continueWith : ∀ out payload, (out, data, payload) ∈ stage.outputLanguage →
      (next out).CompleteAt (data, payload)) :
    (Batches.step ((first earlier).bind stage.finishFront) phases next).CompleteAt data := by
  refine Batches.complete_step fun o ho => ?_
  have finish : Choreo.PerfectlyComplete stage.finishFront
      {i | i.1 ∈ stage.queryLanguage} {result | result.1 ∈ stage.outputLanguage} :=
    (partials_complete stage).bind (exponentChecks_complete stage)
  obtain ⟨accepted, reported⟩ := (correct.perfect.bind finish) (earlier, data) () valid o ho
  have preserved (tr : OracleTranscript (configuredProtocolSpec stage.levels stage.sources spec)) :
      (((first earlier).bind stage.finishFront).eval data tr).2.2.1 = data := by
    obtain ⟨left, right, rfl⟩ : ∃ l r, Generic.Transcript.append spec
        (fun _ => configuredPayloadProtocolSpec stage.levels stage.sources) l r = tr :=
      ⟨_, _, Generic.Transcript.append_split _ _ tr⟩
    obtain ⟨payload, rest⟩ := right
    rw [Choreo.eval_bind]
    simp only [correct.kept]
    erw [Integer.finish_eval stage _ data payload rest]
    simp only [IntegerStage.openPartials, Choreo.eval_check, Integer.eval_keepOracles, OracleMap.id]
  have same : o.2.1.1.2.1 = data :=
    (congrArg Prod.fst (congrArg Prod.snd (Choreo.jointRunAux_claim_eq_evalClaim
      ((first earlier).bind stage.finishFront) () data true o ho))).trans (preserved o.1)
  have extended : o.2.1.1.2 = (data, o.2.1.1.2.2) := Prod.ext same rfl
  change (o.2.1.1.1, o.2.1.1.2) ∈ stage.outputLanguage at reported
  refine ⟨accepted, ?_⟩
  rw [extended] at reported ⊢
  exact continueWith _ _ reported

/-- The sparse draw accepts and preserves data even when it has no coordinates. -/
private theorem sparse_complete {bundle : OracleBundle} (data : bundle.Data) (count : ℕ)
    (earlier : Unit) (phases : PhaseMap (sparseDrawProtocolSpec count))
    (next : SparseOutput Unit count → Batches bundle)
    (continueWith : ∀ out, (next out).CompleteAt data) :
    (Batches.applyBatch (sparseDraw Unit bundle count) earlier phases next).CompleteAt data := by
  have complete := DrawProof.complete (Stage := Unit) (bundle := bundle) (n := count)
    (L := {x | x.2 = data}) (K := {x | (next x.1).CompleteAt x.2})
    (by
      intro _ d same draws
      change d = data at same
      subst d
      exact continueWith _)
  refine Batches.complete_step ?_
  exact complete (earlier, data) () rfl

namespace Configured.LivePlan

variable {shape : Spec.Shape} {inst : Instance shape} (live : Configured.LivePlan inst)

/-- The exponent levels use the same row bound that selected the prime table. -/
private theorem prime_rows : live.front.stage.levels.maxRowLog = live.plan.rank.val + 1 := by
  have valid := inst.admitted.bitzPlanValid
  rw [(acceptedFields inst).1, Integer.Records.acceptedPlan inst, live.selected] at valid
  exact Admission.selected_rank valid live.recovered

/-- Every live plan reaches the sparse members with true split claims on the supplied sheets. -/
theorem arithmetic_complete
    (single : live.front.levels.nonterminalCount = 0 → (split : live.front.stage.Split) →
      SparseOutput Unit (live.front.stage.sparseShape split).drawCount → Batches (original shape))
    (multiple : live.front.levels.nonterminalCount ≠ 0 → (split : live.front.stage.Split) →
      SparseOutput Unit (live.front.stage.sparseShape split).drawCount →
        Batches live.front.stage.extended)
    (sheets : Witness shape) (valid : ((), sheets) ∈ live.front.stage.inputLanguage)
    (one : ∀ h split prologue,
      (((), split), sheets, fun _ => false) ∈ live.front.stage.outputLanguage →
      (single h split prologue).CompleteAt sheets)
    (many : ∀ h split prologue payload,
      (((), split), sheets, payload) ∈ live.front.stage.outputLanguage →
      (multiple h split prologue).CompleteAt (sheets, payload)) :
    (live.arithmetic single multiple).CompleteAt sheets := by
  have fixed := fixed_prefix live.front.stage live.plan.rank live.prime_rows
  have sampled := fun choice => sampled_prefix live.front.stage live.plan.rank choice live.prime_rows
  unfold arithmetic
  dsimp only
  split
  · rename_i terminal
    cases live.plan.prime with
    | fixed =>
      refine single_complete fixed terminal () sheets valid fun out claims => ?_
      refine sparse_complete (bundle := live.front.stage.bundle) sheets _ out.1 _
        (single terminal out.2) ?_
      exact fun prologue => one terminal out.2 prologue claims
    | sampled choice =>
      refine single_complete (sampled choice) terminal () sheets valid fun out claims => ?_
      refine sparse_complete (bundle := live.front.stage.bundle) sheets _ out.1 _
        (single terminal out.2) ?_
      exact fun prologue => one terminal out.2 prologue claims
  · rename_i nonterminal
    cases live.plan.prime with
    | fixed =>
      refine multiple_complete fixed () sheets valid fun out payload claims => ?_
      refine sparse_complete (bundle := live.front.stage.extended) (sheets, payload) _ out.1 _
        (multiple nonterminal out.2) ?_
      exact fun prologue => many nonterminal out.2 prologue payload claims
    | sampled choice =>
      refine multiple_complete (sampled choice) () sheets valid fun out payload claims => ?_
      refine sparse_complete (bundle := live.front.stage.extended) (sheets, payload) _ out.1 _
        (multiple nonterminal out.2) ?_
      exact fun prologue => many nonterminal out.2 prologue payload claims

end Configured.LivePlan

end BinaryJoltQed.Piop.Composition
