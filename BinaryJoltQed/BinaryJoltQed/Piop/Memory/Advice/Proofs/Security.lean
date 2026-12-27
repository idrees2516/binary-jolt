import BinaryJoltQed.Exec.Committed
import BinaryJoltQed.Piop.Field
import BinaryJoltQed.Piop.Memory.Advice.Defs.Admitted
import BinaryJoltQed.Piop.Memory.Bytecode.Proofs.Host.Composition
import BinaryJoltQed.Piop.Memory.Fold.Proofs
import BinaryJoltQed.Piop.Router.Cycles.Proofs.OpeningValues

/-!
# Completeness and soundness of the advice reduction

This file proves that the advice reduction (`protocol`) is complete and round-by-round sound.
A prover who sends a false advice evaluation $e$ must pass $w$ Sum-check rounds from a false
claim, then send column values that fit the terminal check, then fold them into the true
partials at a random column coordinate. Each round challenge lets it through with probability at
most $2/q$, and the column draw with probability at most $1/q$.

## Main statements

* `adviceSummand_initial_iff`: the first Sum-check claim is true exactly when $e$ is the true
  advice evaluation.
* `adviceSummand_terminal_iff`: the last Sum-check claim is true exactly when it is the terminal
  value at the true column values.
* `advice_path_error_le`: the errors along any execution sum to at most $(1 + 2w)/2^{128}$.
* `advice_complete`: completeness with error 0.
* `advice_round_by_round_sound`: round-by-round soundness with the error `adviceRoundError`.
* `advice_knowledge_sound`: round-by-round knowledge soundness with the same error.

The three security statements take a `CheckedConfig`, so they hold only for regions, round counts
and address widths that Rust accepts. The proofs work for any configuration.

The soundness bound concerns the output language, which asks for the verifier's local checks and
true partials. A prover can pass the local checks alone more often. A later opening checks the
partials.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Memory.Advice

open scoped ENNReal NNReal Interactive.Choreo.ProtocolNotation
open CPoly Interactive Interaction OracleComp PFunctor FreeM Sumcheck
open BinaryJoltQed.Protocol BinaryJoltQed.Verifier.Transcript
open EvalContext (mleAt)
open Memory.Bytecode (quadraticCodec)
open Memory.Bytecode.HostComposition

attribute [local instance] fieldComparison lawfulFieldComparison

variable (config : AdviceConfig)

/-! ## Tables at a vertex and at a point -/

/-- At a Boolean vertex, a table with no fixed coordinate reads its entry. -/
private theorem table_vertex {n : ℕ} (t : Fin (2 ^ n) → F128) (v : Fin n → Fin 2) :
    (Spartan.restrictTable t [] n (Nat.zero_add _)).eval ((![0, 1] : Fin 2 → F128) ∘ v) =
      t (finFunctionFinEquiv v) := by
  have hgrid : (![0, 1] : Fin 2 → F128) ∘ v = fun i => ((v i : ℕ) : F128) := by
    funext i
    rw [Function.comp_apply]
    generalize v i = b
    fin_cases b <;> simp
  rw [hgrid, Spartan.eval_restrictTable_boolean, Spartan.columnPoint_nil,
    CompPoly.CMlPolynomialEval.eval_ofFn_boolean]

/-- With every word variable fixed, a restricted table is its extension at the word point. -/
private theorem eval_fixed (fixed : FixedWords config 0)
    (t : Fin (2 ^ config.region.logWords) → F128) :
    (Spartan.restrictTable t fixed.val 0 fixed.property).eval Fin.elim0 =
      mleAt (wordPoint fixed) t := by
  have hPoint : (Spartan.columnPoint fixed.val (Fin.elim0 : Fin 0 → F128) :
      Fin config.region.logWords → F128) = wordPoint fixed := by
    funext i
    have hi : i.val < fixed.val.length := by
      rw [show fixed.val.length = config.region.logWords by simpa using fixed.property]
      exact i.isLt
    simp [Spartan.columnPoint, wordPoint, List.getD, hi]
  rw [Spartan.eval_restrictTable_zero, hPoint, Router.Cycles.eval_table_eq_mleAt]

/-- The extension of a word lift splits into the slot part and the row part of the point: it is
the lane sum of the column extensions at the row part. -/
private theorem mleAt_wordLift (data : config.Oracle.Data) (p : Fin 6 → F128) (bitCount : ℕ)
    (u : Fin config.region.logWords → F128) :
    mleAt u (wordLift config data p bitCount) =
      laneSum (slotPart u) p bitCount (columnAt config data (rowPart u)) := by
  let cell : Fin (2 ^ 2) → Fin (2 ^ config.region.logRows) → F128 := fun s r =>
    ∑ b : Fin (2 ^ 6), if b.val < bitCount then
      Protocol.eq p (bits b) * config.table data r (column s b) else 0
  have hsplit : mleAt u (wordLift config data p bitCount) =
      Exec.BooleanTable.extension (BooleanTable.ofTwo 2 config.region.logRows cell) u := rfl
  rw [hsplit, Exec.extension_ofTwo]
  simp only [mleAt, laneSum, columnAt, cell, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : b.val < bitCount
  · simp only [hb, ite_true]
    exact Finset.sum_congr rfl fun _ _ => by unfold slotPart rowPart; ring
  · simp [hb]

/-! ## The first and last Sum-check claims -/

/-- **The first Sum-check claim is the advice evaluation.** Before any round, the claim that the
summand sums to $e$ over the cube holds exactly when $e$ is the true advice evaluation
(`adviceEvalAt`). The sum of $g$ over the cube is the sum of the two table products by definition
of the multilinear extension.

`crates/binary-jolt-verifier/src/advice/reduction.rs::instance` -/
theorem adviceSummand_initial_iff (aRam : Fin config.logKRam → F128) (p : Fin 6 → F128)
    (e : F128) (data : config.Oracle.Data) :
    ((e, initialWords config), data) ∈
        (adviceSummand config aRam p).language ![0, 1] config.region.logWords ↔
      e = adviceEvalAt config aRam p data := by
  refine ((adviceSummand config aRam p).mem_language ![0, 1] e (initialWords config) data).trans ?_
  change (∑ v : Fin config.region.logWords → Fin 2,
    (productPolynomial config (summandFactors config aRam p data)
      (initialWords config)).eval ((![0, 1] : Fin 2 → F128) ∘ v)) = e ↔ _
  rw [eq_comm]
  refine iff_of_eq (congrArg (e = ·) ?_)
  unfold adviceEvalAt
  refine Fintype.sum_equiv finFunctionFinEquiv _ _ fun v => ?_
  rw [productPolynomial, CMvPolynomial.eval_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [CMvPolynomial.eval_mul, initialWords, table_vertex, table_vertex]

/-- **The last Sum-check claim is the terminal value.** With every word variable fixed to the
point $u$, the claim $c$ about the summand holds exactly when $c$ is `terminalValue` at $u$ and
at the true column values at the row part of $u$ (`columnAt`). The extension of a word lift at
$u$ splits into the slot part and the row part of $u$, which gives the lane sum.

`crates/binary-jolt-verifier/src/advice/reduction.rs::finish` -/
theorem adviceSummand_terminal_iff (aRam : Fin config.logKRam → F128) (p : Fin 6 → F128)
    (c : F128) (fixed : FixedWords config 0) (data : config.Oracle.Data) :
    ((c, fixed), data) ∈ (adviceSummand config aRam p).language ![0, 1] 0 ↔
      c = terminalValue config aRam p (wordPoint fixed)
        (columnAt config data (rowPart (wordPoint fixed))) := by
  refine ((adviceSummand config aRam p).mem_language_zero ![0, 1] c fixed data).trans ?_
  rw [eq_comm]
  refine iff_of_eq (congrArg (c = ·) ?_)
  change (productPolynomial config (summandFactors config aRam p data) fixed).eval Fin.elim0 = _
  simp only [productPolynomial, Fin.sum_univ_two, CMvPolynomial.eval_add,
    CMvPolynomial.eval_mul, eval_fixed, summandFactors, Matrix.cons_val_zero, Matrix.cons_val_one,
    mleAt_wordLift, terminalValue]

section Stages

/-! ## The stages after the evaluation -/

variable {R : Type} (carried : R → F128 → config.Oracle.Data → Prop)

/-- The last stage: the prover sends the column values, the verifier checks the terminal value,
draws the column point and folds the values into the partials. -/
private def reportColumns (statement : InputStatement config R) (e : F128) :
    Choreo.OracleScript (F128 × FixedWords config 0) config.Oracle (OutputStatement config R)
      config.Oracle columnsProtocolSpec Unit Unit :=
  protocol
    input (c, u), oracles table
    prover sends values : Fin 256 → F128 := columnAt config table (rowPart (wordPoint u))
    verifier checks "advice terminal" :
      c = terminalValue config statement.aRam statement.p (wordPoint u) values
    verifier sends challenge columnPoint : Fin 8 → F128
    output ⟨statement, e, columnPoint, rowPart (wordPoint u),
      Fold.columnPartials values (columnPoint 7)⟩, oracles table

/-- **The advice batch after its evaluation message**: the Sum-check rounds from the claimed
evaluation $e$, then the last stage, which reports the column partials. The batch is the
message $e$ followed by this script, so a proof about one run of the batch reads its tail here.
`crates/binary-jolt-verifier/src/advice/reduction.rs::verify_stream` -/
def afterEvaluation (statement : InputStatement config R) (e : F128) :
    Stage config.Oracle (OutputStatement config R)
      (FreeM.append (quadraticCodec.sumcheckProtocolSpec config.region.logWords) fun _ =>
        columnsProtocolSpec) :=
  ((adviceSummand config statement.aRam statement.p).sumcheckWith ![0, 1] quadraticCodec
    config.region.logWords Unit (e, initialWords config)).bind (reportColumns config statement e)

/-- Fixing word variables leaves the committed data unchanged. -/
private theorem fixOracles_data (aRam : Fin config.logKRam → F128) (p : Fin 6 → F128) :
    ∀ {k : ℕ} (r : Fin k → F128) (d : config.Oracle.Data),
      ((adviceSummand config aRam p).fixOracles r).f d = d
  | 0, _, _ => rfl
  | _ + 1, r, d => fixOracles_data aRam p (Fin.tail r) d

/-- **The advice batch's Sum-check rounds keep the committed data.** On every starting claim and
transcript, the rounds return the data they started from: the rounds only fix word
variables, which leaves the committed table unchanged. -/
theorem sumcheck_data (aRam : Fin config.logKRam → F128) (p : Fin 6 → F128)
    (start : F128 × (adviceSummand config aRam p).Stmt config.region.logWords)
    (d : (Choreo.OracleScope.base
      ((adviceSummand config aRam p).Oracle config.region.logWords)).bundle.Data)
    (tr : OracleTranscript (quadraticCodec.sumcheckProtocolSpec config.region.logWords)) :
    (((adviceSummand config aRam p).sumcheckWith ![0, 1] quadraticCodec config.region.logWords
      Unit start).eval d tr).2.2 = d := by
  rw [Summand.eval_sumcheckWith, Summand.eval_sumcheck_data]
  exact fixOracles_data config aRam p _ d

/-! ## Soundness of the stages -/

/-- **The last stage is sound.** From a false last Sum-check claim, the output holds with
probability at most $1/q$. The output holds when the verifier's local checks pass and the
partials are true. Column values that pass the terminal check differ from the true ones, so the
column draw makes their partials false except with probability $1/q$. The local checks alone do
not catch this: a later opening checks the partials. If the record does not hold with $e$, the
output is false. -/
private theorem report_sound (statement : InputStatement config R) (e : F128)
    (x : F128 × FixedWords config 0) (d : config.Oracle.Data) :
    SoundAt columnDrawError
      ((x, d) ∈ (adviceSummand config statement.aRam statement.p).language ![0, 1] 0 ∧
        carried statement.record e d)
      (Valid (reportColumns config statement e x) d
        fun out d' => (out, d') ∈ outputLanguage config carried) := by
  obtain ⟨c, u⟩ := x
  by_cases hcarried : carried statement.record e d
  swap
  · exact SoundAt.direct fun tr h => (hcarried (by
      obtain ⟨values, point, ⟨⟩⟩ := tr
      exact h.2.1)).elim
  let truth := columnAt config d (rowPart (wordPoint u))
  let terminal := terminalValue config statement.aRam statement.p (wordPoint u)
  refine RBRSoundnessTree.toRbrSoundnessUsing _ _ _ _ _ fun _ hFalse =>
    .messageKeep fun values => .oracleChallenge (fun point : Fin 8 → F128 =>
      c = terminal values ∧
        Fold.columnPartials values (point 7) = Fold.columnPartials truth (point 7))
      (fun _ => ?_) fun point => .done fun hNot hAccept => hNot
        ⟨of_decide_eq_true (hAccept.1 ⟨"advice terminal", _⟩ (List.mem_cons_self ..)),
          hAccept.2.2⟩
  have hWrong : c ≠ terminal truth := fun h =>
    hFalse ⟨(adviceSummand_terminal_iff config _ _ c u d).mpr h, hcarried⟩
  by_cases hTerminal : c = terminal values
  · have hne : values ≠ truth := fun h => hWrong (h ▸ hTerminal)
    exact (prEvent_mono _ _ _ fun _ h => h.2).trans
      (Fold.columnPartials_agree_le values truth hne)
  · exact (prEvent_eq_zero_of_forall_not _ _ fun _ h => hTerminal h.1).trans_le bot_le

/-- **The stages after the evaluation are sound.** If the record does not hold with $e$, or $e$
is not the true evaluation, the output holds with probability at most the errors of the rounds
and the column draw. The output needs both the verifier's local checks and true partials. The
local checks alone pass more often, and a later opening checks the partials. -/
private theorem afterEvaluation_sound (statement : InputStatement config R)
    (d : config.Oracle.Data) (e : F128) :
    SoundAt (errors (quadraticCodec.sumcheckRbrError config.region.logWords)
        (q := columnsProtocolSpec) columnDrawError)
      (carried statement.record e d ∧ e = adviceEvalAt config statement.aRam statement.p d)
      (Valid (afterEvaluation config statement e) d
        fun out d' => (out, d') ∈ outputLanguage config carried) := by
  let S := adviceSummand config statement.aRam statement.p
  unfold afterEvaluation
  refine sound_bind
    (mid := fun y d' => (y, d') ∈ S.language ![0, 1] 0 ∧ carried statement.record e d') ?_
    fun tr => report_sound config carried statement e _ _
  by_cases hcarried : carried statement.record e d
  · have hRounds := S.sumcheckWith_rbrSoundness ![0, 1] quadraticCodec config.region.logWords
    exact (soundAt_of_verifier hRounds (e, initialWords config) d).mono
      (fun h => ⟨hcarried, (adviceSummand_initial_iff config _ _ e d).mp h⟩)
      fun _ h => ⟨h.1, h.2.1⟩
  · refine SoundAt.direct fun tr h => (hcarried ?_).elim
    exact Eq.mp (congrArg (carried statement.record e)
      (sumcheck_data config statement.aRam statement.p (e, initialWords config) d tr)) h.2.2

/-! ## Completeness of the stages -/

/-- The honest last stage accepts from a true last Sum-check claim and a record that holds. -/
private theorem report_complete (statement : InputStatement config R) (e c : F128)
    (u : FixedWords config 0) (d : config.Oracle.Data)
    (hClaim : ((c, u), d) ∈ (adviceSummand config statement.aRam statement.p).language ![0, 1] 0)
    (hcarried : carried statement.record e d) :
    HonestAt (reportColumns config statement e (c, u)) d
      (fun out d' => (out, d') ∈ outputLanguage config carried) := by
  intro obs hobs
  have hTerminal := (adviceSummand_terminal_iff config _ _ c u d).mp hClaim
  simp only [reportColumns, Choreo.withInputOracles, Choreo.jointRunAux_send,
    Choreo.liftUnif_pure, mem_support_bind_iff, mem_support_pure_iff] at hobs
  obtain ⟨_, rfl, res, hres, rfl⟩ := hobs
  rw [Choreo.support_simulateQ_liftChalMessage, Choreo.jointRunAux_check,
    Choreo.jointRunAux_challenge] at hres
  simp only [mem_support_bind_iff, Choreo.jointRunAux_finish, simulateQ_pure,
    mem_support_pure_iff] at hres
  obtain ⟨point, -, _, rfl, rfl⟩ := hres
  refine ⟨?_, hcarried, rfl⟩
  dsimp only [OracleMap.weaken, Choreo.PrefixOf.map, OracleMap.comp, OracleMap.id,
    Function.comp_apply]
  simp [hTerminal]

/-- The honest stages after the true evaluation accept, and the output holds. -/
private theorem afterEvaluation_complete (statement : InputStatement config R)
    (d : config.Oracle.Data)
    (hcarried : carried statement.record (adviceEvalAt config statement.aRam statement.p d) d) :
    HonestAt (afterEvaluation config statement (adviceEvalAt config statement.aRam statement.p d))
      d (fun out d' => (out, d') ∈ outputLanguage config carried) := by
  let e := adviceEvalAt config statement.aRam statement.p d
  let S := adviceSummand config statement.aRam statement.p
  let inv : (k : ℕ) → S.Stmt k → (S.Oracle k).Data → Unit → Prop :=
    fun _ _ d' _ => carried statement.record e d'
  have hlaw : quadraticCodec.Lawful (Rule.grid ![0, 1]) :=
    (Codec.omitCoeff_lawful_iff _ _).mpr (Rule.coeffWeight_boolean_of_ne_zero (by decide))
  have hRounds := S.sumcheckWith_perfectlyComplete ![0, 1] quadraticCodec hlaw
    config.region.logWords inv (fun _ _ _ _ => id)
  unfold afterEvaluation
  refine honest_bind (mid := fun x d' => ((x, d'), ()) ∈ S.relation ![0, 1] inv 0) ?_ ?_
  · exact hRounds ((e, initialWords config), d) ()
      ⟨(adviceSummand_initial_iff config _ _ e d).mpr rfl, hcarried⟩
  · rintro ⟨c, u⟩ d' ⟨hClaim, hKeep⟩
    exact report_complete config carried statement e c u d' hClaim hKeep

end Stages

/-! ## The soundness error -/

/-- **The error along any execution.** For $w$ word variables, the errors of `adviceRoundError`
along any execution of the advice reduction sum to at most $(1 + 2w)/2^{128}$: $2/q$ for each of
the $w$ rounds and $1/q$ for the column point, with $q = 2^{128}$. An execution (a `Path`) is one
sequence of prover messages and verifier challenges, so the bound holds for an adaptive prover.

`crates/binary-jolt-verifier/src/advice/reduction.rs::verify_stream` -/
theorem advice_path_error_le (logWords : ℕ) (path : Path (adviceProtocolSpec logWords)) :
    ∑ node ∈ challengeNodesOn oracleRoles (adviceProtocolSpec logWords) path,
        adviceRoundError logWords node
      ≤ (1 + 2 * (logWords : ℝ≥0∞)) / (2 : ℝ≥0∞) ^ 128 := by
  change ∑ node ∈ challengeNodesOn oracleRoles (adviceProtocolSpecParts logWords) path,
      adviceRoundError logWords node ≤ _
  obtain ⟨evaluation, rest⟩ := path
  simp only [adviceRoundError, sum_challengeNodesOn_combineDraw, Finset.sum_const_zero, zero_add]
  have hRounds := quadraticCodec.sum_challengeNodesOn_sumcheckRbrError_le logWords
  let drawError := (Fintype.card F128 : ℝ≥0∞)⁻¹
  refine (add_le_add (hRounds _) (le_of_eq (b := drawError) ?column)).trans_eq ?_
  case column =>
    erw [sum_challengeNodesOn_sender (h := rfl), sum_challengeNodesOn_receiver (h := rfl),
      challengeNodesOn_pure, Finset.sum_empty, add_zero]
    rfl
  unfold drawError
  have hCardinality : Fintype.card F128 = 2 ^ 128 := field_card_eq_two_pow_128
  simp only [ENNReal.coe_div (by simp : (Fintype.card F128 : ℝ≥0) ≠ 0), ENNReal.coe_natCast]
  rw [hCardinality]
  push_cast
  simp only [div_eq_mul_inv]
  ring_nf

/-! ## Completeness and soundness -/

/-- Completeness for any configuration. `advice_complete` states it on a checked one. -/
private theorem complete_of_config {R : Type} (carried : R → F128 → config.Oracle.Data → Prop)
    (oracle : StatefulOracle unifSpec
      (challengeSpec oracleRoles (adviceProtocolSpec config.region.logWords))) :
    (Choreo.oracleReduction («protocol» config R)).completeness oracle
      {input | input.1 ∈ inputLanguage config carried}
      {output | output.1 ∈ outputLanguage config carried} 0 := by
  refine Choreo.oracleReduction_completeness_of_jointRun _ _ _ ?_ oracle
  rintro ⟨statement, data⟩ ⟨⟩ hin obs hobs
  simp only [Choreo.jointRun, «protocol», Choreo.withInputOracles, Choreo.jointRunAux_send,
    Choreo.liftUnif_pure, mem_support_bind_iff,
    Choreo.support_simulateQ_liftChalMessage, mem_support_pure_iff] at hobs
  obtain ⟨_, rfl, res, hres, rfl⟩ := hobs
  exact afterEvaluation_complete config carried statement data hin res hres

/-- Round-by-round soundness for any configuration. `advice_round_by_round_sound` states it on
a checked one. -/
private theorem sound_of_config {R : Type} (carried : R → F128 → config.Oracle.Data → Prop) :
    (Choreo.oracleVerifier («protocol» config R)).rbrSoundness (inputLanguage config carried)
      (outputLanguage config carried) (adviceRoundError config.region.logWords) := by
  refine verifier_of_soundAt fun statement data => ?_
  refine (SoundAt.direct (p := evaluationProtocolSpec) (e := fun _ => 0)
      (P := (statement, data) ∈ inputLanguage config carried)
      (A := fun tr => carried statement.record tr.1 data ∧
        tr.1 = adviceEvalAt config statement.aRam statement.p data) ?_).append
    (q := FreeM.append (quadraticCodec.sumcheckProtocolSpec config.region.logWords) fun _ =>
      columnsProtocolSpec)
    (f := errors (quadraticCodec.sumcheckRbrError config.region.logWords)
      (q := columnsProtocolSpec) columnDrawError) fun tr => ?_
  · rintro ⟨e, ⟨⟩⟩ ⟨hcarried, rfl⟩
    exact hcarried
  · obtain ⟨e, ⟨⟩⟩ := tr
    exact afterEvaluation_sound config carried statement data e

/-- Knowledge soundness for any configuration. `advice_knowledge_sound` states it on a checked
one. -/
private theorem knowledge_sound_of_config {R : Type}
    (carried : R → F128 → config.Oracle.Data → Prop) :
    (Choreo.oracleVerifier («protocol» config R)).rbrKnowledgeSoundness
      (fun input (_ : Unit) => input ∈ inputLanguage config carried)
      (fun _ _ output (_ : Unit) => output ∈ outputLanguage config carried)
      (adviceRoundError config.region.logWords) :=
  Choreo.rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing
    (sound_of_config config carried)

/-! ## The statements on checked configurations -/

/-- **Completeness of the advice reduction** on a checked configuration, with error 0, for every
record type `R`, every reading `carried` of the record, and every challenge oracle. If the record
holds with the true advice evaluation, the honest prover sends that evaluation and the true
column values. The verifier then accepts, and the output holds: the record holds with the sent
evaluation, and the partials are the true partials.

The configuration is checked, so the region and the number of rounds are Rust's.

`crates/binary-jolt-verifier/src/advice/reduction.rs::verify_stream` -/
theorem advice_complete (checked : CheckedConfig) {R : Type}
    (carried : R → F128 → checked.Oracle.Data → Prop)
    (oracle : StatefulOracle unifSpec
      (challengeSpec oracleRoles (adviceProtocolSpec checked.toConfig.region.logWords))) :
    (Choreo.oracleReduction («protocol» checked.toConfig R)).completeness oracle
      {input | input.1 ∈ inputLanguage checked.toConfig carried}
      {output | output.1 ∈ outputLanguage checked.toConfig carried} 0 :=
  complete_of_config checked.toConfig carried oracle

/-- **Round-by-round soundness of the advice reduction** on a checked configuration, for every
record type `R` and every reading `carried` of the record. The verifier with uniform challenges
is round-by-round sound from `inputLanguage` (the record holds with the true advice evaluation)
to `outputLanguage` (the record holds with the sent evaluation $e$, and the partials are true).
The error of each challenge is `adviceRoundError`: $2/q$ for each round and $1/q$ for the column
point.

The output language asks for both the verifier's local checks and the true partials. The local
checks alone do not give the bound: a later opening checks the partials. The record and its
reading are arbitrary. So whatever claim later batches make about the advice evaluation,
replacing the true evaluation by $e$ costs at most these errors.

The configuration is checked, so the region and the number of rounds are Rust's.

`crates/binary-jolt-verifier/src/advice/reduction.rs::verify_stream`;
`crates/binary-jolt-verifier/src/advice/reduction.rs::finish` -/
theorem advice_round_by_round_sound (checked : CheckedConfig) {R : Type}
    (carried : R → F128 → checked.Oracle.Data → Prop) :
    (Choreo.oracleVerifier («protocol» checked.toConfig R)).rbrSoundness
      (inputLanguage checked.toConfig carried) (outputLanguage checked.toConfig carried)
      (adviceRoundError checked.toConfig.region.logWords) :=
  sound_of_config checked.toConfig carried

/-- **Round-by-round knowledge soundness of the advice reduction** on a checked configuration,
with the same uniform challenges and errors as `advice_round_by_round_sound`. The relations are
the two languages with an empty auxiliary witness. The advice table is attached to every claim as
oracle data, so there is nothing left to extract, and this is no stronger than round-by-round
soundness.

`crates/binary-jolt-verifier/src/advice/reduction.rs::verify_stream` -/
theorem advice_knowledge_sound (checked : CheckedConfig) {R : Type}
    (carried : R → F128 → checked.Oracle.Data → Prop) :
    (Choreo.oracleVerifier («protocol» checked.toConfig R)).rbrKnowledgeSoundness
      (fun input (_ : Unit) => input ∈ inputLanguage checked.toConfig carried)
      (fun _ _ output (_ : Unit) => output ∈ outputLanguage checked.toConfig carried)
      (adviceRoundError checked.toConfig.region.logWords) :=
  knowledge_sound_of_config checked.toConfig carried

end BinaryJoltQed.Piop.Memory.Advice
