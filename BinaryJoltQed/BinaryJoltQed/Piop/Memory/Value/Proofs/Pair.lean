import BinaryJoltQed.Piop.Memory.Value.Defs.Pair
import BinaryJoltQed.Piop.Memory.Value.Proofs.Soundness

/-!
# Proofs of completeness and soundness of the value evaluation with pair writes

The proof follows the native one in `Value.Proofs.Soundness`. The register discrepancy now
includes the pair term $\sum_j \mathrm{lt}(j, r_4)\,\mathrm{RdWa}(\bar a_{\rm reg}, j)\,
\mathrm{IncHi}(p, j)$. The two draws, the shared cycle point and the quartic rounds are unchanged.
The terminal check recovers the final claim from the native values and the two extra values.

Without pair writes the batch is `Value.protocol`, so the native theorems apply directly.

## Main statements

* `pairValue_complete`: proof of `PairValueComplete`.
* `pairValue_round_by_round_sound`: proof of `PairValueRoundByRoundSound`.
* `pairValue_knowledge_sound`: proof of `PairValueKnowledgeSound`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Memory.Value

open scoped ENNReal Interactive.Choreo.ProtocolNotation
open CPoly Interactive Interaction OracleComp Sumcheck CoreDefinitions
open BinaryJoltQed.Protocol BinaryJoltQed.Verifier BinaryJoltQed.Verifier.Transcript
open EvalContext (mleAt)

open private cycle_at_vertex cycle_at_point before_at_point equality_at_point affine_extension
  ramError CompleteAt complete_after_pair pair_sound
  from BinaryJoltQed.Piop.Memory.Value.Proofs.Soundness

-- The polynomial arithmetic uses the equality test of `Value.Defs.Summand`, so the summands match.
attribute [local instance] fieldComparison lawfulFieldComparison
attribute [local instance] pairValueUniformChallenges pairValuesUniformChallenges

variable (config : ValueConfig) (high : HighIncrementTable config) (input : ValueInput config)
  (witness : config.Oracle.Data) (γ β : Fin 2 → F128)

/-- Both members have the same input, RAM weights and prefix of cycle challenges. -/
private def pairShared {k : ℕ} (fixed : FixedCycles config k) :
    (pairValueSummand config high).Stmt k :=
  (β, fun _ => (⟨input, γ⟩, fixed))

/-- The claim passed to the quartic rounds after the two draws. -/
private def pairStartClaim : F128 × (pairValueSummand config high).Stmt config.logT :=
  let ramTarget := γ ⬝ᵥ fun i => (ramClaims config input i).1
  (β ⬝ᵥ fun i => (memberClaims config input γ ramTarget i).1,
    pairShared config high input γ β ⟨[], Nat.zero_add _⟩)

/-- Register history with the pair term, minus the claimed register value. -/
private def pairRegisterError : F128 :=
  (∑ j, beforeTable input.r₄ j *
    (writeAddressTable config witness input.aRam j * (1 + storeTable config witness j) *
        incrementTable config witness input.p j +
      reflectedWriteTable config witness input.aRam j *
        highIncrementTable config high witness input.p j)) -
  input.registersVal

/-- The first draw combines the RAM discrepancies and leaves the register discrepancy alone. -/
private def pairMemberError : Fin 2 → F128 :=
  ![pairRegisterError config high input witness, γ ⬝ᵥ ramError config input witness]

/-- The three input identities hold precisely when both sets of discrepancies vanish. -/
private theorem pair_input_iff :
    (input, witness) ∈ pairInputLanguage config high ↔
      pairRegisterError config high input witness = 0 ∧ ramError config input witness = 0 := by
  simp only [pairInputLanguage, Set.mem_ofPred_eq, PairRegisterIdentity, RamValueIdentity,
    RamValueIdentityWith, RamFinalIdentityWith,
    RamFinalIdentity, pairRegisterError, funext_iff, Fin.forall_fin_two, ramError,
    Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, sub_eq_zero]
  exact and_congr eq_comm (and_congr eq_comm eq_comm)

/-- A claim about `pairValueSummand` is the claim about `Summand.sumOf pairMemberSummand` with
the oracle data copied to both members. -/
private theorem mem_pairValueSummand_language {k : ℕ}
    (claim : F128 × (pairValueSummand config high).Stmt k) :
    (claim, witness) ∈ (pairValueSummand config high).language ![0, 1] k ↔
      (claim, fun _ => witness) ∈
        (Summand.sumOf (pairMemberSummand config high)).language ![0, 1] k :=
  Iff.rfl

/-- On a shared statement the grid sum separates into the register and RAM sums. -/
private theorem pair_shared_language {k : ℕ} (fixed : FixedCycles config k) (target : F128) :
    ((target, pairShared config high input γ β fixed), witness) ∈
        (pairValueSummand config high).language ![0, 1] k ↔
      β 0 * (∑ v : Fin k → Fin 2, (registerResidual config witness ⟨input, γ⟩ fixed +
          pairResidual config high witness ⟨input, γ⟩ fixed).eval
        ((![0, 1] : Fin 2 → F128) ∘ v)) +
      β 1 * (∑ v : Fin k → Fin 2, (ramResidual config witness ⟨input, γ⟩ fixed).eval
        ((![0, 1] : Fin 2 → F128) ∘ v)) = target := by
  rw [mem_pairValueSummand_language, pairShared]
  erw [Summand.mem_sumOf_language (pairMemberSummand config high), Fin.sum_univ_two]
  rfl

/-- The starting claim is true exactly when the second draw annihilates the member errors. -/
private theorem pair_start_iff :
    (pairStartClaim config high input γ β, witness) ∈
        (pairValueSummand config high).language ![0, 1] config.logT ↔
      β ⬝ᵥ pairMemberError config high input witness γ = 0 := by
  unfold pairStartClaim
  dsimp only
  rw [pair_shared_language, ← sub_eq_zero]
  apply iff_of_eq
  refine congrArg (· = (0 : F128)) ?_
  simp only [registerResidual, pairResidual, ramResidual, CMvPolynomial.eval_add,
    CMvPolynomial.eval_mul, cycle_at_vertex, ramWeightTable, protectionTable, dotProduct,
    Fin.sum_univ_two, memberClaims, ramClaims, pairMemberError, ramError, pairRegisterError,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have reindex (f : Fin (2 ^ config.logT) → F128) :
      ∑ j, f j = ∑ v, f (finFunctionFinEquiv v) := (finFunctionFinEquiv.sum_comp f).symm
  conv_rhs => simp only [reindex]
  simp only [Finset.mul_sum, Finset.sum_add_distrib, mul_sub, mul_add, add_mul, mul_assoc, one_mul]
  ring

/-- The terminal equality with true openings is exactly the zero-variable Sum-check claim. -/
private theorem pair_terminal_iff (fixed : FixedCycles config 0) (target : F128) :
    ((target, pairShared config high input γ β fixed), witness) ∈
        (pairValueSummand config high).language ![0, 1] 0 ↔
      target = pairTerminalValue config input γ β fixed.point
        (nativeValuesAt config input.aRam input.p fixed.point witness)
        (pairValuesAt config high input.aRam input.p fixed.point witness)
        (portValuesAt config input.aRam input.p fixed.point witness) := by
  have hWeight : mleAt fixed.point (ramWeightTable (config := config) ⟨input, γ⟩) =
      γ 0 * Protocol.lt fixed.point input.r₄ + γ 1 :=
    (affine_extension fixed.point (γ 0) (γ 1) (beforeTable input.r₄)).trans
      (by rw [before_at_point])
  have hProtection : mleAt fixed.point (protectionTable config ⟨input, γ⟩) =
      γ 0 * protectionWeightAt config input.γp input.aRam * Protocol.eq input.r₄ fixed.point := by
    have h := affine_extension fixed.point
      (γ 0 * protectionWeightAt config input.γp input.aRam) 0 (equalityTable input.r₄)
    simp only [add_zero, equality_at_point] at h
    exact h
  have hPorts : mleAt fixed.point (portWriteTable config witness input.aRam input.p) =
      ∑ port, portValuesAt config input.aRam input.p fixed.point witness port := by
    simp only [mleAt, portWriteTable, portValuesAt, Finset.mul_sum]
    exact Finset.sum_comm
  rw [pair_shared_language, Fintype.sum_unique, Fintype.sum_unique, eq_comm]
  simp only [registerResidual, pairResidual, ramResidual, CMvPolynomial.eval_add,
    CMvPolynomial.eval_mul, cycle_at_point, before_at_point, hWeight, hProtection, hPorts,
    pairTerminalValue, terminalValue, nativeValuesAt, pairValuesAt]
  ring_nf

/-! ## Completeness -/

/-- The final seven messages and equality check, with the original input and draws in scope. -/
private def pairReportValues :
    Choreo.OracleScript (F128 × (pairValueSummand config high).Stmt 0) config.Oracle
      (ValueOutput config × PairValues) config.Oracle (pairValuesProtocolSpec config.portCount)
      Unit Unit :=
  protocol
    input (e, (_, final)), oracles table
    prover sends rdWa : F128 :=
      (nativeValuesAt config input.aRam input.p (final 0).2.point table).rdWa
    prover sends store : F128 :=
      (nativeValuesAt config input.aRam input.p (final 0).2.point table).store
    prover sends inc : F128 :=
      (nativeValuesAt config input.aRam input.p (final 0).2.point table).inc
    prover sends rdReflected : F128 :=
      (pairValuesAt config high input.aRam input.p (final 0).2.point table).rdReflected
    prover sends incHi : F128 :=
      (pairValuesAt config high input.aRam input.p (final 0).2.point table).incHi
    prover sends ramRa : F128 :=
      (nativeValuesAt config input.aRam input.p (final 0).2.point table).ramRa
    prover sends wa : Fin config.portCount → F128 :=
      portValuesAt config input.aRam input.p (final 0).2.point table
    verifier checks "memory value" :
      e = pairTerminalValue config input γ β (final 0).2.point ⟨rdWa, store, inc, ramRa⟩
        ⟨rdReflected, incHi⟩ wa
    output (⟨input.aRam, input.p, (final 0).2.point, ⟨rdWa, store, inc, ramRa⟩, wa⟩,
        ⟨rdReflected, incHi⟩), oracles table

/-- The two members remain synchronized throughout the quartic rounds. -/
private def pairSharedPrefix (k : ℕ) (statement : (pairValueSummand config high).Stmt k)
    (_ : config.Oracle.Data) (_ : Unit) : Prop :=
  ∃ fixed : FixedCycles config k, statement = pairShared config high input γ β fixed

/-- Honest messages at a shared point realize exactly the terminal equality. -/
private theorem pair_report_complete :
    Choreo.PerfectlyComplete (pairReportValues config high input γ β)
      ((pairValueSummand config high).relation ![0, 1]
        (pairSharedPrefix config high input γ β) 0)
      {q | q.1 ∈ pairOutputLanguage config high} := by
  rintro ⟨⟨target, statement⟩, table⟩ _ ⟨hTrue, fixed, hFixed⟩ obs hObs
  change statement = pairShared config high input γ β fixed at hFixed
  subst statement
  have hCheck := (pair_terminal_iff config high input table γ β fixed target).mp hTrue
  simp only [Choreo.jointRun, pairReportValues, pairShared, Choreo.withInputOracles,
    Choreo.jointRunAux_send, Choreo.liftUnif_pure, pure_bind, Choreo.jointRunAux_finish,
    simulateQ_pure, mem_support_pure_iff] at hObs
  subst obs
  dsimp only [OracleMap.weaken, Choreo.PrefixOf.map, OracleMap.comp,
    OracleMap.id, Function.comp_apply]
  refine ⟨?_, ⟨rfl, rfl⟩, rfl⟩
  simp only [hCheck, decide_true]
  rfl

/-- Honest runs are complete for every choice of the two pairs of weights. -/
private theorem pair_protocol_complete :
    Choreo.PerfectlyComplete (pairProtocol config high)
      {q | q.1 ∈ pairInputLanguage config high} {q | q.1 ∈ pairOutputLanguage config high} := by
  rintro ⟨claims, table⟩ ⟨⟩ hInput
  obtain ⟨hReg, hRam⟩ := (pair_input_iff config high claims table).mp hInput
  change CompleteAt (pairProtocol config high claims) table (pairOutputLanguage config high)
  unfold pairProtocol
  apply complete_after_pair
  intro ramWeights
  apply complete_after_pair
  intro weights
  have hStart : (pairStartClaim config high claims ramWeights weights, table) ∈
      (pairValueSummand config high).language ![0, 1] config.logT := by
    rw [pair_start_iff]
    simp only [pairMemberError, hReg, hRam, Pi.zero_apply, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero]
  have hCodec : quarticCodec.Lawful (Rule.grid ![0, 1]) :=
    (Codec.omitCoeff_lawful_iff _ _).mpr (Rule.coeffWeight_boolean_of_ne_zero one_ne_zero)
  have hShared : (pairValueSummand config high).IsFixInvariant
      (pairSharedPrefix config high claims ramWeights weights) := by
    rintro k r _ _ _ ⟨fixed, rfl⟩
    exact ⟨⟨fixed.val ++ [r], Spartan.length_append_singleton_add _ _ fixed.property⟩, rfl⟩
  have hRounds := (pairValueSummand config high).sumcheckWith_perfectlyComplete ![0, 1]
    quarticCodec hCodec config.logT _ hShared
  exact (hRounds.bind (pair_report_complete config high claims ramWeights weights))
    (pairStartClaim config high claims ramWeights weights, table) ()
    ⟨hStart, ⟨[], Nat.zero_add _⟩, rfl⟩

/-- **The value evaluation is complete with error zero, with or without pair writes.** -/
theorem pairValue_complete : PairValueComplete := by
  intro pair config high oracle
  cases pair
  · exact valueEvaluation_complete config oracle
  · exact (pair_protocol_complete config high).completeness oracle

/-! ## Round-by-round soundness -/

/-- After the RAM draw, both the register and combined RAM claims must hold. -/
private def pairMemberLanguage : Set (ValueInput config × config.Oracle.Data) :=
  {q | pairMemberError config high q.1 q.2 γ = 0}

/-- A register error survives every RAM draw. Otherwise the RAM error vector is nonzero. -/
private theorem pair_ram_sound :
    rbrSoundnessUsing oracleRoles coefficientPairProtocolSpec (pairInputLanguage config high)
      (fun q tr => q ∈ pairMemberLanguage config high tr.1)
      ⟨Choreo.uniformDraw coefficientPairProtocolSpec⟩
      (fun _ => (Fintype.card F128 : ℝ≥0∞)⁻¹) := by
  apply pair_sound _ (pairMemberLanguage config high)
  rintro ⟨claims, table⟩ hFalse
  by_cases hRam : ramError config claims table = 0
  · refine ⟨1, one_ne_zero, fun weights hTrue => (hFalse ?_).elim⟩
    exact (pair_input_iff config high claims table).mpr ⟨congrFun hTrue 0, hRam⟩
  · exact ⟨_, hRam, fun weights hTrue => congrFun hTrue 1⟩

/-- Project the input with its two draws onto the initial Sum-check claim. -/
private def pairStart (q : ValueInput config × config.Oracle.Data) :
    (F128 × (pairValueSummand config high).Stmt config.logT) × config.Oracle.Data :=
  (pairStartClaim config high q.1 γ β, q.2)

/-- The second draw is sound for the two member discrepancies. -/
private theorem pair_members_sound :
    rbrSoundnessUsing oracleRoles coefficientPairProtocolSpec (pairMemberLanguage config high γ)
      (fun q tr => pairStart config high γ tr.1 q ∈
        (pairValueSummand config high).language ![0, 1] config.logT)
      ⟨Choreo.uniformDraw coefficientPairProtocolSpec⟩
      (fun _ => (Fintype.card F128 : ℝ≥0∞)⁻¹) := by
  refine pair_sound _ (fun weights => {q | pairStart config high γ weights q ∈
    (pairValueSummand config high).language ![0, 1] config.logT}) ?_
  rintro ⟨claims, table⟩ hFalse
  exact ⟨pairMemberError config high claims table γ, hFalse, fun weights =>
    (pair_start_iff config high claims table γ weights).mp⟩

/-- Even for arbitrary round messages, every challenge fixes the same coordinate in both members. -/
private theorem pair_fix_shared {k : ℕ} (point : Fin k → F128) (fixed : FixedCycles config k) :
    ∃ final : FixedCycles config 0,
      (pairValueSummand config high).fixStmts point (pairShared config high input γ β fixed) =
        pairShared config high input γ β final := by
  induction k with
  | zero => exact ⟨fixed, rfl⟩
  | succ k ih =>
    exact ih (Fin.tail point) ⟨fixed.val ++ [point 0],
      Spartan.length_append_singleton_add _ _ fixed.property⟩

/-- Acceptance with true reported openings forces the final claim at the shared point. -/
private theorem pair_report_valid (target : F128) (fixed : FixedCycles config 0)
    (messages : OracleTranscript (pairValuesProtocolSpec config.portCount)) :
    let result := (pairReportValues config high input γ β
      (target, pairShared config high input γ β fixed)).eval witness messages
    (∀ check ∈ result.1, check.holds = true) → result.2 ∈ pairOutputLanguage config high →
      ((target, pairShared config high input γ β fixed), witness) ∈
        (pairValueSummand config high).language ![0, 1] 0 := by
  obtain ⟨rdWa, store, inc, rdReflected, incHi, ramRa, wa, ⟨⟩⟩ := messages
  intro result hChecks hOpenings
  have hValues : (⟨rdWa, store, inc, ramRa⟩ : Stages.Memory.Value.Values) =
      nativeValuesAt config input.aRam input.p fixed.point witness := hOpenings.1.1
  have hPorts : wa = portValuesAt config input.aRam input.p fixed.point witness := hOpenings.1.2
  have hPair : (⟨rdReflected, incHi⟩ : PairValues) =
      pairValuesAt config high input.aRam input.p fixed.point witness := hOpenings.2
  rw [pair_terminal_iff, ← hValues, ← hPair, ← hPorts]
  exact of_decide_eq_true (hChecks _ List.mem_cons_self)

/-- The valid acceptance predicate for the quartic loop, pulled back to the original input. -/
private def pairRoundsValid (q : ValueInput config × config.Oracle.Data)
    (rounds : OracleTranscript (quarticCodec.sumcheckProtocolSpec config.logT)) : Prop :=
  (Choreo.oracleVerifier ((pairValueSummand config high).sumcheckWith ![0, 1] quarticCodec
    config.logT)).validAcceptance (pairStart config high γ β q) rounds
      ((pairValueSummand config high).language ![0, 1] 0)

/-- The quartic loop keeps its ArkLib error when started from the two linear combinations. -/
private theorem pair_rounds_sound :
    rbrSoundnessUsing oracleRoles (quarticCodec.sumcheckProtocolSpec config.logT)
      {q | pairStart config high γ β q ∈ (pairValueSummand config high).language ![0, 1]
        config.logT}
      (pairRoundsValid config high γ β)
      ⟨Choreo.uniformDraw (quarticCodec.sumcheckProtocolSpec config.logT)⟩
      (quarticCodec.sumcheckRbrError config.logT) := by
  have hRounds := (pairValueSummand config high).sumcheckWith_rbrSoundness ![0, 1] quarticCodec
    config.logT
  rw [Choreo.rbrSoundness_iff_uniformDraw, OracleVerifier.rbrSoundnessUsing_iff] at hRounds
  obtain ⟨state, bound⟩ := hRounds
  exact ⟨state.comap (pairStart config high γ β) (fun _ _ h => h), fun q hFalse =>
    StateFunction.BoundedAt.comap (bound _ hFalse)⟩

/-- Prepending the two draws and appending the report to a transcript of the rounds. -/
private def pairFullTranscript
    (rounds : OracleTranscript (quarticCodec.sumcheckProtocolSpec config.logT))
    (messages : OracleTranscript (pairValuesProtocolSpec config.portCount)) :
    OracleTranscript (pairValueEvaluationProtocolSpec config.logT config.portCount) :=
  Generic.Transcript.append coefficientPairProtocolSpec (fun _ =>
    PFunctor.FreeM.append coefficientPairProtocolSpec fun _ =>
      PFunctor.FreeM.append (quarticCodec.sumcheckProtocolSpec config.logT) fun _ =>
        pairValuesProtocolSpec config.portCount) ⟨γ, ⟨⟩⟩ <|
    Generic.Transcript.append coefficientPairProtocolSpec (fun _ =>
      PFunctor.FreeM.append (quarticCodec.sumcheckProtocolSpec config.logT) fun _ =>
        pairValuesProtocolSpec config.portCount) ⟨β, ⟨⟩⟩ <|
    Generic.Transcript.append (quarticCodec.sumcheckProtocolSpec config.logT)
      (fun _ => pairValuesProtocolSpec config.portCount) rounds messages

/-- A valid run of the full verifier restricts to a valid run of the quartic loop. -/
private theorem pair_accepted_rounds
    (rounds : OracleTranscript (quarticCodec.sumcheckProtocolSpec config.logT))
    (messages : OracleTranscript (pairValuesProtocolSpec config.portCount))
    (hAccept : (Choreo.oracleVerifier (pairProtocol config high)).validAcceptance (input, witness)
      (pairFullTranscript config γ β rounds messages) (pairOutputLanguage config high)) :
    pairRoundsValid config high γ β (input, witness) rounds := by
  let loop := (pairValueSummand config high).sumcheckWith ![0, 1] quarticCodec config.logT Unit
  let claim := pairStartClaim config high input γ β
  have hEval := (Choreo.oracleVerifier_validAcceptance_iff (pairProtocol config high)
    input witness _ _).mp hAccept
  dsimp only [pairProtocol, pairFullTranscript] at hEval
  erw [Choreo.eval_bind, Batching.eval_combineClaims] at hEval
  dsimp only at hEval
  erw [Choreo.eval_bind, Batching.eval_combineClaims] at hEval
  dsimp only at hEval
  have hBind := Choreo.eval_bind (loop claim) (pairReportValues config high input γ β)
    witness rounds messages
  erw [hBind] at hEval
  simp only [List.nil_append, List.forall_mem_append] at hEval
  apply (Choreo.oracleVerifier_validAcceptance_iff loop claim witness rounds _).mpr
  refine ⟨hEval.1.1, ?_⟩
  have hShared : ∃ final : FixedCycles config 0,
      ((loop claim).eval witness rounds).2.1.2 = pairShared config high input γ β final := by
    unfold loop
    erw [Summand.eval_sumcheckWith, Summand.eval_sumcheck_stmt]
    exact pair_fix_shared config high input γ β _ ⟨[], Nat.zero_add _⟩
  obtain ⟨fixed, hFixed⟩ := hShared
  have hClaim : ((loop claim).eval witness rounds).2.1 =
      (((loop claim).eval witness rounds).2.1.1, pairShared config high input γ β fixed) :=
    Prod.ext rfl hFixed
  rw [hClaim] at hEval ⊢
  exact pair_report_valid config high input _ γ β _ fixed messages hEval.1.2 hEval.2

/-- The pair batch is round-by-round sound with the errors of `pairValueRoundError`. -/
private theorem pair_round_by_round_sound :
    (Choreo.oracleVerifier (pairProtocol config high)).rbrSoundness
      (pairInputLanguage config high) (pairOutputLanguage config high)
      (pairValueRoundError config.logT config.portCount) := by
  rw [Choreo.rbrSoundness_iff_uniformDraw, OracleVerifier.rbrSoundnessUsing_iff]
  unfold pairValueRoundError
  simp only [pairValueEvaluationProtocolSpec, Choreo.uniformDraw_append]
  refine Interactive.rbrSoundnessUsing_append oracleRoles
    (Lmid := fun tr => pairMemberLanguage config high tr.1)
    (draw₂ := fun _ => ⟨_⟩) (pair_ram_sound config high) ?_ (fun _ _ h => h)
  rintro ⟨γ, ⟨⟩⟩
  refine Interactive.rbrSoundnessUsing_append oracleRoles
    (Lmid := fun tr => {q | pairStart config high γ tr.1 q ∈
      (pairValueSummand config high).language ![0, 1] config.logT})
    (draw₂ := fun _ => ⟨_⟩) (pair_members_sound config high γ) ?_ (fun _ _ h => h)
  rintro ⟨β, ⟨⟩⟩
  refine Interactive.rbrSoundnessUsing_append oracleRoles
    (Lmid := fun rounds => {q | pairRoundsValid config high γ β q rounds})
    (draw₂ := fun _ => ⟨Choreo.uniformDraw (pairValuesProtocolSpec config.portCount)⟩)
    (pair_rounds_sound config high γ β) ?_ (fun _ _ h => h)
  intro rounds
  refine RBRSoundnessTree.toRbrSoundnessUsing oracleRoles _ _ _ _ fun ⟨input, table⟩ hFalse => ?_
  refine .messageKeep fun rdWa => .messageKeep fun store => .messageKeep fun inc =>
    .messageKeep fun rdReflected => .messageKeep fun incHi => .messageKeep fun ramRa =>
      .messageKeep fun wa => .done fun _ hAccept => hFalse ?_
  exact pair_accepted_rounds config high input table γ β rounds
    ⟨rdWa, store, inc, rdReflected, incHi, ramRa, wa, ⟨⟩⟩ hAccept

/-- **The value evaluation is round-by-round sound, with or without pair writes**, with the
errors of `valueRoundError`. -/
theorem pairValue_round_by_round_sound : PairValueRoundByRoundSound := by
  intro pair config high
  cases pair
  · exact valueEvaluation_round_by_round_sound config
  · exact pair_round_by_round_sound config high

/-- **The value evaluation is round-by-round knowledge sound, with or without pair writes**, with
an empty auxiliary witness and the errors of `valueRoundError`. -/
theorem pairValue_knowledge_sound : PairValueKnowledgeSound := by
  intro pair config high
  exact Choreo.rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing
    (pairValue_round_by_round_sound pair config high)

/-- **Fixing cycle coordinates leaves the pair summand's oracle data unchanged.** The pair value
summand reads its oracles through the data it is given; fixing a coordinate only changes its
statement. -/
theorem pairValueSummand_fixOracles {n : ℕ} (point : Fin n → F128) :
    ((pairValueSummand config high).fixOracles point).f witness = witness := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih (Fin.tail point)

/-- **The pair value batch keeps the RAM point and the oracle data.** On every input, data and
transcript, the output's address point and bit point are the input's, and the returned data is
the data the batch started from, even on a run that fails its check.
`crates/binary-jolt-verifier/src/stages/memory/value/verify.rs::verify_stream` -/
theorem pairProtocol_eval_keeps
    (transcript : OracleTranscript (pairValueEvaluationProtocolSpec config.logT config.portCount)) :
    ((pairProtocol config high input).eval witness transcript).2.1.1.aRam = input.aRam ∧
      ((pairProtocol config high input).eval witness transcript).2.1.1.p = input.p ∧
      ((pairProtocol config high input).eval witness transcript).2.2 = witness := by
  obtain ⟨⟨γ, ⟨⟩⟩, afterRam, rfl⟩ : ∃ first rest,
      transcript = Generic.Transcript.append _ _ first rest :=
    ⟨_, _, (Generic.Transcript.append_split _ _ transcript).symm⟩
  obtain ⟨⟨β, ⟨⟩⟩, afterBatch, rfl⟩ : ∃ second rest,
      afterRam = Generic.Transcript.append coefficientPairProtocolSpec
        (fun _ => PFunctor.FreeM.append (quarticCodec.sumcheckProtocolSpec config.logT)
          fun _ => pairValuesProtocolSpec config.portCount) second rest :=
    ⟨_, _, (Generic.Transcript.append_split _ _ afterRam).symm⟩
  obtain ⟨rounds, ⟨rdWa, store, inc, rdReflected, incHi, ramRa, wa, ⟨⟩⟩, rfl⟩ :
      ∃ rounds messages,
      afterBatch = Generic.Transcript.append (quarticCodec.sumcheckProtocolSpec config.logT)
        (fun _ => pairValuesProtocolSpec config.portCount) rounds messages :=
    ⟨_, _, (Generic.Transcript.append_split _ _ afterBatch).symm⟩
  unfold pairProtocol
  dsimp only
  erw [Choreo.eval_bind, Batching.eval_combineClaims]
  dsimp only
  erw [Choreo.eval_bind, Batching.eval_combineClaims]
  dsimp only
  erw [Choreo.eval_bind]
  dsimp only
  refine ⟨rfl, rfl, ?_⟩
  erw [Sumcheck.Summand.eval_sumcheckWith, Sumcheck.Summand.eval_sumcheck_data]
  exact pairValueSummand_fixOracles config high witness _

end BinaryJoltQed.Piop.Memory.Value
