import BinaryJoltQed.Piop.Memory.Read.Proofs.Pair.Comparisons
import BinaryJoltQed.Piop.Memory.Read.Proofs.Pair.Sums

/-!
# The protection draw and the batching draw of the pair batch

After the comparison phases the verifier draws the protection coefficient and then the batching
coefficients $\beta$. The protection draw tests the RAM equation at error `protectionError`.
The batching draw combines the three member equations at error $1/q$. The three member
equations are exactly the equality of `pairSums` with the claimed sums `pairTargets`.

## Main statements

* `pairSums_eq_iff`: the true sums equal the claimed sums exactly when the RAM test, the
  six-coefficient register test and the output test hold.
* `pairBatch_step`: the two draws as a step of the soundness certificate.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Memory.Read

open Interactive Interaction Sumcheck Matrix OracleComp
open BinaryJoltQed.Protocol BinaryJoltQed.Verifier BinaryJoltQed.Verifier.Transcript
open BinaryJoltQed.Protocol.EvalContext (mleAt)
open scoped ENNReal

attribute [local instance] fieldComparison lawfulFieldComparison

variable (config : ReadConfig) (oracle : OracleBundle) (bitsOf : oracle.Data → ReadBits config)
  {plan : PortPlan} (hooks : PortHooks config oracle plan) (reads : PairReads config oracle)
  (data : oracle.Data) (claims : ReadInput config) (high : Fin 3 → F128)
  (memory : Fin (memoryReads plan) → F128) (M : List F128 → Prop)
  (τ : Fin config.logKRam → F128) (γ : PairCoefficients)
  (out : ComparisonOutcome (portComparisons plan))

/-- The claimed registers sum is the six claims combined by the six coefficients. -/
private theorem registers_target (draws : PortDraws config.logKRam plan) :
    pairTargets γ claims.rs1Value claims.rs2Value claims.rdPreValue claims.ramReadValue high
        draws memory 0 =
      pairDot γ (registerClaims claims, high) := by
  simp only [pairTargets, portTargets, memberTargets, pairDot, registerClaims, dotProduct,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]

/-- **The true sums equal the claimed sums exactly when the three tests hold.** The three tests
are the RAM test of the protection draw (`ramTest`), the register test with the six
coefficients `γ`, and the output test at the point `τ`. The six true register values are those
of `pairRegisterValues`. The six claims are the three register claims and the high reads `high`.
`crates/binary-jolt-verifier/src/claims/registers_read_checking.rs::RegistersReadCheckingSymbolic` -/
theorem pairSums_eq_iff (d : ProtectionDraw config.logKRam plan) :
    pairSums config hooks (bitsOf data) data (reads.tag data) (reads.high data) claims.p
        claims.r₃ τ γ (out, d) =
      pairTargets γ claims.rs1Value claims.rs2Value claims.rdPreValue claims.ramReadValue high
        (out, d) memory ↔
    ramTest config hooks (bitsOf data) data claims memory out d ∧
      (pairDot γ (pairRegisterValues config (bitsOf data) (reads.tag data) (reads.high data)
          claims) = pairDot γ (registerClaims claims, high) ∧
        mleAt τ (portOutputResidual config hooks (bitsOf data) data claims.p) = 0) := by
  have target := registers_target config claims high memory γ (out, d)
  constructor
  · intro h
    exact ⟨congrFun h 1, (congrFun h 0).trans target, congrFun h 2⟩
  · rintro ⟨ram, registers, outputs⟩
    funext i
    fin_cases i
    · exact registers.trans target.symm
    · exact ram
    · exact outputs

/-- **The protection draw and the batching draw of the pair batch as a certificate step.**
Suppose that every continuation after the draws `d` and `β` carries the initial claim of the
pair batch, with the pending premises, to `Q`. Then the two draws carry the obligations of
`pairBeforeProtection` to `Q`. The premise `cost` fixes the error of the protection draw at
`protectionError`, and `batchCost` fixes the error of the batching draw at $1/q$.
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::verify_stream` -/
theorem pairBatch_step {X : Type} {q : OracleProtocolSpec} [Choreo.HasUniformChallenges q]
    {k : ProtectionDraw config.logKRam plan → (Fin 3 → F128) →
      Choreo .oracle (.base oracle) oracle Unit Unit X q}
    {Q : X → Prop}
    {err : ChallengeNode oracleRoles (OracleProtocolSpec.challenge
      (ProtectionDraw config.logKRam plan) (OracleProtocolSpec.challenge (Fin 3 → F128) q)) →
      ℝ≥0∞}
    (cost : err ⟨.inl ⟨⟩, rfl⟩ = protectionError config.logKRam plan)
    (batchCost : ∀ d, errChild oracleRoles err d ⟨.inl ⟨⟩, rfl⟩ = (Fintype.card F128 : ℝ≥0∞)⁻¹)
    (next : ∀ d β, Certificate (k d β) data data
      (((β ⬝ᵥ pairTargets γ claims.rs1Value claims.rs2Value claims.rdPreValue
            claims.ramReadValue high (out, d) memory, (β, fun _ => initialStatement config)),
          fun _ => data) ∈
        (Summand.sumOf (pairMembers config oracle bitsOf hooks reads claims.p claims.r₃ τ γ
          (out, d))).language ![0, 1] (config.logKRam + config.logT) ∧
        (PortReadsDisjoint config hooks (bitsOf data) data ∧
          ComparisonsHonest hooks data claims.p _ out) ∧ M []) Q
      (errChild oracleRoles (errChild oracleRoles err d) β)) :
    letI := protectionDrawSampleable config.logKRam plan
    Certificate (.challenge _ fun d => .challenge _ (k d)) data data
      (pairBeforeProtection config hooks (bitsOf data) data claims memory
        (pairRegisterValues config (bitsOf data) (reads.tag data) (reads.high data) claims)
        (registerClaims claims, high) M τ γ out) Q err := by
  let _ := protectionDrawSampleable config.logKRam plan
  let pending := PortReadsDisjoint config hooks (bitsOf data) data ∧
    ComparisonsHonest hooks data claims.p _ out
  let rest := (pairDot γ (pairRegisterValues config (bitsOf data) (reads.tag data)
        (reads.high data) claims) = pairDot γ (registerClaims claims, high) ∧
      mleAt τ (portOutputResidual config hooks (bitsOf data) data claims.p) = 0) ∧ pending ∧ M []
  refine Certificate.challenge (fun d =>
    ramTest config hooks (bitsOf data) data claims memory out d ∧ rest) ?_ ?_ ?_
  · exact fun h d => ⟨ramTest_keep config hooks _ data claims memory out h.1 d, h.2⟩
  · rw [cost]
    exact prEvent_and_keep_le (ramTest_bound config hooks _ data claims memory out)
  intro d
  let u := pairSums config hooks (bitsOf data) data (reads.tag data) (reads.high data) claims.p
    claims.r₃ τ γ (out, d)
  let v := pairTargets γ claims.rs1Value claims.rs2Value claims.rdPreValue claims.ramReadValue
    high (out, d) memory
  change Certificate _ _ _ (_ ∧ (_ ∧ _) ∧ pending ∧ M []) _ _
  rw [← and_assoc, ← pairSums_eq_iff config oracle bitsOf hooks reads data claims high memory τ γ
    out d]
  refine Certificate.challenge (fun β : Fin 3 → F128 => β ⬝ᵥ u = β ⬝ᵥ v ∧ pending ∧ M []) ?_ ?_
    ?_
  · exact fun h β => ⟨congrArg (β ⬝ᵥ ·) h.1, h.2⟩
  · rw [batchCost]
    exact prEvent_and_keep_le (prob_dot_eq u v)
  intro β
  refine (next d β).congr ?_ (fun _ => Iff.rfl)
  exact ⟨fun h => ⟨(pairBatch_initial_iff config oracle bitsOf hooks reads data claims.p
      claims.r₃ τ γ (out, d) β _ h.2.1.1).mpr h.1, h.2⟩,
    fun h => ⟨(pairBatch_initial_iff config oracle bitsOf hooks reads data claims.p claims.r₃
      τ γ (out, d) β _ h.2.1.1).mp h.1, h.2⟩⟩

end BinaryJoltQed.Piop.Memory.Read
