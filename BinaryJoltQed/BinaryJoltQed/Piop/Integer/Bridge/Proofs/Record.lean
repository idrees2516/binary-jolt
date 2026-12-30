import BinaryJoltQed.Piop.Integer.Bridge.Proofs.VertexReads
import BinaryJoltQed.Piop.Integer.Bridge.Statements

/-!
# Evaluation and degree of the record member

The record polynomial meets the degree bound in every variable and evaluates to the verifier's
terminal expression at the host point.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Integer.Bridge

open MvPolynomial Hosted Verifier.Transcript Interactive

variable {O : OracleBundle} (view : BridgeView O) (certificate : PointerCertificateView view)
  (weights : Fin view.sourceCount → Fin (2 ^ view.logRecords) → Fin (2 ^ wordBits) → F128)
  (bits : Fin wordBits → F128) (cycles : Fin view.logT → F128)
  (draws : Fin (pointerDrawCount view certificate) → F128) (data : O.Data)

/-- On certified records only the weighted digit product contributes to the sum. -/
private lemma record_vertex (certified : PointerCertified certificate data cycles)
    (i : Fin (2 ^ view.logRecords)) :
    eval (bitVertex i) (recordSummand view certificate weights bits cycles draws data) =
      (recordWeightTable weights bits (gatherCoefficients draws) i +
        coverageCoefficient draws * (if i.val < view.live then 1 else 0)) *
        digitProduct certificate data cycles i := by
  rw [eval_recordSummand_vertex, certified (mirrorCoefficients draws) i, mul_zero, add_zero]

/-- The claim sent to the host is the sum over records when the pushed weights are true. -/
lemma record_sum (pushed : Fin view.sourceCount → F128)
    (hpushed : ∀ source, pushed source = ∑ i : Fin (2 ^ view.logRecords),
      weightAtBit (weights source) bits i * digitProduct certificate data cycles i)
    (certified : PointerCertified certificate data cycles) :
    recordInputClaim draws pushed (∑ i : Fin (2 ^ view.logRecords),
      if i.val < view.live then digitProduct certificate data cycles i else 0) =
      cubeSum (recordSummand view certificate weights bits cycles draws data) := by
  rw [cubeSum_eq_sum, recordInputClaim]
  simp only [record_vertex view certificate weights bits cycles draws data certified,
    recordWeightTable, add_mul, Finset.sum_add_distrib, Finset.sum_mul, hpushed,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero]

/-- The weight adds one degree to the digit product and equality adds one to the residual. -/
lemma record_degree (i : Fin view.logRecords) :
    (recordSummand view certificate weights bits cycles draws data).degreeOf i ≤
      max (certificate.digitCount + 1) 3 := by
  unfold recordSummand
  refine (degreeOf_add_le i _ _).trans (max_le_max ?_ ?_)
  · rw [Nat.add_comm]
    refine (degreeOf_mul_le i _ _).trans (Nat.add_le_add ?_ ?_)
    · exact (degreeOf_add_le i _ _).trans (max_le (degreeOf_tableExtension _ _)
        ((degreeOf_C_mul_le _ _ _).trans (degreeOf_liveMask view.live_le i)))
    · refine (degreeOf_prod_le i _ _).trans ?_
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun u _ =>
        degreeOf_tableExtension (certificate.readTable data cycles (mirrorCoefficients draws)
          (certificate.digit u)) i)
  · refine (degreeOf_mul_le i _ _).trans
      (Nat.add_le_add (degreeOf_tableExtension _ _) (show _ ≤ 2 from ?_))
    refine degreeOf_substituted_residual_le view certificate cycles _ _ i ?_
    rintro (_ | j)
    · exact degreeOf_liveMask view.live_le i
    · exact degreeOf_tableExtension _ _

/-- The cap never changes the polynomial in a record member. -/
lemma recordMember_summand :
    (recordMember view certificate weights bits cycles draws).summand data =
      recordSummand view certificate weights bits cycles draws data := by
  exact ite_eq_left (record_degree view certificate weights bits cycles draws data)

/-- Evaluating the record polynomial at the host point gives the verifier's terminal. -/
lemma record_terminal (p : Fin view.logRecords → F128) :
    let member := recordMember view certificate weights bits cycles draws
    ∀ host : HostView view.logRecords certificate.readCount,
      host.windowPoint = p → host.ownOutputs = member.outputs data p →
      member.expectedFinalClaim host = eval p (member.summand data) := by
  intro member host hp hout
  dsimp only [member] at hout ⊢
  rw [recordMember_summand]
  simp only [recordMember, hp, hout, recordSummand, map_add, map_mul, map_prod, eval_C,
    eval_equality_table, eval_liveMask, eval_substituted_polynomial]
  simp only [eval_tableExtension]
  refine congrArg₂ (· + ·) rfl (congrArg₂ (· * ·) rfl ?_)
  apply congrArg (fun g => eval g (certificate.residual cycles (mirrorCoefficients draws)))
  funext j
  cases j
  · exact (eval_liveMask p view.live).symm
  · exact (eval_tableExtension p _).symm

end BinaryJoltQed.Piop.Integer.Bridge
