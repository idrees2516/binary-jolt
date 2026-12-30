import BinaryJoltQed.Piop.Integer.Bridge.Proofs.PointerRelation
import BinaryJoltQed.Piop.Integer.Bridge.Statements

/-!
# The M table's pointer certificate

The M table's pointer certificate is the shared affine pointer certificate of
`Proofs/PointerRelation.lean`, at the M pointer and the M live count. This file transports the
shared results to the M names and adds the cycle count identity, which is specific to M.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Integer.Bridge.CertificateProofs

open Interactive Verifier.Transcript MvPolynomial

variable {O : OracleBundle} {v : BridgeView O} (c : PointerCertificateView v)
  (data : O.Data) (p : Fin v.logT → F128)

/-- The mixed-radix bijection orders cycles with the low digit first. -/
def cycleEquiv (v : BridgeView O) :
    (∀ d, Fin (2 ^ v.pointer.width d)) ≃ Fin (2 ^ v.logT) :=
  v.pointer.cycleEquiv

/-- Decoding a cycle by the bijection extracts the bits at the digit's offset. -/
lemma cycle_digit (t : Fin (2 ^ v.logT)) (d : Fin v.pointer.digitCount) :
    ((cycleEquiv v).symm t d).val = t.val / 2 ^ v.pointer.start d % 2 ^ v.pointer.width d :=
  PointerLayout.cycle_digit t d

/-- The direct digit products extend the pointer indicators. -/
private lemma product_eq : DigitsMatchPointer c data p :=
  fun r _ => v.pointer.digitProduct_eq_indicator data r p

/-- The degree and linearity statements are those of the shared certificate. -/
theorem pointer_residual_degrees : PointerResidualDegrees := by
  intro O v c data
  exact ⟨product_eq c data, fun r => ⟨fun m => v.pointer.residualAt_degree_le v.live data r m,
    fun p => v.pointer.residualAt_linear v.live data r p⟩⟩

/-- The live digit products sum to the extension of the cycle count table. -/
lemma count_eq : multilinearAt p (liveCountTable v data) =
    ∑ i : Fin (2 ^ v.logRecords), if i.val < v.live then digitProduct c data p i else 0 := by
  simp only [multilinearAt, liveCountTable, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i.val < v.live
  · simp only [h, ite_true, product_eq c data p i h, multilinearAt]
  · simp [h]

/-- Interpolation identifies both the digit identities and the cycle count identity. -/
theorem pointer_identities_iff : PointerIdentitiesIff := by
  intro O v c data
  refine ⟨v.pointer.certified_iff_oneHot v.live data, ?_⟩
  simp_rw [← count_eq c data]
  constructor
  · intro h t
    simpa only [← eval_tableExtension, eval_tableExtension_vertex] using h (bitVertex t)
  · intro h p
    simp only [multilinearAt, ← Finset.sum_add_distrib, ← mul_add, h _]

end BinaryJoltQed.Piop.Integer.Bridge.CertificateProofs
