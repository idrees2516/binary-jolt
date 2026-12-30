import BinaryJoltQed.Piop.Integer.Bridge.Proofs.PointerRelation
import BinaryJoltQed.Piop.Integer.Bridge.Statements
import ArkLib.Data.MvPolynomial.Degrees
import ToMathlib.Algebra.MvPolynomial.SchwartzZippel

/-!
# Soundness of the affine pointer certificate at one cycle point

The verifier checks the certificate at one uniform cycle point, drawn after the pointer is
committed. If the pointer is not one-hot, one nonzero polynomial of degree at most two in each
cycle coordinate vanishes wherever the certificate holds. Schwartz–Zippel then bounds the
passing points by $2 \log T \cdot q^{\log T - 1}$ of the $q^{\log T}$ points.

The bound holds for any pointer layout and live prefix, so the M table and each Xbigint class
share it. It is the counterpart of Binary's `card_certifiedUndecoded_le`.

## Main results

* `PointerLayout.card_certified_le`: the count of passing points, times $q$.
* `PointerLayout.certified_le_certificateError`: the same bound as a probability.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Integer.Bridge.PointerLayout

open Interactive Verifier.Transcript MvPolynomial

variable {O : OracleBundle} {logT logRecords : ℕ} (layout : PointerLayout O logT logRecords)
  (live : ℕ) (data : O.Data)

/-- **The pointer certificate's error** $2 \log T / q$ over a uniform cycle point, whatever the
number of records.

It is not a union bound. One failing record and digit is fixed by the committed data. A digit
of width $w$ fails on at most $2w/q$ of the points, and $w$ is at most $\log T$.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs:618` (`MirrorCertificate::residual`) -/
def certificateError (logT : ℕ) : ℚ :=
  (2 * logT : ℚ) / Fintype.card F128

open Classical in
/-- **A pointer that is not one-hot passes the certificate rarely**: on at most
$2 \log T \cdot q^{\log T - 1}$ of the $q^{\log T}$ cycle points. The count is multiplied by $q$.

Why the premise: on a one-hot pointer with zero padding, every point passes. -/
theorem card_certified_le (hNot : ¬ layout.OneHot live data) :
    (Finset.univ.filter fun point : Fin logT → F128 => layout.Certified live data point).card *
      Fintype.card F128 ≤ 2 * logT * Fintype.card F128 ^ logT := by
  obtain ⟨g, hDegree, hg, hVanish⟩ := layout.exists_residual_of_not_oneHot live data hNot
  have hTotal : g.totalDegree ≤ 2 * logT := by
    have h := totalDegree_le_card_mul_of_mem_restrictDegree _ 2
      ((mem_restrictDegree_iff_degreeOf_le _ _).mpr hDegree)
    rw [Fintype.card_fin] at h
    omega
  have bound := schwartz_zippel_counting g hg (fun _ => Finset.univ) (2 * logT)
    (Fintype.card F128) hTotal (fun _ => le_rfl)
  simp only [Fintype.piFinset_univ, Finset.card_univ, Finset.prod_const,
    Fintype.card_fin] at bound
  refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card fun point hPoint => ?_)) bound
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hPoint ⊢
  exact hVanish point hPoint

open Classical in
/-- **The certificate's error as a probability**: over a uniform cycle point, a pointer that is
not one-hot passes with probability at most `certificateError`, that is $2 \log T / q$. -/
theorem certified_le_certificateError (hNot : ¬ layout.OneHot live data) :
    ((Finset.univ.filter fun point : Fin logT → F128 =>
      layout.Certified live data point).card : ℚ) / Fintype.card F128 ^ logT ≤
      certificateError logT := by
  have hq : (0 : ℚ) < Fintype.card F128 := by exact_mod_cast Fintype.card_pos
  have hCast : (((Finset.univ.filter fun point : Fin logT → F128 =>
      layout.Certified live data point).card : ℕ) : ℚ) * Fintype.card F128 ≤
      2 * logT * (Fintype.card F128 : ℚ) ^ logT := by
    exact_mod_cast layout.card_certified_le live data hNot
  rw [certificateError, div_le_div_iff₀ (pow_pos hq _) hq]
  calc _ ≤ 2 * logT * (Fintype.card F128 : ℚ) ^ logT := hCast
    _ = _ := by ring

/-- **Completeness of the certificate**: a one-hot pointer with zero padding passes at every
cycle point. -/
theorem certified_of_oneHot (hOne : layout.OneHot live data) (point : Fin logT → F128) :
    layout.Certified live data point :=
  (layout.certified_iff_oneHot live data).mpr hOne point

end BinaryJoltQed.Piop.Integer.Bridge.PointerLayout
