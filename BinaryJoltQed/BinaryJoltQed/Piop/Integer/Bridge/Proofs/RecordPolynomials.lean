import BinaryJoltQed.Piop.Integer.Bridge.Proofs.Cube
import BinaryJoltQed.Piop.Integer.Bridge.Defs.Certificate

/-!
# Polynomials of the record member

The live mask, the equality table and the substituted certificate residual are the building
blocks of the record member and of the M record reduction. This file evaluates them and bounds
their degree in each record variable.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Integer.Bridge

open MvPolynomial Hosted Verifier.Transcript Interactive

variable {n : ℕ}

/-- **The live mask evaluates to the live mass**: at any point $p$, the mask's value is the sum of
$\mathrm{eq}(p, i)$ over the live records $i$. -/
lemma eval_liveMask (p : Fin n → F128) (live : ℕ) :
    eval p (liveMask n live) = liveMass p live := by
  simp only [liveMask, map_sum, eval_cubeWeightPolynomial, liveMass]

/-- **The live mask has degree at most one in each variable.** The premise `live ≤ 2 ^ n` keeps
every basis polynomial an equality polynomial of a vertex. -/
lemma degreeOf_liveMask {live : ℕ} (h : live ≤ 2 ^ n) (i : Fin n) :
    (liveMask n live).degreeOf i ≤ 1 := by
  refine (degreeOf_sum_le i _ _).trans (Finset.sup_le fun j hj => ?_)
  have hindex : j < 2 ^ n := (Finset.mem_range.mp hj).trans_le h
  rw [cubeWeightPolynomial_eq (n := n) ⟨j, hindex⟩]
  exact eqPolynomial_degreeOf _ _

/-- **Interpolating equality weights gives the equality kernel**: the multilinear extension of
$i \mapsto \mathrm{eq}(x, i)$, evaluated at $y$, is $\mathrm{eq}(x, y)$. -/
lemma eval_equality_table (x y : Fin n → F128) :
    eval y (tableExtension (fun i => cubeWeight x i)) = Records.pointEq x y := by
  rw [tableExtension_eq_MLE, Records.pointEq, ← eqTilde_eq_prod x y, eqTilde]
  apply congrArg (eval y)
  symm
  refine eq_MLE_of_degreeOf_le_one_of_eval_zeroOne_eq _ _ (eqPolynomial_degreeOf _) ?_
  intro v
  rw [Function.comp_apply, cubeWeight_eq_eval, Equiv.symm_apply_apply, eqPolynomial_symm]

/-- **Substitution commutes with evaluation**: evaluating `f` with each variable replaced by the
polynomial `g i` gives `f` evaluated at the values `g i (p)`. -/
lemma eval_substituted_polynomial {σ : Type} (p : Fin n → F128)
    (g : σ → MvPolynomial (Fin n) F128) (f : MvPolynomial σ F128) :
    eval p (aeval g f) = eval (fun i => eval p (g i)) f := by
  rw [aeval_eq_bind₁]
  exact eval₂Hom_bind₁ (RingHom.id F128) p g f

variable {O : OracleBundle} (view : BridgeView O) (certificate : PointerCertificateView view)

/-- **The substituted certificate residual is quadratic in each record variable**: replacing each
certificate read and the live mask by a polynomial of degree at most one in variable `i` leaves the
mirror and padding residual of degree at most two in `i`. -/
lemma degreeOf_substituted_residual_le (cycles : Fin view.logT → F128)
    (mirror : Fin certificate.mirrorCount → F128)
    (g : Option (Fin certificate.readCount) → MvPolynomial (Fin view.logRecords) F128)
    (i : Fin view.logRecords) (hg : ∀ j, (g j).degreeOf i ≤ 1) :
    (aeval g (certificate.residual cycles mirror)).degreeOf i ≤ 2 := by
  simp only [PointerCertificateView.residual_eq, map_add, map_mul, map_one, map_sum,
    aeval_C, algebraMap_eq, aeval_X]
  refine (degreeOf_add_le i _ _).trans (max_le ?_ ?_)
  · exact (degreeOf_mul_le i _ _).trans (Nat.add_le_add
      ((degreeOf_add_le i _ _).trans (max_le (by simp) (hg _))) (hg _))
  · refine (degreeOf_sum_le i _ _).trans (Finset.sup_le fun j _ => ?_)
    refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_add_le i _ _).trans (max_le ?_ ?_))
    · simp
    · exact (degreeOf_mul_le i _ _).trans (Nat.add_le_add (hg _) (hg _))

end BinaryJoltQed.Piop.Integer.Bridge
