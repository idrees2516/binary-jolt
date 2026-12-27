import BinaryJoltQed.Piop.Stages.BatchSide
import BinaryJoltQed.Piop.Stages.Examples.EvalThenEval

/-!
# Example: a batch that also reduces a polynomial identity to its point

The batch `sumsToEvals` of `EvalThenEval.lean` reduces the sum claims `∑_y f_m(y) = v_m` to the
evaluation claims `f_m(r) = a_m` at its batch point `r`. Here it also carries a side family:
multilinear polynomials `h_i` of the committed data in the batch's variables. The side claim is
that every `h_i` is the zero polynomial, and the side output claim is that every `h_i` vanishes
at `r`, which the output claims already carry as their point. The verifier is unchanged, and so
is the error: a nonzero `h_i` after the challenges so far has degree at most one in the next
round's variable, so the next challenge makes it zero with probability at most `1 / |F|`, the
error of a round of degree one.

`memory.read` has this shape: its address rounds also reduce the claim that the mirror residuals
of the RAM chunks, with their cycle variables set to `r₃`, are zero, to the output claim that
they vanish at the address point.

## Main definitions

* `sumsToEvalsSide`: a multilinear side family on `sumsToEvals`.

## Main statements

* `sumsToEvals_stageWithSide_cert`: `sumsToEvals` with the side family is certified, at its errors.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages.Examples

open Interactive Interaction OracleComp
open Verifier.Transcript (F128)

variable {ι κ : Type} {n : ℕ} {O : OracleBundle} [Fintype ι] [DecidableEq ι]
  (f : ι → O.Data → MvPolynomial (Fin n) F128) (h : κ → O.Data → MvPolynomial (Fin n) F128)

/-- **A multilinear side family on the batch `sumsToEvals`**: the polynomials `h_i` of the committed
data, of degree at most one in each variable, the degree of the batch's rounds. The side output
claim is that every `h_i` vanishes at the point of the output claims, which is the batch point. -/
def sumsToEvalsSide (sideDeg : ∀ i d k, (h i d).degreeOf k ≤ 1) : (sumsToEvals f).Side κ where
  poly _ d i := h i d
  degree_le _ d i k := sideDeg i d k
  post y d := ∀ i, MvPolynomial.eval y.point (h i d) = 0
  post_iff _ _ _ _ _ _ := Iff.rfl

/-- **The batch `sumsToEvals` with a multilinear side family is certified**, at the batch's
errors, when every `f_m` and every `h_i` is multilinear: from true sum claims and zero `h_i`, the
honest run gives true evaluation claims and every `h_i` zero at the batch point; from false sum
claims or a nonzero `h_i`, a run reaches true output claims only through a bad challenge. -/
theorem sumsToEvals_stageWithSide_cert (deg : ∀ m d k, (f m d).degreeOf k ≤ 1)
    (sideDeg : ∀ i d k, (h i d).degreeOf k ≤ 1) :
    ((sumsToEvals f).stageWithSide (sumsToEvalsSide f h sideDeg)).Cert :=
  Batch.stageWithSide_cert (sumsToEvals_memberFacts deg) _

end BinaryJoltQed.Piop.Stages.Examples
