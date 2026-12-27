import BinaryJoltQed.Piop.Stages.HostedBatchCert
import BinaryJoltQed.Piop.Stages.Examples.BatchWithSide

/-!
# Example: a batch hosting a longer group with a member of no variables

The batch `sumsToEvals` of `EvalThenEval.lean` has `n` rounds of degree one. Here it hosts a
group of two members over `n + 2` rounds, more than the native batch:

* a multilinear polynomial `g` in `n + 2` variables, on all the group's rounds, whose input claim
  is its sum `∑_y g(y) = v` and whose output claim is `g(r) = y` at the group's point;
* a member of no variables, the constant `c` of the committed data, whose input claim is `c = w`
  and whose output claim is `c = z`. It has the empty window, so it is idle in every round, and
  the verifier weighs it by the idle factor `∏_j (1 − r_j)` of all `n + 2` rounds. Rust has such
  members: a family core of exponent zero
  (`crates/binary-jolt-verifier/src/stages/hosted.rs::HostSchedule::new`).

The merged batch has `n + 2` rounds, all of degree one, and the native block starts at round
`2`, as in Rust's test of a hosted member of 5 rounds over a native batch of 3
(`crates/binary-jolt-verifier/src/stages/hosted.rs:192-200`). Its error is
`(n + 3) / |F|`.

## Main definitions

* `LongGroupClaims`: the output claims of the group.
* `longGroup`: the group.

## Main statements

* `longGroup_memberFacts`: the group's members satisfy their member facts when `g` is multilinear.
* `longHosted_coords_inl`: a native variable `k` is bound in round `2 + k`.
* `longHosted_errBound`: the error of the merged batch is `(n + 3) / |F|`.
* `longHosted_cert`, `longHosted_stageWithSide_cert`: the merged batch is certified, also with a
  side family of the native batch.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages.Examples

open Interactive
open Verifier.Transcript (F128)
open scoped ENNReal

variable (n : ℕ) in
/-- **The output claims of the group**: the group's point `r`, the value `y` that the output
claim `g(r) = y` gives, and the value `z` of the constant `c`. -/
structure LongGroupClaims where
  /-- The group's point, the last `n + 2` coordinates of the batch point. -/
  point : Fin (n + 2) → F128
  /-- The claimed value of `g` at the point. -/
  value : F128
  /-- The claimed value of the constant. -/
  scalar : F128

variable {n : ℕ} {O : OracleBundle} (g : O.Data → MvPolynomial (Fin (n + 2)) F128)
  (c : O.Data → F128)

/-- **A hosted group of `n + 2` rounds with a member of no variables.** Member `true` is `g`, on
all the group's rounds; member `false` is the constant `c`, with the empty window. The input
claims are the pair `(v, w)` of `∑_y g(y) = v` and `c = w`; the prover sends `(y, z)`, the terms
are `y` and `z`, and the output claims are `g(r) = y` and `c = z`. -/
def longGroup : HostedGroup O (F128 × F128) (LongGroupClaims n) where
  Member := Bool
  rounds := n + 2
  window
    | true => MemberWindow.full
    | false => MemberWindow.range (n + 2) 0 le_rfl
  degree _ := 1
  degree_pos _ := le_rfl
  deferred := none
  SentOut := F128 × F128
  claim x
    | true => x.1
    | false => x.2
  term _ _ sent
    | true => sent.1
    | false => sent.2
  makeOutput _ r _ sent _ := ⟨r, sent.1, sent.2⟩
  summand _ d
    | true => g d
    | false => MvPolynomial.C (c d)
  honestSent _ r d := (MvPolynomial.eval r (g d), c d)
  Pre x d := x.1 = Hosted.cubeSum (g d) ∧ x.2 = c d
  Post y d := MvPolynomial.eval y.point (g d) = y.value ∧ c d = y.scalar

/-- The sum of a constant over the cube of no variables is the constant. -/
private theorem cubeSum_C_zero (a : F128) :
    Hosted.cubeSum (MvPolynomial.C a : MvPolynomial (Fin 0) F128) = a := by
  simp [Hosted.cubeSum]

variable {g c}

/-- **The group's members satisfy their member facts** when `g` is multilinear: the constant has
no variable, its sum over the cube of no variables is itself, and its value at every point is
itself. -/
theorem longGroup_memberFacts (deg : ∀ d k, (g d).degreeOf k ≤ 1) :
    (longGroup g c).MemberFacts where
  degree_le _ d
    | true, k => deg d k
    | false, k => k.elim0
  claim_of_pre _ d pre
    | true => pre.1
    | false => pre.2.trans (cubeSum_C_zero (c d)).symm
  pre_of_claim _ d h := ⟨h true, (h false).trans (cubeSum_C_zero (c d))⟩
  honest_term _ _ _ m _ _ := match m with
    | true => rfl
    | false => (MvPolynomial.eval_C _).symm
  honest_post _ _ _ _ _ := ⟨rfl, rfl⟩
  term_of_post _ _ _ _ _ _ post m _ := match m with
    | true => post.1.symm
    | false => post.2.symm.trans (MvPolynomial.eval_C _).symm
  residual_of_post _ _ _ _ _ _ _ _ h := nomatch h

variable {ι : Type} [Fintype ι] [DecidableEq ι] {f : ι → O.Data → MvPolynomial (Fin n) F128}

variable (f g c) in
/-- **The native block starts at round `2`**: the native variable `k` is bound in round `2 + k`,
the native offset `(n + 2) − n` (`hostExtend_coords_inl`). -/
theorem longHosted_coords_inl (m : ι) (k : Fin n) :
    (((hostExtend (sumsToEvals f) (longGroup g c)).window (.inl m)).coords k).val = 2 + k.val := by
  show max n (n + 2) - n + k.val = 2 + k.val
  omega

variable (f g c) in
/-- **The error of the merged batch is `(n + 3) / |F|`**: `1 / |F|` at the coefficients and
`1 / |F|` at each of the `n + 2` rounds, all of degree one. -/
theorem longHosted_errBound :
    (hostExtend (sumsToEvals f) (longGroup g c)).errBound = (n + 3 : ℝ≥0∞) / Fintype.card F128 := by
  have one (j : Fin (max (sumsToEvals f).rounds (longGroup g c).rounds)) :
      max (paddedDegree _ (sumsToEvals f).degree j) (paddedDegree _ (longGroup g c).degree j) =
        1 := by
    unfold paddedDegree
    split <;> split <;> rfl
  have rounds : max (sumsToEvals f).rounds (longGroup g c).rounds = n + 2 :=
    max_eq_right (Nat.le_add_right n 2)
  rw [hostExtend_errBound]
  simp only [one, Nat.cast_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, rounds,
    nsmul_eq_mul, mul_one]
  congr 1
  push_cast
  ring

/-- **The merged batch is certified** when every `f_m` and `g` is multilinear. -/
theorem longHosted_cert (deg : ∀ m d k, (f m d).degreeOf k ≤ 1)
    (gdeg : ∀ d k, (g d).degreeOf k ≤ 1) :
    (hostExtend (sumsToEvals f) (longGroup g c)).stage.Cert :=
  hostExtend_stage_cert (sumsToEvals_memberFacts deg) (longGroup_memberFacts gdeg) (.inl rfl)

/-- **The merged batch with the native side family is certified**: the multilinear side
polynomials `h_i` of `sumsToEvalsSide`, in the native rounds, read the last `n` rounds of the
merged batch. -/
theorem longHosted_stageWithSide_cert {κ : Type} {h : κ → O.Data → MvPolynomial (Fin n) F128}
    (deg : ∀ m d k, (f m d).degreeOf k ≤ 1) (gdeg : ∀ d k, (g d).degreeOf k ≤ 1)
    (sideDeg : ∀ i d k, (h i d).degreeOf k ≤ 1) :
    ((hostExtend (sumsToEvals f) (longGroup g c)).stageWithSide
      (hostExtendSide (sumsToEvalsSide f h sideDeg))).Cert :=
  hostExtend_stageWithSide_cert (sumsToEvals_memberFacts deg) (longGroup_memberFacts gdeg)
    (.inl rfl) _

end BinaryJoltQed.Piop.Stages.Examples
