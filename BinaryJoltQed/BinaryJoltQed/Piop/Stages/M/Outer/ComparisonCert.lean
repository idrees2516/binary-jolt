import BinaryJoltQed.Piop.Integer.Records.Proofs.Sparse.Claims
import BinaryJoltQed.Piop.Integer.Records.Proofs.Sparse.Comparison
import BinaryJoltQed.Piop.Stages.M.Outer.Comparison
import BinaryJoltQed.Piop.Stages.BatchCert
import VCVio.OracleComp.Constructions.SampleableType.SchwartzZippel

/-!
# Certificates of the sparse comparison and sign-extension draws

A failing record makes the comparison claim, as a function of the draws $\tau, \xi, \alpha, \beta$,
a nonzero polynomial: multilinear in $\tau$ and $\xi$ and linear in $(\alpha, \beta)$, of total
degree at most $m + 7$. A destination word that is not sign-extended makes the sign-extension
claim a nonzero multilinear polynomial in $\tau, \xi$, of total degree at most $m + 6$. The
Schwartz–Zippel lemma bounds the draws at which they vanish. These are Rust's losses
(`crates/binary-jolt-verifier/src/bitz/sparse.rs:400` and line 423).

## Main statements

* `comparisonDrawStage_cert`, `signExtDrawStage_cert`: the draws are certified.
* `ComparisonBlock.comparisonMemberFacts`: the comparison member satisfies the member facts of a
  hosted group, so `hostExtend` merges it into the native batch.
* `ComparisonBlock.endpointCount_cases`: the prover sends 7 or 8 endpoint values.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages.M

open Interactive OracleComp MvPolynomial
open Verifier.Transcript (F128)
open Integer.Records (MemberClaimHolds comparisonMember pointEq subPoint boolField)
open Integer.Records.SparseProof (host_cube comparison_terminal)
open scoped ENNReal BigOperators

/-- **Schwartz–Zippel for a function of the draws.** A function of a uniform draw that a nonzero
polynomial of total degree at most `d` computes vanishes with probability at most `d / q`. -/
theorem prob_eq_zero_le_of_totalDegree {n d : ℕ} (f : (Fin n → F128) → F128)
    (p : MvPolynomial (Fin n) F128) (value : ∀ x, eval x p = f x) (degree : p.totalDegree ≤ d)
    (nonzero : ¬ ∀ x, f x = 0) :
    Pr{let x ← $ᵗ (Fin n → F128)}[f x = 0] ≤ (d : ℝ≥0∞) / Fintype.card F128 := by
  have hp : p ≠ 0 := fun h => nonzero fun x => by rw [← value, h, map_zero]
  simpa only [value] using prEvent_eval_eq_zero_univ_le_div (F := F128) p hp degree

section Weights

variable {m n : ℕ} (vars : Fin m → Fin n)

/-- The equality weight $\mathrm{eq}(x|_{vars}, y)$ as a polynomial in `x`, one affine factor
$(1 - y_j) + x_j (2 y_j - 1)$ per coordinate. -/
def eqPoly (y : Fin m → F128) : MvPolynomial (Fin n) F128 :=
  ∏ j, (C (1 - y j) + X (vars j) * C (2 * y j - 1))

theorem eval_eqPoly (y : Fin m → F128) (x : Fin n → F128) :
    eval x (eqPoly vars y) = pointEq (fun j => x (vars j)) y := by
  simp only [eqPoly, pointEq, map_prod, map_add, map_mul, eval_C, eval_X]
  exact Finset.prod_congr rfl fun j _ => by ring

/-- The Boolean weight $\mathrm{eq}(x|_{vars}, i)$ of an index as a polynomial in `x`. -/
def cubeWeightPoly (i : ℕ) : MvPolynomial (Fin n) F128 :=
  ∏ k : Fin m, if i.testBit k then X (vars k) else 1 - X (vars k)

theorem eval_cubeWeightPoly (i : ℕ) (x : Fin n → F128) :
    eval x (cubeWeightPoly vars i) = Integer.cubeWeight (fun k => x (vars k)) i := by
  simp only [cubeWeightPoly, Integer.cubeWeight, map_prod, apply_ite (eval x), map_sub, map_one,
    eval_X]

private theorem totalDegree_X_le (i : Fin n) :
    (X i : MvPolynomial (Fin n) F128).totalDegree ≤ 1 :=
  (totalDegree_X i).le

private theorem totalDegree_prod_le_card {f : Fin m → MvPolynomial (Fin n) F128}
    (h : ∀ j, (f j).totalDegree ≤ 1) : (∏ j, f j).totalDegree ≤ m :=
  (totalDegree_finsetProd _ _).trans
    ((Finset.sum_le_sum fun j _ => h j).trans (by simp))

theorem totalDegree_eqPoly (y : Fin m → F128) : (eqPoly vars y).totalDegree ≤ m :=
  totalDegree_prod_le_card fun j => (totalDegree_add _ _).trans (max_le
    ((totalDegree_C _).le.trans (Nat.zero_le _))
    ((totalDegree_mul _ _).trans
      (Nat.add_le_add (totalDegree_X_le (vars j)) (totalDegree_C _).le)))

theorem totalDegree_cubeWeightPoly (i : ℕ) : (cubeWeightPoly vars i).totalDegree ≤ m := by
  unfold cubeWeightPoly
  exact totalDegree_prod_le_card fun k => by
    split_ifs
    · exact totalDegree_X_le _
    · exact (totalDegree_sub _ _).trans (max_le (totalDegree_one.le.trans (Nat.zero_le _))
      (totalDegree_X_le _))

end Weights

namespace ComparisonBlock

variable {O : OracleBundle} (block : ComparisonBlock O)

/-- The summand of a comparison at a point is $\mathrm{eq}(\tau, i)
(\alpha \, \mathrm{eq}(\xi, b) \, a \, b' + \beta \, e \, y)$, with $a, b', e, y$ independent of the
draws. -/
private theorem summand_shape (op : Integer.Records.MOpcode) (n : ℕ)
    (r : ℕ → Integer.Records.MRecord) (live : ℕ) (point : Fin (12 + n) → F128) :
    ∃ a b e y : F128, ∀ tau xi (alpha beta : F128),
      (comparisonMember op n r tau xi alpha beta live).summand point =
        pointEq tau (subPoint point 12 n) *
          (alpha * pointEq xi (subPoint point 0 6) * a * b + beta * e * y) :=
  ⟨_, _, _, _, fun _ _ _ _ => rfl⟩

/-- The coordinate of $\tau_j$ among the draws. -/
def tauVar (j : Fin block.logCapacity) : Fin (block.logCapacity + 8) := ⟨j, by omega⟩

/-- The coordinate of $\xi_j$ among the draws. -/
def xiVar (j : Fin 6) : Fin (block.logCapacity + 8) := ⟨block.logCapacity + j, by omega⟩

/-- The comparison claim on fixed data is a polynomial in the draws of total degree at most
$m + 7$. -/
private theorem claim_poly (d : O.Data) :
    ∃ p : MvPolynomial (Fin (block.logCapacity + 8)) F128,
      p.totalDegree ≤ block.logCapacity + 7 ∧
        ∀ c, eval c p = Integer.Records.cubeSum (block.member d c).summand := by
  choose a b e y h using fun x : Fin (2 ^ (12 + block.logCapacity)) =>
    summand_shape block.opcode block.logCapacity (block.records d) block.live
      fun j => boolField (x.val.testBit j)
  let pt := fun x : Fin (2 ^ (12 + block.logCapacity)) => fun j : Fin (12 + block.logCapacity) =>
    boolField (x.val.testBit j)
  refine ⟨∑ x, eqPoly block.tauVar (subPoint (pt x) 12 block.logCapacity) *
      (X ⟨block.logCapacity + 6, by omega⟩ * eqPoly block.xiVar (subPoint (pt x) 0 6) *
          C (a x) * C (b x) + X ⟨block.logCapacity + 7, by omega⟩ * C (e x) * C (y x)),
    totalDegree_finsetSum_le fun x _ => ?_, fun c => ?_⟩
  · have hτ := totalDegree_eqPoly block.tauVar (subPoint (pt x) 12 block.logCapacity)
    have hξ := totalDegree_eqPoly block.xiVar (subPoint (pt x) 0 6)
    have hα := totalDegree_X_le (n := block.logCapacity + 8) ⟨block.logCapacity + 6, by omega⟩
    have hβ := totalDegree_X_le (n := block.logCapacity + 8) ⟨block.logCapacity + 7, by omega⟩
    refine (totalDegree_mul _ _).trans (Nat.add_le_add hτ ((totalDegree_add _ _).trans
      (max_le ?_ ?_)))
    · refine (totalDegree_mul _ _).trans ((Nat.add_le_add ((totalDegree_mul _ _).trans
        (Nat.add_le_add ((totalDegree_mul _ _).trans (Nat.add_le_add hα hξ))
          (totalDegree_C _).le))
          (totalDegree_C _).le).trans (by omega))
    · exact (totalDegree_mul _ _).trans ((Nat.add_le_add ((totalDegree_mul _ _).trans
        (Nat.add_le_add hβ (totalDegree_C _).le)) (totalDegree_C _).le).trans (by omega))
  · simp only [map_sum, map_mul, map_add, eval_X, eval_C, eval_eqPoly]
    exact Finset.sum_congr rfl fun x _ => (h x _ _ _ _).symm

/-- Draws with given $\tau, \xi, \alpha, \beta$. -/
def drawsOf (τ : Fin block.logCapacity → F128) (ξ : Fin 6 → F128) (α β : F128) :
    block.Draws :=
  fun j => if h : j.val < block.logCapacity then τ ⟨j, h⟩
    else if h' : j.val < block.logCapacity + 6 then ξ ⟨j - block.logCapacity, by omega⟩
    else if j.val = block.logCapacity + 6 then α else β

private theorem member_drawsOf (d : O.Data) (τ ξ) (α β : F128) :
    block.member d (block.drawsOf τ ξ α β) =
      comparisonMember block.opcode block.logCapacity (block.records d) τ ξ α β block.live := by
  have hτ : block.tau (block.drawsOf τ ξ α β) = τ := funext fun j => by
    simp only [tau, drawsOf, dite_eq_left j.isLt]
  have hξ : block.xi (block.drawsOf τ ξ α β) = ξ := funext fun j => by
    simp only [xi, drawsOf,
      dite_eq_right (show ¬ block.logCapacity + j.val < block.logCapacity by omega),
      dite_eq_left (show block.logCapacity + j.val < block.logCapacity + 6 by omega)]
    exact congrArg ξ (Fin.ext (Nat.add_sub_cancel_left ..))
  have hα : block.alpha (block.drawsOf τ ξ α β) = α := by
    simp only [alpha, drawsOf,
      dite_eq_right (show ¬ block.logCapacity + 6 < block.logCapacity by omega),
      dite_eq_right (show ¬ block.logCapacity + 6 < block.logCapacity + 6 by omega), ↓reduceIte]
  have hβ : block.beta (block.drawsOf τ ξ α β) = β := by
    simp only [beta, drawsOf,
      dite_eq_right (show ¬ block.logCapacity + 7 < block.logCapacity by omega),
      dite_eq_right (show ¬ block.logCapacity + 7 < block.logCapacity + 6 by omega),
      ite_eq_right (show block.logCapacity + 7 ≠ block.logCapacity + 6 by omega)]
  simp only [member, hτ, hξ, hα, hβ]

end ComparisonBlock

variable {O : OracleBundle} {In : Type}

/-- **The comparison draw is certified** with error $(m + 7)/q$. From records that pass the
comparison, the claim holds at every draw. From a failing record it holds at a uniform draw with
probability at most $(m + 7)/q$; false carried claims stay false. -/
theorem comparisonDrawStage_cert (block : ComparisonBlock O) (Carry : In → O.Data → Prop) :
    (comparisonDrawStage block Carry).Cert := by
  have iff := Integer.Records.SparseProof.comparison_test block.opcode block.comparison
    block.present block.logCapacity
  refine drawStage_cert (fun x d c pre => ⟨(iff _).mp pre.1 _ _ _ _, pre.2⟩) fun x d bad => ?_
  by_cases carry : Carry x d
  · obtain ⟨p, degree, value⟩ := block.claim_poly d
    have nonzero : ¬ ∀ c, Integer.Records.cubeSum (block.member d c).summand = 0 :=
      fun zero => bad ⟨(iff _).mpr fun τ ξ α β => by
        have h := zero (block.drawsOf τ ξ α β)
        rw [block.member_drawsOf] at h
        exact h, carry⟩
    exact (prEvent_mono _ _ _ fun c h => h.1).trans
      (prob_eq_zero_le_of_totalDegree _ p value degree nonzero)
  · exact (prEvent_mono _ _ (fun _ => False) fun _ h => carry h.2).trans (by simp)

namespace SignExtBlock

variable (block : SignExtBlock O)

/-- The sign-extension claim on fixed data is a polynomial in the draws of total degree at most
$m + 6$. -/
private theorem claim_poly (d : O.Data) :
    ∃ p : MvPolynomial (Fin (block.logCapacity + 6)) F128,
      p.totalDegree ≤ block.logCapacity + 6 ∧ ∀ c, eval c p = block.claim d c := by
  let tauVar : Fin block.logCapacity → Fin (block.logCapacity + 6) := fun j => ⟨j, by omega⟩
  let xiVar : Fin 6 → Fin (block.logCapacity + 6) := fun j =>
    ⟨block.logCapacity + j, by omega⟩
  refine ⟨∑ i : Fin (2 ^ block.logCapacity), cubeWeightPoly tauVar i *
      ∑ b ∈ (Finset.range 64).filter (block.signBit < ·), cubeWeightPoly xiVar b *
        C (boolField ((block.records d i).rd.getLsbD b) +
          boolField ((block.records d i).rd.getLsbD block.signBit)),
    totalDegree_finsetSum_le fun i _ => ?_, fun c => ?_⟩
  · refine (totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_cubeWeightPoly _ _)
      (totalDegree_finsetSum_le fun b _ => ?_))
    exact (totalDegree_mul _ _).trans ((Nat.add_le_add (totalDegree_cubeWeightPoly _ _)
      (totalDegree_C _).le).trans (by omega))
  · simp only [map_sum, map_mul, eval_C, eval_cubeWeightPoly]
    rfl

/-- Draws with given $\tau, \xi$. -/
def drawsOf (τ : Fin block.logCapacity → F128) (ξ : Fin 6 → F128) : block.Draws :=
  fun j => if h : j.val < block.logCapacity then τ ⟨j, h⟩
    else ξ ⟨j - block.logCapacity, by omega⟩

private theorem claim_drawsOf (d : O.Data) (τ ξ) :
    block.claim d (block.drawsOf τ ξ) =
      Integer.Records.signExtensionClaim block.signBit block.logCapacity (block.records d)
        τ ξ := by
  have hτ : block.tau (block.drawsOf τ ξ) = τ := funext fun j => by
    simp only [tau, drawsOf, dite_eq_left j.isLt]
  have hξ : block.xi (block.drawsOf τ ξ) = ξ := funext fun j => by
    simp only [xi, drawsOf,
      dite_eq_right (show ¬ block.logCapacity + j.val < block.logCapacity by omega)]
    exact congrArg ξ (Fin.ext (Nat.add_sub_cancel_left ..))
  simp only [claim, hτ, hξ]

end SignExtBlock

/-- **The sign-extension draw is certified** with error $(m + 6)/q$. When every destination word
is sign-extended, the zero claim on `RdOut` holds at every draw. Otherwise it holds at a uniform
draw with probability at most $(m + 6)/q$; false carried claims stay false. -/
theorem signExtDrawStage_cert (block : SignExtBlock O) (Carry : In → O.Data → Prop) :
    (signExtDrawStage block Carry).Cert := by
  have iff := Integer.Records.SparseProof.sign_test block.signBit block.signBit_lt
    block.logCapacity
  refine drawStage_cert (fun x d c pre => ⟨(iff _).mp pre.1 _ _, pre.2⟩) fun x d bad => ?_
  by_cases carry : Carry x d
  · obtain ⟨p, degree, value⟩ := block.claim_poly d
    have nonzero : ¬ ∀ c, block.claim d c = 0 := fun zero => bad ⟨(iff _).mpr fun τ ξ => by
      rw [← block.claim_drawsOf]
      exact zero _, carry⟩
    exact (prEvent_mono _ _ _ fun c h => h.1).trans
      (prob_eq_zero_le_of_totalDegree _ p value degree nonzero)
  · exact (prEvent_mono _ _ (fun _ => False) fun _ h => carry h.2).trans (by simp)

namespace ComparisonBlock

variable (block : ComparisonBlock O)

theorem eval_summandPoly (d : O.Data) (c : block.Draws)
    (x : Fin (12 + block.logCapacity) → F128) :
    eval x (block.summandPoly d c) = (block.member d c).summand x :=
  (Classical.choose_spec (block.summand_bounded d c)).2 x

theorem degreeOf_summandPoly (d : O.Data) (c : block.Draws) (k : Fin (12 + block.logCapacity)) :
    (block.summandPoly d c).degreeOf k ≤ comparisonDegree block.logCapacity k :=
  (Classical.choose_spec (block.summand_bounded d c)).1 k

/-- **The comparison member satisfies the member facts of a hosted group.** Its claim is zero
exactly when its polynomial sums to zero over the cube, its polynomial has degree 3, 2 and 5 in
the bit, position and record variables, the honest endpoint values give its value at the member
point as its terminal, and true output claims are the honest endpoint values. -/
theorem comparisonMemberFacts : block.comparisonGroup.MemberFacts := by
  refine Batch.MemberFacts.ofHonest (B := block.comparisonGroup.toBatch) rfl (fun c d => ?_)
    (fun _ _ _ _ _ _ => Iff.rfl) (fun c d _ k => block.degreeOf_summandPoly d c k)
    fun c d r _ => ?_
  · have sum : Integer.Records.cubeSum (block.member d c).summand =
        Hosted.cubeSum (block.summandPoly d c) := by
      rw [← host_cube]
      exact congrArg _ (funext fun x => (block.eval_summandPoly d c x).symm)
    change Integer.Records.cubeSum (block.member d c).summand = 0 ↔
      ∀ _ : Unit, (0 : F128) = Hosted.cubeSum (block.summandPoly d c)
    rw [sum]
    exact ⟨fun h _ => h.symm, fun h => (h ()).symm⟩
  · exact (comparison_terminal block.opcode block.logCapacity (block.records d) (block.tau c)
      (block.xi c) (block.alpha c) (block.beta c) block.live r).trans
        (block.eval_summandPoly d c r).symm

/-- **The prover sends 7 or 8 endpoint values**: $L, R, R_k, D_0, D_1, K, z$, and the divisor
sign $s_B$ for a signed target.
`crates/binary-jolt-verifier/src/bitz/sparse.rs:53-60` (`EndpointValues`) -/
theorem endpointCount_cases : block.endpointCount = 7 ∨ block.endpointCount = 8 := by
  unfold endpointCount
  generalize (Integer.Records.comparisonOf block.opcode).target = t
  cases t <;> decide

end ComparisonBlock

end BinaryJoltQed.Piop.Stages.M
