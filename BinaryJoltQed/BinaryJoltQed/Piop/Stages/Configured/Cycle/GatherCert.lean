import BinaryJoltQed.Piop.Stages.HostedBatchCert
import BinaryJoltQed.Piop.Stages.Configured.Cycle.Gather

/-!
# The gather member of `router.cycles` is certified

The gather member satisfies its member facts: its input claim is the cube sum of
$\sum_k \tilde W_k \tilde V_k$, which has degree at most two in each cycle variable, and its
terminal at the true cells is the polynomial's value at the cycle point. So a native batch hosted
with it is certified when the native members satisfy theirs and the native values that the
gather reads are true (`CycleGather.stageOn_cert`). When the
native batch has $t$ rounds of degree five, a group of $t$ rounds of degree at most five keeps
every round at degree five, and the error is $(5t + 1)/|F|$ (`hostExtendOn_errBound_five`): one
coefficient per member, then $t$ rounds, as Rust's `engine::verify` draws them.

## Main results

* `cubeSum_fintype_sum`: the cube sum of a finite sum of polynomials.
* `CycleGather.groupOn_memberFacts`: the member facts of the gather member.
* `CycleGather.stageOn_cert`: the hosted stage is certified.
* `CycleGather.readsNative_of_subsingleton`: a gather that reads nothing native reads true values.
* `hostExtendOn_errBound_five`, `hostExtend_errBound_five`: the error of a degree-five native
  batch hosted with a group of the same rounds and degree at most five.

## References

* `crates/binary-jolt-verifier/src/stages/engine.rs::verify` (lines 706-760): one coefficient per
  member, then the rounds.
* `crates/binary-jolt-verifier/src/bitz/bridge/gather.rs:145`: `CYCLE_DEGREE = 2`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (mleAt)
open BinaryJoltQed.Verifier.Transcript (F128)
open scoped ENNReal

/-- The sum over the cube of a finite sum of polynomials is the sum of their sums. -/
theorem cubeSum_fintype_sum {n : ℕ} {κ : Type} [Fintype κ] (p : κ → MvPolynomial (Fin n) F128) :
    Hosted.cubeSum (∑ s, p s) = ∑ s, Hosted.cubeSum (p s) := by
  simp only [Hosted.cubeSum, map_sum]
  exact Finset.sum_comm

namespace CycleGather

variable {O : OracleBundle} {Γ : Type} {t : ℕ} (G : CycleGather O Γ t)

/-- **The gather polynomial sums over the cube** to the sum that the gather member reduces. -/
theorem cubeSum_summand (y : Γ) (d : O.Data) :
    Hosted.cubeSum (G.summand y d) = G.cubeTotal y d := by
  rw [summand, cubeSum_fintype_sum]
  simp only [cubeSum_onePartProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, cubeTotal]

/-- The gather polynomial has degree at most two in each cycle variable. -/
theorem degreeOf_summand_le (y : Γ) (d : O.Data) (k : Fin t) : (G.summand y d).degreeOf k ≤ 2 :=
  (MvPolynomial.degreeOf_sum_le _ _ _).trans
    (Finset.sup_le fun _ _ => degreeOf_onePartProd_le _ k)

/-- **The terminal at the true native values and cells** is the gather polynomial's value at the
cycle point. -/
theorem eval_summand (y : Γ) (d : O.Data) (r : Fin t → F128) :
    G.term y (G.honestNative y r d) (G.honestWeights y r d) (G.honestWords y r d) =
      MvPolynomial.eval r (G.summand y d) := by
  simp only [term, honestWeights, G.wordAt_honest, summand, map_sum, eval_onePartProd,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

variable {NIn NOut Γ₁ : Type} {N : Batch O NIn NOut} {native : N.SentOut → G.Native}
  {inp : NIn × Γ₁ → Γ}

/-- **The member facts of the gather member**: its input claim is its cube sum, it has degree
at most two, and its output claims are that the sent weights and cells are true. When the native
values it reads are true (`CycleGather.ReadsNative`), its terminal at the true values, or at
true output claims of both blocks, is its value at $r_3$. -/
theorem groupOn_memberFacts (hR : G.ReadsNative N native inp) (claim : Γ → F128) :
    (G.groupOn N native inp claim).MemberFacts where
  degree_le x d _ k := G.degreeOf_summand_le (inp x) d k
  claim_of_pre x d h _ := h.trans (G.cubeSum_summand (inp x) d).symm
  pre_of_claim x d h := (h ()).trans (G.cubeSum_summand (inp x) d)
  honest_term x d r _ pre _ _ := by
    show G.term (inp x)
        (native (N.honestSent x.1
          (N.points x.1 ((MemberWindow.last _ (le_max_left _ t)).point r)) d))
        (G.honestWeights (inp x) ((MemberWindow.last _ (le_max_right N.rounds _)).point r) d)
        (G.honestWords (inp x) ((MemberWindow.last _ (le_max_right N.rounds _)).point r) d) = _
    rw [hR.honest x d r pre]
    exact G.eval_summand (inp x) d _
  honest_post _ _ _ _ _ := ⟨rfl, rfl⟩
  term_of_post x d r β₀ s₀ residual₀ _ sent _ post₀ post _ _ := by
    have hw : sent.1 = G.honestWeights (inp x)
        ((MemberWindow.last _ (le_max_right N.rounds _)).point r) d := post.1
    have hv : sent.2 = G.honestWords (inp x)
        ((MemberWindow.last _ (le_max_right N.rounds _)).point r) d := post.2
    show G.term (inp x) (native s₀) sent.1 sent.2 = _
    rw [hR.post x d r β₀ s₀ residual₀ post₀, hw, hv]
    exact G.eval_summand (inp x) d _
  residual_of_post _ _ _ _ _ _ _ m h := nomatch (h : (none : Option Unit) = some m)

variable {G} in
/-- **A native batch hosted with the gather member is certified** when the native members
satisfy their member facts and the native values that the gather reads are true: the gather
member defers nothing. -/
theorem stageOn_cert {ι : Type} (S : N.Side ι) (hN : N.MemberFacts)
    (hR : G.ReadsNative N native inp) (claim : Γ → F128) :
    (G.stageOn N S native inp claim).Cert :=
  hostExtendOn_stageWithSide_cert hN (G.groupOn_memberFacts hR claim) (.inr rfl) S

/-- **A gather that reads nothing from the native routers reads true native values**: when there
is at most one native value, any reading of it is the true one. -/
theorem readsNative_of_subsingleton [Subsingleton G.Native] : G.ReadsNative N native inp where
  honest _ _ _ _ := Subsingleton.elim _ _
  post _ _ _ _ _ _ _ := Subsingleton.elim _ _

end CycleGather

/-- **The error of a degree-five native batch hosted with a group that reads it**, of the same
$t$ rounds and degree at most five, is $(5t + 1)/|F|$: $1/|F|$ at the coefficients and $5/|F|$
at each round, whose merged degree is the native five. -/
theorem hostExtendOn_errBound_five {O : OracleBundle} {In₀ Out₀ In₁ Out₁ : Type} {t : ℕ}
    (N : Batch O In₀ Out₀) (H : HostedGroupOn N In₁ Out₁) (rounds : N.rounds = t)
    (degree : ∀ j, N.degree j = 5) (hostRounds : H.rounds = t)
    (hostDegree : ∀ j, H.degree j ≤ 5) :
    (hostExtendOn N H).errBound = ((5 * t + 1 : ℕ) : ℝ≥0∞) / Fintype.card F128 := by
  have merged (j : Fin (max N.rounds H.rounds)) :
      max (paddedDegree _ N.degree j) (paddedDegree _ H.degree j) = 5 := by
    have native : max N.rounds H.rounds - N.rounds = 0 := by
      rw [hostRounds, rounds, max_self, Nat.sub_self]
    have hosted : max N.rounds H.rounds - H.rounds = 0 := by
      rw [hostRounds, rounds, max_self, Nat.sub_self]
    unfold paddedDegree
    rw [dite_eq_left (native ▸ Nat.zero_le _), dite_eq_left (hosted ▸ Nat.zero_le _), degree]
    exact max_eq_left (hostDegree _)
  rw [hostExtendOn_errBound]
  simp only [merged, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hostRounds, rounds,
    max_self, nsmul_eq_mul, Nat.cast_ofNat]
  push_cast [div_eq_mul_inv]
  ring

/-- **The error of a degree-five native batch hosted with a group** of the same $t$ rounds and
degree at most five is $(5t + 1)/|F|$: `hostExtendOn_errBound_five` at the group that ignores
the native batch. -/
theorem hostExtend_errBound_five {O : OracleBundle} {In₀ Out₀ In₁ Out₁ : Type} {t : ℕ}
    (N : Batch O In₀ Out₀) (H : HostedGroup O In₁ Out₁) (rounds : N.rounds = t)
    (degree : ∀ j, N.degree j = 5) (hostRounds : H.rounds = t)
    (hostDegree : ∀ j, H.degree j ≤ 5) :
    (hostExtend N H).errBound = ((5 * t + 1 : ℕ) : ℝ≥0∞) / Fintype.card F128 :=
  hostExtendOn_errBound_five N (H.on N) rounds degree hostRounds hostDegree

end BinaryJoltQed.Piop.Stages
