import BinaryJoltQed.Piop.Stages.BatchCert
import BinaryJoltQed.Piop.Stages.SumcheckSide

/-!
# A side family on a batch: an identity reduced to the batch point

Some batches carry, beside their sum claims, a claim that is not a sum: that some polynomials are
zero, which the rounds reduce to the claim that they vanish at the batch point. A *side family* of
a batch is a family of polynomials `h_i` in the batch's rounds, read from the input claims and the
committed data, of degree at most `deg_j` in the variable `X_j` of round `j`; a *side polynomial*
is a member `h_i`. The *side claim* is that every `h_i` is the zero polynomial, and the *side
output claim* is that every `h_i` vanishes at the batch point `r`.

In `memory.read`, the address rounds bind the digit variables of the one-hot mirror residuals of
the RAM chunks: the side claim is that each residual, with its cycle variables set to `r₃`, is
the zero polynomial, and the side output claim is that it vanishes at the address point that the
rounds draw. `reduce.cycles` consumes that output claim.

The verifier is the batch's verifier: the side family adds no message, no challenge and no check.
Its error is the batch's error. In each round the state is "the sum claim is true and every
`h_i` after the challenges so far is zero". If some `h_i` after the challenges so far is nonzero,
the next challenge `r_j` makes it zero with probability at most its degree in `X_j` over `|F|`;
otherwise the
Sum-check argument applies. The error of round `j` is the larger of the degree of `h_i` in `X_j`
and the round's degree `deg_j`, over `|F|`, which is the batch's round error since `h_i` has
degree at most `deg_j`.

## Main definitions

* `Batch.Side`: a side family of a batch, with its degree bound and its side output claim.
* `Batch.Side.prod`: two side families of one batch as one, indexed by the sum of their indices,
  with the conjunction of their side output claims.
* `Batch.stageWithSide`: the batch as a stage from the input claims and the side claim to the
  output claims and the side output claim.

## Main statements

* `Batch.Side.prod_zero_iff`: the side claim of two side families as one is the side claims of
  both.
* `Batch.stageWithSide_script`: the stage runs the batch's script, by `rfl`.
* `Batch.stageWithSide_cert`: a batch whose members satisfy `Batch.MemberFacts` is certified with
  any side family, at the batch's errors.

## Implementation notes

* The side output claim is a field `post` with the law `post_iff`, not the formula
  `∀ i, h_i(r) = 0`, because the stage's `Post` is a predicate on the output record `Out` and the
  data only. `post_iff` must hold for every input, point, coefficients, sent values and residual,
  so `makeOutput` must put into `Out` the batch point, or the part of it that the `h_i` read, and
  every part of the input claims that the `h_i` read.
* A family that lives on the first `k` rounds only, from polynomials `p_i` in `k` variables
  (`hk : k ≤ B.rounds`) of degree at most `deg_j` in `X_j` for each `j < k`, is
  `h_i = MvPolynomial.rename (Fin.castLE hk) p_i`, of degree zero in the later rounds. `degree_le`
  follows from `MvPolynomial.degreeOf_rename_of_injective` on the first `k` rounds and from
  `MvPolynomial.mem_vars_rename` on the others, as in `MemberWindow.degreeOf_embed_le`. `post_iff`
  follows from `MvPolynomial.eval_rename`: the output record must carry `r ∘ Fin.castLE hk`. Other
  sets of rounds work the same way along their embedding.

## References

* `crates/binary-jolt-verifier/src/stages/engine.rs::verify` (lines 684-810): the batch's
  verifier, which a side family leaves unchanged.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open Verifier.Transcript (F128)
open scoped ENNReal NNReal

namespace Batch

variable {O : OracleBundle} {In Out : Type} (B : Batch O In Out) {ι : Type}

/-- **A side family of a batch**, indexed by `ι`: polynomials `h_i` in the batch's rounds, read
from the input claims and the committed data. The side claim is that each `h_i` is the zero
polynomial; the side output claim `post` says, on every output that the verifier forms, that each
`h_i` vanishes at the batch point. -/
structure Side (ι : Type) where
  /-- The polynomial `h_i` in the batch's rounds, from the input claims and the committed data. -/
  poly : In → O.Data → ι → MvPolynomial (Fin B.rounds) F128
  /-- If `h_i` after the challenges of the earlier rounds is nonzero, round `j` makes it zero with
  probability at most its degree in `X_j` over `|F|`. This field bounds that degree by `deg_j`,
  so the probability is at most `deg_j / |F|`, the batch's error at round `j`, and the side
  family adds no error. Every multilinear family fits, since every `deg_j ≥ 1`
  (`BatchSpec.degree_pos`). It holds for every input and data, also where the claims are false,
  since soundness starts from false claims. -/
  degree_le : ∀ x d i j, (poly x d i).degreeOf j ≤ B.degree j
  /-- The side output claim, as a predicate on the batch's output record and the data. -/
  post : Out → O.Data → Prop
  /-- On the output that the verifier forms at the batch point `r`, the side output claim says
  exactly that every `h_i` vanishes at `r`. It is asked for every input, coefficients, sent values
  and residual, so the output record must carry what the `h_i` read of the input claims and
  of `r`. -/
  post_iff : ∀ x d r β sent residual,
    post (B.makeOutput x (B.points x r) β sent residual) d ↔
      ∀ i, MvPolynomial.eval r (poly x d i) = 0

variable {B}

/-- **Two side families of a batch as one**, indexed by `ι₁ ⊕ ι₂`: the polynomials of `S₁` and
those of `S₂`. Its side claim is that every polynomial of both families is zero
(`Side.prod_zero_iff`), and its side output claim is the conjunction of the two side output
claims. A batch whose side polynomials come from several tables, each zero under its own fact
about the committed data, carries them this way as the one side family of
`Batch.stageWithSide`. -/
def Side.prod {ι₁ ι₂ : Type} (S₁ : B.Side ι₁) (S₂ : B.Side ι₂) : B.Side (ι₁ ⊕ ι₂) where
  poly x d := Sum.elim (S₁.poly x d) (S₂.poly x d)
  degree_le x d
    | .inl i, j => S₁.degree_le x d i j
    | .inr i, j => S₂.degree_le x d i j
  post y d := S₁.post y d ∧ S₂.post y d
  post_iff x d r β sent residual :=
    (and_congr (S₁.post_iff x d r β sent residual) (S₂.post_iff x d r β sent residual)).trans
      (Sum.forall (p := fun i =>
        MvPolynomial.eval r (Sum.elim (S₁.poly x d) (S₂.poly x d) i) = 0)).symm

/-- **The side claim of two side families as one** is the side claims of both: every polynomial
of `S₁.prod S₂` is zero exactly when every polynomial of `S₁` and every polynomial of `S₂` is. -/
theorem Side.prod_zero_iff {ι₁ ι₂ : Type} (S₁ : B.Side ι₁) (S₂ : B.Side ι₂) (x : In)
    (d : O.Data) :
    (∀ i, (S₁.prod S₂).poly x d i = 0) ↔ (∀ i, S₁.poly x d i = 0) ∧ ∀ i, S₂.poly x d i = 0 :=
  Sum.forall (p := fun i => (S₁.prod S₂).poly x d i = 0)

/-- **The batch with a side family as a stage.** It runs the batch's script, so its checks are
those of `Batch.eval_stage`, and charges the batch's errors. Its input claims are the batch's
input claims and the side claim `h_i = 0` for every `i`. Its output claims are the batch's output
claims and the side output claim `S.post`, which on the verifier's output says `h_i(r) = 0` for
every `i` (`post_iff`). -/
def stageWithSide (S : B.Side ι) : Stage O In Out where
  spec := B.spec
  script := B.script
  Pre x d := B.Pre x d ∧ ∀ i, S.poly x d i = 0
  Post y d := B.Post y d ∧ S.post y d
  err := B.rbrError
  errBound := B.errBound

/-- **The side family changes nothing the verifier does**: the stage runs the batch's script. -/
theorem stageWithSide_script (S : B.Side ι) : (B.stageWithSide S).script = B.stage.script :=
  rfl

/-- **A batch with a side family is certified** when its members satisfy `Batch.MemberFacts`, at
the batch's errors `1 / |F|` at the coefficients and `deg_j / |F|` at round `j`. Completeness:
zero polynomials vanish at every point. Soundness at the coefficients: they do not touch the side
family, so a false side claim stays false, and from false input claims the combined claim
becomes true with probability at most `1 / |F|`. In the rounds: when some `h_i` after the
challenges so far is nonzero, round `j` makes it zero with probability at most `deg_j / |F|`
(`soundAt_sumcheckWithSchedule_side`), and otherwise the batch's argument applies; the two
certificates are joined at their common error (`SoundAt.and`). -/
theorem stageWithSide_cert (h : B.MemberFacts) (S : B.Side ι) : (B.stageWithSide S).Cert := by
  refine Stage.Cert.of_inputs (B.stage_cert h).keeps (fun x d pre => ?_) (fun x d => ?_)
    (B.stage_cert h).bound
  · exact B.completeAt_script h pre.1 fun r β sent residual =>
      (S.post_iff x d r β sent residual).mpr fun i => by rw [pre.2 i, map_zero]
  · refine SoundAt.draw (fun β => B.combinedClaim x β = Hosted.cubeSum (B.combinedPoly x β d) ∧
      ∀ i, S.poly x d i = 0) (fun npre => ?_) fun β => ?_
    · by_cases zero : ∀ i, S.poly x d i = 0
      · exact (prEvent_mono _ _ _ fun _ hβ => hβ.1).trans
          (B.prob_combinedClaim_le h fun pre => npre ⟨pre, zero⟩)
      · exact (prEvent_eq_zero_of_forall_not _ _ fun _ hβ => zero hβ.2).trans_le bot_le
    refine SoundAt.bind_of_accepts ((soundAt_sumcheckWithSchedule B.degree_pos
      (B.degreeOf_combinedPoly_le h x β) (fun _ => True) fun hin => hin.2).and
      (soundAt_sumcheckWithSchedule_side (fun d => S.poly x d) (S.degree_le x) _ d))
      fun tr _ => SoundAt.message fun sent => soundAt_done fun checks post =>
        ⟨⟨trivial, B.value_of_post h (of_decide_eq_true (checks _ List.mem_cons_self)) post.1⟩,
          (S.post_iff x _ _ β sent _).mp post.2⟩

end Batch

end BinaryJoltQed.Piop.Stages
