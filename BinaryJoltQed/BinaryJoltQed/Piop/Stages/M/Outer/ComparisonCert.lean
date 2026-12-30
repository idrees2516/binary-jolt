import BinaryJoltQed.Piop.Integer.Records.Proofs.RecordTests
import BinaryJoltQed.Piop.Stages.M.Outer.Comparison
import BinaryJoltQed.Piop.Stages.BatchCert

/-!
# Certificates of the sparse comparison and sign-extension draws

A failing record makes the comparison claim, as a function of the draws `τ, ξ, α, β`,
a nonzero polynomial: multilinear in `τ` and `ξ` and linear in `(α, β)`, of total
degree at most `m + 7`. A destination word that is not sign-extended makes the sign-extension
claim a nonzero multilinear polynomial in `τ, ξ`, of total degree at most `m + 6`. The
Schwartz–Zippel lemma bounds the draws at which they vanish. These are Rust's losses
(`crates/binary-jolt-verifier/src/bitz/sparse.rs:400` and line 423). A block's draws are the
records layer's draws of one block at offset zero, so both bounds are the records layer's tests
`Integer.Records.DrawProof.comparison_test` and `Integer.Records.DrawProof.sign_test`.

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
open Integer.Records (MemberClaimHolds comparisonMember drawAt drawRange)
open Integer.Records.DrawProof (Test)
open Integer.Records.SparseProof (host_cube comparison_terminal)
open scoped ENNReal BigOperators

/-- **A record test bounds a carried draw.** When the input claims or the carried claims are
false, the uniform draws make the tested claim and the carried claims true with probability at
most the test's degree over the field size (Schwartz–Zippel). -/
private theorem carried_le {n d : ℕ} {P C : Prop} {Q : (Fin n → F128) → Prop}
    (test : Test d P Q) (bad : ¬ (P ∧ C)) :
    Pr{let x ← $ᵗ (Fin n → F128)}[Q x ∧ C] ≤ (d : ℝ≥0∞) / Fintype.card F128 := by
  by_cases carry : C
  · obtain ⟨p, nonzero, degree, root⟩ := test.2 fun pass => bad ⟨pass, carry⟩
    exact (prEvent_mono _ _ _ fun x h => root x h.1).trans
      (prEvent_eval_eq_zero_univ_le_div (F := F128) p nonzero degree)
  · exact (prEvent_mono _ _ (fun _ => False) fun _ h => carry h.2).trans (by simp)

namespace ComparisonBlock

variable {O : OracleBundle} (block : ComparisonBlock O)

/-- The block's member is the records layer's comparison member read from the draws at offset
zero. -/
private theorem member_eq (d : O.Data) (c : block.Draws) :
    block.member d c = comparisonMember block.opcode block.logCapacity (block.records d)
      (drawRange c 0 block.logCapacity) (drawRange c (0 + block.logCapacity) 6)
      (drawAt c (0 + block.logCapacity + 6)) (drawAt c (0 + block.logCapacity + 7)) block.live := by
  have hτ : block.tau c = drawRange c 0 block.logCapacity := funext fun j => by
    simp [tau, drawRange, drawAt, show j.val < block.logCapacity + 8 by omega]
  have hξ : block.xi c = drawRange c (0 + block.logCapacity) 6 := funext fun j => by
    simp [xi, drawRange, drawAt, show j.val < 8 by omega]
  have hα : block.alpha c = drawAt c (0 + block.logCapacity + 6) := by simp [alpha, drawAt]
  have hβ : block.beta c = drawAt c (0 + block.logCapacity + 7) := by simp [beta, drawAt]
  rw [member, hτ, hξ, hα, hβ]

/-- **The comparison claim is the records layer's comparison test** of one block at offset zero:
records that pass give the claim at every draw, and a failing record fixes a nonzero polynomial
of total degree at most `m + 7` that vanishes wherever the claim holds. -/
theorem claim_test (d : O.Data) :
    Test (block.logCapacity + 7) (block.Passes d) (block.ClaimHolds d) :=
  (Integer.Records.DrawProof.comparison_test (n := block.logCapacity + 8) (start := 0)
    block.present (by omega) le_rfl (block.records d) block.live).congr Iff.rfl
    fun c => by rw [ClaimHolds, member_eq]

end ComparisonBlock

variable {O : OracleBundle} {In : Type}

/-- **The comparison draw is certified** with error `(m + 7)/|F|`. From records that pass the
comparison, the claim holds at every draw. From a failing record it holds at a uniform draw with
probability at most `(m + 7)/|F|`; false carried claims stay false. -/
theorem comparisonDrawStage_cert (block : ComparisonBlock O) (Carry : In → O.Data → Prop) :
    (comparisonDrawStage block Carry).Cert := by
  refine drawStage_cert (fun _ d c pre => ?_) fun x d bad => ?_
  · exact ⟨(block.claim_test d).1 pre.1 c, pre.2⟩
  · exact carried_le (Q := block.ClaimHolds d) (C := Carry x d) (block.claim_test d) bad

namespace SignExtBlock

variable (block : SignExtBlock O)

/-- The block's claim is the records layer's sign-extension claim read from the draws at offset
zero. -/
private theorem claim_eq (d : O.Data) (c : block.Draws) :
    block.claim d c = Integer.Records.signExtensionClaim block.signBit block.logCapacity
      (block.records d) (drawRange c 0 block.logCapacity)
      (drawRange c (0 + block.logCapacity) 6) := by
  have hτ : block.tau c = drawRange c 0 block.logCapacity := funext fun j => by
    simp [tau, drawRange, drawAt, show j.val < block.logCapacity + 6 by omega]
  have hξ : block.xi c = drawRange c (0 + block.logCapacity) 6 := funext fun j => by
    simp [xi, drawRange, drawAt]
  rw [claim, hτ, hξ]

/-- **The sign-extension claim is the records layer's sign-extension test** of one block at
offset zero, with total degree at most `m + 6`. -/
theorem claim_test (d : O.Data) :
    Test (block.logCapacity + 6) (block.Extended d) (fun c => block.claim d c = 0) :=
  (Integer.Records.DrawProof.sign_test (n := block.logCapacity + 6) (start := 0)
    block.signBit_lt (by omega) le_rfl (block.records d)).congr Iff.rfl
    fun c => by rw [claim_eq]

end SignExtBlock

/-- **The sign-extension draw is certified** with error `(m + 6)/|F|`. When every destination word
is sign-extended, the zero claim on `RdOut` holds at every draw. Otherwise it holds at a uniform
draw with probability at most `(m + 6)/|F|`; false carried claims stay false. -/
theorem signExtDrawStage_cert (block : SignExtBlock O) (Carry : In → O.Data → Prop) :
    (signExtDrawStage block Carry).Cert := by
  refine drawStage_cert (fun _ d c pre => ?_) fun x d bad => ?_
  · exact ⟨(block.claim_test d).1 pre.1 c, pre.2⟩
  · exact carried_le (Q := fun c => block.claim d c = 0) (C := Carry x d) (block.claim_test d) bad

namespace ComparisonBlock

variable (block : ComparisonBlock O)

/-- **The comparison polynomial evaluates to the member's summand** at every point `x`. -/
theorem eval_summandPoly (d : O.Data) (c : block.Draws)
    (x : Fin (12 + block.logCapacity) → F128) :
    eval x (block.summandPoly d c) = (block.member d c).summand x :=
  (Classical.choose_spec (block.summand_bounded d c)).2 x

/-- **The comparison polynomial has the comparison degrees** in every variable `k`: 3, 2 and 5 in
the bit, position and record variables (`comparisonDegree`). -/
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

/-- **The prover sends 7 or 8 endpoint values**: `L, R, R_k, D_0, D_1, K, z`, and the divisor
sign `s_B` for a signed target.
`crates/binary-jolt-verifier/src/bitz/sparse.rs:53-60` (`EndpointValues`) -/
theorem endpointCount_cases : block.endpointCount = 7 ∨ block.endpointCount = 8 := by
  unfold endpointCount
  generalize (Integer.Records.comparisonOf block.opcode).target = t
  cases t <;> decide

end ComparisonBlock

end BinaryJoltQed.Piop.Stages.M
