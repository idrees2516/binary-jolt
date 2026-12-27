import BinaryJoltQed.Piop.Stages.BatchCert
import BinaryJoltQed.Piop.Stages.Memory.Bytecode
import BinaryJoltQed.Piop.Stages.OpeningsCert

/-!
# `memory.bytecode` is certified

This file proves that `memoryBytecodeStage` (the RV64I public program) is perfectly complete and
round-by-round sound, from the input claims `BytecodeInputHolds`, `BytecodeMirrorRestricted` and
`FinalRowHalts` to the true address claim `BytecodePost` and `BytecodeMirrorPending`, with the
error of `memoryBytecodeStage_errBound`. The halt check reads only public data and holds exactly
when `FinalRowHalts` does (`haltCheck_iff`), so it is certified with error zero. The mirror claim
rides on the batch as a side family (`Batch.stageWithSide_cert`), at no extra error.

The batch needs only the member facts. Each term of the polynomial is a scaled product of two
multilinear extensions, so it has degree at most two in each variable. Its sum over the cube is
`∑_t γ_t ∑_k ρ_t(k) A_t(k)`, the combined true values (`cubeSum_bytecodeSummand`). At the address
point `a` each extension is its table read there, and grouping the terms by cycle weight turns
the value into `∑_e h_e(a) R̃_e(a)` plus the membership term `γ_κ eq(f, a) ∑_y col_y(a)`, the
batch term at the true address claim.

The draw is affine in `γ`: the claim after the draw is `∑_t γ_t (c_t − termTrueValue t) = 0`,
which from a false input claim holds with probability at most `1 / |F|` (`prob_affine_zero`).

## Main statements

* `cubeSum_bytecodeSummand`: the polynomial sums to the combined true values.
* `bytecodeBatch_memberFacts`: the member of `bytecodeBatch` satisfies `Batch.MemberFacts`.
* `bytecodeDraw_cert`: the draw of `γ` is certified with error `1 / |F|`.
* `haltCheckStage_cert`: the halt check is certified with error zero.
* `bytecodeAddressStage_cert`: the draw of `γ` and the batch are certified.
* `memoryBytecodeStage_cert`: `memory.bytecode` is certified.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open MvPolynomial (C eval)
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (mleAt)
open BinaryJoltQed.Protocol.Tables (BytecodeGroup)
open BinaryJoltQed.Verifier (Admitted)
open BinaryJoltQed.Verifier.Stages.Memory.Bytecode (haltCheck_iff haltCheck_sound)
open BinaryJoltQed.Verifier.Transcript (F128)
open scoped ENNReal

variable {admitted : Admitted}

/-- A sum of polynomials sums over the cube to the sum of their sums. -/
private theorem cube_sum {n : ℕ} {ι : Type} [Fintype ι] (p : ι → MvPolynomial (Fin n) F128) :
    Hosted.cubeSum (∑ i, p i) = ∑ i, Hosted.cubeSum (p i) := by
  simp only [Hosted.cubeSum, map_sum]
  exact Finset.sum_comm

/-- A scaled polynomial sums over the cube to the scaled sum. -/
private theorem cube_C_mul {n : ℕ} (a : F128) (p : MvPolynomial (Fin n) F128) :
    Hosted.cubeSum (C a * p) = a * Hosted.cubeSum p := by
  simp only [Hosted.cubeSum, map_mul, MvPolynomial.eval_C, Finset.mul_sum]

/-- **The polynomial of the batch sums over the rows to the combined true values**
`∑_t γ_t termTrueValue t`. -/
theorem cubeSum_bytecodeSummand (x : BytecodeInput admitted) (γ : BytecodeTerm → F128)
    (bits : BitTable admitted) :
    Hosted.cubeSum (bytecodeSummand x γ bits) = ∑ t, γ t * termTrueValue x bits t := by
  simp only [bytecodeSummand, cube_sum, cube_C_mul, cubeSum_onePartProd, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one, termTrueValue]

/-- Only the membership term has no cycle-weight group. -/
private theorem group_eq_none {t : BytecodeTerm} : t.group = none ↔ t = .kappa := by
  cases t <;> simp only [BytecodeTerm.group, reduceCtorEq]

/-- The extension of `eq(f, ·)` at `a` is `eq(f, a)`. -/
private theorem mleAt_eqFinal (a : Fin admitted.logKBytecode → F128) :
    mleAt a (fun k => eqFinalAt (bits k)) = eqFinalAt a := by
  unfold eqFinalAt
  split
  · exact mleAt_eq a _
  · exact mleAt_const a 0

/-- **Term `t` at the address point, split by group**: its value is its group's share of
`∑_e h_e R̃_e(a)`, plus the membership term when `t = κ`. -/
private theorem term_split (x : BytecodeInput admitted) (γ : BytecodeTerm → F128)
    (a : Fin admitted.logKBytecode → F128) (bits : BitTable admitted) (t : BytecodeTerm) :
    γ t * (mleAt a (termRow x t) * mleAt a (termTable x bits t)) =
      (∑ e, if t.group = some e then
          γ t * mleAt a (termRow x t) * mleAt a (bytecodeReadTable x bits e) else 0) +
      if t = .kappa then γ .kappa * eqFinalAt a * variantColumnSum a else 0 := by
  cases h : t.group with
  | some e =>
    have ne : t ≠ .kappa := fun eq => by rw [eq] at h; exact nomatch h
    simp only [termTable, h, Option.some.injEq, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ne, ite_false, add_zero, mul_assoc]
  | none =>
    obtain rfl := group_eq_none.mp h
    simp only [h, reduceCtorEq, ite_false, Finset.sum_const_zero, ite_true, zero_add, termTable,
      termRow, mleAt_eqFinal, mul_assoc]
    exact congrArg (fun s => γ .kappa * (eqFinalAt a * s)) (mleAt_sum a _)

/-- The true address claim gives the member its value at the batch point as its term. -/
private theorem term_honest (x : WithValue (BytecodeInput admitted) (BytecodeTerm → F128))
    (a : Fin admitted.logKBytecode → F128) (bits : BitTable admitted) :
    eval a (bytecodeSummand x.claims x.value bits) =
      trueAddressClaim x.claims x.value a bits + x.value .kappa * eqFinalAt a *
        variantColumnSum a := by
  simp only [bytecodeSummand, map_sum, map_mul, MvPolynomial.eval_C, eval_onePartProd,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    term_split x.claims x.value a bits, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, trueAddressClaim, bytecodeFold, Finset.sum_mul, ite_mul, zero_mul]
  exact congrArg (· + _) Finset.sum_comm

variable (admitted) {O : OracleBundle} (bitsOf : O.Data → BitTable admitted)

/-- **The member of `bytecodeBatch` satisfies `MemberFacts`.** It does not defer, and true
output claims say that `z_bc` is the true address claim. Its polynomial has degree at most two in
each variable, its sum over the rows is the claim after the draw, and at the batch point it is
its term at the true address claim (`term_honest`). -/
theorem bytecodeBatch_memberFacts : (bytecodeBatch admitted bitsOf).MemberFacts :=
  .ofHonest _ rfl (fun _ _ => ⟨fun h _ => h, fun h => h ()⟩) (fun _ _ _ _ _ _ => Iff.rfl)
    (fun _ _ _ k => (MvPolynomial.degreeOf_sum_le k _ _).trans (Finset.sup_le fun _ _ =>
      (MvPolynomial.degreeOf_C_mul_le _ _ _).trans (degreeOf_onePartProd_le _ k)))
    (fun x d r _ => (term_honest x r (bitsOf d)).symm)

/-- One false input claim makes the claim after the draw true with probability at most
`1 / |F|`: the gap `∑_t γ_t (c_t − termTrueValue t)` is affine in `γ`, and `γ = 1_t` shows it
is not identically zero. -/
private theorem bytecodeDraw_bound (x : BytecodeInput admitted) (bits : BitTable admitted)
    (bad : ¬ BytecodeInputHolds x bits) :
    Pr{let γ ← $ᵗ (BytecodeTerm → F128)}[BytecodeSumHolds ⟨x, γ⟩ bits] ≤
      (Fintype.card F128 : ℝ≥0∞)⁻¹ := by
  let gap := fun γ : BytecodeTerm → F128 => ∑ t, γ t * (claimedValue x t - termTrueValue x bits t)
  have single (t) : gap (Pi.single t 1) = claimedValue x t - termTrueValue x bits t := by
    simp only [gap, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  refine (prEvent_mono _ _ _ fun γ (h : BytecodeSumHolds ⟨x, γ⟩ bits) => (?_ : gap γ = 0)).trans
    (prob_affine_zero gap (fun u v s => ?_) fun zero => bad fun t => ?_)
  · rw [BytecodeSumHolds, cubeSum_bytecodeSummand, inputClaim] at h
    simp only [gap, mul_sub, Finset.sum_sub_distrib, h, sub_self]
  · simp only [gap, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, zero_mul,
      Finset.sum_const_zero, sub_zero, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  · exact sub_eq_zero.mp ((single t).symm.trans (zero _))

/-- **The draw of `γ` is certified** with error `1 / |F|`: true input claims give the claim
after the draw at every draw (`cubeSum_bytecodeSummand`), and from false input claims the draw
makes it true with probability at most `1 / |F|` (`bytecodeDraw_bound`). The mirror claim does
not depend on the draw. -/
theorem bytecodeDraw_cert : (bytecodeDraw admitted bitsOf).Cert := by
  refine drawStage_cert (fun x d γ ⟨h, mirror⟩ => ⟨?_, mirror⟩) fun x d bad => ?_
  · rw [BytecodeSumHolds, cubeSum_bytecodeSummand]
    exact Finset.sum_congr rfl fun t _ => congrArg (γ t * ·) (h t)
  exact prob_le_of_not_imp bad (fun _ h => h.2) fun h =>
    (prEvent_mono _ _ _ fun _ h => h.1).trans (bytecodeDraw_bound admitted x (bitsOf d) h)

/-- **The halt check is certified** with error zero: on a true `FinalRowHalts` the check succeeds
(`haltCheck_iff`) and the stage forwards the other input claims unchanged, and a successful check
gives `FinalRowHalts` (`haltCheck_sound`). -/
theorem haltCheckStage_cert : (haltCheckStage admitted bitsOf).Cert :=
  checkStage_cert
    (fun _ _ ⟨holds, mirror, halts⟩ => ⟨(haltCheck_iff admitted).2 halts, holds, mirror⟩)
    fun _ _ pass ⟨holds, mirror⟩ => ⟨holds, mirror, haltCheck_sound pass⟩

/-- **The address reduction is certified**: the draw of `γ`, then the batch with its mirror
side, from the input claims and the mirror claim to the true address claim and the vanishing
bytecode mirror residuals at `a_bc`. -/
theorem bytecodeAddressStage_cert : (bytecodeAddressStage admitted bitsOf).Cert :=
  Stage.Cert.seq (input := id) (bytecodeDraw_cert admitted bitsOf)
    ((bytecodeBatch admitted bitsOf).stageWithSide_cert
      (bytecodeBatch_memberFacts admitted bitsOf) _) fun y d =>
    and_congr Iff.rfl (bytecodeMirrorPoly_eq_zero_iff admitted y.claims.r₃ (bitsOf d)).symm

/-- **`memory.bytecode` is certified** for the RV64I public program, with the error of
`memoryBytecodeStage_errBound`: from true input claims, the claimed halt included, every honest
run passes the halt check and accepts with the true address claim and bytecode mirror residuals
that vanish at `a_bc`, and from false input claims an accepting run ends with true output claims
only through a bad draw of `γ` or a bad challenge of the batch. A false `FinalRowHalts` fails the
halt check on every run. -/
theorem memoryBytecodeStage_cert : (memoryBytecodeStage admitted bitsOf).Cert :=
  Stage.Cert.seq (input := id) (haltCheckStage_cert admitted bitsOf)
    (bytecodeAddressStage_cert admitted bitsOf) fun _ _ => Iff.rfl

end BinaryJoltQed.Piop.Stages
