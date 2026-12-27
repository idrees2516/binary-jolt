import BinaryJoltQed.Piop.Stages.Memory.BytecodeCert
import BinaryJoltQed.Piop.Stages.Memory.Bytecode.ColumnFolds
import BinaryJoltQed.Piop.Stages.Static.OpeningsCert

/-!
# The certificate of committed `memory.bytecode`

This file certifies `memoryBytecodeCommittedStage` (`Memory/Bytecode/Committed.lean`) with
the error `(2b + 3) / |F|`, for a static table that is the honest key of the admitted program
(`StaticEncodes`). It also shows that on the honest key the input claim of the membership term
is the halt of the final row (`bytecodeCommittedInputHolds_iff`).

The batch is sound because its output claim fixes both sent values: `z_bc` and the 256 columns.
A prover that sends false columns `c'` and the `z_bc'` that compensates in the terminal check
leaves a false output claim, and the draw of `ρ_col` then makes the face claim true with
probability at most `1 / |F|`. With true columns, the folds from the columns are the true folds
(`foldsFromColumnsMeta_eq_bytecodeFold`), so a false `z_bc` is not the address claim with them.

## Main statements

* `bytecodeCommittedBatch_memberFacts`: the member of the batch satisfies `MemberFacts`.
* `cubeSum_committedSummand`: the polynomial of the batch sums over the rows to the combined
  true values.
* `mleAt_staticHaltRow`: the halt table at `a` is the halt term of the face's columns at `a`.
* `bytecodeCommittedDraw_cert`: the draw of `γ` is certified.
* `bytecodeCommittedAddressStage_cert`: the address reduction is certified.
* `addressClaimWithFolds_trueColumns`: with the true columns the address claim with the output
  folds is the true address claim.
* `bytecodeStaticColDrawStage_cert`: the draw of `ρ_col` is certified on the honest key.
* `memoryBytecodeCommittedStage_cert`: committed `memory.bytecode` is certified on the honest key.
* `bytecodeCommittedInputHolds_iff`: on the honest key the input claims are the public claims
  other than `κ`, together with `FinalRowHalts`.
* `committedTrueValue_kappa`: the true value of `κ` is the halt term of the final row of the
  static table.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open MvPolynomial (C eval)
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (mleAt)
open BinaryJoltQed.Protocol.Tables (BytecodeGroup ofBool)
open BinaryJoltQed.Verifier (Admitted)
open BinaryJoltQed.Verifier.Transcript (F128)
open scoped ENNReal

variable {admitted : Admitted}

/-! ## The polynomial of the batch -/

/-- A sum of polynomials sums over the cube to the sum of their sums. -/
private theorem cubeSum_sum {n : ℕ} {ι : Type} [Fintype ι] (p : ι → MvPolynomial (Fin n) F128) :
    Hosted.cubeSum (∑ i, p i) = ∑ i, Hosted.cubeSum (p i) := by
  simp only [Hosted.cubeSum, map_sum]
  exact Finset.sum_comm

/-- A scaled polynomial sums over the cube to the scaled sum. -/
private theorem cubeSum_C_mul {n : ℕ} (a : F128) (p : MvPolynomial (Fin n) F128) :
    Hosted.cubeSum (C a * p) = a * Hosted.cubeSum p := by
  simp only [Hosted.cubeSum, map_mul, MvPolynomial.eval_C, Finset.mul_sum]

/-- **The polynomial of the batch sums over the rows to the combined true values**. -/
theorem cubeSum_committedSummand (x : BytecodeInput admitted) (γ : BytecodeTerm → F128)
    (bits : BitTable admitted) (tbl : StaticTable admitted.committedMeta.shape) :
    Hosted.cubeSum (committedSummand x γ bits tbl) =
      ∑ t, γ t * committedTrueValue x bits tbl t := by
  simp only [committedSummand, cubeSum_sum, cubeSum_C_mul, cubeSum_onePartProd, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one, committedTrueValue]

/-- Only the membership term has no cycle-weight group. -/
private theorem group_eq_none_iff {t : BytecodeTerm} : t.group = none ↔ t = .kappa := by
  cases t <;> simp only [BytecodeTerm.group, reduceCtorEq]

/-- The extension of `eq(f, ·)` at `a` is `eq(f, a)`. -/
private theorem mleAt_eqFinalAt (a : Fin admitted.logKBytecode → F128) :
    mleAt a (fun k => eqFinalAt (bits k)) = eqFinalAt a := by
  unfold eqFinalAt
  split
  · exact mleAt_eq a _
  · exact mleAt_const a 0

/-- **The halt table at `a` is the halt term of the face's columns at `a`**: the halt term is
linear in the columns. -/
theorem mleAt_staticHaltRow (tbl : StaticTable admitted.committedMeta.shape)
    (a : Fin admitted.logKBytecode → F128) :
    mleAt a (staticHaltRow tbl) =
      committedHaltTerm admitted.committedMeta.panic (staticFaceColumns tbl .bytecode a) := by
  unfold staticHaltRow committedHaltTerm
  simp only [mleAt_add, mleAt_sum, mleAt_mul_const]
  rfl

/-- **Term `t` at the address point, split by group**, with the halt table for `κ`. -/
private theorem committedTerm_split (x : BytecodeInput admitted) (γ : BytecodeTerm → F128)
    (a : Fin admitted.logKBytecode → F128) (bits : BitTable admitted)
    (tbl : StaticTable admitted.committedMeta.shape) (t : BytecodeTerm) :
    γ t * (mleAt a (termRow x t) * mleAt a (committedTermTable x bits tbl t)) =
      (∑ e, if t.group = some e then
          γ t * mleAt a (termRow x t) * mleAt a (bytecodeReadTable x bits e) else 0) +
      if t = .kappa then γ .kappa * eqFinalAt a *
        committedHaltTerm admitted.committedMeta.panic (staticFaceColumns tbl .bytecode a)
      else 0 := by
  cases h : t.group with
  | some e =>
    have ne : t ≠ .kappa := fun eq => by rw [eq] at h; exact nomatch h
    simp only [committedTermTable, h, Option.some.injEq, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, ne, ite_false, add_zero, mul_assoc]
  | none =>
    obtain rfl := group_eq_none_iff.mp h
    simp only [h, reduceCtorEq, ite_false, Finset.sum_const_zero, ite_true, zero_add,
      committedTermTable, termRow, mleAt_eqFinalAt, mleAt_staticHaltRow, mul_assoc]

/-- The honest sent values give the member its value at the batch point as its term. -/
private theorem committedTerm_honest
    (x : WithValue (BytecodeInput admitted) (BytecodeTerm → F128))
    (a : Fin admitted.logKBytecode → F128) (bits : BitTable admitted)
    (tbl : StaticTable admitted.committedMeta.shape) :
    eval a (committedSummand x.claims x.value bits tbl) =
      trueAddressClaim x.claims x.value a bits + x.value .kappa *
        eqFinalMeta admitted.committedMeta a *
        committedHaltTerm admitted.committedMeta.panic (staticFaceColumns tbl .bytecode a) := by
  simp only [committedSummand, map_sum, map_mul, MvPolynomial.eval_C, eval_onePartProd,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    committedTerm_split x.claims x.value a bits tbl, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, trueAddressClaim, bytecodeFold,
    Finset.sum_mul, ite_mul, zero_mul, eqFinalMeta_committedMeta]
  exact congrArg (· + _) Finset.sum_comm

variable (admitted) {O : OracleBundle} (bitsOf : O.Data → BitTable admitted)
  (staticOf : O.Data → StaticTable admitted.committedMeta.shape)

/-- **The member of the committed batch satisfies `MemberFacts`.** Its output claim fixes both
sent values, `z_bc` and the columns, so a compensating pair `(z_bc', c')` fails it. -/
theorem bytecodeCommittedBatch_memberFacts :
    (bytecodeCommittedBatch admitted bitsOf staticOf).MemberFacts :=
  .ofHonest _ rfl (fun _ _ => ⟨fun h _ => h, fun h => h ()⟩) (fun _ _ _ _ _ _ => Prod.ext_iff)
    (fun _ _ _ k => (MvPolynomial.degreeOf_sum_le k _ _).trans (Finset.sup_le fun _ _ =>
      (MvPolynomial.degreeOf_C_mul_le _ _ _).trans (degreeOf_onePartProd_le _ k)))
    (fun x d r _ => (committedTerm_honest x r (bitsOf d) (staticOf d)).symm)

/-! ## The draw of `γ` -/

/-- One false input claim makes the claim after the draw true with probability at most
`1 / |F|`: the gap `∑_t γ_t (c_t − committedTrueValue t)` is affine in `γ` and not zero. -/
private theorem bytecodeCommittedDraw_bound (x : BytecodeInput admitted)
    (bits : BitTable admitted) (tbl : StaticTable admitted.committedMeta.shape)
    (bad : ¬ BytecodeCommittedInputHolds x bits tbl) :
    Pr{let γ ← $ᵗ (BytecodeTerm → F128)}[BytecodeCommittedSumHolds ⟨x, γ⟩ bits tbl] ≤
      (Fintype.card F128 : ℝ≥0∞)⁻¹ := by
  let gap := fun γ : BytecodeTerm → F128 =>
    ∑ t, γ t * (claimedValue x t - committedTrueValue x bits tbl t)
  have single (t) : gap (Pi.single t 1) = claimedValue x t - committedTrueValue x bits tbl t := by
    simp only [gap, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  refine (prEvent_mono _ _ _ fun γ (h : BytecodeCommittedSumHolds ⟨x, γ⟩ bits tbl) =>
    (?_ : gap γ = 0)).trans (prob_affine_zero gap (fun u v s => ?_) fun zero => bad fun t => ?_)
  · rw [BytecodeCommittedSumHolds, cubeSum_committedSummand, inputClaim] at h
    simp only [gap, mul_sub, Finset.sum_sub_distrib, h, sub_self]
  · simp only [gap, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, zero_mul,
      Finset.sum_const_zero, sub_zero, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  · exact sub_eq_zero.mp ((single t).symm.trans (zero _))

/-- **The draw of `γ` is certified** with error `1 / |F|`. -/
theorem bytecodeCommittedDraw_cert : (bytecodeCommittedDraw admitted bitsOf staticOf).Cert := by
  refine drawStage_cert (fun x d γ ⟨h, mirror⟩ => ⟨?_, mirror⟩) fun x d bad => ?_
  · rw [BytecodeCommittedSumHolds, cubeSum_committedSummand]
    exact Finset.sum_congr rfl fun t _ => congrArg (γ t * ·) (h t)
  exact prob_le_of_not_imp bad (fun _ h => h.2) fun h => (prEvent_mono _ _ _ fun _ h => h.1).trans
    (bytecodeCommittedDraw_bound admitted x (bitsOf d) (staticOf d) h)

/-- **The address reduction is certified**: the draw of `γ`, then the batch with its mirror
side. -/
theorem bytecodeCommittedAddressStage_cert :
    (bytecodeCommittedAddressStage admitted bitsOf staticOf).Cert :=
  Stage.Cert.seq (input := id) (bytecodeCommittedDraw_cert admitted bitsOf staticOf)
    ((bytecodeCommittedBatch admitted bitsOf staticOf).stageWithSide_cert
      (bytecodeCommittedBatch_memberFacts admitted bitsOf staticOf) _) fun y d =>
    and_congr Iff.rfl (bytecodeMirrorPoly_eq_zero_iff admitted y.claims.r₃ (bitsOf d)).symm

/-! ## The draw of `ρ_col` -/

/-- **The face claim of `ρ_col` holds** exactly when the halving at `ρ_7` of the sent columns is
that of the face's true columns. -/
private theorem holds_bytecodeFaceClaim (y : BytecodeCommittedBatchOut admitted) (d : O.Data)
    (ρ : Fin 8 → F128) :
    (bytecodeColumnOutput admitted y ρ).opening.Holds staticOf d ↔ ∀ i,
      halve (n := 7) (ρ 7) y.columns i =
        halve (n := 7) (ρ 7) (staticFaceColumns (staticOf d) .bytecode y.aBc) i := by
  simp only [bytecodeColumnOutput, StaticFaceClaim.Holds, staticFaceClaimOf,
    columnPartials_eq_halve]
  rfl

variable {staticOf}

/-- **With the true columns the output folds are the true folds**, so the address claim with
them is the true address claim. -/
theorem addressClaimWithFolds_trueColumns (encodes : StaticEncodes admitted staticOf)
    (x : BytecodeInput admitted) (γ : BytecodeTerm → F128) (a : Fin admitted.logKBytecode → F128)
    (d : O.Data) :
    addressClaimWithFolds x a (foldsFromColumnsMeta admitted.committedMeta x.x x.aRam γ a
        (staticFaceColumns (staticOf d) .bytecode a)) (bitsOf d) =
      trueAddressClaim x γ a (bitsOf d) := by
  simp only [addressClaimWithFolds, foldsFromColumnsMeta_eq_bytecodeFold encodes]
  rfl

/-- **The draw of `ρ_col` is certified** on the honest key, with error `1 / |F|`. From true batch
claims the output claims hold at every `ρ_col`. From false ones: a false mirror claim is never
made true; false columns give a true face claim with probability at most `1 / |F|`; with true
columns a false `z_bc` is not the address claim with the true folds. -/
theorem bytecodeStaticColDrawStage_cert (encodes : StaticEncodes admitted staticOf) :
    (bytecodeStaticColDrawStage admitted bitsOf staticOf).Cert := by
  refine drawMapStage_cert (fun y d ρ ⟨⟨hz, hc⟩, mirror⟩ => ⟨?_, ?_, mirror⟩) fun y d bad => ?_
  · change y.zBc = addressClaimWithFolds y.input y.aBc (foldsFromColumnsMeta _ _ _ _ _ _) _
    rw [hc, addressClaimWithFolds_trueColumns admitted bitsOf encodes]
    exact hz
  · exact (holds_bytecodeFaceClaim admitted staticOf y d ρ).mpr fun i => by rw [hc]
  refine prob_le_of_not_imp bad (fun _ h => h.2.2) fun npost => ?_
  by_cases hc : y.columns = staticFaceColumns (staticOf d) .bytecode y.aBc
  · refine (prEvent_eq_zero_of_forall_not _ _ fun ρ h => npost ⟨?_, hc⟩).trans_le bot_le
    have hz : y.zBc = addressClaimWithFolds y.input y.aBc (foldsFromColumnsMeta _ _ _ _ _ _) _ :=
      h.1
    rwa [hc, addressClaimWithFolds_trueColumns admitted bitsOf encodes] at hz
  · have key := prob_halve_eq_le (V := Fin 8 → F128) (n := 7) (fun v => v 7)
      (fun a b t => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul])
      (fun v => ⟨fun _ => v, rfl⟩) hc
    exact (prEvent_mono _ _ _ fun ρ h =>
      (holds_bytecodeFaceClaim admitted staticOf y d ρ).mp h.2.1).trans key

/-- **Committed `memory.bytecode` is certified** on the honest key, with the error of
`memoryBytecodeCommittedStage_errBound`, `(2b + 3) / |F|`. -/
theorem memoryBytecodeCommittedStage_cert (encodes : StaticEncodes admitted staticOf) :
    (memoryBytecodeCommittedStage admitted bitsOf staticOf).Cert :=
  Stage.Cert.seq (input := id) (bytecodeCommittedAddressStage_cert admitted bitsOf staticOf)
    (bytecodeStaticColDrawStage_cert admitted bitsOf encodes) fun _ _ => Iff.rfl

/-! ## The input claim of the membership term -/

/-- **The true value of `κ` is the halt term of the final row** of the static table. -/
theorem committedTrueValue_kappa (x : BytecodeInput admitted) (w : BitTable admitted)
    (tbl : StaticTable admitted.committedMeta.shape) :
    committedTrueValue x w tbl .kappa = staticHaltRow tbl admitted.committedMeta.finalRow := by
  have row : termRow x .kappa = fun k => eq (bits admitted.committedMeta.finalRow) (bits k) := by
    funext k
    rw [termRow]
    unfold eqFinalAt
    rw [finalRow_committedMeta]
    rfl
  rw [committedTrueValue, row, ← mleAt_bits admitted.committedMeta.finalRow (staticHaltRow tbl)]
  rfl

/-- **On the honest key the input claims are the public claims other than `κ` and the halt**:
the claim `H(T_f) = 1` of `κ` is `FinalRowHalts` (`committedHaltTerm_eq_one_iff_halts`). -/
theorem bytecodeCommittedInputHolds_iff (encodes : StaticEncodes admitted staticOf)
    (x : BytecodeInput admitted) (d : O.Data) :
    BytecodeCommittedInputHolds x (bitsOf d) (staticOf d) ↔
      (∀ t, t ≠ .kappa → claimedValue x t = termTrueValue x (bitsOf d) t) ∧
        FinalRowHalts admitted.widths admitted.pub admitted.statement.panic := by
  have other (t : BytecodeTerm) (ht : t ≠ .kappa) :
      committedTrueValue x (bitsOf d) (staticOf d) t = termTrueValue x (bitsOf d) t := by
    obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp (mt group_eq_none_iff.mp ht)
    simp only [committedTrueValue, termTrueValue, committedTermTable, termTable, he]
  have halt : committedTrueValue x (bitsOf d) (staticOf d) .kappa =
      committedHaltTerm admitted.statement.panic
        (sheetRow admitted.lowestAddress.toBitVec admitted.pub
          admitted.committedMeta.finalRow) := by
    rw [committedTrueValue_kappa]
    unfold staticHaltRow
    exact congrArg _ (funext fun c => congrArg ofBool (encodes.bytecode d _ c))
  constructor
  · intro h
    refine ⟨fun t ht => (h t).trans (other t ht), ?_⟩
    rw [← committedHaltTerm_eq_one_iff_halts admitted (finalRow_committedMeta admitted), ← halt]
    exact (h .kappa).symm
  · rintro ⟨h, halts⟩ t
    by_cases ht : t = .kappa
    · subst ht
      rw [halt, (committedHaltTerm_eq_one_iff_halts admitted
        (finalRow_committedMeta admitted)).mpr halts]
      rfl
    · exact (h t ht).trans (other t ht).symm

end BinaryJoltQed.Piop.Stages
