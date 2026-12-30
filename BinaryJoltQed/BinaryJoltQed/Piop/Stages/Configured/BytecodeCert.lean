import BinaryJoltQed.Piop.Stages.Configured.Bytecode
import BinaryJoltQed.Piop.Stages.Configured.Cycle.GatherCert
import BinaryJoltQed.Piop.Stages.HostedBatchCert
import BinaryJoltQed.Piop.Stages.Memory.BytecodeCert

/-!
# `memory.bytecode` on configured rows is certified

This file proves that `memory.bytecode` on the rows of a `BytecodeView` is perfectly complete and
round-by-round sound, for every configuration and every family of added router terms, with no
hosted member (`BytecodeView.stage_cert`) and with a hosted group
(`BytecodeView.hostedStage_cert`).

The proofs follow the RV64I stage (`Memory/BytecodeCert.lean`). The halt check holds exactly
when `Constraints.Run.FinalRowHalts` of the configuration does (`BytecodeView.haltCheck_iff`):
the configured packed-row identities give an invalid row no variant selector, so a row that
selects the halt variant is valid. Each term of the batch polynomial, the added ones included,
is a scaled product of two multilinear extensions; at the address point an added term joins the
router fold, and the value is the batch term at the true address claim. The draw is affine in
the coefficients, so a false input claim survives it with probability at most `1 / |F|`, however
many coefficients it draws.

## Main statements

* `BytecodeView.haltCheckStage_cert`: the halt check.
* `BytecodeView.cubeSum_summand`, `BytecodeView.draw_bound`, `BytecodeView.draw_cert`: the draw.
* `BytecodeView.batch_memberFacts`, `BytecodeView.batch_stageWithSide_errBound`: the batch.
* `BytecodeView.stage_cert`, `BytecodeView.stage_errBound`: no hosted member, error
  `(2b + 2) / |F|`.
* `BytecodeView.hostedStage_cert`, `BytecodeView.hostedStage_errBound`: a hosted group.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open MvPolynomial (C eval)
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (mleAt)
open BinaryJoltQed.Protocol.Tables (BytecodeGroup)
open BinaryJoltQed.Verifier.Transcript (F128)
open scoped ENNReal

namespace BytecodeView

variable (V : BytecodeView)

/-! ## The halt check -/

/-- **The halt check is certified** with error zero: on a true claimed halt the check succeeds
and the stage forwards the claims `P` of the next stage, and a successful
check gives the claimed halt. -/
theorem haltCheckStage_cert {O : OracleBundle} {In Out : Type} (next : In → Out)
    (P : Out → O.Data → Prop) : (V.haltCheckStage next P).Cert :=
  checkStage_cert (fun _ _ ⟨p, halts⟩ => ⟨(V.haltCheck_iff).2 halts, p⟩)
    fun _ _ pass p => ⟨p, (V.haltCheck_iff).1 pass⟩

/-! ## The batch -/

variable {A : Type} [Fintype A] (addedRow : A → Fin (2 ^ V.layout.logKBytecode) → F128)

/-- **The polynomial of the batch sums over the rows to the combined true values**
`∑_s γ_s trueValue s`. -/
theorem cubeSum_summand (x : Points V.layout) (γ : BytecodeTerm ⊕ A → F128)
    (bits : V.layout.BitTable) :
    Hosted.cubeSum (V.summand addedRow x γ bits) = ∑ s, γ s * V.trueValue addedRow x bits s := by
  simp only [summand, cubeSum_fintype_sum, Hosted.cubeSum_C_mul, cubeSum_onePartProd, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one, trueValue]

omit [Fintype A] in
/-- Only the membership term has no cycle-weight group. -/
private theorem group_eq_none {s : BytecodeTerm ⊕ A} : group s = none ↔ s = .inl .kappa := by
  rcases s with t | a
  · cases t <;> simp only [group, Sum.elim_inl, BytecodeTerm.group, reduceCtorEq, Sum.inl.injEq]
  · simp only [group, Sum.elim_inr, reduceCtorEq]

/-- The extension of `eq(f, ·)` at `a` is `eq(f, a)`. -/
private theorem mleAt_eqFinal {a : ℕ} (pub : Tables.PublicRows a V.layout.logKBytecode)
    (u : Fin V.layout.logKBytecode → F128) : mleAt u (fun k => eqFinal pub (bits k)) =
      eqFinal pub u := by
  unfold eqFinal
  split
  · exact mleAt_eq u _
  · exact mleAt_const u 0

omit [Fintype A] in
/-- **Term `s` at the address point, split by group**: its value is its group's share of
`∑_e h_e R̃_e(a)`, plus the membership term when `s` is the membership term. -/
private theorem term_split [DecidableEq A] (x : Points V.layout)
    (γ : BytecodeTerm ⊕ A → F128) (a : Fin V.layout.logKBytecode → F128)
    (bits : V.layout.BitTable) (s : BytecodeTerm ⊕ A) :
    γ s * (mleAt a (V.row addedRow x s) * mleAt a (V.table x bits s)) =
      (∑ e, if group s = some e then
          γ s * mleAt a (V.row addedRow x s) * mleAt a (readTable x bits e) else 0) +
      if s = .inl .kappa then γ (.inl .kappa) * eqFinal V.pub a * V.columnSum a else 0 := by
  cases h : group s with
  | some e =>
    have ne : s ≠ .inl .kappa := fun eq => by rw [eq] at h; exact nomatch h
    simp only [table, h, Option.some.injEq, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ne,
      ite_false, add_zero, mul_assoc]
  | none =>
    obtain rfl := group_eq_none.mp h
    simp only [h, reduceCtorEq, ite_false, Finset.sum_const_zero, ite_true, zero_add, table, row,
      Sum.elim_inl, nativeRow, mleAt_eqFinal, mul_assoc]
    exact congrArg (fun v => γ (.inl .kappa) * (eqFinal V.pub a * v)) (mleAt_sum a _)

/-- The true address claim gives the member its value at the batch point as its term. -/
private theorem term_honest (x : Points V.layout) (γ : BytecodeTerm ⊕ A → F128)
    (a : Fin V.layout.logKBytecode → F128) (bits : V.layout.BitTable) :
    eval a (V.summand addedRow x γ bits) = V.trueAddressClaim addedRow x γ a bits +
      γ (.inl .kappa) * eqFinal V.pub a * V.columnSum a := by
  classical
  simp only [summand, map_sum, map_mul, MvPolynomial.eval_C, eval_onePartProd, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one, V.term_split addedRow x γ a bits,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, trueAddressClaim, fold,
    Finset.sum_mul, ite_mul, zero_mul]
  exact congrArg (· + _) Finset.sum_comm

variable {J : Type} (inp : J → Input V.layout A) {O : OracleBundle}
  (bitsOf : O.Data → V.layout.BitTable) {I Out : Type} (rec : I → J)
  (mk : Output V.layout A J → Out) (fst : Out → Output V.layout A J)

/-- **The member of the batch satisfies `MemberFacts`.** Its polynomial has degree at most two
in each variable, its sum over the rows is the claim after the draw, and at the batch point it
is its term at the true address claim. -/
theorem batch_memberFacts (fst_mk : ∀ y, fst (mk y) = y) :
    (V.batch addedRow inp bitsOf rec mk fst).MemberFacts :=
  .ofHonest _ rfl (fun _ _ => ⟨fun h _ => h, fun h => h ()⟩)
    (fun _ _ _ _ _ _ => by simp only [batch, fst_mk, Post, iff_self])
    (fun _ _ _ k => (MvPolynomial.degreeOf_sum_le k _ _).trans (Finset.sup_le fun _ _ =>
      (MvPolynomial.degreeOf_C_mul_le _ _ _).trans (degreeOf_onePartProd_le _ k)))
    (fun x d r _ => (V.term_honest addedRow _ x.value r (bitsOf d)).symm)

/-- **The error of the batch with its mirror side** is `(2b + 1) / |F|`: `1 / |F|` at `β` and
`2 / |F|` at each of the `b` rounds of degree two. -/
theorem batch_stageWithSide_errBound (fst_mk : ∀ y, fst (mk y) = y) :
    ((V.batch addedRow inp bitsOf rec mk fst).stageWithSide
        (V.mirror addedRow inp bitsOf rec mk fst fst_mk)).errBound =
      (2 * V.layout.logKBytecode + 1 : ℝ≥0∞) / Fintype.card F128 := by
  have q : (Fintype.card F128 : NNReal) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have degree (j) : (V.batch addedRow inp bitsOf rec mk fst).degree j = 2 := rfl
  have rounds : (V.batch addedRow inp bitsOf rec mk fst).rounds = V.layout.logKBytecode := rfl
  simp only [Batch.stageWithSide, BatchSpec.errBound, degree, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, rounds, nsmul_eq_mul, Nat.cast_ofNat, ENNReal.coe_div q]
  push_cast [div_eq_mul_inv]
  ring

/-- **True input claims give the claim after the draw** at every draw: the polynomial sums to
the combined true values (`cubeSum_summand`). -/
theorem sumHolds_of_inputHolds {x : Input V.layout A} {bits : V.layout.BitTable}
    (h : V.InputHolds addedRow x bits) (γ : BytecodeTerm ⊕ A → F128) :
    V.SumHolds addedRow x γ bits := by
  rw [SumHolds, cubeSum_summand]
  exact Finset.sum_congr rfl fun s _ => congrArg (γ s * ·) (h s)

/-- **One false input claim makes the claim after the draw true with probability at most
`1 / |F|`**: the gap `∑_s γ_s (c_s − trueValue s)` is affine in `γ`, and `γ = 1_s` shows that it
is not identically zero. -/
theorem draw_bound (x : Input V.layout A) (bits : V.layout.BitTable)
    (bad : ¬ V.InputHolds addedRow x bits) :
    Pr{let γ ← $ᵗ (BytecodeTerm ⊕ A → F128)}[V.SumHolds addedRow x γ bits] ≤
      (Fintype.card F128 : ℝ≥0∞)⁻¹ := by
  classical
  let gap := fun γ : BytecodeTerm ⊕ A → F128 =>
    ∑ s, γ s * (V.claimed x s - V.trueValue addedRow x.points bits s)
  have single (s) : gap (Pi.single s 1) = V.claimed x s - V.trueValue addedRow x.points bits s := by
    simp only [gap, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  refine (prEvent_mono _ _ _ fun γ (h : V.SumHolds addedRow x γ bits) => (?_ : gap γ = 0)).trans
    (prob_affine_zero gap (fun u v t => ?_) fun zero => bad fun s => ?_)
  · rw [SumHolds, cubeSum_summand, inputClaim] at h
    simp only [gap, mul_sub, Finset.sum_sub_distrib, h, sub_self]
  · simp only [gap, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, zero_mul,
      Finset.sum_const_zero, sub_zero, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  · exact sub_eq_zero.mp ((single s).symm.trans (zero _))

/-- **The draw of the coefficients is certified** with error `1 / |F|`: true input claims give
the claim after the draw at every draw, and from false input claims the draw makes it true with
probability at most `1 / |F|`. The claims `Q` do not depend on the draw. -/
theorem draw_cert (Q : I → O.Data → Prop) : (V.draw addedRow inp bitsOf rec Q).Cert := by
  refine drawStage_cert (fun x d γ ⟨h, q⟩ => ⟨V.sumHolds_of_inputHolds addedRow h γ, q⟩)
    fun x d bad => ?_
  exact prob_le_of_not_imp bad (fun _ h => h.2) fun h =>
    (prEvent_mono _ _ _ fun _ h => h.1).trans (V.draw_bound addedRow _ _ h)

/-! ## The stages -/

variable (fst_mk : ∀ y, fst (mk y) = y)

/-- **The address reduction with no hosted member is certified**: the draw of the
coefficients, then the batch with its mirror side. -/
theorem addressStage_cert : (V.addressStage addedRow inp bitsOf mk fst fst_mk).Cert :=
  Stage.Cert.seq (input := id) (V.draw_cert addedRow inp bitsOf _ _)
    ((V.batch addedRow inp bitsOf id mk fst).stageWithSide_cert
      (V.batch_memberFacts addedRow inp bitsOf id mk fst fst_mk) _) fun _ d =>
    and_congr Iff.rfl (bytecodeMirrorPoly_eq_zero_iff V.layout _ (bitsOf d)).symm

/-- **`memory.bytecode` with no hosted member is certified**: from true input claims, the
claimed halt included, every honest run passes the halt check and accepts with the true address
claim and vanishing bytecode mirror residuals at `a_bc`; from false input claims an accepting run
ends with true output claims only through a bad draw of the coefficients or a bad batch
challenge. -/
theorem stage_cert {In : Type} (next : In → J) :
    (V.stage addedRow inp bitsOf mk fst fst_mk next).Cert :=
  Stage.Cert.seq (input := id) (V.haltCheckStage_cert next _)
    (V.addressStage_cert addedRow inp bitsOf mk fst fst_mk) fun _ _ => Iff.rfl

/-- **The error of `memory.bytecode` with no hosted member** is `(2b + 2) / |F|`: `0` at the
halt check, `1 / |F|` at the coefficients and `(2b + 1) / |F|` at the batch, as for RV64I: the
added coefficients cost nothing. -/
theorem stage_errBound {In : Type} (next : In → J) :
    (V.stage addedRow inp bitsOf mk fst fst_mk next).errBound =
      (2 * V.layout.logKBytecode + 2 : ℝ≥0∞) / Fintype.card F128 := by
  change 0 + ((Fintype.card F128 : ℝ≥0∞)⁻¹ +
    ((V.batch addedRow inp bitsOf id mk fst).stageWithSide
      (V.mirror addedRow inp bitsOf id mk fst fst_mk)).errBound) = _
  rw [V.batch_stageWithSide_errBound, zero_add]
  simp only [div_eq_mul_inv]
  ring

/-- The mirror claim, moved to the native rounds at the tail of the extended batch, is the
mirror claim: renaming the variables injectively keeps a polynomial zero or nonzero. -/
theorem hostExtendSide_mirror_iff {In₁ Out₁ : Type} (G : HostedGroup O In₁ Out₁)
    (x : WithValue I (BytecodeTerm ⊕ A → F128) × In₁) (d : O.Data) :
    (∀ i, (hostExtendSide (G := G) (V.mirror addedRow inp bitsOf rec mk fst fst_mk)).poly
        x d i = 0) ↔
      BytecodeMirrorRestricted V.layout (inp (rec x.1.claims)).points.r₃ (bitsOf d) :=
  (forall_congr' fun _ => map_eq_zero_iff _
    (MvPolynomial.rename_injective _ (MemberWindow.last _ _).injective)).trans
    (bytecodeMirrorPoly_eq_zero_iff V.layout _ _)

/-- **The address reduction with a hosted group is certified** when the group's members satisfy
their member facts: the draw of the coefficients, then the native batch extended by the group,
with the native block at the native offset and the mirror side. The native batch defers no
terminal, so the group may defer one. -/
theorem hostedAddressStage_cert {In₁ Out₁ : Type} (G : HostedGroup O In₁ Out₁)
    (hG : G.MemberFacts) : (V.hostedAddressStage addedRow inp bitsOf mk fst fst_mk G).Cert :=
  Stage.Cert.seq (V.draw_cert addedRow inp bitsOf _ _)
    (hostExtend_stageWithSide_cert (V.batch_memberFacts addedRow inp bitsOf id mk fst fst_mk)
      hG (.inl rfl) _) fun y d =>
    have mirror := V.hostExtendSide_mirror_iff addedRow inp bitsOf id mk fst fst_mk G
      ⟨⟨y.claims.1, y.value⟩, y.claims.2⟩ d
    ⟨fun ⟨s, m, g⟩ => ⟨⟨s, g⟩, mirror.2 m⟩, fun ⟨⟨s, g⟩, m⟩ => ⟨s, mirror.1 m, g⟩⟩

/-- **`memory.bytecode` with a hosted group is certified** when the group's members satisfy
their member facts: from the input claims, the mirror claim, the group's input claims and the
claimed halt to the true address claim, the vanishing mirror residuals and the group's output
claims. -/
theorem hostedStage_cert {In₁ Out₁ : Type} (G : HostedGroup O In₁ Out₁) (hG : G.MemberFacts) :
    (V.hostedStage addedRow inp bitsOf mk fst fst_mk G).Cert :=
  Stage.Cert.seq (input := id) (V.haltCheckStage_cert id _)
    (V.hostedAddressStage_cert addedRow inp bitsOf mk fst fst_mk G hG) fun _ _ => Iff.rfl

/-- **The error of `memory.bytecode` with a hosted group** is `1 / |F|` at the coefficients
plus the error of the extended batch (`hostExtend_errBound`): over `max b n_h` rounds, each of
the larger of the two blocks' padded degrees. -/
theorem hostedStage_errBound {In₁ Out₁ : Type} (G : HostedGroup O In₁ Out₁) :
    (V.hostedStage addedRow inp bitsOf mk fst fst_mk G).errBound =
      (Fintype.card F128 : ℝ≥0∞)⁻¹ +
        (hostExtend (V.batch addedRow inp bitsOf id mk fst) G).errBound := by
  simp only [hostedStage, haltCheckStage, checkStage, hostedAddressStage, Stage.seq, zero_add,
    draw, drawStage]
  rfl

end BytecodeView

end BinaryJoltQed.Piop.Stages
