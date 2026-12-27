import BinaryJoltQed.Piop.Stages.HostedBatchCert
import BinaryJoltQed.Piop.Stages.M.Tail.BytecodeDefs
import BinaryJoltQed.Piop.Stages.Memory.BytecodeCert

/-!
# The configured `memory.bytecode` is certified

This file proves that the configured `memory.bytecode` of `BytecodeDefs.lean` is perfectly
complete and round-by-round sound, for every native configuration and every family of added
router terms, with no hosted member (`configuredBytecodeStage_cert`) and with a hosted group
(`configuredHostedBytecodeStage_cert`), and instantiates it at RV64IM with no reserved M rank
(`configuredBytecodeEmpty_cert`).

The proofs follow the RV64I stage (`Memory/BytecodeCert.lean`). The halt check on the configured
rows holds exactly when `Constraints.Run.FinalRowHalts` of the configuration does
(`nativeHaltCheck_iff`): the configured packed-row identities (`NativeConfiguration.encoded`)
give an invalid row no variant selector, so a row that selects the halt variant is valid. Each
term of the batch polynomial, the added ones included, is a scaled product of two multilinear
extensions; at the address point an added term joins the router fold, and the value is the
batch term at the true address claim. The draw is affine in the coefficients, so a false input
claim survives it with probability at most `1 / |F|`, however many coefficients it draws.

With no reserved M rank the `Advice` claim is zero, so the input claims of `configuredBytecodeEmpty`
include that the `ADVICE` lane of the fetched rows vanishes at `r₃` (`AdviceVanishes`,
`configuredBytecodeEmpty_pre_iff`).

## Main statements

* `nativeHaltCheck_iff`: the halt check holds exactly when the final row is the claimed halt.
* `configuredHaltCheckStage_cert`: the halt check is certified with error zero;
  `configuredFinalRowHalts_rv64im` reads its claim at RV64IM.
* `configuredBytecodeBatch_memberFacts`, `configuredBytecodeDraw_cert`.
* `configuredAddressStage_cert`, `configuredBytecodeStage_cert`,
  `configuredBytecodeStage_errBound`: the stage with no hosted member, error `(2b + 2) / |F|`.
* `configuredHostedAddressStage_cert`, `configuredHostedBytecodeStage_cert`,
  `configuredHostedBytecodeStage_errBound`: the stage with a hosted group.
* `card_rv64imTerms`, `configuredBytecodeEmpty_cert`, `configuredBytecodeEmpty_pre_iff`,
  `configuredBytecodeEmpty_errBound`: RV64IM with no reserved M rank, 18 coefficients.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open MvPolynomial (C eval)
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (mleAt)
open BinaryJoltQed.Protocol.Tables (BytecodeGroup)
open BinaryJoltQed.Piop.Memory.Bytecode (NativeConfiguration adviceRowTable)
open BinaryJoltQed.Bytecode (Configuration)
open BinaryJoltQed.Verifier (Admitted)
open BinaryJoltQed.Verifier.Transcript (F128)
open scoped ENNReal

variable {admitted : Admitted} (native : NativeConfiguration admitted)

/-! ## The halt check -/

/-- On the configured rows, a row that selects a variant is valid: the configured packed-row
identities give an invalid row no variant selector. -/
private theorem valid_of_configuredSelects {f : Fin (2 ^ admitted.logKBytecode)}
    {v : Bytecode.Variant}
    (h : Protocol.Configured.SelectsVariant native.configuration admitted.widths native.pub f v) :
    native.pub.valid f = true := by
  obtain ⟨q, hq, -⟩ := h
  by_contra hv
  have hf : native.pub.valid f = false := (Bool.not_eq_true _).mp hv
  have := (native.encoded.invalid f hf).1 q
  exact absurd (hq.symm.trans this) (by decide)

/-- **The halt check holds exactly when the final row is the claimed halt** under the
configuration. -/
theorem nativeHaltCheck_iff : nativeHaltCheck native = true ↔ ConfiguredFinalRowHalts native := by
  unfold nativeHaltCheck ConfiguredFinalRowHalts Constraints.Run.FinalRowHalts
  constructor
  · intro h
    split at h
    · cases h
    · rename_i f hf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hs, hi⟩, hr⟩ := h
      exact ⟨native.pcRange, f, hf, valid_of_configuredSelects native hs, hs, hi, hr⟩
  · rintro ⟨-, f, hf, -, hs, hi, hr⟩
    rw [hf]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hs, hi⟩, hr⟩

/-- **The claimed halt at RV64IM** is `Constraints.Run.FinalRowHalts` of RV64IM, the RV64I
configuration with `m` set. -/
theorem configuredFinalRowHalts_rv64im
    (hcfg : native.configuration = { Configuration.rv64i with m := true }) :
    ConfiguredFinalRowHalts native ↔ Constraints.Run.FinalRowHalts
      { Configuration.rv64i with m := true } admitted.widths native.pub
      admitted.statement.panic := by
  rw [ConfiguredFinalRowHalts, hcfg]

/-- **The halt check is certified** with error zero: on a true claimed halt the check succeeds
(`nativeHaltCheck_iff`) and the stage forwards the claims `P` of the next stage, and a
successful check gives the claimed halt. -/
theorem configuredHaltCheckStage_cert {O : OracleBundle} {In Out : Type} (next : In → Out)
    (P : Out → O.Data → Prop) : (configuredHaltCheckStage native next P).Cert :=
  checkStage_cert (fun _ _ ⟨p, halts⟩ => ⟨(nativeHaltCheck_iff native).2 halts, p⟩)
    fun _ _ pass p => ⟨p, (nativeHaltCheck_iff native).1 pass⟩

/-! ## The batch -/

/-- A sum of polynomials sums over the cube to the sum of their sums. -/
private theorem cubeSum_finsum {n : ℕ} {ι : Type} [Fintype ι]
    (p : ι → MvPolynomial (Fin n) F128) :
    Hosted.cubeSum (∑ i, p i) = ∑ i, Hosted.cubeSum (p i) := by
  simp only [Hosted.cubeSum, map_sum]
  exact Finset.sum_comm

/-- A scaled polynomial sums over the cube to the scaled sum. -/
private theorem cubeSum_C_mul {n : ℕ} (a : F128) (p : MvPolynomial (Fin n) F128) :
    Hosted.cubeSum (C a * p) = a * Hosted.cubeSum p := by
  simp only [Hosted.cubeSum, map_mul, MvPolynomial.eval_C, Finset.mul_sum]

variable {A : Type} [Fintype A] (addedRow : A → Fin (2 ^ admitted.logKBytecode) → F128)

/-- **The polynomial of the batch sums over the rows to the combined true values**
`∑_s γ_s configuredTrueValue s`. -/
theorem cubeSum_configuredBytecodeSummand (x : ConfiguredBytecodeInput admitted A)
    (γ : BytecodeTerm ⊕ A → F128) (bits : BitTable admitted) :
    Hosted.cubeSum (configuredBytecodeSummand native addedRow x γ bits) =
      ∑ s, γ s * configuredTrueValue native addedRow x bits s := by
  simp only [configuredBytecodeSummand, cubeSum_finsum, cubeSum_C_mul, cubeSum_onePartProd,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, configuredTrueValue]

omit [Fintype A] in
/-- Only the membership term has no cycle-weight group. -/
private theorem configuredGroup_eq_none {s : BytecodeTerm ⊕ A} :
    configuredGroup s = none ↔ s = .inl .kappa := by
  rcases s with t | a
  · cases t <;> simp only [configuredGroup, BytecodeTerm.group, reduceCtorEq, Sum.inl.injEq]
  · simp only [configuredGroup, reduceCtorEq]

/-- The extension of `eq(f, ·)` at `a` is `eq(f, a)`. -/
private theorem mleAt_eqFinalOn (pub : Tables.PublicRows admitted.logKRam admitted.logKBytecode)
    (a : Fin admitted.logKBytecode → F128) :
    mleAt a (fun k => eqFinalOn pub (bits k)) = eqFinalOn pub a := by
  unfold eqFinalOn
  split
  · exact mleAt_eq a _
  · exact mleAt_const a 0

omit [Fintype A] in
/-- **Term `s` at the address point, split by group**: its value is its group's share of
`∑_e h_e R̃_e(a)`, plus the membership term when `s` is the membership term. -/
private theorem configured_term_split [DecidableEq A] (x : ConfiguredBytecodeInput admitted A)
    (γ : BytecodeTerm ⊕ A → F128) (a : Fin admitted.logKBytecode → F128)
    (bits : BitTable admitted) (s : BytecodeTerm ⊕ A) :
    γ s * (mleAt a (configuredRow native addedRow x s) *
        mleAt a (configuredTable native x bits s)) =
      (∑ e, if configuredGroup s = some e then
          γ s * mleAt a (configuredRow native addedRow x s) *
            mleAt a (bytecodeReadTable x.base bits e) else 0) +
      if s = .inl .kappa then
        γ (.inl .kappa) * eqFinalOn native.pub a * configuredColumnSum native a else 0 := by
  cases h : configuredGroup s with
  | some e =>
    have ne : s ≠ .inl .kappa := fun eq => by rw [eq] at h; exact nomatch h
    simp only [configuredTable, h, Option.some.injEq, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, ne, ite_false, add_zero, mul_assoc]
  | none =>
    obtain rfl := configuredGroup_eq_none.mp h
    simp only [h, reduceCtorEq, ite_false, Finset.sum_const_zero, ite_true, zero_add,
      configuredTable, configuredRow, nativeTermRow, mleAt_eqFinalOn, mul_assoc]
    exact congrArg (fun v => γ (.inl .kappa) * (eqFinalOn native.pub a * v)) (mleAt_sum a _)

/-- The true address claim gives the member its value at the batch point as its term. -/
private theorem configured_term_honest
    (x : WithValue (ConfiguredBytecodeInput admitted A) (BytecodeTerm ⊕ A → F128))
    (a : Fin admitted.logKBytecode → F128) (bits : BitTable admitted) :
    eval a (configuredBytecodeSummand native addedRow x.claims x.value bits) =
      configuredTrueAddressClaim native addedRow x.claims x.value a bits +
        x.value (.inl .kappa) * eqFinalOn native.pub a * configuredColumnSum native a := by
  classical
  simp only [configuredBytecodeSummand, map_sum, map_mul, MvPolynomial.eval_C, eval_onePartProd,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    configured_term_split native addedRow x.claims x.value a bits, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, configuredTrueAddressClaim, configuredFold,
    Finset.sum_mul, ite_mul, zero_mul]
  exact congrArg (· + _) Finset.sum_comm

variable {O : OracleBundle} (bitsOf : O.Data → BitTable admitted)

/-- **The member of `configuredBytecodeBatch` satisfies `MemberFacts`.** Its polynomial has
degree at most two in each variable, its sum over the rows is the claim after the draw, and at
the batch point it is its term at the true address claim (`configured_term_honest`). -/
theorem configuredBytecodeBatch_memberFacts :
    (configuredBytecodeBatch native addedRow bitsOf).MemberFacts :=
  .ofHonest _ rfl (fun _ _ => ⟨fun h _ => h, fun h => h ()⟩) (fun _ _ _ _ _ _ => Iff.rfl)
    (fun _ _ _ k => (MvPolynomial.degreeOf_sum_le k _ _).trans (Finset.sup_le fun _ _ =>
      (MvPolynomial.degreeOf_C_mul_le _ _ _).trans (degreeOf_onePartProd_le _ k)))
    (fun x d r _ => (configured_term_honest native addedRow x r (bitsOf d)).symm)

/-- One false input claim makes the claim after the draw true with probability at most
`1 / |F|`: the gap `∑_s γ_s (c_s − configuredTrueValue s)` is affine in `γ`, and `γ = 1_s`
shows that it is not identically zero. -/
private theorem configuredDraw_bound (x : ConfiguredBytecodeInput admitted A)
    (bits : BitTable admitted) (bad : ¬ ConfiguredInputHolds native addedRow x bits) :
    Pr{let γ ← $ᵗ (BytecodeTerm ⊕ A → F128)}[ConfiguredSumHolds native addedRow
        ⟨x, γ⟩ bits] ≤
      (Fintype.card F128 : ℝ≥0∞)⁻¹ := by
  classical
  let gap := fun γ : BytecodeTerm ⊕ A → F128 => ∑ s, γ s *
    (configuredClaimedValue native x s - configuredTrueValue native addedRow x bits s)
  have single (s) : gap (Pi.single s 1) =
      configuredClaimedValue native x s - configuredTrueValue native addedRow x bits s := by
    simp only [gap, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  refine (prEvent_mono _ _ _ fun γ (h : ConfiguredSumHolds native addedRow ⟨x, γ⟩ bits) =>
    (?_ : gap γ = 0)).trans (prob_affine_zero gap (fun u v t => ?_) fun zero => bad fun s => ?_)
  · rw [ConfiguredSumHolds, cubeSum_configuredBytecodeSummand, configuredInputClaim] at h
    simp only [gap, mul_sub, Finset.sum_sub_distrib, h, sub_self]
  · simp only [gap, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, zero_mul,
      Finset.sum_const_zero, sub_zero, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  · exact sub_eq_zero.mp ((single s).symm.trans (zero _))

/-- **The draw of the coefficients is certified** with error `1 / |F|`: true input claims give
the claim after the draw at every draw (`cubeSum_configuredBytecodeSummand`), and from false
input claims the draw makes it true with probability at most `1 / |F|`. The claims `Q` do not
depend on the draw. -/
theorem configuredBytecodeDraw_cert {I : Type} (proj : I → ConfiguredBytecodeInput admitted A)
    (Q : I → O.Data → Prop) : (configuredBytecodeDraw native addedRow bitsOf proj Q).Cert := by
  refine drawStage_cert (fun x d γ ⟨h, q⟩ => ⟨?_, q⟩) fun x d bad => ?_
  · rw [ConfiguredSumHolds, cubeSum_configuredBytecodeSummand]
    exact Finset.sum_congr rfl fun s _ => congrArg (γ s * ·) (h s)
  exact prob_le_of_not_imp bad (fun _ h => h.2) fun h =>
    (prEvent_mono _ _ _ fun _ h => h.1).trans (configuredDraw_bound native addedRow _ _ h)

/-! ## The stages -/

/-- **The address reduction with no hosted member is certified**: the draw of the
coefficients, then the batch with its mirror side. -/
theorem configuredAddressStage_cert : (configuredAddressStage native addedRow bitsOf).Cert :=
  Stage.Cert.seq (input := id) (configuredBytecodeDraw_cert native addedRow bitsOf _ _)
    ((configuredBytecodeBatch native addedRow bitsOf).stageWithSide_cert
      (configuredBytecodeBatch_memberFacts native addedRow bitsOf) _) fun y d =>
    and_congr Iff.rfl (bytecodeMirrorPoly_eq_zero_iff admitted y.claims.base.r₃ (bitsOf d)).symm

/-- **The configured `memory.bytecode` with no hosted member is certified**, for every native
configuration and every family of added router terms: from true input claims, the claimed halt
included, every honest run passes the halt check and accepts with the true address claim and
vanishing bytecode mirror residuals at `a_bc`; from false input claims an accepting run ends
with true output claims only through a bad draw of the coefficients or a bad batch challenge. -/
theorem configuredBytecodeStage_cert {In : Type}
    (next : In → ConfiguredBytecodeInput admitted A) :
    (configuredBytecodeStage native addedRow bitsOf next).Cert :=
  Stage.Cert.seq (input := id) (configuredHaltCheckStage_cert native next _)
    (configuredAddressStage_cert native addedRow bitsOf) fun _ _ => Iff.rfl

/-- **The error of the configured `memory.bytecode` with no hosted member** is
`(2b + 2) / |F|`: `0` at the halt check, `1 / |F|` at the coefficients, `1 / |F|` at `β` and
`2 / |F|` at each of the `b` rounds, as for RV64I: the added coefficients cost nothing. -/
theorem configuredBytecodeStage_errBound {In : Type}
    (next : In → ConfiguredBytecodeInput admitted A) :
    (configuredBytecodeStage native addedRow bitsOf next).errBound =
      (2 * admitted.logKBytecode + 2 : ℝ≥0∞) / Fintype.card F128 := by
  have q : (Fintype.card F128 : NNReal) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have degree (j) : (configuredBytecodeBatch native addedRow bitsOf).degree j = 2 := rfl
  have rounds :
      (configuredBytecodeBatch native addedRow bitsOf).rounds = admitted.logKBytecode := rfl
  simp only [configuredBytecodeStage, configuredHaltCheckStage, checkStage,
    configuredAddressStage, Stage.seq, zero_add, configuredBytecodeDraw, drawStage,
    Batch.stageWithSide, BatchSpec.errBound, degree, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, rounds, nsmul_eq_mul, Nat.cast_ofNat, ENNReal.coe_div q]
  push_cast [div_eq_mul_inv]
  ring

/-- The mirror claim, moved to the native rounds at the tail of the extended batch, is the
mirror claim: renaming the variables injectively keeps a polynomial zero or nonzero. -/
private theorem hostExtendSide_mirror_iff {In₁ Out₁ : Type} (G : HostedGroup O In₁ Out₁)
    (x : WithValue (ConfiguredBytecodeInput admitted A) (BytecodeTerm ⊕ A → F128) × In₁)
    (d : O.Data) :
    (∀ i, (hostExtendSide (G := G) (configuredBytecodeMirror native addedRow bitsOf)).poly
        x d i = 0) ↔ BytecodeMirrorRestricted admitted x.1.claims.base.r₃ (bitsOf d) :=
  (forall_congr' fun _ => map_eq_zero_iff _
    (MvPolynomial.rename_injective _ (MemberWindow.last _ _).injective)).trans
    (bytecodeMirrorPoly_eq_zero_iff admitted _ _)

/-- **The address reduction with a hosted group is certified** when the group's members satisfy
their member facts: the draw of the coefficients, then the native batch extended by the group,
with the native block at the native offset and the mirror side. The native batch defers no
terminal, so the group may defer one. -/
theorem configuredHostedAddressStage_cert {In₁ Out₁ : Type} (G : HostedGroup O In₁ Out₁)
    (hG : G.MemberFacts) : (configuredHostedAddressStage native addedRow bitsOf G).Cert :=
  Stage.Cert.seq (configuredBytecodeDraw_cert native addedRow bitsOf _ _)
    (hostExtend_stageWithSide_cert (configuredBytecodeBatch_memberFacts native addedRow bitsOf)
      hG (.inl rfl) _) fun y d =>
    have mirror := hostExtendSide_mirror_iff native addedRow bitsOf G
      ⟨⟨y.claims.1, y.value⟩, y.claims.2⟩ d
    ⟨fun ⟨s, m, g⟩ => ⟨⟨s, g⟩, mirror.2 m⟩,
      fun ⟨⟨s, g⟩, m⟩ => ⟨s, mirror.1 m, g⟩⟩

/-- **The configured `memory.bytecode` with a hosted group is certified** when the group's
members satisfy their member facts: the halt check on the configured rows, then the hosted
address reduction, from the input claims, the mirror claim, the group's input claims and the
claimed halt to the true address claim, the vanishing mirror residuals and the group's output
claims. -/
theorem configuredHostedBytecodeStage_cert {In₁ Out₁ : Type} (G : HostedGroup O In₁ Out₁)
    (hG : G.MemberFacts) : (configuredHostedBytecodeStage native addedRow bitsOf G).Cert :=
  Stage.Cert.seq (input := id) (configuredHaltCheckStage_cert native id _)
    (configuredHostedAddressStage_cert native addedRow bitsOf G hG) fun _ _ => Iff.rfl

/-- **The error of the configured `memory.bytecode` with a hosted group** is `1 / |F|` at the
coefficients plus the error of the extended batch (`hostExtend_errBound`): over
`max b n_h` rounds, each of the larger of the two blocks' padded degrees. -/
theorem configuredHostedBytecodeStage_errBound {In₁ Out₁ : Type}
    (G : HostedGroup O In₁ Out₁) :
    (configuredHostedBytecodeStage native addedRow bitsOf G).errBound =
      (Fintype.card F128 : ℝ≥0∞)⁻¹ +
        (hostExtend (configuredBytecodeBatch native addedRow bitsOf) G).errBound := by
  simp only [configuredHostedBytecodeStage, configuredHaltCheckStage, checkStage,
    configuredHostedAddressStage, Stage.seq, zero_add, configuredBytecodeDraw, drawStage]
  rfl

/-! ## RV64IM with no reserved M rank -/

/-- **RV64IM draws 18 coefficients**: the 17 native ones and the `Advice` coefficient
(`Configuration::bytecode_coefficients`, `crates/binary-jolt-arith/src/configuration.rs:194-196`,
with `consumer_tags` at lines 191-193). -/
theorem card_rv64imTerms : Fintype.card (BytecodeTerm ⊕ Unit) = 18 := by
  rw [Fintype.card_sum, Fintype.card_unit]
  rfl

/-- **The `ADVICE` lane of the fetched rows vanishes at `r₃`**: the true value of the `Advice`
term, `∑_k [row k is ADVICE] R_router[k]`, is zero. With no reserved M rank Rust's input claim
has no `Advice` summand (`BytecodeConsumer::producer`,
`crates/binary-jolt-verifier/src/claims/bytecode_read.rs:92-97`), while the batch polynomial still
carries the `ADVICE` row value in the router fold, so the stage tests this claim: every family
lane claim is the constant zero (`FamilyOccupancy::EMPTY`, lines 47-53). -/
def AdviceVanishes (x : BytecodeInput admitted) (bits : BitTable admitted) : Prop :=
  ∑ k, adviceRowTable native k * bytecodeReadTable x bits .router k = 0

/-- **The input claims of RV64IM with no reserved M rank**: the native terms on the configured rows,
the vanishing `ADVICE` lane, the mirror claim and the claimed halt. -/
theorem configuredBytecodeEmpty_pre_iff (x : BytecodeInput admitted) (d : O.Data) :
    (configuredBytecodeEmpty native bitsOf).Pre x d ↔
      (((∀ t, nativeClaimedValue native.pub x t =
          configuredTrueValue native (rv64imAdvice native) ⟨x, fun _ => 0⟩ (bitsOf d)
            (.inl t)) ∧
        AdviceVanishes native x (bitsOf d)) ∧
      BytecodeMirrorRestricted admitted x.r₃ (bitsOf d)) ∧ ConfiguredFinalRowHalts native := by
  refine and_congr (and_congr ⟨fun h => ⟨fun t => h (.inl t), (h (.inr ())).symm⟩,
    fun ⟨h, a⟩ => ?_⟩ Iff.rfl) Iff.rfl
  rintro (t | ⟨⟩)
  · exact h t
  · exact a.symm

/-- **`memory.bytecode` for RV64IM with no reserved M rank is certified**: the configured stage
with the `Advice` term and a zero `Advice` claim, from the input claims of
`configuredBytecodeEmpty_pre_iff` to the true address claim and the vanishing mirror residuals.
At RV64IM the claimed halt is `Constraints.Run.FinalRowHalts` of RV64IM
(`configuredFinalRowHalts_rv64im`). -/
theorem configuredBytecodeEmpty_cert : (configuredBytecodeEmpty native bitsOf).Cert :=
  configuredBytecodeStage_cert native (rv64imAdvice native) bitsOf _

/-- **The error of `memory.bytecode` for RV64IM with no reserved M rank** is `(2b + 2) / |F|`,
the RV64I error: the 18th coefficient is part of the one linear draw. -/
theorem configuredBytecodeEmpty_errBound : (configuredBytecodeEmpty native bitsOf).errBound =
    (2 * admitted.logKBytecode + 2 : ℝ≥0∞) / Fintype.card F128 :=
  configuredBytecodeStage_errBound native (rv64imAdvice native) bitsOf _

end BinaryJoltQed.Piop.Stages
