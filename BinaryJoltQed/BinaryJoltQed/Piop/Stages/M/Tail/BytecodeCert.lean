import BinaryJoltQed.Piop.Stages.Configured.BytecodeCert
import BinaryJoltQed.Piop.Stages.M.Tail.BytecodeDefs

/-!
# The configured `memory.bytecode` is certified

This file proves that the configured `memory.bytecode` of `BytecodeDefs.lean` is perfectly
complete and round-by-round sound, for every native configuration and every family of added
router terms, with no hosted member (`configuredBytecodeStage_cert`) and with a hosted group
(`configuredHostedBytecodeStage_cert`), and instantiates it at RV64IM with no reserved M rank
(`configuredBytecodeEmpty_cert`).

Each statement is the configuration-generic one of `Configured/BytecodeCert.lean` at the view of
the native configuration. The halt check on the configured rows holds exactly when
`Constraints.Run.FinalRowHalts` of the configuration does (`nativeHaltCheck_iff`). The draw is
affine in the coefficients, so a false input claim survives it with probability at most
`1 / |F|`, however many coefficients it draws.

With no reserved M rank the `Advice` claim is zero, so the input claims of `configuredBytecodeEmpty`
include that the `ADVICE` lane of the fetched rows vanishes at `r₃` (`AdviceVanishes`,
`configuredBytecodeEmpty_pre_iff`).

## Main definitions

* `AdviceVanishes`: the `ADVICE` lane of the fetched rows vanishes at `r₃`, an input claim of
  `memory.bytecode` with no reserved M rank.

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

/-- **The halt check holds exactly when the final row is the claimed halt** under the
configuration. -/
theorem nativeHaltCheck_iff : nativeHaltCheck native = true ↔ ConfiguredFinalRowHalts native :=
  native.view.haltCheck_iff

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
  native.view.haltCheckStage_cert next P

/-! ## The batch -/

variable {A : Type} [Fintype A] (addedRow : A → Fin (2 ^ admitted.logKBytecode) → F128)

/-- **The polynomial of the batch sums over the rows to the combined true values**
`∑_s γ_s configuredTrueValue s`. -/
theorem cubeSum_configuredBytecodeSummand (x : ConfiguredBytecodeInput admitted A)
    (γ : BytecodeTerm ⊕ A → F128) (bits : BitTable admitted) :
    Hosted.cubeSum (configuredBytecodeSummand native addedRow x γ bits) =
      ∑ s, γ s * configuredTrueValue native addedRow x bits s :=
  native.view.cubeSum_summand addedRow x.base.points γ bits

variable {O : OracleBundle} (bitsOf : O.Data → BitTable admitted)

/-- **The member of `configuredBytecodeBatch` satisfies `MemberFacts`.** Its polynomial has
degree at most two in each variable, its sum over the rows is the claim after the draw, and at
the batch point it is its term at the true address claim. -/
theorem configuredBytecodeBatch_memberFacts :
    (configuredBytecodeBatch native addedRow bitsOf).MemberFacts :=
  native.view.batch_memberFacts addedRow ConfiguredBytecodeInput.toView bitsOf id
    ConfiguredBytecodeOutput.ofView ConfiguredBytecodeOutput.toView fun _ => rfl

/-- **The draw of the coefficients is certified** with error `1 / |F|`: true input claims give
the claim after the draw at every draw (`cubeSum_configuredBytecodeSummand`), and from false
input claims the draw makes it true with probability at most `1 / |F|`. The claims `Q` do not
depend on the draw. -/
theorem configuredBytecodeDraw_cert {I : Type} (proj : I → ConfiguredBytecodeInput admitted A)
    (Q : I → O.Data → Prop) : (configuredBytecodeDraw native addedRow bitsOf proj Q).Cert :=
  native.view.draw_cert addedRow ConfiguredBytecodeInput.toView bitsOf proj Q

/-! ## The stages -/

/-- **The address reduction with no hosted member is certified**: the draw of the
coefficients, then the batch with its mirror side. -/
theorem configuredAddressStage_cert : (configuredAddressStage native addedRow bitsOf).Cert :=
  native.view.addressStage_cert addedRow ConfiguredBytecodeInput.toView bitsOf
    ConfiguredBytecodeOutput.ofView ConfiguredBytecodeOutput.toView fun _ => rfl

/-- **The configured `memory.bytecode` with no hosted member is certified**, for every native
configuration and every family of added router terms: from true input claims, the claimed halt
included, every honest run passes the halt check and accepts with the true address claim and
vanishing bytecode mirror residuals at `a_bc`; from false input claims an accepting run ends
with true output claims only through a bad draw of the coefficients or a bad batch challenge. -/
theorem configuredBytecodeStage_cert {In : Type}
    (next : In → ConfiguredBytecodeInput admitted A) :
    (configuredBytecodeStage native addedRow bitsOf next).Cert :=
  native.view.stage_cert addedRow ConfiguredBytecodeInput.toView bitsOf
    ConfiguredBytecodeOutput.ofView ConfiguredBytecodeOutput.toView (fun _ => rfl) next

/-- **The error of the configured `memory.bytecode` with no hosted member** is
`(2b + 2) / |F|`: `0` at the halt check, `1 / |F|` at the coefficients, `1 / |F|` at `β` and
`2 / |F|` at each of the `b` rounds, as for RV64I: the added coefficients cost nothing. -/
theorem configuredBytecodeStage_errBound {In : Type}
    (next : In → ConfiguredBytecodeInput admitted A) :
    (configuredBytecodeStage native addedRow bitsOf next).errBound =
      (2 * admitted.logKBytecode + 2 : ℝ≥0∞) / Fintype.card F128 :=
  native.view.stage_errBound addedRow ConfiguredBytecodeInput.toView bitsOf
    ConfiguredBytecodeOutput.ofView ConfiguredBytecodeOutput.toView (fun _ => rfl) next

/-- **The address reduction with a hosted group is certified** when the group's members satisfy
their member facts: the draw of the coefficients, then the native batch extended by the group,
with the native block at the native offset and the mirror side. -/
theorem configuredHostedAddressStage_cert {In₁ Out₁ : Type} (G : HostedGroup O In₁ Out₁)
    (hG : G.MemberFacts) : (configuredHostedAddressStage native addedRow bitsOf G).Cert :=
  native.view.hostedAddressStage_cert addedRow ConfiguredBytecodeInput.toView bitsOf
    ConfiguredBytecodeOutput.ofView ConfiguredBytecodeOutput.toView (fun _ => rfl) G hG

/-- **The configured `memory.bytecode` with a hosted group is certified** when the group's
members satisfy their member facts: the halt check on the configured rows, then the hosted
address reduction, from the input claims, the mirror claim, the group's input claims and the
claimed halt to the true address claim, the vanishing mirror residuals and the group's output
claims. -/
theorem configuredHostedBytecodeStage_cert {In₁ Out₁ : Type} (G : HostedGroup O In₁ Out₁)
    (hG : G.MemberFacts) : (configuredHostedBytecodeStage native addedRow bitsOf G).Cert :=
  native.view.hostedStage_cert addedRow ConfiguredBytecodeInput.toView bitsOf
    ConfiguredBytecodeOutput.ofView ConfiguredBytecodeOutput.toView (fun _ => rfl) G hG

/-- **The error of the configured `memory.bytecode` with a hosted group** is `1 / |F|` at the
coefficients plus the error of the extended batch (`hostExtend_errBound`): over
`max b n_h` rounds, each of the larger of the two blocks' padded degrees. -/
theorem configuredHostedBytecodeStage_errBound {In₁ Out₁ : Type}
    (G : HostedGroup O In₁ Out₁) :
    (configuredHostedBytecodeStage native addedRow bitsOf G).errBound =
      (Fintype.card F128 : ℝ≥0∞)⁻¹ +
        (hostExtend (configuredBytecodeBatch native addedRow bitsOf) G).errBound :=
  native.view.hostedStage_errBound addedRow ConfiguredBytecodeInput.toView bitsOf
    ConfiguredBytecodeOutput.ofView ConfiguredBytecodeOutput.toView (fun _ => rfl) G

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
