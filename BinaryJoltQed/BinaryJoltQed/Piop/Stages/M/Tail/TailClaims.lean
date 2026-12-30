import BinaryJoltQed.Piop.Stages.Keeps
import BinaryJoltQed.Piop.Stages.TailClaims
import BinaryJoltQed.Piop.Stages.M.Tail.Tail

/-!
# The claims that the stages of the RV64IM tail pass to each other

As for RV64I (`Stages/TailClaims.lean`), each stage of the tail leaves claims that a later stage
reads. Under RV64IM `memory.bytecode` reads the configured rows and outputs the record
reduction's reads, so three facts change.

* `memory.read` and `memory.value` run on the configured rows, the rows `memory.bytecode` reads,
  so a configured read or value term is the opening that one of them leaves
  (`configuredTrueValue_rs1Ra` and the four lemmas beside it). Rust has one set of rows, decoded
  with the configured codec (`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs:47-60`).
* The address claim of `reduce.cycles` is the true address claim of the configured stage, with
  the `Advice` term in the router fold (`bytecodeAddressSum_mCycleInputOf`).
* The input claims of `reduce.cycles` are the claims that the earlier stages leave, the tensor
  claims included (`mCycleInputClaims_iff`).

## Main definitions

* `UntouchedReadClaimsAt`: the claims of `memory.read` that `memory.value` does not read, on
  given rows.
* `MCycleClaimsOfMemory`: the input claims of `reduce.cycles`, sorted by the stage that leaves
  each.

## Main statements

* `memoryReadStage_post_iff_rows`, `memoryReadStage_keeps_rows`, `memoryValueStage_keeps_rows`:
  the joins of the two memory stages on given rows.
* `configuredTrueValue_rs1Ra`, `configuredTrueValue_rs2Ra`, `configuredTrueValue_rdWaRead`,
  `configuredTrueValue_rdWaWrite`, `configuredTrueValue_store`: a configured read or value term
  is the opening of a memory stage on the configured rows.
* `bytecodeAddressSum_mCycleInputOf`: the address sum of `reduce.cycles` is the configured true
  address claim.
* `mRouterCycleClaims_transport`: the router claims do not depend on the memory stages.
* `mCycleInputClaims_iff`: the input claims of `reduce.cycles` are the claims that the earlier
  stages leave.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (mleAt slice)
open BinaryJoltQed.Protocol.Tables (BytecodeGroup)
open BinaryJoltQed.Piop.Memory.Bytecode (NativeConfiguration)
open BinaryJoltQed.Piop.Integer.Bridge
open BinaryJoltQed.Verifier (Admitted)
open BinaryJoltQed.Verifier.Transcript (F128)

variable {admitted : Admitted}

/-! ## The memory stages on the configured rows -/

/-- **The claims of `memory.read` that `memory.value` does not read**, on the public rows `rows`:
`rs1Ra`, `rs2Ra`, `rdWa` are the openings at `(a_reg, r₄)` and `ramRa` at `(a_ram, r₄)`
(`trueValues` on `rows`), and the mirror residuals vanish at `r₃` and the slices of `a_ram`. It is
`UntouchedReadClaims` with the register selectors read on `rows`. -/
def UntouchedReadClaimsAt (rows : Tables.PublicRows admitted.logKRam admitted.logKBytecode)
    (y : ReadStageOutput admitted) (bits : BitTable admitted) : Prop :=
  let v := trueValues bits y.openings.p y.openings.γp y.openings.aRam y.openings.r₄ rows
  (y.openings.values.rs1Ra = v.rs1Ra ∧ y.openings.values.rs2Ra = v.rs2Ra ∧
    y.openings.values.rdWa = v.rdWa ∧ y.openings.values.ramRa = v.ramRa) ∧
    RamMirrorPending admitted y.r₃ y.openings.aRam bits

section Stages

variable (rows : Tables.PublicRows admitted.logKRam admitted.logKBytecode)
  {O : OracleBundle} (bitsOf : O.Data → BitTable admitted)

/-- **The input claims of `memory.value` on `rows` are the value claims of `memory.read`**, as
`mem_inputLanguage_valueInputOfRead` for the admitted rows. -/
theorem mem_valueInputLanguage_rows (y : ReadOutput admitted) (bits : BitTable admitted) :
    (valueInputOfRead y, bits) ∈ valueInputLanguage admitted rows ↔
      let v := trueValues bits y.p y.γp y.aRam y.r₄ rows
      y.values.registersVal = v.registersVal ∧ y.values.ramVal = v.ramVal ∧
        y.values.ramFinal = v.ramFinal := by
  refine (valueInputLanguage_iff _ bits rows).trans ?_
  simp only [valueInputOfRead, trueValues, threePartValue, twoPartValue, mleAt, Finset.mul_sum,
    mul_assoc]

/-- **The output claims of `memory.read` on `rows` are the input claims of `memory.value` on
`rows` and the claims it does not read**, as `memoryReadStage_post_iff` for the admitted rows. -/
theorem memoryReadStage_post_iff_rows (y : ReadStageOutput admitted) (d : O.Data) :
    (memoryReadStage admitted bitsOf rows).Post y d ↔
      (memoryValueStage admitted bitsOf rows).Pre (valueInputOfRead y.openings) d ∧
        UntouchedReadClaimsAt rows y (bitsOf d) := by
  change (_ = _ ∧ _) ↔
    (valueInputOfRead y.openings, bitsOf d) ∈ valueInputLanguage admitted rows ∧ _
  rw [ReadValues.ext_iff, mem_valueInputLanguage_rows]
  exact ⟨fun ⟨⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, m⟩ => ⟨⟨h₄, h₆, h₇⟩, ⟨h₁, h₂, h₃, h₅⟩, m⟩,
    fun ⟨⟨h₄, h₆, h₇⟩, ⟨h₁, h₂, h₃, h₅⟩, m⟩ => ⟨⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, m⟩⟩

/-- **`memory.read` on `rows` passes on `p` and `r₃`**, as `memoryReadStage_keeps`. -/
theorem memoryReadStage_keeps_rows :
    (memoryReadStage admitted bitsOf rows).Keeps (fun x => (x.p, x.r₃))
      fun y => (y.openings.p, y.r₃) :=
  Stage.Keeps.seq (drawStage_keeps _) ((readBatch admitted bitsOf rows).stageWithSide_keeps
    (readMirror admitted bitsOf rows) (f := fun w => (w.claims.p, w.claims.r₃))
    (g := fun y => (y.openings.p, y.r₃)) fun _ _ _ _ _ => rfl) fun _ => rfl

/-- **`memory.value` on `rows` passes on `a_ram` and `p`**, as `memoryValueStage_keeps`. -/
theorem memoryValueStage_keeps_rows :
    (memoryValueStage admitted bitsOf rows).Keeps (fun x => (x.aRam, x.p))
      fun z => (z.aRam, z.p) :=
  Stage.Keeps.seq (drawStage_keeps _) (Batch.stage_keeps (valueBatch admitted bitsOf rows)
    (f := fun w => (w.claims.aRam, w.claims.p)) (g := fun z => (z.aRam, z.p))
    fun _ _ _ _ _ => rfl) fun _ => rfl

end Stages

/-! ## The read and value terms on the configured rows -/

section Terms

variable {native : NativeConfiguration admitted} (x : ConfiguredBytecodeInput admitted Unit)
  (bits : BitTable admitted)

/-- **The configured `Rs1Ra` term is the opening of `memory.read` on the configured rows**: at
the register point of `a_ram` and `r₄`, `∑_k ρ_{rs1}(k) R_read[k]` is `Rs1Ra(a_reg, r₄)` read on
`native.pub` (`trueValues`). Rust reads the register selectors of `memory.read` from the one set
of configured rows (`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs:47-60`). -/
theorem configuredTrueValue_rs1Ra (p : Fin 6 → F128) (γp : F128) :
    configuredTrueValue native (rv64imAdvice native) x bits (.inl .rs1Ra) =
      (trueValues bits p γp x.base.aRam x.base.r₄ native.pub).rs1Ra :=
  sum_mle_mul_weighted (registerPoint x.base.aRam) x.base.r₄
    (fun k u => Tables.ofBool (native.pub.rs1Ra k u))
    (fun k j => Tables.bcRa admitted.widths (fieldTable bits) k j)

/-- **The configured `Rs2Ra` term is the opening of `memory.read`**, as
`configuredTrueValue_rs1Ra`. -/
theorem configuredTrueValue_rs2Ra (p : Fin 6 → F128) (γp : F128) :
    configuredTrueValue native (rv64imAdvice native) x bits (.inl .rs2Ra) =
      (trueValues bits p γp x.base.aRam x.base.r₄ native.pub).rs2Ra :=
  sum_mle_mul_weighted (registerPoint x.base.aRam) x.base.r₄
    (fun k u => Tables.ofBool (native.pub.rs2Ra k u))
    (fun k j => Tables.bcRa admitted.widths (fieldTable bits) k j)

/-- **The configured `RdWa` term at `r₄` is the opening of `memory.read`**, as
`configuredTrueValue_rs1Ra`. -/
theorem configuredTrueValue_rdWaRead (p : Fin 6 → F128) (γp : F128) :
    configuredTrueValue native (rv64imAdvice native) x bits (.inl .rdWaRead) =
      (trueValues bits p γp x.base.aRam x.base.r₄ native.pub).rdWa :=
  sum_mle_mul_weighted (registerPoint x.base.aRam) x.base.r₄
    (fun k u => Tables.ofBool (native.pub.rdWa k u))
    (fun k j => Tables.bcRa admitted.widths (fieldTable bits) k j)

/-- **The configured `RdWa` term at `r₅` is the opening of `memory.value` on the configured
rows** (`valueOpenings`). -/
theorem configuredTrueValue_rdWaWrite (p : Fin 6 → F128) :
    configuredTrueValue native (rv64imAdvice native) x bits (.inl .rdWaWrite) =
      (valueOpenings bits x.base.aRam p x.base.r₅ native.pub).rdWa :=
  (sum_mle_mul_weighted (registerPoint x.base.aRam) x.base.r₅
    (fun k u => Tables.ofBool (native.pub.rdWa k u))
    (fun k j => Tables.bcRa admitted.widths (fieldTable bits) k j)).trans
    (mleAt_mleAt_eq_twoPartValue _ _ _).symm

/-- **The configured `Store` term is the opening of `memory.value` on the configured rows**
(`valueOpenings`). -/
theorem configuredTrueValue_store (p : Fin 6 → F128) :
    configuredTrueValue native (rv64imAdvice native) x bits (.inl .store) =
      (valueOpenings bits x.base.aRam p x.base.r₅ native.pub).store :=
  sum_mul_weighted x.base.r₅ (fun k => Tables.ofBool (native.pub.store k))
    (fun k j => Tables.bcRa admitted.widths (fieldTable bits) k j)

end Terms

/-! ## The claims of `reduce.cycles` -/

variable {O : OracleBundle} {bview : BridgeView O} {certificate : PointerCertificateView bview}
  {view : TableView bview.admitted O} {shape : CycleBatchShape bview.admitted}
  {logBits : ℕ} {levels : Integer.ExponentSchedule logBits} {otherCount : ℕ}
  (family : (Fin otherCount → TensorClaim view) → MRecordOutput bview certificate →
    Fin (familySize shape) → TensorClaim view)

/-- A sum over the five groups. -/
private theorem group_sum {M : Type} [AddCommMonoid M] (g : BytecodeGroup → M) :
    ∑ e, g e = g .router + g .read + g .value + g .entry + g .next := by
  show ∑ e ∈ {.router, .read, .value, .entry, .next}, g e = _
  simp [add_assoc]

/-- **The address sum of `reduce.cycles` is the configured true address claim**, when the
output of `memory.bytecode` keeps its input and `Bits₀` is the bit table `bits` read as field
elements: `∑_q eq(a_bc, q) ∑_j w(j) BcRa(q, j)` with `w(j) = ∑_e h_e E_e(j)` is
`∑_e h_e R̃_e(a_bc)`, since `R_e[q] = ∑_j E_e(j) BcRa(q, j)`. The folds `h_e` are those of the
configured stage, the `Advice` term in the router fold. -/
theorem bytecodeAddressSum_mCycleInputOf
    {x : MTailInput bview certificate view shape levels otherCount}
    {y : ReadStageOutput bview.admitted} {z : ValueOutput bview.admitted}
    {b : ConfiguredBytecodeOutput bview.admitted Unit × MRecordOutput bview certificate}
    {d : O.Data} {bits : BitTable bview.admitted} (hbits : tableBits view d = fieldTable bits)
    (keep : b.1.input = (mBytecodeInputOf x y z).1) :
    bytecodeAddressSum view shape (mCycleInputOf family x y z b) d =
      configuredTrueAddressClaim bview.bytecode (rv64imAdvice bview.bytecode) b.1.input b.1.γ
        b.1.aBc bits := by
  obtain ⟨⟨input, γ, aBc, zBc⟩, r⟩ := b
  dsimp only at keep
  subst keep
  have weight (j) : bytecodeWeight
      (mCycleInputOf family x y z (⟨(mBytecodeInputOf x y z).1, γ, aBc, zBc⟩, r)) j =
      ∑ e, configuredFold bview.bytecode (rv64imAdvice bview.bytecode) (mBytecodeInputOf x y z).1
        γ aBc e * Tables.bytecodeCycleWeight x.r₃ y.openings.r₄ z.r₅ e j := by
    rw [group_sum]
    simp only [bytecodeWeight, mCycleInputOf, mCycleRecordOf, pointOf_ofFn,
      Tables.bytecodeCycleWeight]
    rfl
  rw [bytecodeAddressSum, hbits, show pointOf (mCycleInputOf family x y z
    (⟨(mBytecodeInputOf x y z).1, γ, aBc, zBc⟩, r)).base.aBc = aBc from pointOf_ofFn _]
  simp only [weight, configuredTrueAddressClaim, BytecodeView.trueAddressClaim, configuredFold,
    BytecodeView.readTable, Tables.bytecodeWeighted, mleAt, Finset.sum_mul, Finset.mul_sum,
    mul_assoc]
  symm
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans ?_)
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- **The router claims of `reduce.cycles` do not depend on the memory stages**: they read the
slot point, `r₃`, the router claims and the added column claims of the tail input, and the
untested mirror identities, which read only `x_s` and `r₃` (`untestedMirror_transport`). So they
hold at the cycle input built from any outputs once they hold at the one built from some
outputs. -/
theorem mRouterCycleClaims_transport
    {x : MTailInput bview certificate view shape levels otherCount} {d : O.Data}
    {y y' : ReadStageOutput bview.admitted} {z z' : ValueOutput bview.admitted}
    {b b' : ConfiguredBytecodeOutput bview.admitted Unit × MRecordOutput bview certificate}
    (h : MRouterCycleClaims view shape (mCycleInputOf family x y z b) d) :
    MRouterCycleClaims view shape (mCycleInputOf family x y' z' b') d := by
  have px (y z b) : (mCycleInputOf family x y z b).base.x = Vector.ofFn x.x := rfl
  have pr (y z b) : (mCycleInputOf family x y z b).base.r₃ = Vector.ofFn x.r₃ := rfl
  have cv (y z b) : (mCycleInputOf family x y z b).base.claims.variantBits = x.variantBits := rfl
  have c₀ (y z b) : (mCycleInputOf family x y z b).base.claims.posRa0 = x.posRa0 := rfl
  have c₁ (y z b) : (mCycleInputOf family x y z b).base.claims.posRa1 = x.posRa1 := rfl
  have cs (y z b) : (mCycleInputOf family x y z b).base.claims.shouldBranch = x.shouldBranch :=
    rfl
  have ca (y z b) : (mCycleInputOf family x y z b).added = x.added := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, fun k h₁ h₂ => untestedMirror_transport _ _ d k
    ((px y z b).trans (px y' z' b').symm) ((pr y z b).trans (pr y' z' b').symm) h₁ h₂
    (h.mirror k h₁ h₂)⟩
  · simpa only [px, pr, cv] using h.variantBits
  · simpa only [px, pr, c₀] using h.pos₀
  · simpa only [px, pr, c₁] using h.pos₁
  · simpa only [pr, cs] using h.shouldBranch
  · simpa only [pr, ca] using h.added

variable (view shape) in
/-- **The input claims of `reduce.cycles`, sorted by the stage that leaves each**, at the cycle
input built from the tail input `x` and the outputs `y`, `z`, `b` of the memory stages, about the
bit table `bits`: the router claims (`MRouterCycleClaims`), the tensor claims, the address claim
and bytecode mirror claim of `memory.bytecode` (`ConfiguredBytecodePost`,
`BytecodeMirrorPending`), `RamRa` at `(a_ram, r₄)` and the RAM mirror claim of `memory.read`,
and `RamRa`, `Inc` at `r₅` of `memory.value`, as `CycleClaimsOfMemory` for RV64I. -/
structure MCycleClaimsOfMemory (x : MTailInput bview certificate view shape levels otherCount)
    (y : ReadStageOutput bview.admitted) (z : ValueOutput bview.admitted)
    (b : ConfiguredBytecodeOutput bview.admitted Unit × MRecordOutput bview certificate)
    (d : O.Data) (bits : BitTable bview.admitted) : Prop where
  /-- The router claims, the added column claims and the untested mirror identities. -/
  router : MRouterCycleClaims view shape (mCycleInputOf family x y z b) d
  /-- The tensor claims, the pointer claims among them. -/
  family : ∀ i, TensorClaimHolds view ((mCycleInputOf family x y z b).family i) d
  /-- The address claim of `memory.bytecode`. -/
  address : ConfiguredBytecodePost bview.bytecode (rv64imAdvice bview.bytecode) b.1 bits
  /-- The bytecode mirror claim at `r₃` and `a_bc`. -/
  bytecodeMirror : BytecodeMirrorPending bview.admitted x.r₃ b.1.aBc bits
  /-- `RamRa(a_ram, r₄)`, from `memory.read`. -/
  ramRaRead : y.openings.values.ramRa = twoPartValue y.openings.aRam y.openings.r₄
    (Tables.ramRa bview.admitted.widths (fieldTable bits))
  /-- The RAM mirror claim at `r₃` and `a_ram`, from `memory.read`. -/
  ramMirror : RamMirrorPending bview.admitted x.r₃ y.openings.aRam bits
  /-- `RamRa(a_ram, r₅)`, from `memory.value`. -/
  ramRaVal : z.values.ramRa = (valueOpenings bits y.openings.aRam (slice x.x 0 6) z.r₅
      bview.bytecode.pub).ramRa
  /-- `Inc(p, r₅)`, from `memory.value`. -/
  inc : z.values.inc = (valueOpenings bits y.openings.aRam (slice x.x 0 6) z.r₅
      bview.bytecode.pub).inc

/-- **The input claims of `reduce.cycles` are the claims that the earlier stages leave**, in both
directions, at the cycle input built from the outputs `y`, `z`, `b`, when `b` keeps its input
and the two readings of the committed data agree, as `cycleInputClaims_iff` for RV64I. The
address claim is the configured one (`bytecodeAddressSum_mCycleInputOf`). -/
theorem mCycleInputClaims_iff {x : MTailInput bview certificate view shape levels otherCount}
    {y : ReadStageOutput bview.admitted} {z : ValueOutput bview.admitted}
    {b : ConfiguredBytecodeOutput bview.admitted Unit × MRecordOutput bview certificate}
    {d : O.Data} {bits : BitTable bview.admitted} (agrees : tableBits view d = fieldTable bits)
    (keep : b.1.input = (mBytecodeInputOf x y z).1) :
    CycleInputClaims view shape (mCycleInputOf family x y z b) d ↔
      MCycleClaimsOfMemory view shape family x y z b d bits := by
  have pr₃ : pointOf (mCycleInputOf family x y z b).base.r₃ = x.r₃ := pointOf_ofFn _
  have pa : pointOf (mCycleInputOf family x y z b).base.aRam = y.openings.aRam := pointOf_ofFn _
  have pr₄ : pointOf (mCycleInputOf family x y z b).base.r₄ = y.openings.r₄ := pointOf_ofFn _
  have pr₅ : pointOf (mCycleInputOf family x y z b).base.r₅ = z.r₅ := pointOf_ofFn _
  have px : pointOf (mCycleInputOf family x y z b).base.x = x.x := pointOf_ofFn _
  have pb : pointOf (mCycleInputOf family x y z b).base.aBc = b.1.aBc := pointOf_ofFn _
  have ramRead : tableAt (pointOf (mCycleInputOf family x y z b).base.aRam)
      (pointOf (mCycleInputOf family x y z b).base.r₄)
        (Tables.ramRa bview.admitted.widths (tableBits view d)) =
      twoPartValue y.openings.aRam y.openings.r₄
        (Tables.ramRa bview.admitted.widths (fieldTable bits)) := by
    rw [pa, pr₄, agrees]
    rfl
  have ramVal : tableAt (pointOf (mCycleInputOf family x y z b).base.aRam)
      (pointOf (mCycleInputOf family x y z b).base.r₅)
        (Tables.ramRa bview.admitted.widths (tableBits view d)) =
      (valueOpenings bits y.openings.aRam (slice x.x 0 6) z.r₅
        bview.bytecode.pub).ramRa := by
    rw [pa, pr₅, agrees]
    exact (mleAt_mleAt_eq_twoPartValue _ _ _).symm
  have inc : tableAt (slice (pointOf (mCycleInputOf family x y z b).base.x) 0 6)
      (pointOf (mCycleInputOf family x y z b).base.r₅) (Tables.incTable (tableBits view d)) =
      (valueOpenings bits y.openings.aRam (slice x.x 0 6) z.r₅
        bview.bytecode.pub).inc := by
    rw [px, pr₅, agrees]
    exact (mleAt_mleAt_eq_twoPartValue _ _ _).symm
  have address : (mCycleInputOf family x y z b).base.claims.addressClaim =
      bytecodeAddressSum view shape (mCycleInputOf family x y z b) d ↔
        ConfiguredBytecodePost bview.bytecode (rv64imAdvice bview.bytecode) b.1 bits := by
    rw [bytecodeAddressSum_mCycleInputOf family agrees keep]
    exact Iff.rfl
  have ram := ramMirror_iff_pending view shape (mCycleInputOf family x y z b) d bits agrees
  rw [pr₃, pa] at ram
  have bc := bytecodeMirror_iff_pending view shape (mCycleInputOf family x y z b) d bits agrees
  rw [pr₃, pb] at bc
  constructor
  · intro h
    exact ⟨⟨h.variantBits, h.pos₀, h.pos₁, h.shouldBranch, h.added, fun k _ _ => h.mirror k⟩,
      h.family, address.mp h.address, bc.mp fun k _ => h.mirror k, h.ramRaRead.trans ramRead,
      ram.mp fun k _ => h.mirror k, h.ramRaVal.trans ramVal, h.inc.trans inc⟩
  · intro h
    refine ⟨address.mpr h.address, h.ramRaRead.trans ramRead.symm, h.ramRaVal.trans ramVal.symm,
      h.router.variantBits, h.router.pos₀, h.router.pos₁, h.router.shouldBranch,
      h.inc.trans inc.symm, h.router.added, h.family, fun k => ?_⟩
    by_cases hr : mirrorIndex shape.mirror k ∈ ramMirrorChunks bview.admitted
    · exact ram.mpr h.ramMirror k hr
    by_cases hb : mirrorIndex shape.mirror k ∈ bytecodeMirrorChunks bview.admitted
    · exact bc.mpr h.bytecodeMirror k hb
    exact h.router.mirror k hr hb

end BinaryJoltQed.Piop.Stages
