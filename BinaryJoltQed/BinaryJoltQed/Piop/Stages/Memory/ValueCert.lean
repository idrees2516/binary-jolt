import BinaryJoltQed.Piop.Stages.BatchCert
import BinaryJoltQed.Piop.Stages.Memory.Value

/-!
# `memory.value` is certified

This file proves that the stage `memoryValueStageAt` is perfectly complete and round-by-round
sound at every initial memory `ι` given beside the claims, from the identities of the claims of
`memory.read` at `ι` (`valueInputLanguageAt`) to the openings at `r₅` (`valueOutputLanguage`).
The public stage `memoryValueStage` is the case `ι = M̃₀(a_ram, p)`, with the identities
`valueInputLanguage`. The error is `1 / |F|` at the draw of `(γ_v, γ_f)`, `1 / |F|` at the
batching coefficients and `4 / |F|` at each of the `t` rounds: in total `(4t + 2) / |F|`
(`memoryValueStageAt_errBound`).

The draw charges `1 / |F|` because a failed RAM identity leaves a nonzero pair of RAM errors that
`(γ_v, γ_f)` must cancel. The batch needs only the member facts: each member's polynomial has
degree at most four, and at `r₅` it is its term at the openings, because the cycle tables
`lt(·, r₄)` and `eq(r₄, ·)` read as `lt(r₅, r₄)` and `eq(r₄, r₅)` at `r₅` (`mleAt_lt`,
`mleAt_eq`).

The file also proves that the identities say that the value claims of `memory.read`
are the openings of the register value, protected RAM value and final RAM tables
(`valueInputLanguage_iff`), which the block `Memory/Block.lean` uses to join the two stages.

## Main statements

* `valueBatch_memberFacts`, `valueBatchAt_memberFacts`: the members of the batch satisfy
  `Batch.MemberFacts`.
* `valueDraw_cert`, `valueDrawAt_cert`: the draw of `(γ_v, γ_f)` is certified with error
  `1 / |F|`.
* `memoryValueStage_cert`, `memoryValueStageAt_cert`: `memory.value` is certified, at the public
  initial memory and at an initial memory given beside the claims.
* `mem_valueInputLanguage_iff`: the identities are the openings of the value tables;
  `valueInputLanguage_iff` is its form over an admitted RV64I proof.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open MvPolynomial (eval)
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (mleAt)
open Verifier.Transcript (F128)
open scoped ENNReal

variable {mem : MemoryView}

/-! ## The members -/

section Members

variable (x : ValueInput mem) (γ : Fin 2 → F128) (bits : mem.BitTable)
  (rows : Tables.PublicRows mem.logKRam mem.logKBytecode := mem.pub)

/-- The register polynomial sums to the right side of the register identity. -/
theorem cubeSum_valuePolynomial_registers :
    Hosted.cubeSum (valuePolynomial ⟨x, γ⟩ bits .registers rows) =
      ∑ j, lt (Protocol.bits j) x.r₄ * mem.writeAddressTable bits x.aRam j rows *
        (1 + mem.storeTable bits j rows) * mem.incrementTable bits x.p j := by
  simp only [valuePolynomial, cubeSum_onePartProd, MemoryView.registerFactors, List.map_cons,
      List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, mul_assoc]

/-- The RAM polynomial sums to `γ_v S_v + γ_f S_f`, where `S_v` and `S_f` are the right sides of
the RAM value identity and the final RAM identity. -/
theorem cubeSum_valuePolynomial_ram :
    Hosted.cubeSum (valuePolynomial ⟨x, γ⟩ bits .ram rows) =
      γ 0 * ∑ j, (lt (Protocol.bits j) x.r₄ * mem.ramAddressTable bits x.aRam j *
          mem.storeTable bits j rows * mem.incrementTable bits x.p j +
        mem.protectionWeightAt x.γp x.aRam * eq x.r₄ (Protocol.bits j) *
          mem.storeTable bits j rows * mem.incrementTable bits x.p j) +
      γ 1 * ∑ j, mem.ramAddressTable bits x.aRam j * mem.storeTable bits j rows *
        mem.incrementTable bits x.p j := by
  simp only [valuePolynomial, cubeSum_add, cubeSum_onePartProd, MemoryView.ramWriteFactors,
    MemoryView.protectionFactors, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Members

/-- Each member's polynomial has degree at most four in each cycle variable: each is a product of
at most four multilinear extensions, or a sum of two such products. -/
private theorem degreeOf_valuePolynomial_le (x : WithValue (ValueInput mem) (Fin 2 → F128))
    (bits : mem.BitTable) (rows : Tables.PublicRows mem.logKRam mem.logKBytecode)
    (m : ValueMember)
    (k : Fin mem.logT) : (valuePolynomial x bits m rows).degreeOf k ≤ 4 := by
  cases m
  · exact degreeOf_onePartProd_le _ k
  · exact (MvPolynomial.degreeOf_add_le k _ _).trans
      (max_le (degreeOf_onePartProd_le _ k)
        ((degreeOf_onePartProd_le _ k).trans (by simp [MemoryView.protectionFactors])))

section Stage

variable {O : OracleBundle} (bitsOf : O.Data → mem.BitTable)

/-- At `r₅`, the register polynomial is its term at the true openings. -/
private theorem eval_registers {I : Type} (view : I → ValueInput mem × F128)
    (rows : Tables.PublicRows mem.logKRam mem.logKBytecode)
    (x : WithValue I (Fin 2 → F128)) (d : O.Data)
    (r₅ : Fin mem.logT → F128) :
    (valueBatchAt mem bitsOf view rows).term x r₅
        ((valueBatchAt mem bitsOf view rows).honestSent x r₅ d) .registers =
      eval r₅ ((valueBatchAt mem bitsOf view rows).summand x d .registers) := by
  change _ = eval r₅ (onePartProd (mem.registerFactors (bitsOf d) (view x.claims).1 rows))
  simp only [valueBatchAt, MemoryView.valueOpenings, eval_onePartProd, MemoryView.registerFactors,
      List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mleAt_lt, mleAt_add, mleAt_const]
  ring

/-- At `r₅`, the RAM polynomial is its term at the true openings. -/
private theorem eval_ram {I : Type} (view : I → ValueInput mem × F128)
    (rows : Tables.PublicRows mem.logKRam mem.logKBytecode)
    (x : WithValue I (Fin 2 → F128)) (d : O.Data)
    (r₅ : Fin mem.logT → F128) :
    (valueBatchAt mem bitsOf view rows).term x r₅
        ((valueBatchAt mem bitsOf view rows).honestSent x r₅ d) .ram =
      eval r₅ ((valueBatchAt mem bitsOf view rows).summand x d .ram) := by
  change _ = eval r₅ (onePartProd (mem.ramWriteFactors (bitsOf d) (view x.claims).1 x.value rows) +
    onePartProd (mem.protectionFactors (bitsOf d) (view x.claims).1 x.value rows))
  simp only [valueBatchAt, MemoryView.valueOpenings, map_add, eval_onePartProd,
      MemoryView.ramWriteFactors,
    MemoryView.protectionFactors, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mleAt_lt,
    mleAt_add, mleAt_const, mleAt_const_mul, mleAt_eq]
  ring

variable (mem) in
/-- **The members of `valueBatchAt` satisfy `MemberFacts`.** No member defers, the claims are
the sums by the definition of `Pre`, and true output claims say that the sent values are the
true openings. Each member's polynomial has degree at most four in each cycle variable, and at
the batch point `r₅` it is its term at the true openings. -/
theorem valueBatchAt_memberFacts {I : Type} (view : I → ValueInput mem × F128)
    (rows : Tables.PublicRows mem.logKRam mem.logKBytecode := mem.pub) :
    (valueBatchAt mem bitsOf view rows).MemberFacts :=
  .ofHonest _ rfl (fun _ _ => Iff.rfl) (fun _ _ _ _ _ _ => Iff.rfl)
    (fun x d => degreeOf_valuePolynomial_le ⟨(view x.claims).1, x.value⟩ (bitsOf d) rows)
    fun x d r₅ m => by
      cases m
      exacts [eval_registers bitsOf view rows x d r₅, eval_ram bitsOf view rows x d r₅]

variable (mem) in
/-- **The members of `valueBatch` satisfy `MemberFacts`**, at the public initial memory. -/
theorem valueBatch_memberFacts
    (rows : Tables.PublicRows mem.logKRam mem.logKBytecode := mem.pub) :
    (valueBatch mem bitsOf rows).MemberFacts :=
  valueBatchAt_memberFacts mem bitsOf (initialView · rows) rows

/-! ## The draw of the RAM coefficients -/

/-- From true identities, the member claims hold at every `(γ_v, γ_f)`. -/
private theorem pre_of_inputLanguage {I : Type} (view : I → ValueInput mem × F128)
    (rows : Tables.PublicRows mem.logKRam mem.logKBytecode) {z : I} {d : O.Data}
    (h : (view z, bitsOf d) ∈ valueInputLanguageAt mem rows) (γ : Fin 2 → F128) :
    (valueBatchAt mem bitsOf view rows).Pre ⟨z, γ⟩ d := by
  obtain ⟨registers, ramValue, ramFinal⟩ := h
  rintro (_ | _)
  · exact registers.trans (cubeSum_valuePolynomial_registers (view z).1 γ (bitsOf d) rows).symm
  · refine Eq.trans ?_ (cubeSum_valuePolynomial_ram (view z).1 γ (bitsOf d) rows).symm
    change γ 0 * ((view z).1.ramVal + _) + γ 1 * ((view z).1.ramFinal + _) = _
    rw [ramValue, ramFinal]

/-- From false identities, the member claims hold with probability at most `1 / |F|` over
`(γ_v, γ_f)`. Each member's claim minus its sum is affine in `(γ_v, γ_f)`: a constant for the
registers, and `γ_v e_v + γ_f e_f` for the RAM, with the errors `(e_v, e_f)` of the RAM
identities. A false identity makes one of them nonzero (`prob_forall_affine_zero`). -/
private theorem prob_pre_le {I : Type} (view : I → ValueInput mem × F128)
    (rows : Tables.PublicRows mem.logKRam mem.logKBytecode) {z : I} {d : O.Data}
    (h : (view z, bitsOf d) ∉ valueInputLanguageAt mem rows) :
    Pr{let γ ← $ᵗ (Fin 2 → F128)}[(valueBatchAt mem bitsOf view rows).Pre ⟨z, γ⟩ d] ≤
      (Fintype.card F128 : ℝ≥0∞)⁻¹ := by
  let r (m : ValueMember) (γ : Fin 2 → F128) : F128 :=
    valueClaimAt view ⟨z, γ⟩ m -
      Hosted.cubeSum (valuePolynomial ⟨(view z).1, γ⟩ (bitsOf d) m rows)
  refine (prEvent_mono _ _ (fun γ => ∀ m, r m γ = 0) fun γ pre m => sub_eq_zero.mpr (pre m)).trans
    (prob_forall_affine_zero r (fun m γ δ t => ?_) fun zero => h ?_)
  · cases m <;> simp only [r, valueClaimAt, cubeSum_valuePolynomial_registers,
      cubeSum_valuePolynomial_ram, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] <;>
      ring
  · have registers := sub_eq_zero.mp (zero .registers 0)
    have value := sub_eq_zero.mp (zero .ram ![1, 0])
    have final := sub_eq_zero.mp (zero .ram ![0, 1])
    simp only [valueClaimAt, cubeSum_valuePolynomial_registers, cubeSum_valuePolynomial_ram,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, zero_mul,
      add_zero, zero_add] at registers value final
    exact ⟨registers, value, final⟩

variable (mem) in
/-- **The draw of `(γ_v, γ_f)` is certified** with error `1 / |F|`: from true identities the
member claims hold at every draw, and from false identities at a fraction `1 / |F|` of draws. -/
theorem valueDrawAt_cert {I : Type} (view : I → ValueInput mem × F128)
    (rows : Tables.PublicRows mem.logKRam mem.logKBytecode := mem.pub) :
    (valueDrawAt mem bitsOf view rows).Cert :=
  drawStage_cert (fun _ _ γ h => pre_of_inputLanguage bitsOf view rows h γ)
    fun _ _ h => prob_pre_le bitsOf view rows h

variable (mem) in
/-- **The draw of `(γ_v, γ_f)` is certified** at the public initial memory. -/
theorem valueDraw_cert
    (rows : Tables.PublicRows mem.logKRam mem.logKBytecode := mem.pub) :
    (valueDraw mem bitsOf rows).Cert :=
  valueDrawAt_cert mem bitsOf (initialView · rows) rows

/-! ## The stage -/

variable (mem) in
/-- **`memory.value` is certified**, with the error `(4t + 2) / |F|` of
`memoryValueStageAt_errBound`: from true identities every honest run accepts with the true
openings at `r₅`, and from false identities an accepting run ends with true openings only through
a bad draw of `(γ_v, γ_f)` or a bad challenge of the batch. -/
theorem memoryValueStageAt_cert {I : Type} (view : I → ValueInput mem × F128)
    (rows : Tables.PublicRows mem.logKRam mem.logKBytecode := mem.pub) :
    (memoryValueStageAt mem bitsOf view rows).Cert :=
  (valueDrawAt_cert mem bitsOf view rows).seq
    ((valueBatchAt mem bitsOf view rows).stage_cert
      (valueBatchAt_memberFacts mem bitsOf view rows))
    fun _ _ => Iff.rfl

variable (mem) in
/-- **`memory.value` of a public program is certified**, at `ι = M̃₀(a_ram, p)`. -/
theorem memoryValueStage_cert
    (rows : Tables.PublicRows mem.logKRam mem.logKBytecode := mem.pub) :
    (memoryValueStage mem bitsOf rows).Cert :=
  memoryValueStageAt_cert mem bitsOf (initialView · rows) rows

end Stage

/-! ## The identities as openings -/

section Openings

variable (x : ValueInput mem) (bits : mem.BitTable)
  (rows : Tables.PublicRows mem.logKRam mem.logKBytecode := mem.pub)

/-- The register history opens as the sum of writes weighted by the strict prefix. -/
private theorem register_opening :
    (mleAt (mem.registerPoint x.aRam) fun k => mleAt x.p fun i => mleAt x.r₄ fun j =>
      Tables.regVal mem.widths (bitsField bits) rows k i j) =
    ∑ j, lt (Protocol.bits j) x.r₄ * mem.writeAddressTable bits x.aRam j rows *
      (1 + mem.storeTable bits j rows) * mem.incrementTable bits x.p j := by
  simp only [Tables.regVal, mleAt_sum, mleAt_mul_const, mleAt_const_mul, mleAt_ite_lt]
  rfl

/-- The protection term uses the store at the current cycle, so it takes the equality weight. -/
private theorem protection_opening :
    (mleAt x.aRam fun k => mleAt x.p fun i => mleAt x.r₄ fun j =>
      x.γp * Tables.protectedMask mem.protectedWords k *
        Tables.store mem.widths (bitsField bits) rows j *
        Tables.incTable (bitsField bits) i j) =
    ∑ j, mem.protectionWeightAt x.γp x.aRam * eq x.r₄ (Protocol.bits j) *
      mem.storeTable bits j rows * mem.incrementTable bits x.p j := by
  change (mleAt x.aRam fun k => mleAt x.p fun i =>
    ∑ j, eq x.r₄ (Protocol.bits j) *
      (x.γp * Tables.protectedMask mem.protectedWords k * mem.storeTable bits j rows *
        Tables.incTable (bitsField bits) i j)) = _
  simp only [mleAt_sum, mleAt_const_mul, mleAt_mul_const, MemoryView.protectionWeightAt,
      MemoryView.incrementTable]
  exact Finset.sum_congr rfl fun _ _ => by ac_rfl

/-- The RAM value identity says that `RamVal` is the opening of the protected RAM value table. -/
private theorem ramValue_iff_opening :
    RamValueIdentity x bits rows ↔
      x.ramVal = mleAt x.aRam fun k => mleAt x.p fun i => mleAt x.r₄ fun j =>
        Tables.protectedRamVal mem.widths (bitsField bits) rows
          mem.protectedWords x.γp k i j := by
  rw [RamValueIdentity, RamValueIdentityAt, CharTwo.add_eq_iff_eq_add]
  refine iff_of_eq (congrArg (x.ramVal = ·) ?_)
  simp only [Tables.protectedRamVal, Tables.ramVal, mleAt_add, mleAt_const]
  rw [protection_opening x bits rows]
  simp only [mleAt_sum, mleAt_ite_lt, mleAt_mul_const, mleAt_const_mul, Finset.sum_add_distrib]
  simp only [← mleAt_mleAt]
  rw [add_comm, ← add_assoc]
  rfl

/-- The final RAM identity says that `RamFinal` is the opening of the final RAM table. -/
private theorem ramFinal_iff_opening :
    RamFinalIdentity x bits rows ↔
      x.ramFinal = mleAt x.aRam fun k => mleAt x.p fun i =>
        Tables.ramFinal mem.widths (bitsField bits) rows k i := by
  rw [RamFinalIdentity, RamFinalIdentityAt, CharTwo.add_eq_iff_eq_add]
  refine iff_of_eq (congrArg (x.ramFinal = ·) ?_)
  simp only [Tables.ramFinal, mleAt_add, mleAt_sum, mleAt_mul_const, mleAt_const_mul]
  simp only [← mleAt_mleAt]
  exact add_comm _ _

/-- **The identities are the openings of the value tables.** The identities hold exactly
when `RegistersVal`, `RamVal` and `RamFinal` are the openings at `(a_reg, p, r₄)`,
`(a_ram, p, r₄)` and `(a_ram, p)` of the register value table `Tables.regVal`, the protected RAM
value table `Tables.protectedRamVal` and the final RAM table `Tables.ramFinal`. -/
theorem mem_valueInputLanguage_iff :
    (x, bits) ∈ valueInputLanguage mem rows ↔
      (x.registersVal = mleAt (mem.registerPoint x.aRam) fun k => mleAt x.p fun i =>
          mleAt x.r₄ fun j => Tables.regVal mem.widths (bitsField bits) rows k i j) ∧
        (x.ramVal = mleAt x.aRam fun k => mleAt x.p fun i => mleAt x.r₄ fun j =>
          Tables.protectedRamVal mem.widths (bitsField bits) rows
            mem.protectedWords x.γp k i j) ∧
        x.ramFinal = mleAt x.aRam fun k => mleAt x.p fun i =>
          Tables.ramFinal mem.widths (bitsField bits) rows k i := by
  rw [register_opening x bits rows, ← ramValue_iff_opening x bits rows,
    ← ramFinal_iff_opening x bits rows]
  exact Iff.rfl

end Openings

/-- `mem_valueInputLanguage_iff` on an admitted RV64I proof, whose bit table does not determine a
view. -/
theorem valueInputLanguage_iff {admitted : Verifier.Admitted} (x : ValueInput admitted)
    (bits : BitTable admitted)
    (rows : Tables.PublicRows admitted.logKRam admitted.logKBytecode := admitted.pub) :
    (x, bits) ∈ valueInputLanguage admitted rows ↔
      (x.registersVal = mleAt (registerPoint x.aRam) fun k => mleAt x.p fun i =>
          mleAt x.r₄ fun j => Tables.regVal admitted.widths (bitsField bits) rows k i j) ∧
        (x.ramVal = mleAt x.aRam fun k => mleAt x.p fun i => mleAt x.r₄ fun j =>
          Tables.protectedRamVal admitted.widths (bitsField bits) rows
            admitted.protectedWords x.γp k i j) ∧
        x.ramFinal = mleAt x.aRam fun k => mleAt x.p fun i =>
          Tables.ramFinal admitted.widths (bitsField bits) rows k i :=
  mem_valueInputLanguage_iff (mem := admitted) x bits rows

end BinaryJoltQed.Piop.Stages
