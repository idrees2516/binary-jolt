import BinaryJoltQed.Piop.Stages.Memory.ValueCert
import BinaryJoltQed.Piop.Stages.Ports.Value

/-!
# `memory.value` with port writes is certified

This file proves that `memoryValuePortsStageAt` is perfectly complete and round-by-round sound
at every initial memory `ι` given beside the claims, from the identities with port writes
(`valuePortsInputLanguageAt`) to the openings at `r₅` (`valuePortsOutputLanguage`), with the
error `(4t + 2) / |F|` of `memoryValuePortsStageAt_errBound`.

The batch reuses the member facts of `valueBatchAt` (`valueBatchAt_memberFacts`) for the native
part of each member: its degree and its term at the true openings. The port part has degree two,
and at `r₅` it is `(γ_v lt(r₅, r₄) + γ_f) WA(a_ram, p, r₅)`, the sum of the writers' openings. The
draw still charges `1 / |F|`, because the port writes keep each member's claim minus its sum
affine in `(γ_v, γ_f)`.

With no writer the port write table is zero, and the stage has the input claims, the output
claims, the terms and the error of `memoryValueStageAt`.

## Main statements

* `valuePortsBatchAt_memberFacts`: the members of the batch satisfy `Batch.MemberFacts`.
* `valuePortsDrawAt_cert`: the draw of `(γ_v, γ_f)` is certified with error `1 / |F|`.
* `memoryValuePortsStageAt_cert`, `memoryValuePortsStage_cert`: `memory.value` with port writes is
  certified.
* `valuePortsInputLanguage_iff`: the identities are the openings of the value tables with port
  writes; `valuePortsInputLanguageAt_iff_shifted`: at every `ι` they are the native identities of
  the claims shifted by the port sums.
* `memoryValuePortsStageAt_pre_iff`, `memoryValuePortsStageAt_post_iff`,
  `valuePortsBatchAt_term_eq`, `valuePortsBatchAt_pre_iff`, `memoryValuePortsStageAt_errBound_eq`:
  with no writer the stage has the claims, terms and error of `memoryValueStageAt`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open MvPolynomial (eval)
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (mleAt)
open Verifier.Transcript (F128)
open scoped ENNReal

variable {mem : MemoryView} {O : OracleBundle}

/-! ## The sums of the members -/

section Sums

variable (x : ValueInput mem) (γ : Fin 2 → F128) (bits : mem.BitTable)
  (wa : Fin (2 ^ mem.logT) → F128)

/-- The port part of the RAM polynomial sums to `γ_v ∑_j lt(j, r₄) WA(j) + γ_f ∑_j WA(j)`. -/
theorem cubeSum_portValuePolynomial_ram :
    Hosted.cubeSum (portValuePolynomial x γ wa .ram) =
      γ 0 * ∑ j, lt (Protocol.bits j) x.r₄ * wa j + γ 1 * ∑ j, wa j := by
  simp only [portValuePolynomial, cubeSum_onePartProd, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The register polynomial with port writes sums to the right side of the register identity. -/
theorem cubeSum_valuePorts_registers :
    Hosted.cubeSum
        (valuePolynomial ⟨x, γ⟩ bits .registers + portValuePolynomial x γ wa .registers) =
      ∑ j, lt (Protocol.bits j) x.r₄ * mem.writeAddressTable bits x.aRam j *
        (1 + mem.storeTable bits j) * mem.incrementTable bits x.p j := by
  rw [cubeSum_add, cubeSum_valuePolynomial_registers]
  simp only [portValuePolynomial, Hosted.cubeSum, map_zero, Finset.sum_const_zero, add_zero]

/-- The RAM polynomial with port writes sums to `γ_v S_v + γ_f S_f`, with `S_v` and `S_f` the
right sides of the RAM identities with port writes. -/
theorem cubeSum_valuePorts_ram :
    Hosted.cubeSum (valuePolynomial ⟨x, γ⟩ bits .ram + portValuePolynomial x γ wa .ram) =
      γ 0 * ((∑ j, (lt (Protocol.bits j) x.r₄ * mem.ramAddressTable bits x.aRam j *
          mem.storeTable bits j * mem.incrementTable bits x.p j +
        mem.protectionWeightAt x.γp x.aRam * eq x.r₄ (Protocol.bits j) *
          mem.storeTable bits j * mem.incrementTable bits x.p j)) +
        ∑ j, lt (Protocol.bits j) x.r₄ * wa j) +
      γ 1 * ((∑ j, mem.ramAddressTable bits x.aRam j * mem.storeTable bits j *
        mem.incrementTable bits x.p j) + ∑ j, wa j) := by
  rw [cubeSum_add, cubeSum_valuePolynomial_ram, cubeSum_portValuePolynomial_ram]
  ring

end Sums

/-! ## The members -/

/-- The port part of each member's polynomial has degree at most four in each cycle variable: it
is zero or a product of two multilinear extensions. -/
theorem degreeOf_portValuePolynomial_le (x : ValueInput mem) (γ : Fin 2 → F128)
    (wa : Fin (2 ^ mem.logT) → F128) (m : ValueMember) (k : Fin mem.logT) :
    (portValuePolynomial x γ wa m).degreeOf k ≤ 4 := by
  cases m
  · simp only [portValuePolynomial, MvPolynomial.degreeOf_zero, zero_le]
  · exact (degreeOf_onePartProd_le _ k).trans (by simp)

/-- **The writers' openings sum to the reading of the port write table**:
`Σ_P WA_P(a_ram, p, r₅) = WA(a_ram, p, r₅)`. -/
theorem sum_portWriteOpenings (H : PortMemoryHooks O mem.logKRam mem.logT)
    (d : O.Data) (aRam : Fin mem.logKRam → F128) (p : Fin 6 → F128)
    (r₅ : Fin mem.logT → F128) :
    ∑ w, portWriteOpenings H d aRam p r₅ w = mleAt r₅ (portWriteTable H d aRam p) := by
  change _ = mleAt r₅ fun j => mleAt aRam fun k => mleAt p fun bit => ∑ w, H.portWa w d k bit j
  simp only [portWriteOpenings, mleAt_sum]

/-- At `r₅` the port part of each member's polynomial is its port term at the true openings. -/
theorem portValueTerm_honest (H : PortMemoryHooks O mem.logKRam mem.logT)
    (d : O.Data) (x : ValueInput mem) (γ : Fin 2 → F128) (r₅ : Fin mem.logT → F128)
    (m : ValueMember) :
    portValueTerm x γ r₅ (portWriteOpenings H d x.aRam x.p r₅) m =
      eval r₅ (portValuePolynomial x γ (portWriteTable H d x.aRam x.p) m) := by
  cases m
  · simp only [portValueTerm, portValuePolynomial, map_zero]
  · simp only [portValueTerm, portValuePolynomial, eval_onePartProd, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, mleAt_add, mleAt_const_mul, mleAt_lt,
      mleAt_const, sum_portWriteOpenings]

section Stage

variable (bitsOf : O.Data → mem.BitTable)
  (H : PortMemoryHooks O mem.logKRam mem.logT)

variable (mem) in
/-- **The members of `valuePortsBatchAt` satisfy `MemberFacts`.** No member defers, the claims
are the sums by the definition of `Pre`, and true output claims say that the sent values are the
true openings. The native part of each member's polynomial has the degree and the value at `r₅`
of `valueBatchAt_memberFacts`; the port part has degree two and at `r₅` is its port term at the
true openings. -/
theorem valuePortsBatchAt_memberFacts {I : Type} (view : I → ValueInput mem × F128) :
    (valuePortsBatchAt mem bitsOf H view).MemberFacts := by
  have native := valueBatchAt_memberFacts mem bitsOf view
  refine .ofHonest _ rfl (fun _ _ => Iff.rfl) (fun _ _ _ _ _ _ => Prod.ext_iff)
    (fun x d m k => (MvPolynomial.degreeOf_add_le k _ _).trans
      (max_le (native.degree_le x d m k) (degreeOf_portValuePolynomial_le _ _ _ m k)))
    fun x d r m => ?_
  refine (congrArg₂ (· + ·)
    (native.term_of_post x d r 0
      (mem.valueOpenings (bitsOf d) (view x.claims).1.aRam (view x.claims).1.p r) none rfl m
      (Option.some_ne_none m).symm)
    (portValueTerm_honest H d (view x.claims).1 x.value r m)).trans (map_add _ _ _).symm

/-- From true identities, the member claims hold at every `(γ_v, γ_f)`. -/
private theorem pre_of_inputLanguage {I : Type} (view : I → ValueInput mem × F128) {z : I}
    {d : O.Data} (h : (view z, d) ∈ valuePortsInputLanguageAt bitsOf H) (γ : Fin 2 → F128) :
    (valuePortsBatchAt mem bitsOf H view).Pre ⟨z, γ⟩ d := by
  obtain ⟨registers, ramValue, ramFinal⟩ := h
  rintro (_ | _)
  · exact registers.trans (cubeSum_valuePorts_registers _ γ _ _).symm
  · refine Eq.trans ?_ (cubeSum_valuePorts_ram _ γ _ _).symm
    change γ 0 * ((view z).1.ramVal + _) + γ 1 * ((view z).1.ramFinal + _) = _
    rw [ramValue, ramFinal]

/-- From false identities, the member claims hold with probability at most `1 / |F|` over
`(γ_v, γ_f)`: each member's claim minus its sum is affine in `(γ_v, γ_f)`, and a false identity
makes one of them nonzero (`prob_forall_affine_zero`). -/
private theorem prob_pre_le {I : Type} (view : I → ValueInput mem × F128) {z : I}
    {d : O.Data} (h : (view z, d) ∉ valuePortsInputLanguageAt bitsOf H) :
    Pr{let γ ← $ᵗ (Fin 2 → F128)}[(valuePortsBatchAt mem bitsOf H view).Pre ⟨z, γ⟩ d] ≤
      (Fintype.card F128 : ℝ≥0∞)⁻¹ := by
  let wa := portWriteTable H d (view z).1.aRam (view z).1.p
  let r (m : ValueMember) (γ : Fin 2 → F128) : F128 :=
    valueClaimAt view ⟨z, γ⟩ m -
      Hosted.cubeSum (valuePolynomial ⟨(view z).1, γ⟩ (bitsOf d) m +
        portValuePolynomial (view z).1 γ wa m)
  refine (prEvent_mono _ _ (fun γ => ∀ m, r m γ = 0) fun γ pre m => sub_eq_zero.mpr (pre m)).trans
    (prob_forall_affine_zero r (fun m γ δ t => ?_) fun zero => h ?_)
  · cases m <;> simp only [r, valueClaimAt, cubeSum_valuePorts_registers, cubeSum_valuePorts_ram,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] <;> ring
  · have registers := sub_eq_zero.mp (zero .registers 0)
    have value := sub_eq_zero.mp (zero .ram ![1, 0])
    have final := sub_eq_zero.mp (zero .ram ![0, 1])
    simp only [valueClaimAt, cubeSum_valuePorts_registers, cubeSum_valuePorts_ram,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, zero_mul,
      add_zero, zero_add] at registers value final
    exact ⟨registers, value, final⟩

variable (mem) in
/-- **The draw of `(γ_v, γ_f)` with port writes is certified** with error `1 / |F|`. -/
theorem valuePortsDrawAt_cert {I : Type} (view : I → ValueInput mem × F128) :
    (valuePortsDrawAt mem bitsOf H view).Cert :=
  drawStage_cert (fun _ _ γ h => pre_of_inputLanguage bitsOf H view h γ)
    fun _ _ h => prob_pre_le bitsOf H view h

variable (mem) in
/-- **`memory.value` with port writes is certified**, with the error `(4t + 2) / |F|` of
`memoryValuePortsStageAt_errBound`: from true identities every honest run accepts with the true
native and port openings at `r₅`, and from false identities an accepting run ends with true
openings only through a bad draw of `(γ_v, γ_f)` or a bad challenge of the batch. -/
theorem memoryValuePortsStageAt_cert {I : Type} (view : I → ValueInput mem × F128) :
    (memoryValuePortsStageAt mem bitsOf H view).Cert :=
  (valuePortsDrawAt_cert mem bitsOf H view).seq
    ((valuePortsBatchAt mem bitsOf H view).stage_cert
      (valuePortsBatchAt_memberFacts mem bitsOf H view))
    fun _ _ => Iff.rfl

variable (mem) in
/-- **`memory.value` of a public program with port writes is certified**, at
`ι = M̃₀(a_ram, p)`. -/
theorem memoryValuePortsStage_cert : (memoryValuePortsStage mem bitsOf H).Cert :=
  memoryValuePortsStageAt_cert mem bitsOf H initialView

/-! ## No writer -/

section NoWriter

variable {H} (empty : H.writers = 0)
include empty

/-- With no writer the port write table is zero. -/
theorem portWriteTable_eq_zero (d : O.Data) (aRam : Fin mem.logKRam → F128)
    (p : Fin 6 → F128) : portWriteTable H d aRam p = fun _ => 0 := by
  have : IsEmpty (Fin H.writers) := empty ▸ Fin.isEmpty'
  funext j
  simp only [portWriteTable, PortMemoryHooks.portWrites, Finset.univ_eq_empty, Finset.sum_empty,
    mleAt_const]

/-- **With no writer the input claims are those of `memory.value`**: the identities with port
writes are the identities `valueInputLanguageAt`. -/
theorem valuePortsInputLanguageAt_iff (y : ValueInput mem × F128) (d : O.Data) :
    (y, d) ∈ valuePortsInputLanguageAt bitsOf H ↔
      (y, bitsOf d) ∈ valueInputLanguageAt mem := by
  simp only [valuePortsInputLanguageAt, valueInputLanguageAt, Set.mem_ofPred_eq,
    portWriteTable_eq_zero empty, RamValuePortsIdentityAt, RamFinalPortsIdentityAt,
    RamValueIdentityAt, RamFinalIdentityAt, mul_zero, Finset.sum_const_zero, add_zero]

variable (mem) in
/-- **With no writer the stage has the input claims of `memoryValueStageAt`.** -/
theorem memoryValuePortsStageAt_pre_iff {I : Type} (view : I → ValueInput mem × F128) (z : I)
    (d : O.Data) :
    (memoryValuePortsStageAt mem bitsOf H view).Pre z d ↔
      (memoryValueStageAt mem bitsOf view).Pre z d :=
  valuePortsInputLanguageAt_iff bitsOf empty (view z) d

variable (mem) in
/-- **With no writer the stage has the output claims of `memoryValueStageAt`**: the port write
values are an empty list, and the native values are the openings at `r₅`. -/
theorem memoryValuePortsStageAt_post_iff {I : Type} (view : I → ValueInput mem × F128)
    (y : ValuePortsOutput mem H.writers) (d : O.Data) :
    (memoryValuePortsStageAt mem bitsOf H view).Post y d ↔
      (memoryValueStageAt mem bitsOf view).Post y.native d := by
  have : IsEmpty (Fin H.writers) := empty ▸ Fin.isEmpty'
  exact and_iff_left (funext fun w => isEmptyElim w)

variable (mem) in
/-- **With no writer the batch has the member claims of `valueBatchAt`**: the port part of
each member's polynomial sums to zero. -/
theorem valuePortsBatchAt_pre_iff {I : Type} (view : I → ValueInput mem × F128)
    (x : WithValue I (Fin 2 → F128)) (d : O.Data) :
    (valuePortsBatchAt mem bitsOf H view).Pre x d ↔
      (valueBatchAt mem bitsOf view).Pre x d := by
  refine forall_congr' fun m => ?_
  rw [cubeSum_add, portWriteTable_eq_zero empty]
  cases m
  · simp only [portValuePolynomial, Hosted.cubeSum, map_zero, Finset.sum_const_zero, add_zero]
  · simp only [cubeSum_portValuePolynomial_ram, mul_zero, Finset.sum_const_zero, add_zero]

variable (mem) in
/-- **With no writer the batch has the terms of `valueBatchAt`**: the RAM terminal's port term
`(γ_v ℓ + γ_f) Σ_P wa_P` is an empty sum. -/
theorem valuePortsBatchAt_term_eq {I : Type} (view : I → ValueInput mem × F128)
    (x : WithValue I (Fin 2 → F128)) (r₅ : Fin mem.logT → F128)
    (v : ValueValues × (Fin H.writers → F128)) (m : ValueMember) :
    (valuePortsBatchAt mem bitsOf H view).term x r₅ v m =
      (valueBatchAt mem bitsOf view).term x r₅ v.1 m := by
  have : IsEmpty (Fin H.writers) := empty ▸ Fin.isEmpty'
  change _ + portValueTerm (view x.claims).1 x.value r₅ v.2 m = _
  cases m
  · exact add_zero _
  · simp only [portValueTerm, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero]

end NoWriter

variable (mem) in
/-- **The port writes do not change the error**: the stage has the error `(4t + 2) / |F|` of
`memoryValueStageAt`, with or without writers. -/
theorem memoryValuePortsStageAt_errBound_eq {I : Type} (view : I → ValueInput mem × F128) :
    (memoryValuePortsStageAt mem bitsOf H view).errBound =
      (memoryValueStageAt mem bitsOf view).errBound := by
  rw [memoryValuePortsStageAt_errBound, memoryValueStageAt_errBound]

end Stage

/-! ## The identities as openings -/

section Openings

variable (bitsOf : O.Data → mem.BitTable)
  (H : PortMemoryHooks O mem.logKRam mem.logT)

/-- In characteristic two, moving the port sum `c` across the identity. -/
private theorem add_eq_add_iff_add_add_eq (a ι s c : F128) : a + ι = s + c ↔ a + c + ι = s := by
  constructor
  · intro h
    rw [add_right_comm, h, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · intro h
    rw [← h, add_right_comm a c ι, add_assoc _ c c, CharTwo.add_self_eq_zero, add_zero]

/-- **The identities with port writes are the native identities of the shifted claims**: they
hold at `(x, ι)` exactly when the native identities (`valueInputLanguageAt`) hold at `ι` for
the claims whose `RamVal` and `RamFinal` are shifted by the port sums `∑_j lt(j, r₄) WA(j)` and
`∑_j WA(j)`. -/
theorem valuePortsInputLanguageAt_iff_shifted (y : ValueInput mem × F128) (d : O.Data) :
    (y, d) ∈ valuePortsInputLanguageAt bitsOf H ↔
      (({ y.1 with
          ramVal := y.1.ramVal + ∑ j, lt (Protocol.bits j) y.1.r₄ *
            portWriteTable H d y.1.aRam y.1.p j
          ramFinal := y.1.ramFinal + ∑ j, portWriteTable H d y.1.aRam y.1.p j }, y.2),
        bitsOf d) ∈ valueInputLanguageAt mem := by
  simp only [valuePortsInputLanguageAt, valueInputLanguageAt, Set.mem_ofPred_eq,
    RamValuePortsIdentityAt, RamFinalPortsIdentityAt, RamValueIdentityAt, RamFinalIdentityAt]
  exact and_congr Iff.rfl (and_congr (add_eq_add_iff_add_add_eq _ _ _ _)
    (add_eq_add_iff_add_add_eq _ _ _ _))

/-- The RAM history with port writes opens as the native opening plus the port writes before
`r₄`, `∑_j lt(j, r₄) WA(a_ram, p, j)`. -/
theorem mleAt_portRamVal (d : O.Data)
    (native : Fin (2 ^ mem.logKRam) → Fin 64 → Fin (2 ^ mem.logT) → F128)
    (aRam : Fin mem.logKRam → F128) (p : Fin 6 → F128) (r₄ : Fin mem.logT → F128) :
    (mleAt aRam fun k => mleAt p fun i => mleAt r₄ fun j => portRamVal H native d k i j) =
      (mleAt aRam fun k => mleAt p fun i => mleAt r₄ fun j => native k i j) +
        ∑ j, lt (Protocol.bits j) r₄ * portWriteTable H d aRam p j := by
  simp only [portRamVal, portWriteTable, mleAt_add, mleAt_sum, mleAt_mul_const, mleAt_ite_lt,
    mleAt_const_mul]

/-- The final RAM with port writes opens as the native opening plus every port write,
`∑_j WA(a_ram, p, j)`. -/
theorem mleAt_portRamFinal (d : O.Data) (native : Fin (2 ^ mem.logKRam) → Fin 64 → F128)
    (aRam : Fin mem.logKRam → F128) (p : Fin 6 → F128) :
    (mleAt aRam fun k => mleAt p fun i => portRamFinal H native d k i) =
      (mleAt aRam fun k => mleAt p fun i => native k i) +
        ∑ j, portWriteTable H d aRam p j := by
  simp only [portRamFinal, portWriteTable, mleAt_add, mleAt_sum]

/-- **The identities with port writes are the openings of the value tables with port writes.**
At the public initial memory `ι = M̃₀(a_ram, p)` the identities hold exactly when `RegistersVal`
is the opening of the register value table, and `RamVal` and `RamFinal` are the openings at
`(a_ram, p, r₄)` and `(a_ram, p)` of the RAM history with port writes (`portRamVal`) over the
protected RAM value table and of the final RAM with port writes (`portRamFinal`). These are the
tables that `memory.read` with ports reads. With no writer `portRamVal` and `portRamFinal` are
the native tables, and this is `valueInputLanguage_iff`. -/
theorem valuePortsInputLanguage_iff (x : ValueInput mem) (d : O.Data) :
    (initialView x, d) ∈ valuePortsInputLanguageAt bitsOf H ↔
      (x.registersVal = mleAt (mem.registerPoint x.aRam) fun k => mleAt x.p fun i =>
          mleAt x.r₄ fun j =>
            Tables.regVal mem.widths (bitsField (bitsOf d)) mem.pub k i j) ∧
        (x.ramVal = mleAt x.aRam fun k => mleAt x.p fun i => mleAt x.r₄ fun j =>
          portRamVal H (Tables.protectedRamVal mem.widths (bitsField (bitsOf d))
            mem.pub mem.protectedWords x.γp) d k i j) ∧
        x.ramFinal = mleAt x.aRam fun k => mleAt x.p fun i =>
          portRamFinal H (Tables.ramFinal mem.widths (bitsField (bitsOf d)) mem.pub)
            d k i := by
  rw [mleAt_portRamVal, mleAt_portRamFinal, ← CharTwo.add_eq_iff_eq_add,
    ← CharTwo.add_eq_iff_eq_add]
  exact (valuePortsInputLanguageAt_iff_shifted bitsOf H (initialView x) d).trans
    (mem_valueInputLanguage_iff { x with
      ramVal := x.ramVal + ∑ j, lt (Protocol.bits j) x.r₄ * portWriteTable H d x.aRam x.p j
      ramFinal := x.ramFinal + ∑ j, portWriteTable H d x.aRam x.p j } (bitsOf d))

end Openings

end BinaryJoltQed.Piop.Stages
