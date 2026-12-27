import BinaryJoltQed.Piop.Stages.BatchCert
import BinaryJoltQed.Piop.Stages.Cycles.Reduce
import BinaryJoltQed.Piop.Stages.Cycles.Tables

/-!
# `reduce.cycles` is certified

This file proves that `cycleReductionStage` is perfectly complete and round-by-round sound,
from the input claims `CycleInputClaims` to the output claims `CycleOutputClaims`, with the
error `(2 + logT · D) / |F|` of `cycleReductionStage_errBound`, and with no hypothesis beyond the
input claims.

**The draw of `θ`.** Each member's polynomial sums over the cycles to a value that the table
identities of `Cycles/Tables.lean` express through the tables of the input claims
(`cubeSum_bytecode`, `cubeSum_ram`, `cubeSum_bits`, `cubeSum_mirror`, `cubeSum_family`): the
bytecode read to the bytecode address sum, since `BcRa` is the product of the bytecode chunk
reads; the RAM address member to the `γ`-combination of the `RamRa` reads at `r₄` and `r₅`; the bits
reduction to the `δ`-combination of the column tables with the digit-zero corrections, plus
the `κ`-combination of the added claims' true values; the mirror member to the `μ`-combination of
the mirror sums; the family to the `γ_F`-combination of the tensor sums. So true input claims give
the claims after the draw at every `θ`. Each member's claim minus its sum is affine in `θ`, and a
false input claim makes one of them nonzero at a unit `θ`, so false input claims give the claims
after the draw with probability at most `1 / |F|` (`prob_forall_affine_zero`).

**The batch.** Each member's polynomial has degree at most `D` in each cycle variable; at the true
column values `C = Trace(r₆, ·)` each member's term is its polynomial at `r₆`, the family's only
when the table does not grow, since the trace columns are then all the committed columns; and
the deferred family's weighted value is `β_F` times its value at `r₆`, which the endpoint claim
states.

## Main statements

* `cubeSum_bytecode`, `cubeSum_ram`, `cubeSum_bits`, `cubeSum_mirror`, `cubeSum_family`: the sums
  of the members' polynomials over the cycles.
* `cycleDraw_cert`, `cycleBatch_memberFacts`: the draw is certified, and the members satisfy the
  member facts.
* `cycleReductionStage_cert`: `reduce.cycles` is certified.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open BinaryJoltQed.Protocol BinaryJoltQed.Verifier BinaryJoltQed.Verifier.Transcript
open BinaryJoltQed.Protocol.EvalContext (mleAt)
open CycleBatchMember
open scoped ENNReal

variable {L : StageLayout} {O : OracleBundle} (view : TableView L O)
  (shape : CycleBatchShape L)

/-! ## Sums over the cycles -/

/-- A sum of polynomials sums over the cube to the sum of their sums. -/
private theorem cube_sum {n : ℕ} {ι : Type} [Fintype ι] (p : ι → MvPolynomial (Fin n) F128) :
    Hosted.cubeSum (∑ i, p i) = ∑ i, Hosted.cubeSum (p i) := by
  simp only [Hosted.cubeSum, map_sum]
  exact Finset.sum_comm

/-- A scaled polynomial sums over the cube to the scaled sum. -/
private theorem cube_C_mul {n : ℕ} (a : F128) (p : MvPolynomial (Fin n) F128) :
    Hosted.cubeSum (MvPolynomial.C a * p) = a * Hosted.cubeSum p := by
  simp only [Hosted.cubeSum, map_mul, MvPolynomial.eval_C, Finset.mul_sum]

/-- The trace columns hold sheet zero. -/
private theorem le_traceColumns : 256 ≤ view.traceColumns :=
  Nat.le_mul_of_pos_right 256 (Nat.two_pow_pos _)

/-- The weights `eq(r, ·)` sum to one over the cycles. -/
private theorem sum_eq_one {n : ℕ} (r : Fin n → F128) : ∑ j, Protocol.eq r (bits j) = 1 := by
  have h := mleAt_const r 1
  simpa only [mleAt, mul_one] using h

section Sums

variable {view shape} {live : Bool} (x : CycleInput view shape) (θ : CycleCoefficients shape)
  (d : O.Data)

/-- **The bytecode read sums to the bytecode address sum**: on each cycle the bytecode chunk
reads multiply to `BcRa` read at `a_bc` (`bytecode_chunks_prod`). -/
theorem cubeSum_bytecode :
    Hosted.cubeSum ((bytecodeRead : CycleBatchMember live).summand view x θ d) =
      bytecodeAddressSum view shape x d := by
  simp only [CycleBatchMember.summand, cubeSum_onePartProd, List.map_cons, List.prod_cons,
    List.map_ofFn, Function.comp_def, List.prod_ofFn, chunkTable,
    bytecode_chunks_prod x.base (tableBits view d), bytecodeAddressSum, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- **The RAM address member sums to `γ₀ RamRa(a_ram, r₄) + γ₁ RamRa(a_ram, r₅)`**: on each
cycle the RAM chunk reads multiply to `RamRa` read at `a_ram` (`ram_chunks_prod`). -/
theorem cubeSum_ram :
    Hosted.cubeSum ((ramAddress : CycleBatchMember live).summand view x θ d) =
      θ.γ 0 * tableAt (pointOf x.base.aRam) (pointOf x.base.r₄)
          (Tables.ramRa L.widths (tableBits view d)) +
        θ.γ 1 * tableAt (pointOf x.base.aRam) (pointOf x.base.r₅)
          (Tables.ramRa L.widths (tableBits view d)) := by
  simp only [CycleBatchMember.summand, cubeSum_onePartProd, List.map_cons, List.prod_cons,
    List.map_ofFn, Function.comp_def, List.prod_ofFn, chunkTable,
    ram_chunks_prod x.base (tableBits view d), ← sum_eq_mul_mleAt_eq_tableAt, ramWeight]
  simp only [mleAt, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

/-- The bits combination of one cycle row, at the cycle weights `eq(r₃, j)` and `eq(r₅, j)`. -/
private theorem bits_row (j : Fin (2 ^ L.logT)) :
    Protocol.eq (pointOf x.base.r₃) (bits j) *
        columnTable view d (fun y => bitsColumnWeight x.base θ.δ 1 0 y) j +
      Protocol.eq (pointOf x.base.r₅) (bits j) *
        columnTable view d (fun y => bitsColumnWeight x.base θ.δ 0 1 y) j =
    θ.δ 0 * (Protocol.eq (pointOf x.base.r₃) (bits j) *
        mleAt (EvalContext.slice (pointOf x.base.x) 0 10)
          (fun v => Tables.variantBits L.widths (tableBits view d) v j)) +
      θ.δ 1 * (Protocol.eq (pointOf x.base.r₃) (bits j) *
        mleAt (EvalContext.slice (pointOf x.base.x) 6 3)
          (fun v => Tables.posTable (tableBits view d) 0 v j)) +
      θ.δ 1 * (Protocol.eq (pointOf x.base.r₃) (bits j) *
        Protocol.eq (EvalContext.slice (pointOf x.base.x) 6 3) (fun _ => 0)) +
      θ.δ 2 * (Protocol.eq (pointOf x.base.r₃) (bits j) *
        mleAt (EvalContext.slice (pointOf x.base.x) 9 3)
          (fun v => Tables.posTable (tableBits view d) 1 v j)) +
      θ.δ 2 * (Protocol.eq (pointOf x.base.r₃) (bits j) *
        Protocol.eq (EvalContext.slice (pointOf x.base.x) 9 3) (fun _ => 0)) +
      θ.δ 3 * (Protocol.eq (pointOf x.base.r₃) (bits j) * Tables.sbTable (tableBits view d) j) +
      θ.δ 4 * (Protocol.eq (pointOf x.base.r₅) (bits j) *
        mleAt (EvalContext.slice (pointOf x.base.x) 0 6)
          (fun v => Tables.incTable (tableBits view d) v j)) := by
  have three := columnWeight_row (view.traceRow d) (le_traceColumns view) j x.base θ.δ 1 0
  have five := columnWeight_row (view.traceRow d) (le_traceColumns view) j x.base θ.δ 0 1
  simp only [columnTable]
  rw [three, five]
  unfold tableBits
  ring

/-- **The bits reduction sums to the `δ`-combination of the column tables**, the position
tables with their digit-zero corrections, plus the `κ`-combination of the added claims' sums. -/
theorem cubeSum_bits :
    Hosted.cubeSum ((bitsReduction : CycleBatchMember live).summand view x θ d) =
      θ.δ 0 * tableAt (EvalContext.slice (pointOf x.base.x) 0 10) (pointOf x.base.r₃)
          (Tables.variantBits L.widths (tableBits view d)) +
        θ.δ 1 * tableAt (EvalContext.slice (pointOf x.base.x) 6 3) (pointOf x.base.r₃)
          (Tables.posTable (tableBits view d) 0) +
        θ.δ 1 * Protocol.eq (EvalContext.slice (pointOf x.base.x) 6 3) (fun _ => 0) +
        θ.δ 2 * tableAt (EvalContext.slice (pointOf x.base.x) 9 3) (pointOf x.base.r₃)
          (Tables.posTable (tableBits view d) 1) +
        θ.δ 2 * Protocol.eq (EvalContext.slice (pointOf x.base.x) 9 3) (fun _ => 0) +
        θ.δ 3 * ∑ j, Protocol.eq (pointOf x.base.r₃) (bits j) *
          Tables.sbTable (tableBits view d) j +
        θ.δ 4 * tableAt (EvalContext.slice (pointOf x.base.x) 0 6) (pointOf x.base.r₅)
          (Tables.incTable (tableBits view d)) +
        ∑ i, θ.κ i * ∑ j, Protocol.eq (pointOf x.base.r₃) (bits j) *
          ∑ y, (x.added i).columnWeight y * view.traceRow d j y := by
  simp only [CycleBatchMember.summand, cubeSum_add, cube_sum, cube_C_mul, cubeSum_onePartProd,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [← Finset.sum_add_distrib]
  simp only [bits_row]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    sum_eq_mul_mleAt_eq_tableAt, sum_eq_one, one_mul, columnTable]

/-- **The mirror member sums to the `μ`-combination of the mirror sums.** -/
theorem cubeSum_mirror :
    Hosted.cubeSum ((chunkMirror : CycleBatchMember live).summand view x θ d) =
      ∑ k, θ.μ k * mirrorSum view shape x d k := by
  simp only [CycleBatchMember.summand, cube_sum, cube_C_mul, cubeSum_onePartProd, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one, mirrorSum, chunkTable, flipTable,
    mul_assoc]

/-- **The family member sums to the `γ_F`-combination of the tensor sums**
`∑_j ∑_z ω_i(j, z) Cells(j, z)`. -/
theorem cubeSum_family (h : live = true) :
    Hosted.cubeSum ((family h : CycleBatchMember live).summand view x θ d) =
      ∑ i, θ.γF i * ∑ j, ∑ z, (x.family i).weight j z * view.cells d j z := by
  simp only [CycleBatchMember.summand, cube_sum, cube_C_mul, cubeSum_onePartProd, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  exact Finset.sum_congr rfl fun _ _ => congrArg _ Finset.sum_comm

end Sums

/-! ## The draw -/

/-- Without a live family record there are no tensor claims. -/
private theorem familySize_eq_zero (h : shape.familyCount.isSome ≠ true) :
    familySize shape = 0 := by
  unfold familySize
  cases hc : shape.familyCount <;> simp_all

variable {view shape} in
/-- The claim of each member minus the sum of its polynomial, at the coefficients `c`. -/
private def residual (x : CycleInput view shape) (d : O.Data)
    (m : CycleBatchMember shape.familyCount.isSome) (c : CycleCoefficients.Tuple shape) : F128 :=
  m.claim x (CycleCoefficients.equiv shape c) -
    Hosted.cubeSum (m.summand view x (CycleCoefficients.equiv shape c) d)

/-- **True input claims give the claims after the draw at every `θ`.** -/
private theorem sums_of_input (x : CycleInput view shape) (d : O.Data)
    (θ : CycleCoefficients shape) (h : CycleInputClaims view shape x d) :
    CycleSumsHold view shape ⟨x, θ⟩ d := by
  intro m
  cases m with
  | bytecodeRead => exact h.address.trans (cubeSum_bytecode x θ d).symm
  | ramAddress => rw [cubeSum_ram, claim, h.ramRaRead, h.ramRaVal]
  | bitsReduction =>
    rw [cubeSum_bits, claim, h.variantBits, h.pos₀, h.pos₁, h.shouldBranch, h.inc]
    simp only [h.added]
    ring
  | chunkMirror =>
    rw [cubeSum_mirror, claim]
    exact Finset.sum_congr rfl fun k _ => congrArg _ (h.mirror k).symm
  | family live =>
    rw [cubeSum_family x θ d live, claim]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (h.family i)

/-- Each residual is affine in the coefficients. -/
private theorem residual_affine (x : CycleInput view shape) (d : O.Data)
    (m : CycleBatchMember shape.familyCount.isSome) (a b : CycleCoefficients.Tuple shape)
    (t : F128) : residual x d m (a + t • b) =
      residual x d m a + t * (residual x d m b - residual x d m 0) := by
  cases m <;> simp only [residual, claim, cubeSum_bytecode, cubeSum_ram, cubeSum_bits,
    cubeSum_mirror, cubeSum_family, CycleCoefficients.equiv, Equiv.coe_fn_mk, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_zero, Prod.snd_zero, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Pi.zero_apply, add_mul, zero_mul, Finset.sum_add_distrib,
    mul_assoc, ← Finset.mul_sum, Finset.sum_const_zero] <;> ring

/-- **The input claims hold when every residual vanishes at every `θ`**: a unit `θ` isolates
each input claim. -/
private theorem input_of_residual (x : CycleInput view shape) (d : O.Data)
    (zero : ∀ m c, residual x d m c = 0) : CycleInputClaims view shape x d := by
  have at_unit (m : CycleBatchMember shape.familyCount.isSome) (c) := sub_eq_zero.mp (zero m c)
  have ram (e : Fin 2) := at_unit ramAddress (0, 0, Pi.single e 1, 0, 0)
  have bits (e : Fin 5) := at_unit bitsReduction (Pi.single e 1, 0, 0, 0, 0)
  have added (i : Fin shape.addedCount) := at_unit bitsReduction (0, Pi.single i 1, 0, 0, 0)
  have mirror (k : Fin shape.mirror.chunks.card) := at_unit chunkMirror (0, 0, 0, Pi.single k 1, 0)
  simp only [claim, cubeSum_ram, cubeSum_bits, cubeSum_mirror, CycleCoefficients.equiv,
    Equiv.coe_fn_mk, Pi.single_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    add_zero, zero_add, ite_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Fin.isValue] at ram bits added mirror
  refine ⟨(at_unit bytecodeRead 0).trans (cubeSum_bytecode x _ d), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun i => ?_, fun i => ?_, fun k => (mirror k).symm⟩
  · simpa using ram 0
  · simpa using ram 1
  · simpa using bits 0
  · simpa using bits 1
  · simpa using bits 2
  · simpa using bits 3
  · simpa using bits 4
  · simpa using added i
  · by_cases live : shape.familyCount.isSome = true
    · have e := at_unit (family live) (0, 0, 0, 0, Pi.single i 1)
      simpa [claim, cubeSum_family x _ d live, CycleCoefficients.equiv, Pi.single_apply] using e
    · exact (Nat.not_lt_zero i.val (lt_of_lt_of_eq i.isLt (familySize_eq_zero shape live))).elim

/-- **The draw of `θ` is certified** with error `1 / |F|`: true input claims give the claims
after the draw at every `θ`, and from false input claims the residuals, which are affine in `θ`
and not all zero, vanish together with probability at most `1 / |F|`. -/
theorem cycleDraw_cert : (cycleDraw view shape).Cert := by
  refine drawStage_cert (fun x d θ pre => sums_of_input view shape x d θ pre) fun x d bad => ?_
  rw [← SampleableType.prEvent_uniformSample_equiv (CycleCoefficients.equiv shape)]
  exact (prEvent_mono _ _ (fun c => ∀ m, residual x d m c = 0)
      fun c h m => sub_eq_zero.mpr (h m)).trans
    (prob_forall_affine_zero (residual x d) (residual_affine view shape x d)
      fun zero => bad (input_of_residual view shape x d zero))

/-! ## The members -/

section Terms

variable {view shape} (x : CycleInput view shape) (θ : CycleCoefficients shape)
  (d : O.Data) (r : Fin L.logT → F128)

/-- The bytecode weight read at `r`. -/
private theorem mleAt_bytecodeWeight :
    mleAt r (bytecodeWeight x) =
      x.base.folds[0] * Protocol.eq (pointOf x.base.r₃) r +
        x.base.folds[1] * Protocol.eq (pointOf x.base.r₄) r +
        x.base.folds[2] * Protocol.eq (pointOf x.base.r₅) r +
        x.base.folds[3] * Protocol.eq (fun _ => 0) r +
        x.base.folds[4] * Protocol.next (pointOf x.base.r₃) r := by
  unfold bytecodeWeight
  simp only [mleAt_add, mleAt_const_mul, mleAt_eq, mleAt_next]

/-- The RAM weight read at `r`. -/
private theorem mleAt_ramWeight :
    mleAt r (ramWeight x θ.γ) =
      θ.γ 0 * Protocol.eq (pointOf x.base.r₄) r + θ.γ 1 * Protocol.eq (pointOf x.base.r₅) r := by
  unfold ramWeight
  simp only [mleAt_add, mleAt_const_mul, mleAt_eq]

/-- **The family's polynomial at `r`** is its value over all committed columns. -/
private theorem eval_family {n : ℕ} (claims : Fin n → TensorClaim view) (γ : Fin n → F128) :
    MvPolynomial.eval r (∑ i, MvPolynomial.C (γ i) *
        ∑ z, onePartProd [fun j => (claims i).weight j z, fun j => view.cells d j z]) =
      familyGrowthValue view claims γ r d := by
  simp only [map_sum, map_mul, MvPolynomial.eval_C, eval_onePartProd, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one, familyGrowthValue, committedValuesAt]

/-- **At the true column values each native member's term is its polynomial at `r`.** -/
private theorem native_term {live : Bool} (m : CycleBatchMember live)
    (native : ∀ h, m ≠ family h) :
    m.term x θ r (columnValuesAt view r d) = MvPolynomial.eval r (m.summand view x θ d) := by
  cases m with
  | bytecodeRead =>
    unfold CycleBatchMember.summand chunkTable tableBits
    simp only [eval_onePartProd, List.map_cons, List.prod_cons, List.map_ofFn, Function.comp_def,
      List.prod_ofFn, mleAt_bytecodeWeight, mleAt_chunkValueAt, term]
  | ramAddress =>
    unfold CycleBatchMember.summand chunkTable tableBits
    simp only [eval_onePartProd, List.map_cons, List.prod_cons,
      List.map_ofFn, Function.comp_def, List.prod_ofFn, mleAt_chunkValueAt, term, mleAt_ramWeight]
  | bitsReduction =>
    unfold CycleBatchMember.summand columnTable
    simp only [map_add, map_sum, map_mul, MvPolynomial.eval_C,
      eval_onePartProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      mleAt_eq, mleAt_columns, term, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => by ring)
      (Finset.sum_congr rfl fun _ _ => by ring))
      (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  | chunkMirror =>
    unfold CycleBatchMember.summand chunkTable flipTable tableBits
    simp only [map_sum, map_mul, MvPolynomial.eval_C, eval_onePartProd,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mleAt_eq,
      mleAt_chunkValueAt, mleAt_flippedChunkValueAt, term, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  | family h => exact absurd rfl (native h)

end Terms

/-- Without growth the trace columns are all the committed columns, so the family's term at the
true column values is its value at the point. -/
private theorem family_terminal {n : ℕ} (claims : Fin n → TensorClaim view) (γ : Fin n → F128)
    (d : O.Data) (r : Fin L.logT → F128) (hg : view.grows = false) :
    familyTerm view claims γ r (columnValuesAt view r d) = familyGrowthValue view claims γ r d := by
  have hs : view.logTraceSheets = view.logCommittedSheets :=
    le_antisymm view.trace_le (by simpa [SizedTable.grows] using hg)
  have hw : view.traceColumns = 256 * 2 ^ view.logCommittedSheets := by
    rw [SizedTable.traceColumns, hs]
  refine Finset.sum_congr rfl fun i _ => congrArg (γ i * ·) ?_
  exact (finCongr hw).sum_comp (fun z => mleAt r
    (fun j => (claims i).weight j z) * committedValuesAt view r d z)

/-- The family is deferred exactly when it is live and the table grows. -/
private theorem deferred_family (h : shape.familyCount.isSome = true) :
    cycleDeferred view shape = some (family h) ↔ view.grows = true := by
  by_cases hg : view.grows = true <;> simp [cycleDeferred, familyDeferred, h, hg]

/-- Some member defers exactly when the family defers. -/
private theorem deferred_isSome :
    (cycleDeferred view shape).isSome = familyDeferred view shape := by
  unfold cycleDeferred
  split <;> simp_all

/-- Only the family member defers, and only when the family defers. -/
private theorem eq_family_of_deferred {m : CycleBatchMember shape.familyCount.isSome}
    (hm : cycleDeferred view shape = some m) :
    ∃ h, m = family h ∧ familyDeferred view shape = true := by
  unfold cycleDeferred at hm
  split at hm
  · exact ⟨_, (Option.some_inj.mp hm).symm, by assumption⟩
  · exact absurd hm (by simp)

/-- **At the true column values each member that does not defer has its polynomial's value at
`r₆` as its term.** -/
private theorem term_eq_eval (x : CycleInput view shape) (θ : CycleCoefficients shape)
    (d : O.Data) (r : Fin L.logT → F128) (m : CycleBatchMember shape.familyCount.isSome)
    (nd : cycleDeferred view shape ≠ some m) :
    m.term x θ r (columnValuesAt view r d) = MvPolynomial.eval r (m.summand view x θ d) := by
  cases m
  case family h =>
    exact (family_terminal view _ _ d r (Bool.not_eq_true _ ▸
      mt (deferred_family view shape h).2 nd)).trans (eval_family d r _ _).symm
  all_goals exact native_term x θ d r _ fun _ h => nomatch h

/-- A combination `∑_i C(a_i) p_i` has degree at most `D` in a variable when each `p_i` does. -/
private theorem degreeOf_sum_C_mul_le {n D : ℕ} {ι : Type} [Fintype ι] (a : ι → F128)
    (p : ι → MvPolynomial (Fin n) F128) (k : Fin n) (h : ∀ i, (p i).degreeOf k ≤ D) :
    (∑ i, MvPolynomial.C (a i) * p i).degreeOf k ≤ D :=
  (MvPolynomial.degreeOf_sum_le k _ _).trans
    (Finset.sup_le fun i _ => (MvPolynomial.degreeOf_C_mul_le _ _ _).trans (h i))

/-- **Each member's polynomial has degree at most `D` in each cycle variable**: the products have
`1 + m_bc`, `1 + m_ram`, two, three and two factors. -/
private theorem summand_degree_le (x : CycleInput view shape) (θ : CycleCoefficients shape)
    (d : O.Data) (m : CycleBatchMember shape.familyCount.isSome) (k : Fin L.logT) :
    (m.summand view x θ d).degreeOf k ≤ cycleDegree L := by
  have three : 3 ≤ cycleDegree L := le_max_left _ _
  have two {fs : List (Fin (2 ^ L.logT) → F128)} (h : fs.length ≤ 3) :
      (onePartProd fs).degreeOf k ≤ cycleDegree L :=
    ((degreeOf_onePartProd_le fs k).trans h).trans three
  cases m with
  | bytecodeRead | ramAddress =>
    refine (degreeOf_onePartProd_le _ k).trans ?_
    simp only [List.length_cons, List.length_ofFn, cycleDegree]
    omega
  | bitsReduction =>
    refine (MvPolynomial.degreeOf_add_le k _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.degreeOf_add_le k _ _).trans (max_le (two (by simp)) (two (by simp)))
    · exact degreeOf_sum_C_mul_le _ _ k fun _ => two (by simp)
  | chunkMirror => exact degreeOf_sum_C_mul_le _ _ k fun _ => two (by simp)
  | family _ =>
    exact degreeOf_sum_C_mul_le _ _ k fun _ => (MvPolynomial.degreeOf_sum_le k _ _).trans
      (Finset.sup_le fun _ _ => two (by simp))

/-- The deferred family's weighted value is `β_F` times its value at `r₆`. -/
private theorem family_value (x : WithValue (CycleInput view shape) (CycleCoefficients shape))
    (d : O.Data) (r : Fin L.logT → F128)
    (β : CycleBatchMember shape.familyCount.isSome → F128) (h : shape.familyCount.isSome = true) :
    β (family h) * MemberWindow.full.idleScale r *
        MvPolynomial.eval r ((family h).summand view x.claims x.value d) =
      familyWeight β * familyGrowthValue view x.claims.family x.value.γF r d := by
  rw [MemberWindow.idleScale_full, mul_one, familyWeight, dite_eq_left_of_eq_true (eq_true h)]
  exact congrArg (β (family h) * ·) (eval_family d r _ _)

/-- **The members of `cycleBatch` satisfy the member facts.** Each member's polynomial has degree
at most `D` in each cycle variable; the claims are the cycle sums by the definition of
`CycleSumsHold`; at the true column values `C = Trace(r₆, ·)` each member that does not defer has
its polynomial's value at `r₆` as its term (the family's only when the table does not grow); and
the deferred family's weighted value is `β_F` times its value at `r₆`, which the endpoint claim
states. -/
theorem cycleBatch_memberFacts : (cycleBatch view shape).MemberFacts where
  degree_le x d m k := summand_degree_le view shape x.claims x.value d m k
  claim_of_pre _ _ h := h
  pre_of_claim _ _ h := h
  honest_term x d r m _ nd := term_eq_eval view shape x.claims x.value d r m nd
  honest_post x d r β _ := by
    refine ⟨fun _ => rfl, Option.isSome_map.trans (Option.isSome_map.trans
      (deferred_isSome view shape)), fun ep hep => ?_⟩
    obtain ⟨m, hm, rfl⟩ := Option.mem_map.mp hep
    obtain ⟨m, hd, rfl⟩ := Option.mem_map.mp hm
    obtain ⟨h, rfl, -⟩ := eq_family_of_deferred view shape hd
    exact family_value view shape x d r β h
  term_of_post x d r β sent residual post m nd := by
    rw [show sent = columnValuesAt view r d from funext post.columns]
    exact term_eq_eval view shape x.claims x.value d r m nd
  residual_of_post x d r β sent residual post m hm := by
    obtain ⟨h, rfl, deferred⟩ := eq_family_of_deferred view shape hm
    obtain ⟨ρ, rfl⟩ := Option.isSome_iff_exists.mp
      (Option.isSome_map.symm.trans (post.deferred.trans deferred))
    have endpoint := post.endpoint _ rfl
    change ρ = familyWeight β * familyGrowthValue view x.claims.family x.value.γF r d at endpoint
    exact congrArg some (endpoint.trans (family_value view shape x d r β h).symm)

/-- **`reduce.cycles` is certified** from the input claims `CycleInputClaims` to the output
claims `CycleOutputClaims` (`cycleReductionStage_pre`, `cycleReductionStage_post`), with the error
of `cycleReductionStage_errBound` and no hypothesis beyond the input claims: from true input
claims every honest run accepts with the true column values and, when the family defers, the true
endpoint; from false input claims an accepting run ends with true output claims only through a
bad draw of `θ` or a bad challenge of the batch. -/
theorem cycleReductionStage_cert : (cycleReductionStage view shape).Cert :=
  Stage.Cert.seq (input := id) (cycleDraw_cert view shape)
    ((cycleBatch view shape).stage_cert (cycleBatch_memberFacts view shape)) fun _ _ => Iff.rfl

end BinaryJoltQed.Piop.Stages
