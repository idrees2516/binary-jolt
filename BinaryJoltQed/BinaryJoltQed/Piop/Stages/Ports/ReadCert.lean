import BinaryJoltQed.Piop.Stages.Memory.ReadCert
import BinaryJoltQed.Piop.Stages.Ports.IndexedHooks

/-!
# `memory.read` with port families is certified

This file proves that `memoryReadPortsStage` is perfectly complete and round-by-round sound with
the error of `memoryReadPortsStage_errBound`, and that without ports it has the claims and the
error of `memoryReadStage`.

The batch needs the member facts. The registers member and the output check are products of
three extensions, as in `Memory/ReadCert.lean`. The RAM member is a sum of three such products:
the native read, the port reads and the protected writes. Their cube sums are
`RamRead⁺(p, r₃) + γ_p P(p, r₃)`, `γ_mem (V(p) + γ_p E(p))` (`sum_portRa_mul_protected`) and
`γ_p Σ_k eq(q, k) C[k] WA(k, p, r₃)`, which sum to the RAM claim after the draws
(`combinedProtectionResidual_eq`).

The draw is the joint draw of `(τ, γ, q, γ_p, γ_mem)`. A false register claim passes through `γ`
with probability at most `1 / |F|`, a false output claim through `τ` with probability at most
`a / |F|`. A false RAM claim leaves the residual `A + γ_p B + γ_mem D + γ_p γ_mem E`, of degree
one in each coefficient. Without a store family `B` is a constant and the residual vanishes with
probability at most `2 / |F|` (`prob_quad_zero`), at most `a / |F|` since `a ≥ 5`. With one,
`B = Σ_k eq(q, k) R[k]` reads the combined protection residual at the writer address `q`, and
`prob_protect_quad_zero` bounds the residual by `(a + 1) / |F|`.

With read hooks indexed by the port input and the bit point (`memoryReadPortsIndexedStage`), the
batch at each input is `readPortsBatch` at that input's hooks, so its member facts are those of
`readPortsBatch` there, and the draw's completeness and bound are the ones above at those hooks.

## Main statements

* `prob_protect_quad_zero`: the degree-two bound with the writer address.
* `readPortsBatch_memberFacts`, `readPortsDraw_cert`, `memoryReadPortsStage_cert`: the batch's
  member facts, the draw and the stage are certified.
* `memoryReadPortsStage_pre_noPorts`, `memoryReadPortsStage_post_noPorts`,
  `memoryReadPortsStage_errBound_noStore`: with no accessor, no writer and no store family the
  stage has the input claims (with `c_mem = 0`), the output claims and the error of
  `memoryReadStage`.
* `readPortsIndexedBatch_memberFacts`, `readPortsIndexedDraw_cert`,
  `memoryReadPortsIndexedStage_cert`: the same with indexed read hooks.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open MvPolynomial (MLE eval)
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (mleAt)
open BinaryJoltQed.Verifier.Transcript (F128)
open scoped ENNReal Matrix

/-! ## Readings of products and sums -/

/-- A two-part reading is linear in the table. -/
private theorem ports_twoPartValue_combo {m n : ℕ} (x : Fin m → F128) (y : Fin n → F128)
    (c₀ c₁ c₂ : F128) (f g h : Fin (2 ^ m) → Fin (2 ^ n) → F128) :
    twoPartValue x y (fun k j => c₀ * f k j + c₁ * g k j + c₂ * h k j) =
      c₀ * twoPartValue x y f + c₁ * twoPartValue x y g + c₂ * twoPartValue x y h := by
  simp only [twoPartValue, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A two-part reading of a product of a scalar, a word table and a cycle table. -/
private theorem twoPartValue_sep {m n : ℕ} (x : Fin m → F128) (y : Fin n → F128) (c : F128)
    (f : Fin (2 ^ m) → F128) (g : Fin (2 ^ n) → F128) :
    twoPartValue x y (fun k j => c * f k * g j) = c * mleAt x f * mleAt y g := by
  simp only [twoPartValue, mleAt]
  rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- A two-part reading of a word table. -/
private theorem twoPartValue_const_right {m n : ℕ} (x : Fin m → F128) (y : Fin n → F128)
    (f : Fin (2 ^ m) → F128) : twoPartValue x y (fun k _ => f k) = mleAt x f := by
  rw [← mleAt_mleAt]
  simp only [mleAt_const]

/-- A two-part reading of a scaled sum is the scaled sum of the readings. -/
private theorem twoPartValue_mul_sum {m n l : ℕ} (x : Fin m → F128) (y : Fin n → F128)
    (c : F128) (f : Fin l → Fin (2 ^ m) → Fin (2 ^ n) → F128) :
    twoPartValue x y (fun k j => c * ∑ i, f i k j) = ∑ i, c * twoPartValue x y (f i) := by
  simp only [twoPartValue, Finset.mul_sum]
  refine ((Finset.sum_congr rfl fun k _ => Finset.sum_comm).trans Finset.sum_comm).trans ?_
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

/-- A three-part reading of a sum is the sum of the readings. -/
private theorem threePartValue_sum {m n l w : ℕ} (x : Fin m → F128) (y : Fin n → F128)
    (z : Fin l → F128) (f : Fin w → Fin (2 ^ m) → Fin (2 ^ n) → Fin (2 ^ l) → F128) :
    threePartValue x y z (fun i j k => ∑ v, f v i j k) = ∑ v, threePartValue x y z (f v) := by
  simp only [threePartValue, Finset.mul_sum]
  exact (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ => Finset.sum_comm))).symm

/-- The port-read sum: `Σ_k Σ_j (c Σ_i R_i) (X + e Y) = c (Σ_i Σ_k Σ_j R_i X + e Σ R_i Y)`. -/
private theorem virtual_sum {m n l : ℕ} (c e : F128) (R : Fin l → Fin m → Fin n → F128)
    (X Y : Fin m → Fin n → F128) :
    ∑ k, ∑ j, (c * ∑ i, R i k j) * (X k j + e * Y k j) =
      c * (∑ i, ∑ k, ∑ j, R i k j * X k j + e * ∑ i, ∑ k, ∑ j, R i k j * Y k j) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
  refine ((Finset.sum_congr rfl fun k _ => Finset.sum_comm).trans Finset.sum_comm).trans ?_
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

/-- The protected-write sum: `Σ_k Σ_j c eq(q, k) eq(r, j) C[k] W(k, p, j)`. -/
private theorem write_sum {m n : ℕ} (c : F128) (q : Fin m → F128) (r : Fin n → F128)
    (p : Fin 6 → F128) (C : Fin (2 ^ m) → F128) (W : Fin (2 ^ m) → Fin 64 → Fin (2 ^ n) → F128) :
    ∑ k, ∑ j, c * eq q (bits k) * eq r (bits j) * C k * mleAt p (fun i => W k i j) =
      c * mleAt q (fun k => C k * twoPartValue p r (W k)) := by
  simp only [mleAt, twoPartValue, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans ?_
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-! ## The degree-two bound with the writer address -/

/-- A uniform field element is zero with probability at most `1 / |F|`. -/
private theorem prob_coord_zero : Pr{let x ← $ᵗ F128}[x = 0] ≤ (Fintype.card F128 : ℝ≥0∞)⁻¹ :=
  prob_affine_zero (fun x : F128 => x) (fun x y t => by simp only [smul_eq_mul, sub_zero])
    fun zero => one_ne_zero (zero 1)

/-- An affine function `c + y E` with `E ≠ 0` vanishes at a uniform `y` with probability at most
`1 / |F|`. -/
private theorem prob_offset_zero (c E : F128) (h : E ≠ 0) :
    Pr{let y ← $ᵗ F128}[c + y * E = 0] ≤ (Fintype.card F128 : ℝ≥0∞)⁻¹ :=
  prob_affine_zero (fun y => c + y * E) (fun x y t => by simp only [smul_eq_mul]; ring)
    fun zero => h (by
      have h0 := zero 0
      have h1 := zero 1
      simp only [zero_mul, add_zero, one_mul] at h0 h1
      rwa [h0, zero_add] at h1)

/-- **The RAM residual with a writer address vanishes with probability at most `(n + 1) / |F|`.**
For the words `k < 2ⁿ`, a table `R` and constants `A`, `D`, `E` not all zero, the residual
`A + x Σ_k eq(q, k) R[k] + y D + x y E` at a uniform `(q, x, y)` vanishes with probability at
most `(n + 1) / |F|`. If `A` or `D` is nonzero, `prob_quad_zero` at each `q` gives `2 / |F|`.
Otherwise the residual is `x (R̃(q) + y E)`, zero only when `x = 0` (probability `1 / |F|`) or
`R̃(q) + y E = 0`, which has probability at most `1 / |F|` when `E ≠ 0` and at most `n / |F|`
when `E = 0` and `R ≠ 0` (`prob_mleAt_eq_zero_le`). The sequential bound, `q` before `(x, y)`,
gives only `(n + 2) / |F|`. -/
theorem prob_protect_quad_zero {n : ℕ} (one : 1 ≤ n) (A D E : F128) (R : Fin (2 ^ n) → F128)
    (h : ¬ (A = 0 ∧ (∀ k, R k = 0) ∧ D = 0 ∧ E = 0)) :
    Pr{let z ← $ᵗ ((Fin n → F128) × F128 × F128)}[
      A + z.2.1 * mleAt z.1 R + z.2.2 * D + z.2.1 * z.2.2 * E = 0] ≤
      ((n + 1 : ℕ) : ℝ≥0∞) / Fintype.card F128 := by
  have inv_le : (Fintype.card F128 : ℝ≥0∞)⁻¹ ≤ (n : ℝ≥0∞) / Fintype.card F128 := by
    rw [← one_div]
    exact ENNReal.div_le_div_right (by exact_mod_cast one) _
  by_cases AD : A = 0 ∧ D = 0
  · obtain ⟨rfl, rfl⟩ := AD
    have RE : ¬ ((∀ k, R k = 0) ∧ E = 0) := fun zero => h ⟨rfl, zero.1, rfl, zero.2⟩
    have split : ((n + 1 : ℕ) : ℝ≥0∞) / Fintype.card F128 =
        (Fintype.card F128 : ℝ≥0∞)⁻¹ + (n : ℝ≥0∞) / Fintype.card F128 := by
      rw [Nat.cast_add, Nat.cast_one, add_comm, ENNReal.add_div, one_div]
    rw [split]
    refine (prEvent_mono _ _ (fun z => z.2.1 = 0 ∨ mleAt z.1 R + z.2.2 * E = 0)
      fun z held => mul_eq_zero.mp (by linear_combination held)).trans
      ((prEvent_or_le _ _ _).trans (add_le_add ?_ ?_))
    · exact SampleableType.prEvent_uniformSample_prod_le_of_forall_fst _ fun _ =>
        (SampleableType.prEvent_uniformSample_fst (fun x : F128 => x = 0)).le.trans
          prob_coord_zero
    · by_cases e : E = 0
      · have nonzero : ¬ ∀ k, R k = 0 := fun zero => RE ⟨zero, e⟩
        refine (prEvent_mono _ _ (fun z => mleAt z.1 R = 0) fun z held => by
          rwa [e, mul_zero, add_zero] at held).trans ?_
        exact (SampleableType.prEvent_uniformSample_fst (fun q => mleAt q R = 0)).le.trans
          (prob_mleAt_eq_zero_le R nonzero)
      · exact SampleableType.prEvent_uniformSample_prod_le_of_forall_fst _ fun q =>
          SampleableType.prEvent_uniformSample_prod_le_of_forall_fst _ fun _ =>
            (prob_offset_zero (mleAt q R) E e).trans inv_le
  · refine SampleableType.prEvent_uniformSample_prod_le_of_forall_fst _ fun q =>
      (prob_quad_zero A (mleAt q R) D E fun zero => AD ⟨zero.1, zero.2.2.1⟩).trans ?_
    exact ENNReal.div_le_div_right (by exact_mod_cast (by omega : 2 ≤ n + 1)) _

/-! ## The members' sums and values -/

section Members

variable {mem : MemoryView} {O : OracleBundle}
  (H : PortMemoryHooks O mem.logKRam mem.logT) (bits : mem.BitTable) (d : O.Data)

/-- **The native RAM part's sum** is `RamRead⁺(p, r₃) + γ_p P(p, r₃)`. -/
private theorem cubeSum_portNative (p : Fin 6 → F128) (r₃ : Fin mem.logT → F128)
    (γp : F128) :
    Hosted.cubeSum (∏ i, MLE (twoPart (readPortRamFactors H bits d p r₃ γp i))) =
      twoPartValue p r₃ (readPortRamRead H bits d) +
        γp * twoPartValue p r₃ (mem.protectedResidual bits) := by
  refine (cubeSum_prod_MLE _).trans ((sum_twoPart fun k j =>
    ∏ i, readPortRamFactors H bits d p r₃ γp i k j).trans ?_)
  simp only [Fin.prod_univ_three]
  refine (read_sum p r₃ (fun k j => Tables.ramRa mem.widths (bitsField bits) k j)
    (readPortProtected H bits d γp)).trans ?_
  simp only [twoPartValue, readPortProtected, readPortRamRead, MemoryView.protectedResidual,
    mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  refine congrArg₂ (· + ·) rfl ?_
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => by ring

/-- The protected state at the bit point is the state plus `γ_p C[k] Store[j] Inc(p, j)`. -/
private theorem mleAt_readPortProtected (p : Fin 6 → F128) (γp : F128)
    (k : Fin (2 ^ mem.logKRam)) (j : Fin (2 ^ mem.logT)) :
    (mleAt p fun i => readPortProtected H bits d γp k i j) =
      (mleAt p fun i => readPortRam H bits d k i j) +
        γp * (Tables.protectedMask mem.protectedWords k *
          Tables.store mem.widths (bitsField bits) mem.pub j *
            mleAt p fun i => Tables.incTable (bitsField bits) i j) := by
  simp only [readPortProtected]
  rw [mleAt_add, mleAt_const_mul]
  ring

/-- **The port-read part's sum** is `γ_mem (V(p) + γ_p E(p))`. -/
private theorem cubeSum_portVirtual (p : Fin 6 → F128) (γp γmem : F128) :
    Hosted.cubeSum (∏ i, MLE (twoPart (readVirtualFactors H bits d p γp γmem i))) =
      γmem * (readVirtualRead H bits d p + γp * readOverlap H bits d p) := by
  refine (cubeSum_prod_MLE _).trans ((sum_twoPart fun k j =>
    ∏ i, readVirtualFactors H bits d p γp γmem i k j).trans ?_)
  simp only [Fin.prod_univ_two, readVirtualFactors, Matrix.cons_val_zero, Matrix.cons_val_one,
    mleAt_readPortProtected]
  rw [readOverlap, ← sum_portRa_mul_protected]
  exact virtual_sum γmem γp (fun i => H.portRa i d) _ _

/-- **The protected-write part's sum** is `γ_p Σ_k eq(q, k) C[k] WA(k, p, r₃)`. -/
private theorem cubeSum_portWrite (p : Fin 6 → F128) (r₃ : Fin mem.logT → F128) (γp : F128)
    (q : Fin mem.logKRam → F128) :
    Hosted.cubeSum (∏ i, MLE (twoPart (readWriteFactors H d p r₃ γp q i))) =
      γp * mleAt q (fun k => Tables.protectedMask mem.protectedWords k *
        twoPartValue p r₃ (H.portWrites d k)) := by
  refine (cubeSum_prod_MLE _).trans ((sum_twoPart fun k j =>
    ∏ i, readWriteFactors H d p r₃ γp q i k j).trans ?_)
  simp only [Fin.prod_univ_three]
  exact write_sum γp q r₃ p _ (H.portWrites d)

/-- **The coefficient of `γ_p` from the native and the write parts** is `B`. -/
private theorem protection_sum (p : Fin 6 → F128) (r₃ : Fin mem.logT → F128) (γp : F128) :
    (hasStore : Bool) → (q : Fin (cond hasStore mem.logKRam 0) → F128) →
      γp * twoPartValue p r₃ (mem.protectedResidual bits) +
          Hosted.cubeSum (readWriteSummand H d p r₃ γp hasStore q) =
        γp * readProtectionValue H bits d p r₃ hasStore q
  | false, _ => by
    simp only [readWriteSummand, readProtectionValue, Hosted.cubeSum, map_zero,
      Finset.sum_const_zero, add_zero]
  | true, q => by
    have residual : readProtectionResidual H bits d p r₃ = fun k =>
        twoPartValue p r₃ (mem.protectedResidual bits) +
          Tables.protectedMask mem.protectedWords k * twoPartValue p r₃ (H.portWrites d k) :=
      funext fun k => combinedProtectionResidual_eq H _ _ d p r₃ k
    simp only [readWriteSummand, readProtectionValue]
    rw [cubeSum_portWrite, residual]
    show _ = γp * mleAt (n := mem.logKRam) q _
    rw [mleAt_add, mleAt_const]
    ring

/-- **The RAM member's sum** is the RAM claim after the draws,
`RamRead⁺(p, r₃) + γ_p B + γ_mem (V(p) + γ_p E(p))`. -/
private theorem cubeSum_portRam (hasStore : Bool)
    (x : WithValue (ReadPortsInput mem H.readsVirtually)
      (ReadPortsDraws mem H.readsVirtually hasStore)) :
    Hosted.cubeSum (readPortsSummand H hasStore x bits d .ram) =
      twoPartValue x.claims.base.p x.claims.base.r₃ (readPortRamRead H bits d) +
        x.value.γp * readProtectionValue H bits d x.claims.base.p x.claims.base.r₃ hasStore
          x.value.q +
        x.value.γmem * (readVirtualRead H bits d x.claims.base.p +
          x.value.γp * readOverlap H bits d x.claims.base.p) := by
  refine ((cubeSum_add (n := mem.logKRam + mem.logT) _ _).trans
    (congrArg (· + _) (cubeSum_add _ _))).trans ?_
  rw [cubeSum_portNative, cubeSum_portVirtual, ← protection_sum H bits d _ _ _ hasStore x.value.q]
  ring

/-- **The registers member's sum** is `γ₀ Rs1(p, r₃) + γ₁ Rs2(p, r₃) + γ₂ RdPre(p, r₃)`. -/
private theorem cubeSum_portRegisters (p : Fin 6 → F128) (r₃ : Fin mem.logT → F128)
    (γ : Fin 3 → F128) :
    Hosted.cubeSum (∏ i, MLE (twoPart (mem.registersFactors bits p r₃ γ i))) =
      γ 0 * twoPartValue p r₃ (Tables.rs1 mem.widths (bitsField bits) mem.pub) +
        γ 1 * twoPartValue p r₃ (Tables.rs2 mem.widths (bitsField bits) mem.pub) +
        γ 2 * twoPartValue p r₃ (Tables.rdPre mem.widths (bitsField bits) mem.pub) := by
  let table := bitsField bits
  refine (cubeSum_prod_MLE _).trans ((sum_twoPart fun k j =>
    ∏ i, mem.registersFactors bits p r₃ γ i k j).trans ?_)
  simp only [Fin.prod_univ_three]
  exact (read_sum p r₃ (fun k j =>
      γ 0 * Tables.rs1Ra mem.widths table mem.pub k j +
        γ 1 * Tables.rs2Ra mem.widths table mem.pub k j +
        γ 2 * Tables.rdWa mem.widths table mem.pub k j)
      (Tables.regVal mem.widths table mem.pub)).trans
    (combined_reads p r₃ γ (Tables.rs1Ra mem.widths table mem.pub)
      (Tables.rs2Ra mem.widths table mem.pub)
      (Tables.rdWa mem.widths table mem.pub)
      (Tables.regVal mem.widths table mem.pub))

/-- **The output check's sum** is `Σ_k eq(τ, k) IoMask(k) (RamFinal⁺(k, p) + ValIo(k, p))`. -/
private theorem cubeSum_portOutput (p : Fin 6 → F128) (τ : Fin mem.logKRam → F128) :
    Hosted.cubeSum (∏ i, MLE (onePart (readPortOutputFactors H bits d p τ i))) =
      mleAt τ (readPortOutputResidual H bits d p) := by
  refine (cubeSum_prod_MLE _).trans ((sum_onePart fun k =>
    ∏ i, readPortOutputFactors H bits d p τ i k).trans ?_)
  simp only [Fin.prod_univ_three]
  exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _

/-- **The registers member at a point** with register part `A` and cycle part `R`. -/
private theorem eval_portRegisters (p : Fin 6 → F128) (r₃ : Fin mem.logT → F128)
    (γ : Fin 3 → F128) (u : Fin (5 + mem.logT) → F128) (A : Fin 5 → F128)
    (R : Fin mem.logT → F128) (low : ∀ i, u (Fin.castAdd mem.logT i) = A i)
    (high : ∀ i, u (Fin.natAdd 5 i) = R i) :
    eval u (∏ i, MLE (twoPart (mem.registersFactors bits p r₃ γ i))) =
      eq r₃ R * (γ 0 * twoPartValue A R
            (Tables.rs1Ra mem.widths (bitsField bits) mem.pub) +
          γ 1 * twoPartValue A R (Tables.rs2Ra mem.widths (bitsField bits) mem.pub) +
          γ 2 * twoPartValue A R (Tables.rdWa mem.widths (bitsField bits) mem.pub)) *
        threePartValue A p R (Tables.regVal mem.widths (bitsField bits) mem.pub) := by
  let table := bitsField bits
  have point (i) : eval u (MLE (twoPart (mem.registersFactors bits p r₃ γ i))) =
      twoPartValue A R (mem.registersFactors bits p r₃ γ i) :=
    (eval_MLE_twoPart _ u).trans
      (congrArg₂ (fun a b => twoPartValue a b _) (funext low) (funext high))
  rw [eval_prod_MLE]
  simp only [Fin.prod_univ_three, point]
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·)
    ((twoPartValue_const_left A R fun j => eq r₃ (Protocol.bits j)).trans (mleAt_eq R _))
    (ports_twoPartValue_combo A R _ _ _ (Tables.rs1Ra mem.widths table mem.pub)
      (Tables.rs2Ra mem.widths table mem.pub)
      (Tables.rdWa mem.widths table mem.pub)))
    (twoPartValue_mleAt A p R (Tables.regVal mem.widths table mem.pub))

/-- **The native RAM part at a point** `u`: `eq(r₃, R) RamRa(A, R) RamVal⁺_{γ_p}(A, p, R)`. -/
private theorem eval_portNative (p : Fin 6 → F128) (r₃ : Fin mem.logT → F128) (γp : F128)
    (u : Fin (mem.logKRam + mem.logT) → F128) :
    eval u (∏ i, MLE (twoPart (readPortRamFactors H bits d p r₃ γp i))) =
      eq r₃ (fun i => u (Fin.natAdd mem.logKRam i)) *
        twoPartValue (fun i => u (Fin.castAdd mem.logT i))
          (fun i => u (Fin.natAdd mem.logKRam i))
          (Tables.ramRa mem.widths (bitsField bits)) *
        threePartValue (fun i => u (Fin.castAdd mem.logT i)) p
          (fun i => u (Fin.natAdd mem.logKRam i)) (readPortProtected H bits d γp) := by
  rw [eval_prod_MLE]
  simp only [Fin.prod_univ_three, eval_MLE_twoPart]
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·)
    ((twoPartValue_const_left _ _ fun j => eq r₃ (Protocol.bits j)).trans (mleAt_eq _ _)) rfl)
    (twoPartValue_mleAt _ p _ _)

/-- **The port-read part at a point** `u`: `(Σ_i γ_mem RA_i(A, R)) RamVal⁺_{γ_p}(A, p, R)`. -/
private theorem eval_portVirtual (p : Fin 6 → F128) (γp γmem : F128)
    (u : Fin (mem.logKRam + mem.logT) → F128) :
    eval u (∏ i, MLE (twoPart (readVirtualFactors H bits d p γp γmem i))) =
      (∑ i, γmem * twoPartValue (fun i => u (Fin.castAdd mem.logT i))
          (fun i => u (Fin.natAdd mem.logKRam i)) (H.portRa i d)) *
        threePartValue (fun i => u (Fin.castAdd mem.logT i)) p
          (fun i => u (Fin.natAdd mem.logKRam i)) (readPortProtected H bits d γp) := by
  rw [eval_prod_MLE]
  simp only [Fin.prod_univ_two, eval_MLE_twoPart]
  exact congrArg₂ (· * ·) (twoPartValue_mul_sum _ _ γmem fun i => H.portRa i d)
    (twoPartValue_mleAt _ p _ _)

/-- **The protected-write part at a point** `u`:
`eq(r₃, R) γ_p eq(q, A) C̃(A) Σ_w WA_w(A, p, R)`. -/
private theorem eval_portWrite (p : Fin 6 → F128) (r₃ : Fin mem.logT → F128) (γp : F128)
    (q : Fin mem.logKRam → F128) (u : Fin (mem.logKRam + mem.logT) → F128) :
    eval u (∏ i, MLE (twoPart (readWriteFactors H d p r₃ γp q i))) =
      eq r₃ (fun i => u (Fin.natAdd mem.logKRam i)) *
        (γp * eq q (fun i => u (Fin.castAdd mem.logT i)) *
          mleAt (fun i => u (Fin.castAdd mem.logT i))
            (Tables.protectedMask mem.protectedWords)) *
        ∑ w, threePartValue (fun i => u (Fin.castAdd mem.logT i)) p
          (fun i => u (Fin.natAdd mem.logKRam i)) (H.portWa w d) := by
  rw [eval_prod_MLE]
  simp only [Fin.prod_univ_three, eval_MLE_twoPart]
  have first := twoPartValue_sep (fun i => u (Fin.castAdd mem.logT i))
    (fun i => u (Fin.natAdd mem.logKRam i)) γp (fun k => eq q (Protocol.bits k))
    (fun j => eq r₃ (Protocol.bits j))
  rw [mleAt_eq, mleAt_eq] at first
  refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) first
    (twoPartValue_const_right _ _ (Tables.protectedMask mem.protectedWords)))
    ((twoPartValue_mleAt _ p _ (H.portWrites d)).trans
      (threePartValue_sum _ p _ fun w => H.portWa w d))).trans ?_
  ring

/-- **The protected-write part at a point is its term at the true `port_wa`.** -/
private theorem eval_portWriteSummand (p : Fin 6 → F128) (r₃ : Fin mem.logT → F128)
    (γp : F128) (u : Fin (mem.logKRam + mem.logT) → F128) :
    (hasStore : Bool) → (q : Fin (cond hasStore mem.logKRam 0) → F128) →
      eval u (readWriteSummand H d p r₃ γp hasStore q) =
        readWriteTerm H r₃ γp (fun i => u (Fin.castAdd mem.logT i))
          (fun i => u (Fin.natAdd mem.logKRam i)) hasStore q
          (readHonestWa H d p (fun i => u (Fin.castAdd mem.logT i))
            (fun i => u (Fin.natAdd mem.logKRam i)) hasStore)
  | false, _ => map_zero _
  | true, q => eval_portWrite H d p r₃ γp q u

/-- **The RAM member at a point** `u` is its term at the true openings. -/
private theorem eval_portRam (p : Fin 6 → F128) (r₃ : Fin mem.logT → F128) (γp γmem : F128)
    (hasStore : Bool) (q : Fin (cond hasStore mem.logKRam 0) → F128)
    (u : Fin (mem.logKRam + mem.logT) → F128) :
    eval u (∏ i, MLE (twoPart (readPortRamFactors H bits d p r₃ γp i)) +
        ∏ i, MLE (twoPart (readVirtualFactors H bits d p γp γmem i)) +
        readWriteSummand H d p r₃ γp hasStore q) =
      eq r₃ (fun i => u (Fin.natAdd mem.logKRam i)) *
          twoPartValue (fun i => u (Fin.castAdd mem.logT i))
            (fun i => u (Fin.natAdd mem.logKRam i))
            (Tables.ramRa mem.widths (bitsField bits)) *
          threePartValue (fun i => u (Fin.castAdd mem.logT i)) p
            (fun i => u (Fin.natAdd mem.logKRam i)) (readPortProtected H bits d γp) +
        (∑ i, γmem * twoPartValue (fun i => u (Fin.castAdd mem.logT i))
            (fun i => u (Fin.natAdd mem.logKRam i)) (H.portRa i d)) *
          threePartValue (fun i => u (Fin.castAdd mem.logT i)) p
            (fun i => u (Fin.natAdd mem.logKRam i)) (readPortProtected H bits d γp) +
        readWriteTerm H r₃ γp (fun i => u (Fin.castAdd mem.logT i))
          (fun i => u (Fin.natAdd mem.logKRam i)) hasStore q
          (readHonestWa H d p (fun i => u (Fin.castAdd mem.logT i))
            (fun i => u (Fin.natAdd mem.logKRam i)) hasStore) := by
  rw [map_add, map_add, eval_portNative, eval_portVirtual, eval_portWriteSummand]

/-- **The output check at a point** `u` of the address rounds. -/
private theorem eval_portOutput (p : Fin 6 → F128) (τ : Fin mem.logKRam → F128)
    (u : Fin mem.logKRam → F128) :
    eval u (∏ i, MLE (onePart (readPortOutputFactors H bits d p τ i))) =
      eq τ u * mleAt u (Tables.ioMask mem.widths mem.pub) *
        (twoPartValue u p
            (portRamFinal H (Tables.ramFinal mem.widths (bitsField bits) mem.pub) d) +
          twoPartValue u p (Tables.valIo mem.widths mem.pub)) := by
  rw [eval_prod_MLE]
  simp only [Fin.prod_univ_three, eval_MLE_onePart]
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (mleAt_eq u τ) rfl)
    ((congrArg (mleAt u) (funext fun k => mleAt_add p _ _)).trans
      ((mleAt_add u _ _).trans (congrArg₂ (· + ·) (mleAt_mleAt u p _) (mleAt_mleAt u p _))))

/-- The protected-write part has degree at most three in each variable. -/
private theorem degreeOf_readWriteSummand_le (p : Fin 6 → F128) (r₃ : Fin mem.logT → F128)
    (γp : F128) (k : Fin (mem.logKRam + mem.logT)) :
    (hasStore : Bool) → (q : Fin (cond hasStore mem.logKRam 0) → F128) →
      (readWriteSummand H d p r₃ γp hasStore q).degreeOf k ≤ 3
  | false, _ => (MvPolynomial.degreeOf_zero k).trans_le (Nat.zero_le 3)
  | true, _ => (degreeOf_prod_MLE_le _ k).trans (Fintype.card_fin 3).le

end Members

/-! ## The batch -/

section Batch

variable {mem : MemoryView} {O : OracleBundle}
  (H : PortMemoryHooks O mem.logKRam mem.logT) (hasStore : Bool)
  (bitsOf : O.Data → mem.BitTable)

/-- The honest values give each member its value at the batch point as its term. -/
private theorem readPorts_term_honest
    (x : WithValue (ReadPortsInput mem H.readsVirtually)
      (ReadPortsDraws mem H.readsVirtually hasStore)) (d : O.Data)
    (r : Fin (mem.logKRam + mem.logT) → F128) (m : ReadMember) :
    let B := readPortsBatch H hasStore bitsOf
    B.term x (B.points x r) (B.honestSent x (B.points x r) d) m = B.memberValue x d r m := by
  intro B
  cases m with
  | registers =>
    have five : 5 ≤ mem.logKRam := mem.ramFive
    exact (eval_portRegisters (bitsOf d) x.claims.base.p x.claims.base.r₃ x.value.γ
      ((ReadMember.window mem .registers).point r)
      (mem.registerPoint fun i => r (Fin.castAdd mem.logT i))
      (fun i => r (Fin.natAdd mem.logKRam i)) (fun i => congrArg r (Fin.ext rfl))
      (fun i => congrArg r (Fin.ext
        (show mem.logKRam - 5 + (5 + i.val) = mem.logKRam + i.val by omega)))).symm
  | ram =>
    exact (eval_portRam H (bitsOf d) d x.claims.base.p x.claims.base.r₃ x.value.γp x.value.γmem
      hasStore x.value.q ((ReadMember.window mem .ram).point r)).symm
  | output =>
    have point : (ReadMember.window mem .output).point r =
        fun i => r (Fin.castAdd mem.logT i) :=
      funext fun i => congrArg r (Fin.ext (Nat.zero_add _))
    refine Eq.trans ?_ (congrArg
      (fun u => eval u (readPortsSummand H hasStore x (bitsOf d) d .output)) point).symm
    exact (eval_portOutput H (bitsOf d) d _ _ _).symm

/-- **The members of `readPortsBatch` satisfy `MemberFacts`.** No member defers, and true output
claims say that the sent values are the true openings. Each member has degree at most three in
each variable, its sum over the cube is its claim after the draws, and at the batch point it is
its term at the true openings. -/
theorem readPortsBatch_memberFacts : (readPortsBatch H hasStore bitsOf).MemberFacts :=
  .ofHonest _ rfl
    (fun x d => ⟨fun pre m => by
        cases m
        exacts [pre.registers.trans (cubeSum_portRegisters (bitsOf d) _ _ _).symm,
          pre.ram.trans (cubeSum_portRam H (bitsOf d) d hasStore x).symm,
          pre.output.symm.trans (cubeSum_portOutput H (bitsOf d) d _ _).symm],
      fun h => ⟨(h .registers).trans (cubeSum_portRegisters (bitsOf d) _ _ _),
        (h .ram).trans (cubeSum_portRam H (bitsOf d) d hasStore x),
        ((h .output).trans (cubeSum_portOutput H (bitsOf d) d _ _)).symm⟩⟩)
    (fun _ _ _ _ _ _ => ReadPortsValues.ext_iff)
    (fun x d m k => by
      cases m
      · exact (degreeOf_prod_MLE_le _ k).trans (Fintype.card_fin 3).le
      · exact (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le
          ((MvPolynomial.degreeOf_add_le _ _ _).trans (max_le
            ((degreeOf_prod_MLE_le _ k).trans (Fintype.card_fin 3).le)
            ((degreeOf_prod_MLE_le _ k).trans
              ((Fintype.card_fin 2).le.trans (by norm_num : 2 ≤ 3)))))
          (degreeOf_readWriteSummand_le H d _ _ _ k hasStore x.value.q))
      · exact (degreeOf_prod_MLE_le _ k).trans (Fintype.card_fin 3).le)
    (readPorts_term_honest H hasStore bitsOf)

end Batch

/-! ## The draw and the stage -/

section Block

variable {mem : MemoryView} {O : OracleBundle}
  (H : PortMemoryHooks O mem.logKRam mem.logT) (hasStore : Bool)
  (bitsOf : O.Data → mem.BitTable)

/-- A true protection claim makes the coefficient `B` zero at every writer address. -/
private theorem readProtectionValue_eq_zero (bits : mem.BitTable) (d : O.Data)
    (p : Fin 6 → F128) (r₃ : Fin mem.logT → F128) :
    (hasStore : Bool) → (q : Fin (cond hasStore mem.logKRam 0) → F128) →
      ReadProtectionHolds H bits d p r₃ hasStore →
        readProtectionValue H bits d p r₃ hasStore q = 0
  | false, _, h => h
  | true, q, h => (congrArg (mleAt q) (funext h)).trans (mleAt_const q 0)

/-- Without a virtual reader there is no accessor. -/
private theorem noReads_of_readsVirtually (h : H.readsVirtually = false) : H.accessors = 0 :=
  of_decide_eq_false h |> not_not.mp

/-- A sum over the fold's coordinates is zero without a virtual reader. -/
private theorem sum_cond_false {virtual : Bool} (h : virtual = false)
    (f : Fin (cond virtual 1 0) → F128) : ∑ i, f i = 0 := by
  subst h
  exact Finset.sum_empty

/-- Without accessors the virtual read is zero. -/
private theorem readVirtualRead_noReads (bits : mem.BitTable) (d : O.Data)
    (noReads : H.accessors = 0) (p : Fin 6 → F128) : readVirtualRead H bits d p = 0 :=
  Finset.sum_eq_zero fun i _ => absurd i.isLt (by omega)

/-- Without accessors the overlap is zero. -/
private theorem readOverlap_noReads (bits : mem.BitTable) (d : O.Data)
    (noReads : H.accessors = 0) (p : Fin 6 → F128) : readOverlap H bits d p = 0 := by
  have empty (f : Fin H.accessors → F128) : ∑ i, f i = 0 :=
    Finset.sum_eq_zero fun i _ => absurd i.isLt (by omega)
  refine (Finset.sum_eq_zero fun j _ =>
    (congrArg (mleAt p) (funext fun bit => ?_)).trans (mleAt_const p 0) :
      portOverlapValue H _ _ _ d p = 0)
  show (∑ i, _) * _ * _ = 0
  rw [empty, zero_mul, zero_mul]

/-- **The fold `γ_mem` drawn only with a virtual reader.** A bound for the residual
`A + x B(q) + y D + x y E` at a uniform `(q, x, y)` holds at the uniform `(q, x, γ_mem)`, where
`γ_mem` is one coordinate when `virtual` and zero otherwise, provided `D = E = 0` without
`virtual`. -/
private theorem prob_fold_quad_le {virtual : Bool} {Q : Type} [SampleableType Q] (A D E : F128)
    (B : Q → F128) (ε : ℝ≥0∞)
    (h : Pr{let z ← $ᵗ (Q × F128 × F128)}[
      A + z.2.1 * B z.1 + z.2.2 * D + z.2.1 * z.2.2 * E = 0] ≤ ε)
    (absent : virtual = false → D = 0 ∧ E = 0) :
    Pr{let z ← $ᵗ (Q × F128 × (Fin (cond virtual 1 0) → F128))}[
      A + z.2.1 * B z.1 + (∑ i, z.2.2 i) * D + z.2.1 * (∑ i, z.2.2 i) * E = 0] ≤ ε := by
  cases virtual with
  | true =>
    show Pr{let z ← $ᵗ (Q × F128 × (Fin 1 → F128))}[
      A + z.2.1 * B z.1 + (∑ i, z.2.2 i) * D + z.2.1 * (∑ i, z.2.2 i) * E = 0] ≤ ε
    simp only [Fin.sum_univ_one]
    exact (SampleableType.prEvent_uniformSample_equiv ((Equiv.refl Q).prodCongr
      ((Equiv.refl F128).prodCongr (Equiv.funUnique (Fin 1) F128)))
        (fun z : Q × F128 × F128 => A + z.2.1 * B z.1 + z.2.2 * D + z.2.1 * z.2.2 * E = 0)).le.trans
      h
  | false =>
    obtain ⟨rfl, rfl⟩ := absent rfl
    have drop (β : Type) [SampleableType β] :
        Pr{let z ← $ᵗ (Q × F128 × β)}[A + z.2.1 * B z.1 = 0] =
          Pr{let w ← $ᵗ (Q × F128)}[A + w.2 * B w.1 = 0] :=
      (SampleableType.prEvent_uniformSample_equiv (Equiv.prodAssoc Q F128 β).symm
        (fun w => A + w.1.2 * B w.1.1 = 0)).trans
        (SampleableType.prEvent_uniformSample_fst (fun w : Q × F128 => A + w.2 * B w.1 = 0))
    simp only [mul_zero, add_zero] at h ⊢
    exact ((drop _).trans (drop F128).symm).le.trans h

/-- **A false RAM claim passes the joint draw of `(q, γ_p, γ_mem)`** with probability at most
`(a + [store]) / |F|`: `prob_quad_zero` without a store family (`2 ≤ a`), and
`prob_protect_quad_zero` with one. -/
private theorem readPortsRam_bound (x : ReadPortsInput mem H.readsVirtually)
    (bits : mem.BitTable) (d : O.Data) (τ : Fin mem.logKRam → F128) (γ : Fin 3 → F128)
    (ram : ¬ (x.base.ramReadValue = twoPartValue x.base.p x.base.r₃ (readPortRamRead H bits d) ∧
      x.cMem = readVirtualRead H bits d x.base.p ∧ readOverlap H bits d x.base.p = 0 ∧
      ReadProtectionHolds H bits d x.base.p x.base.r₃ hasStore)) :
    Pr{let z ← $ᵗ ((Fin (cond hasStore mem.logKRam 0) → F128) × F128 ×
        (Fin (cond H.readsVirtually 1 0) → F128))}[
      PortSumsHold H hasStore ⟨x, ⟨τ, γ, z.1, z.2.1, z.2.2⟩⟩ bits d] ≤
      ((mem.logKRam + hasStore.toNat : ℕ) : ℝ≥0∞) / Fintype.card F128 := by
  have five : 5 ≤ mem.logKRam := mem.ramFive
  obtain ⟨A, hA⟩ : ∃ A, A = twoPartValue x.base.p x.base.r₃ (readPortRamRead H bits d) -
      x.base.ramReadValue := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = readVirtualRead H bits d x.base.p - x.cMem := ⟨_, rfl⟩
  have nonzero (B : Prop) (zero : A = 0 ∧ B ∧ D = 0 ∧ readOverlap H bits d x.base.p = 0)
      (protection : B → ReadProtectionHolds H bits d x.base.p x.base.r₃ hasStore) : False :=
    ram ⟨(sub_eq_zero.mp (hA.symm.trans zero.1)).symm,
      (sub_eq_zero.mp (hD.symm.trans zero.2.2.1)).symm, zero.2.2.2, protection zero.2.1⟩
  have absent (h : H.readsVirtually = false) : D = 0 ∧ readOverlap H bits d x.base.p = 0 := by
    have noReads := noReads_of_readsVirtually H h
    refine ⟨?_, readOverlap_noReads H bits d noReads x.base.p⟩
    rw [hD, readVirtualRead_noReads H bits d noReads, ReadPortsInput.cMem,
      sum_cond_false h, sub_zero]
  have fold := prob_fold_quad_le (Q := Fin (cond hasStore mem.logKRam 0) → F128)
    (virtual := H.readsVirtually) A D (readOverlap H bits d x.base.p)
    (readProtectionValue H bits d x.base.p x.base.r₃ hasStore)
    (((mem.logKRam + hasStore.toNat : ℕ) : ℝ≥0∞) / Fintype.card F128) ?_ absent
  · refine le_trans (prEvent_mono _ _ _ fun z h => ?_) fold
    have sum := h.ram
    dsimp only [ReadPortsDraws.γmem] at sum ⊢
    linear_combination (-1 : F128) * sum + hA + (∑ i, z.2.2 i) * hD
  cases hasStore with
  | false =>
    refine SampleableType.prEvent_uniformSample_prod_le_of_forall_fst _ fun q =>
      (prob_quad_zero A (twoPartValue x.base.p x.base.r₃ (mem.protectedResidual bits)) D _
        fun zero => nonzero _ zero id).trans ?_
    exact ENNReal.div_le_div_right (by exact_mod_cast (by omega : 2 ≤ mem.logKRam + 0)) _
  | true =>
    exact prob_protect_quad_zero (by omega) A D _
      (readProtectionResidual H bits d x.base.p x.base.r₃) fun zero => nonzero _ zero id

/-- One bad register, RAM or output claim makes the claims after the draws true with probability
at most `(a + [store]) / |F|`. -/
private theorem readPortsDraw_bound (x : ReadPortsInput mem H.readsVirtually)
    (bits : mem.BitTable) (d : O.Data) (bad : ¬ PortInputHolds H hasStore x bits d) :
    Pr{let drawn ← $ᵗ (ReadPortsDraws mem H.readsVirtually hasStore)}[
      PortSumsHold H hasStore ⟨x, drawn⟩ bits d] ≤
        ((mem.logKRam + hasStore.toNat : ℕ) : ℝ≥0∞) / Fintype.card F128 := by
  have five : 5 ≤ mem.logKRam := mem.ramFive
  have small : (Fintype.card F128 : ℝ≥0∞)⁻¹ ≤
      ((mem.logKRam + hasStore.toNat : ℕ) : ℝ≥0∞) / Fintype.card F128 := by
    rw [← one_div]
    exact ENNReal.div_le_div_right
      (by exact_mod_cast (by omega : 1 ≤ mem.logKRam + hasStore.toNat)) _
  have widen : (mem.logKRam : ℝ≥0∞) / Fintype.card F128 ≤
      ((mem.logKRam + hasStore.toNat : ℕ) : ℝ≥0∞) / Fintype.card F128 :=
    ENNReal.div_le_div_right
      (by exact_mod_cast (by omega : mem.logKRam ≤ mem.logKRam + hasStore.toNat)) _
  rw [← SampleableType.prEvent_uniformSample_equiv
    (ReadPortsDraws.equiv mem hasStore H.readsVirtually)]
  let reads : Fin 3 → F128 := ![x.base.rs1Value, x.base.rs2Value, x.base.rdPreValue]
  let values : Fin 3 → F128 := ![
    twoPartValue x.base.p x.base.r₃ (Tables.rs1 mem.widths (bitsField bits) mem.pub),
    twoPartValue x.base.p x.base.r₃ (Tables.rs2 mem.widths (bitsField bits) mem.pub),
    twoPartValue x.base.p x.base.r₃
      (Tables.rdPre mem.widths (bitsField bits) mem.pub)]
  by_cases registers : reads = values
  · by_cases ram : x.base.ramReadValue =
        twoPartValue x.base.p x.base.r₃ (readPortRamRead H bits d) ∧
      x.cMem = readVirtualRead H bits d x.base.p ∧ readOverlap H bits d x.base.p = 0 ∧
      ReadProtectionHolds H bits d x.base.p x.base.r₃ hasStore
    · have outputs : ¬ ∀ k, readPortOutputResidual H bits d x.base.p k = 0 :=
        fun outputs => bad ⟨congrFun registers 0, congrFun registers 1, congrFun registers 2,
          ram.1, ram.2.1, ram.2.2.1, ram.2.2.2, outputs⟩
      refine (prEvent_mono _ _ _ fun y h =>
        (h.output : mleAt y.1 (readPortOutputResidual H bits d x.base.p) = 0)).trans ?_
      exact ((SampleableType.prEvent_uniformSample_fst
        (fun τ => mleAt τ (readPortOutputResidual H bits d x.base.p) = 0)).le.trans
          (prob_mleAt_eq_zero_le _ outputs)).trans widen
    · exact SampleableType.prEvent_uniformSample_prod_le_of_forall_fst _ fun τ =>
        SampleableType.prEvent_uniformSample_prod_le_of_forall_fst _ fun γ =>
          readPortsRam_bound H hasStore x bits d τ γ ram
  · refine SampleableType.prEvent_uniformSample_prod_le_of_forall_fst _ fun _ => ?_
    refine (prEvent_mono _ _ _ fun y h => (show y.1 ⬝ᵥ reads = y.1 ⬝ᵥ values by
      rw [dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
      exact h.registers)).trans ?_
    exact ((SampleableType.prEvent_uniformSample_fst
      (fun γ => γ ⬝ᵥ reads = γ ⬝ᵥ values)).le.trans
        (prob_dot_eq reads values registers)).trans small

/-- True input claims give the claims after the draws at every draw: the register sums by
linearity in `γ`, the RAM claim since the protection coefficient `B` and the overlap vanish, and
the output check since its residual vanishes at every word. -/
private theorem readPortsDraw_complete (x : ReadPortsInput mem H.readsVirtually)
    (bits : mem.BitTable) (d : O.Data) (drawn : ReadPortsDraws mem H.readsVirtually hasStore)
    (h : PortInputHolds H hasStore x bits d) : PortSumsHold H hasStore ⟨x, drawn⟩ bits d := by
  refine ⟨?_, ?_, ?_⟩
  · exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg (_ * ·) h.rs1)
      (congrArg (_ * ·) h.rs2)) (congrArg (_ * ·) h.rdPre)
  · have zero := readProtectionValue_eq_zero H bits d x.base.p x.base.r₃ hasStore drawn.q
      h.protection
    dsimp only
    linear_combination h.ramRead + drawn.γmem * h.cMem - drawn.γp * zero -
      drawn.γmem * drawn.γp * h.overlap
  · exact (congrArg (mleAt drawn.τ) (funext h.outputs)).trans (mleAt_const drawn.τ 0)

/-- **The joint draw is certified beside any claim it does not touch**, with error
`(a + [store]) / |F|`: for a claim `I` about the native input claims and the data, true input
claims and `I` give the claims after the draws and `I` at every draw, and from false ones the
draw makes them true with probability at most that. -/
theorem readPortsDrawBeside_cert (I : ReadInput mem → O.Data → Prop) :
    (drawStage (ReadPortsDraws mem H.readsVirtually hasStore)
      (fun x d => PortInputHolds H hasStore x (bitsOf d) d ∧ I x.base d)
      (fun x d => PortSumsHold H hasStore x (bitsOf d) d ∧ I x.claims.base d)
      ((mem.logKRam + hasStore.toNat : ℕ) / Fintype.card F128)).Cert :=
  drawStage_cert (fun x d drawn ⟨h, inv⟩ =>
      ⟨readPortsDraw_complete H hasStore x (bitsOf d) d drawn h, inv⟩) fun x d bad =>
    prob_le_of_not_imp bad (fun _ h => h.2) fun h =>
      (prEvent_mono _ _ _ fun _ h => h.1).trans (readPortsDraw_bound H hasStore x (bitsOf d) d h)

/-- **The joint draw is certified** with error `(a + [store]) / |F|`: true input claims give the
claims after the draws at every draw, and false ones pass with probability at most that. -/
theorem readPortsDraw_cert : (readPortsDraw H hasStore bitsOf).Cert :=
  readPortsDrawBeside_cert H hasStore bitsOf fun x d => RamMirrorRestricted mem x.r₃ (bitsOf d)

/-- **`memory.read` with port families is certified**, with the error of
`memoryReadPortsStage_errBound`: from true input claims every honest run accepts with the true
openings, and from false input claims an accepting run ends with true output claims only through
a bad joint draw or a bad challenge of the batch. -/
theorem memoryReadPortsStage_cert : (memoryReadPortsStage H hasStore bitsOf).Cert :=
  Stage.Cert.seq (input := id) (readPortsDraw_cert H hasStore bitsOf)
    ((readPortsBatch H hasStore bitsOf).stageWithSide_cert
      (readPortsBatch_memberFacts H hasStore bitsOf) _) fun y d =>
    and_congr Iff.rfl (ramMirrorPoly_eq_zero_iff mem y.claims.base.r₃ (bitsOf d)).symm

end Block

/-! ## Without ports the stage is `memoryReadStage` -/

section NoPorts

variable {mem : MemoryView} {O : OracleBundle}
  (H : PortMemoryHooks O mem.logKRam mem.logT) (bitsOf : O.Data → mem.BitTable)

/-- Without writers no port writes. -/
private theorem portWrites_eq_zero (noWrites : H.writers = 0) (d : O.Data)
    (k : Fin (2 ^ mem.logKRam)) (bit : Fin 64) (cycle : Fin (2 ^ mem.logT)) :
    H.portWrites d k bit cycle = 0 :=
  Finset.sum_eq_zero fun w _ => absurd w.isLt (by omega)

/-- Without writers the RAM state is the native one. -/
private theorem readPortRam_noWrites (noWrites : H.writers = 0) (bits : mem.BitTable)
    (d : O.Data) (k : Fin (2 ^ mem.logKRam)) (i : Fin 64) (j : Fin (2 ^ mem.logT)) :
    readPortRam H bits d k i j = Tables.ramVal mem.widths (bitsField bits) mem.pub k i j
    := by
  simp only [readPortRam, portRamVal, portWrites_eq_zero H noWrites, mul_zero,
    Finset.sum_const_zero, add_zero]

/-- Without writers the final RAM is the native one. -/
private theorem portRamFinal_noWrites (noWrites : H.writers = 0) (bits : mem.BitTable)
    (d : O.Data) (k : Fin (2 ^ mem.logKRam)) (i : Fin 64) :
    portRamFinal H (Tables.ramFinal mem.widths (bitsField bits) mem.pub) d k i =
      Tables.ramFinal mem.widths (bitsField bits) mem.pub k i := by
  simp only [portRamFinal, portWrites_eq_zero H noWrites, Finset.sum_const_zero, add_zero]

/-- **Without ports the input claims are those of `memoryReadStage`**: no family reads
virtually, so the input carries no `c_mem`. -/
theorem memoryReadPortsStage_pre_noPorts (noReads : H.accessors = 0) (noWrites : H.writers = 0)
    (x : ReadInput mem) (c : Fin (cond H.readsVirtually 1 0) → F128) (d : O.Data) :
    (memoryReadPortsStage H false bitsOf).Pre ⟨x, c⟩ d ↔ (memoryReadStage mem bitsOf).Pre x d
    := by
  rw [memoryReadPortsStage_pre, memoryReadStage_pre]
  have ram : readPortRamRead H (bitsOf d) d =
      Tables.ramRead mem.widths (bitsField (bitsOf d)) mem.pub := by
    funext i j
    simp only [readPortRamRead, readPortRam_noWrites H noWrites, Tables.ramRead]
  have outputs (k) : readPortOutputResidual H (bitsOf d) d x.p k =
      mem.outputResidual (bitsOf d) x.p k
      := by
    simp only [readPortOutputResidual, MemoryView.outputResidual, portRamFinal_noWrites H noWrites]
  have cMem : ReadPortsInput.cMem ⟨x, c⟩ = readVirtualRead H (bitsOf d) d x.p :=
    (sum_cond_false (decide_eq_false (not_not.mpr noReads)) c).trans
      (readVirtualRead_noReads H (bitsOf d) d noReads x.p).symm
  constructor
  · rintro ⟨h, mirror⟩
    exact ⟨⟨h.rs1, h.rs2, h.rdPre, h.ramRead.trans (congrArg (twoPartValue x.p x.r₃) ram),
      h.protection, fun k => (outputs k).symm.trans (h.outputs k)⟩, mirror⟩
  · rintro ⟨h, mirror⟩
    exact ⟨⟨h.rs1, h.rs2, h.rdPre, h.ramRead.trans (congrArg (twoPartValue x.p x.r₃) ram.symm),
      cMem, readOverlap_noReads H (bitsOf d) d noReads x.p, h.protectedWrites,
      fun k => (outputs k).trans (h.outputs k)⟩, mirror⟩

/-- **Without ports the output claims are those of `memoryReadStage`**: the port values are
empty and the true openings are `trueValues`. -/
theorem memoryReadPortsStage_post_noPorts (noReads : H.accessors = 0) (noWrites : H.writers = 0)
    (y : ReadPortsOutput mem false H.accessors (cond false H.writers 0)) (d : O.Data) :
    (memoryReadPortsStage H false bitsOf).Post y d ↔
      (memoryReadStage mem bitsOf).Post y.toStage d := by
  rw [memoryReadPortsStage_post, memoryReadStage_post]
  have protection : readPortProtected H (bitsOf d) d y.openings.γp =
      Tables.protectedRamVal mem.widths (bitsField (bitsOf d)) mem.pub
        mem.protectedWords y.openings.γp := by
    funext k i j
    simp only [readPortProtected, readPortRam_noWrites H noWrites, Tables.protectedRamVal]
  have values : readPortTrueValues H (bitsOf d) d y.openings.p y.openings.γp y.openings.aRam
      y.openings.r₄ =
        mem.trueValues (bitsOf d) y.openings.p y.openings.γp y.openings.aRam y.openings.r₄ :=
    ReadValues.ext rfl rfl rfl rfl rfl (congrArg (threePartValue _ _ _) protection)
      (congrArg (twoPartValue _ _)
        (funext fun k => funext (portRamFinal_noWrites H noWrites (bitsOf d) d k)))
  constructor
  · rintro ⟨⟨h, -, -⟩, mirror⟩
    exact ⟨h.trans values, mirror⟩
  · rintro ⟨h, mirror⟩
    exact ⟨⟨(h : y.openings.values = mem.trueValues (bitsOf d) y.openings.p y.openings.γp
        y.openings.aRam y.openings.r₄).trans values.symm,
      funext fun i => absurd i.isLt (by omega), funext fun w => w.elim0⟩, mirror⟩

/-- **Without a store family the error is that of `memoryReadStage`**, `(4a + 3t + 1) / |F|`. -/
theorem memoryReadPortsStage_errBound_noStore :
    (memoryReadPortsStage H false bitsOf).errBound =
      (memoryReadStage mem bitsOf).errBound := by
  rw [memoryReadPortsStage_errBound, MemoryView.memoryReadStage_errBound]
  simp only [Bool.toNat_false, Nat.cast_zero, add_zero]

end NoPorts

/-! ## `memory.read` with indexed hooks -/

section Indexed

variable {mem : MemoryView} {O : OracleBundle} {PortIn : Type}
  (H : IndexedPortHooks PortIn O mem.logKRam mem.logT) (hasStore : Bool)
  (bitsOf : O.Data → mem.BitTable)

/-- **The members of the indexed batch satisfy `MemberFacts`**: at each input they are the
members of `readPortsBatch` at that input's hooks (`readPortsBatch_memberFacts`). -/
theorem readPortsIndexedBatch_memberFacts :
    (readPortsIndexedBatch H hasStore bitsOf).MemberFacts where
  degree_le x := (readPortsBatch_memberFacts (H.atInput x.claims) hasStore bitsOf).degree_le
    (readPortsDrawnInput H hasStore x)
  claim_of_pre x := (readPortsBatch_memberFacts (H.atInput x.claims) hasStore bitsOf).claim_of_pre
    (readPortsDrawnInput H hasStore x)
  pre_of_claim x := (readPortsBatch_memberFacts (H.atInput x.claims) hasStore bitsOf).pre_of_claim
    (readPortsDrawnInput H hasStore x)
  honest_term x := (readPortsBatch_memberFacts (H.atInput x.claims) hasStore bitsOf).honest_term
    (readPortsDrawnInput H hasStore x)
  honest_post x := (readPortsBatch_memberFacts (H.atInput x.claims) hasStore bitsOf).honest_post
    (readPortsDrawnInput H hasStore x)
  term_of_post x := (readPortsBatch_memberFacts (H.atInput x.claims) hasStore bitsOf).term_of_post
    (readPortsDrawnInput H hasStore x)
  residual_of_post x :=
    (readPortsBatch_memberFacts (H.atInput x.claims) hasStore bitsOf).residual_of_post
      (readPortsDrawnInput H hasStore x)

/-- **The joint draw with indexed hooks is certified** with error `(a + [store]) / |F|`: at each
input it is the joint draw of `memory.read` with ports at that input's hooks. -/
theorem readPortsIndexedDraw_cert : (readPortsIndexedDraw H hasStore bitsOf).Cert :=
  drawStage_cert (fun x d drawn ⟨h, inv⟩ => ⟨readPortsDraw_complete (H.atInput x) hasStore
      x.toReadPortsInput (bitsOf d) d drawn h, inv⟩) fun x d bad =>
    prob_le_of_not_imp bad (fun _ h => h.2) fun h => (prEvent_mono _ _ _ fun _ h => h.1).trans
      (readPortsDraw_bound (H.atInput x) hasStore x.toReadPortsInput (bitsOf d) d h)

/-- **`memory.read` with indexed hooks is certified**, with the error of `memory.read` with
ports (`memoryReadPortsIndexedStage_errBound`). -/
theorem memoryReadPortsIndexedStage_cert : (memoryReadPortsIndexedStage H hasStore bitsOf).Cert :=
  Stage.Cert.seq (input := id) (readPortsIndexedDraw_cert H hasStore bitsOf)
    ((readPortsIndexedBatch H hasStore bitsOf).stageWithSide_cert
      (readPortsIndexedBatch_memberFacts H hasStore bitsOf) _) fun y d =>
    and_congr Iff.rfl (ramMirrorPoly_eq_zero_iff mem y.claims.base.r₃ (bitsOf d)).symm

end Indexed

end BinaryJoltQed.Piop.Stages
