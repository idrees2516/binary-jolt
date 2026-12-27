import BinaryJoltQed.Piop.Stages.BatchCert
import BinaryJoltQed.Piop.Stages.Memory.Read

/-!
# `memory.read` is certified

This file proves that `memoryReadStage` is perfectly complete and round-by-round sound, from the
input claims `InputHolds` and `RamMirrorRestricted` to the claims that the sent values
are the openings at their points (`readOutputLanguage`) and `RamMirrorPending`, with the error of
`memoryReadStage_errBound`. The mirror claim rides on the batch as a side family
(`Batch.stageWithSide_cert`), at no extra error.

The batch needs only the member facts. Each member is the product of the multilinear extensions
of three tables on its window (`ReadMember.summand`), so it has degree at most three in each
variable. Its sum over the window's cube is the sum of the product of the tables over their
indices, which the table identities `Tables.rs1 = ∑_k Rs1Ra · RegVal` (and its peers) and the
definition of the protected state turn into the claims after the draws. At the member's point
each extension is the table read there, so the product is the member's term at the true openings.

## Main statements

* `readBatch_memberFacts`: the members of `readBatch` satisfy `Batch.MemberFacts`.
* `readDraw_cert`: the draw of `(τ, γ, γ_p)` is certified with error `a / |F|`.
* `memoryReadStage_cert`: `memory.read` is certified.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open MvPolynomial (MLE eval)
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (mleAt)
open BinaryJoltQed.Verifier (Admitted)
open BinaryJoltQed.Verifier.Transcript (F128)
open scoped ENNReal Matrix

/-! ## Sums of selected states -/

/-- **Summing selected states commutes with reading the bit and cycle parts.** The sum over the
words `k` and cycles `j` of `eq(r, j)` times a selector times the state read at `p` is the
selected state `∑_k selector[k, j] state[k, i, j]` read at `(p, r)`. -/
private theorem read_sum {m n : ℕ} (p : Fin 6 → F128) (r : Fin n → F128)
    (selector : Fin m → Fin (2 ^ n) → F128) (state : Fin m → Fin 64 → Fin (2 ^ n) → F128) :
    ∑ k, ∑ j, eq r (bits j) * selector k j * mleAt p (fun i => state k i j) =
      twoPartValue p r (fun i j => ∑ k, selector k j * state k i j) := by
  simp only [mleAt, twoPartValue, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i j =>
    ∑ k, eq p (bits i) * eq r (bits j) * (selector k j * state k i j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

/-- **Three selectors of one state combine before the reading**: the weights do not depend on
the word, bit or cycle. -/
private theorem combined_reads {n : ℕ} (p : Fin 6 → F128) (r : Fin n → F128)
    (weights : Fin 3 → F128) (first second third : Fin 32 → Fin (2 ^ n) → F128)
    (state : Fin 32 → Fin 64 → Fin (2 ^ n) → F128) :
    twoPartValue p r (fun i j => ∑ k,
      (weights 0 * first k j + weights 1 * second k j + weights 2 * third k j) * state k i j) =
      weights 0 * twoPartValue p r (fun i j => ∑ k, first k j * state k i j) +
      weights 1 * twoPartValue p r (fun i j => ∑ k, second k j * state k i j) +
      weights 2 * twoPartValue p r (fun i j => ∑ k, third k j * state k i j) := by
  simp only [twoPartValue, add_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum, mul_assoc]
  simp only [mul_left_comm]

/-- A two-part reading is linear in the table. -/
private theorem twoPartValue_combo {m n : ℕ} (x : Fin m → F128) (y : Fin n → F128)
    (c₀ c₁ c₂ : F128) (f g h : Fin (2 ^ m) → Fin (2 ^ n) → F128) :
    twoPartValue x y (fun k j => c₀ * f k j + c₁ * g k j + c₂ * h k j) =
      c₀ * twoPartValue x y f + c₁ * twoPartValue x y g + c₂ * twoPartValue x y h := by
  simp only [twoPartValue, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

section Members

variable {admitted : Admitted} (x : WithValue (ReadInput admitted) (ReadDraws admitted))
  (bits : BitTable admitted)

/-! ## The members' sums -/

/-- **The registers member's sum** is `γ₀ Rs1(p, r₃) + γ₁ Rs2(p, r₃) + γ₂ RdPre(p, r₃)`. -/
private theorem cubeSum_registers :
    Hosted.cubeSum (ReadMember.summand x bits .registers) =
      x.value.γ 0 * twoPartValue x.claims.p x.claims.r₃
          (Tables.rs1 admitted.widths (fieldTable bits) admitted.pub) +
        x.value.γ 1 * twoPartValue x.claims.p x.claims.r₃
          (Tables.rs2 admitted.widths (fieldTable bits) admitted.pub) +
        x.value.γ 2 * twoPartValue x.claims.p x.claims.r₃
          (Tables.rdPre admitted.widths (fieldTable bits) admitted.pub) := by
  let table := fieldTable bits
  refine (cubeSum_prod_MLE _).trans ((sum_twoPart fun k j =>
    ∏ i, registersFactors bits x.claims.p x.claims.r₃ x.value.γ i k j).trans ?_)
  simp only [Fin.prod_univ_three]
  exact (read_sum x.claims.p x.claims.r₃ (fun k j =>
      x.value.γ 0 * Tables.rs1Ra admitted.widths table admitted.pub k j +
        x.value.γ 1 * Tables.rs2Ra admitted.widths table admitted.pub k j +
        x.value.γ 2 * Tables.rdWa admitted.widths table admitted.pub k j)
      (Tables.regVal admitted.widths table admitted.pub)).trans
    (combined_reads x.claims.p x.claims.r₃ x.value.γ
      (Tables.rs1Ra admitted.widths table admitted.pub)
      (Tables.rs2Ra admitted.widths table admitted.pub)
      (Tables.rdWa admitted.widths table admitted.pub)
      (Tables.regVal admitted.widths table admitted.pub))

/-- **The RAM member's sum** is `RamRead(p, r₃) + γ_p P(p, r₃)`: the protected state is the RAM
state plus `γ_p C[k] Store[j] Inc[i, j]`. -/
private theorem cubeSum_ram :
    Hosted.cubeSum (ReadMember.summand x bits .ram) =
      twoPartValue x.claims.p x.claims.r₃
          (Tables.ramRead admitted.widths (fieldTable bits) admitted.pub) +
        x.value.γp * twoPartValue x.claims.p x.claims.r₃ (protectedResidual bits) := by
  let table := fieldTable bits
  refine (cubeSum_prod_MLE _).trans ((sum_twoPart fun k j =>
    ∏ i, ramFactors bits x.claims.p x.claims.r₃ x.value.γp i k j).trans ?_)
  simp only [Fin.prod_univ_three]
  refine (read_sum x.claims.p x.claims.r₃ (fun k j => Tables.ramRa admitted.widths table k j)
    (Tables.protectedRamVal admitted.widths table admitted.pub admitted.protectedWords
      x.value.γp)).trans ?_
  simp only [twoPartValue, Tables.protectedRamVal, Tables.ramRead, protectedResidual, mul_add,
    Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  refine congrArg₂ (· + ·) rfl ?_
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => by ring

/-- **The output check's sum** is `∑_k eq(τ, k) IoMask(k) (RamFinal(k, p) + ValIo(k, p))`. -/
private theorem cubeSum_output :
    Hosted.cubeSum (ReadMember.summand x bits .output) =
      mleAt x.value.τ (outputResidual bits x.claims.p) := by
  refine (cubeSum_prod_MLE _).trans ((sum_onePart fun k =>
    ∏ i, outputFactors bits x.claims.p x.value.τ i k).trans ?_)
  simp only [Fin.prod_univ_three]
  exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _

/-! ## The members' values -/

/-- **The registers member at a point** `u` of its window whose register part is `A` and whose
cycle part is `R`: `eq(r₃, R) (γ₀ Rs1Ra(A, R) + γ₁ Rs2Ra(A, R) + γ₂ RdWa(A, R)) RegVal(A, p, R)`. -/
private theorem eval_registers (u : Fin (5 + admitted.logT) → F128) (A : Fin 5 → F128)
    (R : Fin admitted.logT → F128) (low : ∀ i, u (Fin.castAdd admitted.logT i) = A i)
    (high : ∀ i, u (Fin.natAdd 5 i) = R i) :
    eval u (∏ i, MLE (twoPart (registersFactors bits x.claims.p x.claims.r₃ x.value.γ i))) =
      eq x.claims.r₃ R *
        (x.value.γ 0 * twoPartValue A R
            (Tables.rs1Ra admitted.widths (fieldTable bits) admitted.pub) +
          x.value.γ 1 * twoPartValue A R
            (Tables.rs2Ra admitted.widths (fieldTable bits) admitted.pub) +
          x.value.γ 2 * twoPartValue A R
            (Tables.rdWa admitted.widths (fieldTable bits) admitted.pub)) *
        threePartValue A x.claims.p R
          (Tables.regVal admitted.widths (fieldTable bits) admitted.pub) := by
  let table := fieldTable bits
  have point (i) : eval u (MLE (twoPart (registersFactors bits x.claims.p x.claims.r₃
      x.value.γ i))) =
        twoPartValue A R (registersFactors bits x.claims.p x.claims.r₃ x.value.γ i) :=
    (eval_MLE_twoPart _ u).trans
      (congrArg₂ (fun a b => twoPartValue a b _) (funext low) (funext high))
  rw [eval_prod_MLE]
  simp only [Fin.prod_univ_three, point]
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·)
    ((twoPartValue_const_left A R fun j => eq x.claims.r₃ (Protocol.bits j)).trans (mleAt_eq R _))
    (twoPartValue_combo A R _ _ _ (Tables.rs1Ra admitted.widths table admitted.pub)
      (Tables.rs2Ra admitted.widths table admitted.pub)
      (Tables.rdWa admitted.widths table admitted.pub)))
    (twoPartValue_mleAt A x.claims.p R (Tables.regVal admitted.widths table admitted.pub))

/-- **The RAM member at a point** `u` with address part `A` and cycle part `R`:
`eq(r₃, R) RamRa(A, R) RamVal_{γ_p}(A, p, R)`. -/
private theorem eval_ram (u : Fin (admitted.logKRam + admitted.logT) → F128) :
    eval u (∏ i, MLE (twoPart (ramFactors bits x.claims.p x.claims.r₃ x.value.γp i))) =
      eq x.claims.r₃ (fun i => u (Fin.natAdd admitted.logKRam i)) *
        twoPartValue (fun i => u (Fin.castAdd admitted.logT i))
          (fun i => u (Fin.natAdd admitted.logKRam i))
          (Tables.ramRa admitted.widths (fieldTable bits)) *
        threePartValue (fun i => u (Fin.castAdd admitted.logT i)) x.claims.p
          (fun i => u (Fin.natAdd admitted.logKRam i))
          (Tables.protectedRamVal admitted.widths (fieldTable bits) admitted.pub
            admitted.protectedWords x.value.γp) := by
  rw [eval_prod_MLE]
  simp only [Fin.prod_univ_three, eval_MLE_twoPart]
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·)
    ((twoPartValue_const_left _ _ fun j => eq x.claims.r₃ (Protocol.bits j)).trans
      (mleAt_eq _ _)) rfl)
    (twoPartValue_mleAt _ x.claims.p _ _)

/-- **The output check at a point** `u` of the address rounds:
`eq(τ, u) IoMask(u) (RamFinal(u, p) + ValIo(u, p))`. -/
private theorem eval_output (u : Fin admitted.logKRam → F128) :
    eval u (∏ i, MLE (onePart (outputFactors bits x.claims.p x.value.τ i))) =
      eq x.value.τ u * mleAt u (Tables.ioMask admitted.widths admitted.pub) *
        (twoPartValue u x.claims.p
            (Tables.ramFinal admitted.widths (fieldTable bits) admitted.pub) +
          twoPartValue u x.claims.p (Tables.valIo admitted.widths admitted.pub)) := by
  rw [eval_prod_MLE]
  simp only [Fin.prod_univ_three, eval_MLE_onePart]
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (mleAt_eq u x.value.τ) rfl)
    ((congrArg (mleAt u) (funext fun k => mleAt_add x.claims.p _ _)).trans
      ((mleAt_add u _ _).trans (congrArg₂ (· + ·) (mleAt_mleAt u x.claims.p _)
        (mleAt_mleAt u x.claims.p _))))

end Members

section Batch

variable (admitted : Admitted) {O : OracleBundle} (bitsOf : O.Data → BitTable admitted)

/-- The honest values give each member its value at the batch point as its term. -/
private theorem term_honest (x : WithValue (ReadInput admitted) (ReadDraws admitted)) (d : O.Data)
    (r : Fin (admitted.logKRam + admitted.logT) → F128) (m : ReadMember) :
    let B := readBatch admitted bitsOf
    B.term x (B.points x r) (B.honestSent x (B.points x r) d) m = B.memberValue x d r m := by
  intro B
  cases m with
  | registers =>
    have five : 5 ≤ admitted.logKRam := admitted.dims.ram.1
    exact (eval_registers x (bitsOf d) ((ReadMember.window admitted .registers).point r)
      (registerPoint fun i => r (Fin.castAdd admitted.logT i))
      (fun i => r (Fin.natAdd admitted.logKRam i)) (fun i => congrArg r (Fin.ext rfl))
      (fun i => congrArg r (Fin.ext
        (show admitted.logKRam - 5 + (5 + i.val) = admitted.logKRam + i.val by omega)))).symm
  | ram => exact (eval_ram x (bitsOf d) ((ReadMember.window admitted .ram).point r)).symm
  | output =>
    have point : (ReadMember.window admitted .output).point r =
        fun i => r (Fin.castAdd admitted.logT i) :=
      funext fun i => congrArg r (Fin.ext (Nat.zero_add _))
    refine Eq.trans ?_ (congrArg (fun u => eval u (ReadMember.summand x (bitsOf d) .output))
      point).symm
    exact (eval_output x (bitsOf d) _).symm

/-- **The members of `readBatch` satisfy `MemberFacts`.** No member defers, and true output
claims say that the sent values are the true openings. Each member is the product of three
multilinear extensions, so it has degree at most three in each variable. Its sum over its
window's cube is the claim after the draws (`cubeSum_registers`, `cubeSum_ram`,
`cubeSum_output`), and at the batch point it is its term at the true openings. -/
theorem readBatch_memberFacts : (readBatch admitted bitsOf).MemberFacts :=
  .ofHonest _ rfl
    (fun x d => ⟨fun pre m => by
        cases m
        exacts [pre.registers.trans (cubeSum_registers x (bitsOf d)).symm,
          pre.ram.trans (cubeSum_ram x (bitsOf d)).symm,
          pre.output.symm.trans (cubeSum_output x (bitsOf d)).symm],
      fun h => ⟨(h .registers).trans (cubeSum_registers x (bitsOf d)),
        (h .ram).trans (cubeSum_ram x (bitsOf d)),
        ((h .output).trans (cubeSum_output x (bitsOf d))).symm⟩⟩)
    (fun _ _ _ _ _ _ => Iff.rfl)
    (fun _ _ m k => by
      cases m <;> exact (degreeOf_prod_MLE_le _ k).trans (Fintype.card_fin 3).le)
    (term_honest admitted bitsOf)

end Batch

/-! ## The draw and the stage -/

section Block

variable {O : OracleBundle} (admitted : Admitted) (bitsOf : O.Data → BitTable admitted)

/-- One bad register, RAM or output claim makes the claims after the draws true with probability
at most `a / |F|`: the registers claim through `γ` with probability at most `1 / |F|`, the RAM
claim through `γ_p` with probability at most `1 / |F|`, and the output claims through `τ` with
probability at most `a / |F|`. -/
private theorem readDraw_bound (x : ReadInput admitted) (bits : BitTable admitted)
    (bad : ¬ InputHolds x bits) :
    Pr{let drawn ← $ᵗ (ReadDraws admitted)}[
      ReadSumsHold admitted ⟨x, drawn⟩ bits] ≤
        (admitted.logKRam : ℝ≥0∞) / Fintype.card F128 := by
  have small : (Fintype.card F128 : ℝ≥0∞)⁻¹ ≤
      (admitted.logKRam : ℝ≥0∞) / Fintype.card F128 := by
    have : 1 ≤ admitted.logKRam := le_trans (by decide) admitted.dims.ram.1
    rw [← one_div]
    exact ENNReal.div_le_div_right (by exact_mod_cast this) _
  rw [← SampleableType.prEvent_uniformSample_equiv (ReadDraws.equiv _)]
  let reads : Fin 3 → F128 := ![x.rs1Value, x.rs2Value, x.rdPreValue]
  let values : Fin 3 → F128 := ![
    twoPartValue x.p x.r₃ (Tables.rs1 admitted.widths (fieldTable bits) admitted.pub),
    twoPartValue x.p x.r₃ (Tables.rs2 admitted.widths (fieldTable bits) admitted.pub),
    twoPartValue x.p x.r₃ (Tables.rdPre admitted.widths (fieldTable bits) admitted.pub)]
  by_cases registers : reads = values
  · by_cases ram : x.ramReadValue = twoPartValue x.p x.r₃
        (Tables.ramRead admitted.widths (fieldTable bits) admitted.pub) ∧
      twoPartValue x.p x.r₃ (protectedResidual bits) = 0
    · have outputs : ¬ ∀ k, outputResidual bits x.p k = 0 :=
        fun outputs => bad ⟨congrFun registers 0, congrFun registers 1, congrFun registers 2,
          ram.1, ram.2, outputs⟩
      refine (prEvent_mono _ _ _ fun y h =>
        (h.output : mleAt y.1 (outputResidual bits x.p) = 0)).trans ?_
      rw [SampleableType.prEvent_uniformSample_fst
        (fun τ => mleAt τ (outputResidual bits x.p) = 0)]
      exact prob_mleAt_eq_zero_le _ outputs
    · let gap := fun γp : F128 => twoPartValue x.p x.r₃
        (Tables.ramRead admitted.widths (fieldTable bits) admitted.pub) +
          γp * twoPartValue x.p x.r₃ (protectedResidual bits) -
        x.ramReadValue
      have nonzero : ¬ ∀ γp, gap γp = 0 := fun zero => ram
        ⟨(sub_eq_zero.mp (by simpa [gap] using zero 0)).symm, by
          simpa [gap, sub_eq_zero.mp (by simpa [gap] using zero 0)] using zero 1⟩
      refine SampleableType.prEvent_uniformSample_prod_le_of_forall_fst _ fun _ =>
        SampleableType.prEvent_uniformSample_prod_le_of_forall_fst _ fun _ => ?_
      exact (prEvent_mono _ _ _ fun γp h => sub_eq_zero.mpr h.ram.symm).trans ((prob_affine_zero gap
        (fun u v t => by simp only [gap, smul_eq_mul]; ring) nonzero).trans small)
  · refine SampleableType.prEvent_uniformSample_prod_le_of_forall_fst _ fun _ => ?_
    refine (prEvent_mono _ _ _ fun y h => (show y.1 ⬝ᵥ reads = y.1 ⬝ᵥ values by
      rw [dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
      exact h.registers)).trans ?_
    rw [SampleableType.prEvent_uniformSample_fst (fun γ => γ ⬝ᵥ reads = γ ⬝ᵥ values)]
    exact (prob_dot_eq reads values registers).trans small

/-- **The draw of `(τ, γ, γ_p)` is certified** with error `a / |F|`: true input claims give the
claims after the draws at every draw, and from false input claims the draw makes them true with
probability at most `a / |F|` (`prob_dot_eq`, `prob_affine_zero`, `prob_mleAt_eq_zero_le`). The
mirror claim does not depend on the draw. -/
theorem readDraw_cert : (readDraw admitted bitsOf).Cert := by
  refine drawStage_cert (fun x d drawn ⟨h, mirror⟩ => ⟨⟨?_, ?_, ?_⟩, mirror⟩) fun x d bad => ?_
  · exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg (_ * ·) h.rs1)
      (congrArg (_ * ·) h.rs2)) (congrArg (_ * ·) h.rdPre)
  · exact (h.ramRead.trans (add_zero _).symm).trans
      (congrArg (_ + ·) (mul_eq_zero_of_right _ h.protectedWrites).symm)
  · exact (congrArg (mleAt drawn.τ) (funext h.outputs)).trans (mleAt_const drawn.τ 0)
  exact prob_le_of_not_imp bad (fun _ h => h.2) fun h =>
    (prEvent_mono _ _ _ fun _ h => h.1).trans (readDraw_bound admitted x (bitsOf d) h)

/-- **`memory.read` is certified**, with the error of `memoryReadStage_errBound`: from true input
claims every honest run accepts with the true openings and mirror residuals that vanish at the batch
point, and from false input claims an accepting run ends with true output claims only through a bad
draw of `(τ, γ, γ_p)` or a bad challenge of the batch. The input and output claims are those of
`memoryReadStage_pre` and `memoryReadStage_post`. -/
theorem memoryReadStage_cert : (memoryReadStage admitted bitsOf).Cert :=
  Stage.Cert.seq (input := id) (readDraw_cert admitted bitsOf)
    ((readBatch admitted bitsOf).stageWithSide_cert
      (readBatch_memberFacts admitted bitsOf) _) fun y d =>
    and_congr Iff.rfl (ramMirrorPoly_eq_zero_iff admitted y.claims.r₃ (bitsOf d)).symm

end Block

end BinaryJoltQed.Piop.Stages
