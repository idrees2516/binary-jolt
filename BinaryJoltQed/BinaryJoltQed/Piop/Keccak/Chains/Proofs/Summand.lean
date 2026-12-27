import BinaryJoltQed.Piop.Keccak.Chains.Summand
import BinaryJoltQed.Piop.Keccak.Proofs.Terminal

/-!
# Facts about the summand of a Keccak GKR layer

The summand `layerSummand` is the polynomial that a shared tick runs its rounds on. This file
proves the three facts the chain combinator needs.

* Its value at a point is the equality factor times the layer polynomial (`eval_layerSummand`).
* Its sum over the Boolean cube is the sum that the first pack relation states
  (`packHolds_zero_iff`). So a true Sum-check claim is a true first pack relation.
* It has degree at most three in every variable (`degreeOf_layerSummand_le`).

`eqPoints_charTwo` shows that `eqPoints` is Rust's `eq` in characteristic two.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak

open MvPolynomial BinaryJoltQed.Piop.Hosted BinaryJoltQed.Verifier.Transcript

variable {F : Type} [Field F] {shape : Shape}

/-- **`eqPoints` is Rust's equality polynomial.** In characteristic two each factor
`a · b + (1 - a) · (1 - b)` equals `1 + a + b`, the factor Rust multiplies.
`crates/binary-jolt-verifier/src/points.rs:85` (`eq`) -/
theorem eqPoints_charTwo [CharP F 2] {n : ℕ} (a b : Fin n → F) :
    eqPoints a b = ∏ i, (1 + a i + b i) := by
  refine Finset.prod_congr rfl fun i _ => ?_
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  linear_combination (a i * b i - a i - b i) * h2

/-! ### Values -/

/-- The equality polynomial at a Boolean index has the value `eqAt`. -/
theorem eval_bitPolynomial {n : ℕ} (z : Fin n → F) (b : ℕ) :
    eval z (bitPolynomial n b) = eqAt z b := by
  simp only [bitPolynomial, eqAt, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- The equality polynomial at a point has the value `eqPoints`. -/
theorem eval_pointPolynomial {n : ℕ} (a z : Fin n → F) :
    eval z (pointPolynomial a) = eqPoints a z := by
  simp [pointPolynomial, eqPoints, map_prod]

/-- A polynomial in the pack variables takes its value at the pack coordinates. -/
theorem eval_onPack (z : Fin (shape.yVars + localVars) → F) (p : MvPolynomial (Fin shape.yVars) F) :
    eval z (onPack p) = eval (tickPack z) p := by
  rw [onPack, eval_rename]
  rfl

/-- A polynomial in the position variables takes its value at the position coordinates. -/
theorem eval_onLocal (z : Fin (shape.yVars + localVars) → F) (p : MvPolynomial (Fin localVars) F) :
    eval z (onLocal p) = eval (tickLocal z) p := by
  rw [onLocal, eval_rename]
  rfl

/-- The linear part `shift` as a polynomial has the value `linearAt`. -/
theorem eval_linearPolynomial (frame : LayerFrame shape F) (shift : ℕ)
    (z : Fin (shape.yVars + localVars) → F) :
    eval z (linearPolynomial frame shift) = frame.linearAt shift (tickPack z) (tickLocal z) := by
  simp only [linearPolynomial, map_sum, map_mul, eval_C, eval_onPack, eval_onLocal,
    eval_bitPolynomial, LayerFrame.linearAt]

/-- The position weights as a polynomial have the value `weightsAt`. -/
theorem eval_weightsPolynomial (frame : LayerFrame shape F)
    (z : Fin (shape.yVars + localVars) → F) :
    eval z (weightsPolynomial frame) = weightsAt frame.weights (tickLocal z) := by
  simp only [weightsPolynomial, map_sum, map_mul, eval_C, eval_onLocal, eval_bitPolynomial,
    weightsAt]

/-- **The value of the summand** at a point `z` is the equality polynomial of the claim point and
the pack coordinates of `z`, times the layer polynomial at the coordinates of `z`. -/
theorem eval_layerSummand (frame : LayerFrame shape F) (z : Fin (shape.yVars + localVars) → F) :
    eval z (layerSummand frame) =
      eqPoints frame.point (tickPack z) * frame.poly (tickPack z) (tickLocal z) := by
  simp only [layerSummand, map_mul, map_add, eval_C, eval_onPack, eval_pointPolynomial,
    eval_weightsPolynomial, eval_linearPolynomial]
  rfl

/-! ### The sum over the Boolean cube -/

/-- The vertex of the cube with index `b` is the Boolean point of `b`. -/
theorem vertex_finFunctionFinEquiv {n : ℕ} (b : Fin (2 ^ n)) :
    ((![0, 1] : Fin 2 → F) ∘ finFunctionFinEquiv.symm b) = boolPoint b.val := by
  funext i
  have hv : ((finFunctionFinEquiv.symm b i : Fin 2) : ℕ) = b.val / 2 ^ i.val % 2 :=
    finFunctionFinEquiv_symm_apply_val b i
  have hbit : b.val.testBit i.val = decide (b.val / 2 ^ i.val % 2 = 1) :=
    Nat.testBit_eq_decide_div_mod_eq
  rcases Nat.mod_two_eq_zero_or_one (b.val / 2 ^ i.val) with h | h
  · have h0 : finFunctionFinEquiv.symm b i = 0 := Fin.ext (by rw [hv, h]; rfl)
    simp [boolPoint, h0, hbit, h]
  · have h1 : finFunctionFinEquiv.symm b i = 1 := Fin.ext (by rw [hv, h]; rfl)
    simp [boolPoint, h1, hbit, h]

/-- A sum over the vertices of the cube is a sum over the indices of their Boolean points. -/
theorem sum_vertices {n : ℕ} (g : (Fin n → F) → F) :
    ∑ v : Fin n → Fin 2, g ((![0, 1] : Fin 2 → F) ∘ v) = ∑ b : Fin (2 ^ n), g (boolPoint b.val) := by
  calc ∑ v : Fin n → Fin 2, g ((![0, 1] : Fin 2 → F) ∘ v)
      = ∑ b : Fin (2 ^ n), g ((![0, 1] : Fin 2 → F) ∘ finFunctionFinEquiv.symm b) :=
        (finFunctionFinEquiv.symm.sum_comp fun v => g ((![0, 1] : Fin 2 → F) ∘ v)).symm
    _ = ∑ b : Fin (2 ^ n), g (boolPoint b.val) :=
        Finset.sum_congr rfl fun b _ => by rw [vertex_finFunctionFinEquiv]

/-- A sum over the vertices of a product cube is a double sum over the two factors. -/
theorem sum_vertices_append {m n : ℕ} (g : (Fin (m + n) → Fin 2) → F) :
    ∑ v, g v = ∑ a : Fin m → Fin 2, ∑ c : Fin n → Fin 2, g (Fin.append a c) := by
  rw [← (Fin.appendEquiv m n).sum_comp g, Fintype.sum_prod_type]
  rfl

omit [Field F] in
/-- The pack coordinates of an appended vertex are the first part. -/
theorem tickPack_comp_append (f : Fin 2 → F) (a : Fin shape.yVars → Fin 2)
    (c : Fin localVars → Fin 2) : tickPack (f ∘ Fin.append a c) = f ∘ a := by
  funext j
  simp [tickPack, Fin.append_left]

omit [Field F] in
/-- The position coordinates of an appended vertex are the second part. -/
theorem tickLocal_comp_append (f : Fin 2 → F) (a : Fin shape.yVars → Fin 2)
    (c : Fin localVars → Fin 2) : tickLocal (f ∘ Fin.append a c) = f ∘ c := by
  funext j
  simp [tickLocal, Fin.append_right]

/-- The equality polynomial at the Boolean point of `b` is `eqFrom 0`. -/
theorem eqPoints_boolPoint {n : ℕ} (point : Fin n → F) (b : ℕ) :
    eqPoints point (boolPoint b) = eqFrom 0 point b := by
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : b.testBit i.val <;> simp [boolPoint, h]

/-- **The sum of the summand over the Boolean cube**, as a double sum over the indices of the
pack and position coordinates. -/
theorem cubeSum_layerSummand (frame : LayerFrame shape F128) :
    cubeSum (layerSummand frame) = ∑ b : Fin (2 ^ shape.yVars), eqFrom 0 frame.point b.val *
      ∑ j : Fin (2 ^ localVars), frame.poly (boolPoint b.val) (boolPoint j.val) := by
  unfold cubeSum
  simp only [eval_layerSummand]
  rw [sum_vertices_append]
  simp only [tickPack_comp_append, tickLocal_comp_append, ← Finset.mul_sum]
  rw [sum_vertices (fun a => eqPoints frame.point a *
    ∑ c : Fin localVars → Fin 2, frame.poly a ((![0, 1] : Fin 2 → F128) ∘ c))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sum_vertices (fun c => frame.poly (boolPoint b.val) c), eqPoints_boolPoint]

/-- **A true Sum-check claim is a true first pack relation.** The first pack relation, before any
round, states that the value is the sum of the summand over the Boolean cube. -/
theorem packHolds_zero_iff (frame : LayerFrame shape F128) (r : Fin shape.yVars → F128)
    (v : F128) : frame.PackHolds 0 r v ↔ v = cubeSum (layerSummand frame) := by
  have mix (b : ℕ) : mixPoint 0 r b = boolPoint b := by
    funext i
    simp [mixPoint, boolPoint]
  rw [cubeSum_layerSummand]
  simp only [LayerFrame.PackHolds, Nat.sub_zero, mix]

/-! ### Degrees -/

/-- A renamed polynomial has degree zero in a variable outside the image of the renaming. -/
theorem degreeOf_rename_eq_zero {σ τ : Type} (f : σ → τ) (j : τ) (hj : ∀ i, f i ≠ j)
    (p : MvPolynomial σ F) : degreeOf j (rename f p) = 0 := by
  classical
  refine MvPolynomial.induction_on (motive := fun p => degreeOf j (rename f p) = 0) p
    (fun a => by simp) (fun p q hp hq => ?_) fun p n hp => ?_
  · rw [map_add]
    exact Nat.le_zero.mp ((degreeOf_add_le _ _ _).trans (by simp [hp, hq]))
  · rw [map_mul, rename_X]
    exact Nat.le_zero.mp ((degreeOf_mul_le _ _ _).trans (by simp [hp, degreeOf_X, (hj n).symm]))

/-- A product of factors, each of degree one in its own variable only, has degree at most one. -/
theorem degreeOf_prod_factors_le {n : ℕ} (g : Fin n → MvPolynomial (Fin n) F)
    (hg : ∀ i k, degreeOf i (g k) ≤ if i = k then 1 else 0) (i : Fin n) :
    degreeOf i (∏ k, g k) ≤ 1 :=
  (degreeOf_prod_le _ _ _).trans ((Finset.sum_le_sum fun k _ => hg i k).trans (by simp))

/-- The variable `k` has degree at most one in itself, and zero in the others. -/
theorem degreeOf_X_le {n : ℕ} (i k : Fin n) :
    degreeOf i (X k : MvPolynomial (Fin n) F) ≤ if i = k then 1 else 0 :=
  (degreeOf_X i k).le

/-- The factor `1 - X k` has degree at most one in `X k`, and zero in the others. -/
theorem degreeOf_one_sub_X_le {n : ℕ} (i k : Fin n) :
    degreeOf i (1 - X k : MvPolynomial (Fin n) F) ≤ if i = k then 1 else 0 := by
  refine (degreeOf_sub_le _ _ _).trans (max_le ?_ (degreeOf_X_le i k))
  rw [← C_1, degreeOf_C]
  exact Nat.zero_le _

/-- The equality polynomial at a Boolean index has degree at most one in every variable. -/
theorem degreeOf_bitPolynomial_le {n : ℕ} (b : ℕ) (i : Fin n) :
    degreeOf i (bitPolynomial (F := F) n b) ≤ 1 :=
  degreeOf_prod_factors_le _ (fun i k => by
    by_cases hb : b.testBit k.val
    · simp only [hb, ↓reduceIte]
      exact degreeOf_X_le i k
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact degreeOf_one_sub_X_le i k) i

/-- The equality polynomial at a point has degree at most one in every variable. -/
theorem degreeOf_pointPolynomial_le {n : ℕ} (a : Fin n → F) (i : Fin n) :
    degreeOf i (pointPolynomial a) ≤ 1 :=
  degreeOf_prod_factors_le _ (fun i k => (degreeOf_add_le _ _ _).trans (max_le
    ((degreeOf_C_mul_le _ _ _).trans (degreeOf_X_le i k))
    ((degreeOf_C_mul_le _ _ _).trans (degreeOf_one_sub_X_le i k)))) i

/-- A pack coordinate is never a position coordinate. -/
theorem castAdd_ne_natAdd (a : Fin shape.yVars) (b : Fin localVars) :
    Fin.castAdd localVars a ≠ Fin.natAdd shape.yVars b := by
  intro h
  have h' := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at h'
  have := a.isLt
  omega

/-- The degree of a pack polynomial in a pack coordinate. -/
theorem degreeOf_onPack_castAdd (p : MvPolynomial (Fin shape.yVars) F) (a : Fin shape.yVars) :
    degreeOf (Fin.castAdd localVars a) (onPack p) = degreeOf a p :=
  degreeOf_rename_of_injective (Fin.castAdd_injective _ _) a

/-- A pack polynomial has degree zero in a position coordinate. -/
theorem degreeOf_onPack_natAdd (p : MvPolynomial (Fin shape.yVars) F) (b : Fin localVars) :
    degreeOf (Fin.natAdd shape.yVars b) (onPack p) = 0 :=
  degreeOf_rename_eq_zero _ _ (fun a => castAdd_ne_natAdd a b) p

/-- The degree of a position polynomial in a position coordinate. -/
theorem degreeOf_onLocal_natAdd (p : MvPolynomial (Fin localVars) F) (b : Fin localVars) :
    degreeOf (Fin.natAdd shape.yVars b) (onLocal (shape := shape) p) = degreeOf b p :=
  degreeOf_rename_of_injective (Fin.natAdd_injective _ _) b

/-- A position polynomial has degree zero in a pack coordinate. -/
theorem degreeOf_onLocal_castAdd (p : MvPolynomial (Fin localVars) F) (a : Fin shape.yVars) :
    degreeOf (Fin.castAdd localVars a) (onLocal (shape := shape) p) = 0 :=
  degreeOf_rename_eq_zero _ _ (fun b h => castAdd_ne_natAdd a b h.symm) p

/-- In every variable, a pack factor and a position factor together have degree at most one. -/
theorem degreeOf_pack_add_local_le (p : MvPolynomial (Fin shape.yVars) F)
    (q : MvPolynomial (Fin localVars) F) (hp : ∀ a, degreeOf a p ≤ 1)
    (hq : ∀ b, degreeOf b q ≤ 1) (j : Fin (shape.yVars + localVars)) :
    degreeOf j (onPack p) + degreeOf j (onLocal (shape := shape) q) ≤ 1 := by
  refine Fin.addCases (fun a => ?_) (fun b => ?_) j
  · rw [degreeOf_onPack_castAdd, degreeOf_onLocal_castAdd]
    exact hp a
  · rw [degreeOf_onPack_natAdd, degreeOf_onLocal_natAdd]
    simpa using hq b

/-- Each linear part has degree at most one in every variable. -/
theorem degreeOf_linearPolynomial_le (frame : LayerFrame shape F) (shift : ℕ)
    (j : Fin (shape.yVars + localVars)) : degreeOf j (linearPolynomial frame shift) ≤ 1 := by
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun b _ => ?_)
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun c _ => ?_)
  refine (degreeOf_mul_C_le _ _ _).trans ((degreeOf_mul_le _ _ _).trans ?_)
  exact degreeOf_pack_add_local_le _ _ (degreeOf_bitPolynomial_le _)
    (degreeOf_bitPolynomial_le _) j

/-- The equality factor and the weights together have degree at most one in every variable. -/
theorem degreeOf_point_add_weights_le (frame : LayerFrame shape F)
    (j : Fin (shape.yVars + localVars)) :
    degreeOf j (onPack (pointPolynomial frame.point)) + degreeOf j (weightsPolynomial frame) ≤ 1 := by
  refine Fin.addCases (fun a => ?_) (fun b => ?_) j
  · rw [degreeOf_onPack_castAdd]
    have : degreeOf (Fin.castAdd localVars a) (weightsPolynomial frame) = 0 :=
      Nat.le_zero.mp ((degreeOf_sum_le _ _ _).trans (Finset.sup_le fun c _ =>
        (degreeOf_mul_C_le _ _ _).trans (degreeOf_onLocal_castAdd _ a).le))
    rw [this]
    exact degreeOf_pointPolynomial_le _ a
  · rw [degreeOf_onPack_natAdd, zero_add]
    exact (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun c _ =>
      (degreeOf_mul_C_le _ _ _).trans ((degreeOf_onLocal_natAdd _ b).trans_le
        (degreeOf_bitPolynomial_le _ b)))

/-- **The summand has degree at most three in every variable.** In a pack variable the equality
factor has degree one and the linear parts degree two. In a position variable the weights have
degree one and the linear parts degree two. -/
theorem degreeOf_layerSummand_le (frame : LayerFrame shape F)
    (j : Fin (shape.yVars + localVars)) : (layerSummand frame).degreeOf j ≤ 3 := by
  simp only [layerSummand]
  have hpw := degreeOf_point_add_weights_le frame j
  have hl := fun shift => degreeOf_linearPolynomial_le frame shift j
  have hc : ∀ a : F, degreeOf j (C a : MvPolynomial (Fin (shape.yVars + localVars)) F) = 0 :=
    fun a => degreeOf_C a j
  have hsum : degreeOf j (C (∑ i, instanceWeights frame.rmfe frame.productPoint i) *
      linearPolynomial frame 0 + (C (∑ i, instanceWeights frame.rmfe frame.productPoint i) +
        linearPolynomial frame 1) * linearPolynomial frame 2) ≤ 2 := by
    refine (degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
    · exact (degreeOf_C_mul_le _ _ _).trans ((hl 0).trans (by norm_num))
    · refine (degreeOf_mul_le _ _ _).trans (Nat.add_le_add ?_ (hl 2))
      exact (degreeOf_add_le _ _ _).trans (max_le (by rw [hc]; exact Nat.zero_le _) (hl 1))
  refine (degreeOf_mul_le _ _ _).trans ?_
  refine (Nat.add_le_add_left (degreeOf_mul_le _ _ _) _).trans ?_
  omega

end BinaryJoltQed.Piop.Keccak
