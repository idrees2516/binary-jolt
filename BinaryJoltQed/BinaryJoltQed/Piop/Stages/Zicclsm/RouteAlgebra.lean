import BinaryJoltQed.Piop.Stages.Router.SlotsRoute
import BinaryJoltQed.Piop.Stages.Spartan.Lane

/-!
# The route algebra of `router.slots` for any slot geometry and routes

The facts of `Router/SlotsRoute.lean`, stated once for any slot geometry and any routed witness,
so that each configuration of `router.slots` is one instance. A router's geometry is a source
slot map `src` and a selector slot map `sel` into the 17 coordinates of the slot point with
disjoint images (Rust `source_slots_for` and `selector_slots_for`,
`crates/binary-jolt-verifier/src/public/routes.rs:305-314`); the slots outside both are idle. A
routed witness is the sum of the router contributions `Route_ρ[c, s, h] S_ρ[s, j] H_ρ[h, j]` plus
the constant one of the control column. For such a witness the lane factors satisfy the paper's
slot-routing identity `eq:piop-2a`,

`c_A A + c_B B′ + C″ + θ⁴ eq(ρ₁, 1) = ∑_u ∑_ρ W_ρ(u) Fold_ρ(u)`,

and the route weight `W_ρ` and the fold `Fold_ρ` are multilinear in the slot point. The proofs
are those of the RV64I file, whose own statements fix the RV64I geometry and tensor.

## Main definitions

* `slotPadAt`, `slotIdleOf`, `slotWeightOf`, `slotFoldOf`, with their cube tables: the padded
  point, the idle factor, the route weight and the fold of one router of a slot geometry.
* `routedWitnessOf`, `routeCoeffOf`, `routerFoldOf`: the routed witness, the coefficients of the
  route weight and the fold table of any routes, sources and selectors.

## Main statements

* `mleAt_slotWeightOf`, `mleAt_slotFoldOf`: the weight and the fold are multilinear.
* `sum_slotWeightOf_mul_slotFoldOf`: the cube sum of one router samples its fold.
* `laneClaim_eq_columnSum`: the lane coefficients combine the lane factors of any witness.
* `slotRouting_of_routes`: the slot-routing identity of any routes.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open MvPolynomial
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (mleAt laneWeight)
open BinaryJoltQed.Protocol.Encoding (theta weight)
open BinaryJoltQed.Protocol.Tables (LaneRouter)
open BinaryJoltQed.Verifier.Transcript (F128)

/-! ## The route algebra of one slot geometry -/

section Geometry

variable {n m : ℕ} (src : Fin n → Fin 17) (sel : Fin m → Fin 17)

/-- **The padded point** of a source index `s` and a selector index `h`: the bits of `s` on the
source slots `src`, the bits of `h` on the selector slots `sel` and zero elsewhere. -/
def slotPadAt (s : Fin (2 ^ n)) (h : Fin (2 ^ m)) : Fin 17 → F128 :=
  Function.extend (Fin.append src sel) (Fin.append (bits s) (bits h)) fun _ => 0

/-- **The idle factor** `∏_j (1 + x_j)` over the slots `j` that neither map reads. -/
def slotIdleOf (x : Fin 17 → F128) : F128 :=
  ∏ j, if ∃ i, Fin.append src sel i = j then 1 else 1 + x j

/-- **The route weight** of a router with coefficients `coeff`:
`Idle(x) ∑_{c,s,h} coeff[c, s, h] eq(x_src, s) eq(x_sel, h)`. -/
def slotWeightOf (coeff : Fin 448 → Fin (2 ^ n) → Fin (2 ^ m) → F128) (x : Fin 17 → F128) :
    F128 :=
  slotIdleOf src sel x * ∑ col, ∑ s, ∑ h, coeff col s h *
    eq (fun i => x (src i)) (bits s) * eq (fun i => x (sel i)) (bits h)

/-- **The fold** of a router with table `F`: the extension of `F` read at the source slots of `x`,
then at its selector slots. -/
def slotFoldOf (F : Fin (2 ^ n) → Fin (2 ^ m) → F128) (x : Fin 17 → F128) : F128 :=
  twoPartValue (fun i => x (src i)) (fun i => x (sel i)) F

/-- The route weight on the cube. -/
def slotWeightTableOf (coeff : Fin 448 → Fin (2 ^ n) → Fin (2 ^ m) → F128) :
    Fin (2 ^ 17) → F128 :=
  fun k => slotWeightOf src sel coeff (bits k)

/-- The fold on the cube. -/
def slotFoldTableOf (F : Fin (2 ^ n) → Fin (2 ^ m) → F128) : Fin (2 ^ 17) → F128 :=
  fun k => slotFoldOf src sel F (bits k)

variable {src sel} (inj : Function.Injective (Fin.append src sel))
include inj

/-- The padded point reads `s` on the source slots and `h` on the selector slots. -/
theorem slotPadAt_slots (s : Fin (2 ^ n)) (h : Fin (2 ^ m)) :
    (fun i => slotPadAt src sel s h (src i)) = bits s ∧
      (fun i => slotPadAt src sel s h (sel i)) = bits h := by
  have read := inj.extend_apply (Fin.append (bits s) (bits h)) (fun _ => (0 : F128))
  refine ⟨funext fun i => ?_, funext fun i => ?_⟩
  · simpa only [slotPadAt, Fin.append_left] using read (Fin.castAdd _ i)
  · simpa only [slotPadAt, Fin.append_right] using read (Fin.natAdd _ i)

/-- **One equality weight at the padded point** is the idle factor times the equality weights at
the source and selector slots. -/
theorem eq_slotPadAt (x : Fin 17 → F128) (s : Fin (2 ^ n)) (h : Fin (2 ^ m)) :
    eq x (slotPadAt src sel s h) = slotIdleOf src sel x *
      (eq (fun i => x (src i)) (bits s) * eq (fun i => x (sel i)) (bits h)) := by
  rw [slotPadAt, eq_extend_zero inj, slotIdleOf]
  congr 1
  unfold eq
  rw [Fin.prod_univ_add]
  simp only [Function.comp_apply, Fin.append_left, Fin.append_right]

/-- **The route weight is a sum of equality weights at the padded points**. -/
theorem slotWeightOf_eq_sum (coeff : Fin 448 → Fin (2 ^ n) → Fin (2 ^ m) → F128)
    (x : Fin 17 → F128) :
    slotWeightOf src sel coeff x =
      ∑ col, ∑ s, ∑ h, coeff col s h * eq (slotPadAt src sel s h) x := by
  rw [slotWeightOf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun col _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [show eq (slotPadAt src sel s h) x = eq x (slotPadAt src sel s h) from
    Finset.prod_congr rfl fun _ _ => by ring, eq_slotPadAt inj]
  ring

/-- **The route weight is multilinear in the slot point**. -/
theorem mleAt_slotWeightOf (coeff : Fin 448 → Fin (2 ^ n) → Fin (2 ^ m) → F128)
    (x : Fin 17 → F128) :
    mleAt x (slotWeightTableOf src sel coeff) = slotWeightOf src sel coeff x := by
  have table : slotWeightTableOf src sel coeff = fun k =>
      ∑ col, ∑ s, ∑ h, coeff col s h * eq (slotPadAt src sel s h) (bits k) :=
    funext fun k => slotWeightOf_eq_sum inj coeff (bits k)
  simp only [table, slotWeightOf_eq_sum inj, mleAt_sum, mleAt_const_mul, mleAt_eq]

omit inj in
/-- The fold as a polynomial in the 17 slot variables. -/
theorem eval_rename_slotFold (F : Fin (2 ^ n) → Fin (2 ^ m) → F128) (x : Fin 17 → F128) :
    eval x (rename (Fin.append src sel) (MLE (twoPart F))) = slotFoldOf src sel F x := by
  rw [eval_rename, eval_MLE_twoPart]
  simp only [Function.comp_apply, Fin.append_left, Fin.append_right]
  rfl

/-- **The fold is multilinear in the slot point**. -/
theorem mleAt_slotFoldOf (F : Fin (2 ^ n) → Fin (2 ^ m) → F128) (x : Fin 17 → F128) :
    mleAt x (slotFoldTableOf src sel F) = slotFoldOf src sel F x := by
  have ext := eval_eq_mleAt_of_degreeOf_le_one (rename (Fin.append src sel) (MLE (twoPart F)))
    (degreeOf_rename_le_of_injective inj _ (MLE_degreeOf _)) x
  simp only [eval_rename_slotFold] at ext
  exact ext.symm

/-- **The fold at a padded point** is the entry of its table. -/
theorem slotFoldOf_slotPadAt (F : Fin (2 ^ n) → Fin (2 ^ m) → F128) (s : Fin (2 ^ n))
    (h : Fin (2 ^ m)) : slotFoldOf src sel F (slotPadAt src sel s h) = F s h := by
  rw [slotFoldOf, (slotPadAt_slots inj s h).1, (slotPadAt_slots inj s h).2, ← mleAt_mleAt,
    mleAt_bits, mleAt_bits]

/-- **The cube sum of one router** samples its fold at the padded points:
`∑_u W(u) Fold(u) = ∑_{c,s,h} coeff[c, s, h] F[s, h]`. -/
theorem sum_slotWeightOf_mul_slotFoldOf (coeff : Fin 448 → Fin (2 ^ n) → Fin (2 ^ m) → F128)
    (F : Fin (2 ^ n) → Fin (2 ^ m) → F128) :
    ∑ k, slotWeightTableOf src sel coeff k * slotFoldTableOf src sel F k =
      ∑ col, ∑ s, ∑ h, coeff col s h * F s h := by
  simp only [← slotFoldOf_slotPadAt inj F, ← mleAt_slotFoldOf inj F, slotWeightTableOf,
    slotWeightOf_eq_sum inj, mleAt, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun col _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact Finset.sum_comm

end Geometry

/-! ## The lane side -/

/-- The lane weight of a column collects its contributions to the three forms in each lane
row: `w(c) = ∑_i eq(ρ₁, i) (c_A weight_A(i, c) + c_B weight_B(i, c) + weight_C(i, c))`. -/
theorem laneWeight_eq_formSum (ρ₁ : Fin 6 → F128) (a b : F128) (col : Fin 448) :
    laneWeight ρ₁ a b theta col.val =
      ∑ i : Fin 64, eq ρ₁ (bits (n := 6) i) *
        (a * weight .A i col.val + b * weight .B i col.val + weight .C i col.val) := by
  unfold laneWeight weight
  rw [Protocol.Encoding.entry_eq_spec col]
  cases Protocol.Encoding.entrySpec col.val with
  | none => simp
  | some e =>
    obtain ⟨form, i, k⟩ := e
    have hi : (⟨i.val % 64, Nat.mod_lt _ (by decide)⟩ : Fin 64) = i :=
      Fin.ext (Nat.mod_eq_of_lt i.isLt)
    cases form <;> simp [EvalContext.eqAt, hi, mul_ite] <;> ring

/-- A column indicator picks its column out of a weighted sum over the witness columns. -/
private theorem sum_column_indicator (z : Fin 448 → F128) (n : ℕ) (hn : n < 448) (a : F128) :
    (∑ col : Fin 448, a * (if col.val = n then 1 else 0) * z col) = a * z ⟨n, hn⟩ := by
  have he (col : Fin 448) : col.val = n ↔ col = ⟨n, hn⟩ := by rw [Fin.ext_iff]
  simp [he, mul_ite, ite_mul]

/-- **The form weights of a lane row** read the lane factors. -/
private theorem sum_column_formWeight {T : ℕ} (Z : Fin 448 → Fin T → F128) (t : Fin T)
    (i : Fin 64) (a b : F128) :
    (∑ col : Fin 448,
      (a * weight .A i col.val + b * weight .B i col.val + weight .C i col.val) * Z col t) =
      a * Tables.laneA Z i t + b * Tables.laneB theta Z i t + Tables.laneC theta Z i t := by
  have pick (n : ℕ) (hn : n < 448) (d : F128) := sum_column_indicator (fun col => Z col t) n hn d
  have unit (n : ℕ) (hn : n < 448) :
      (∑ col : Fin 448, (if col.val = n then 1 else 0) * Z col t) = Z ⟨n, hn⟩ t := by
    simpa only [one_mul] using pick n hn 1
  simp only [Protocol.Encoding.weight_A, Protocol.Encoding.weight_B, Protocol.Encoding.weight_C,
    mul_add, add_mul, Finset.sum_add_distrib, ← mul_assoc, Tables.laneA, Tables.laneB,
    Tables.laneC, Tables.laneSmallC, Lane.rightKeyBitColumn]
  rw [pick (64 + i.val) (by omega), pick (128 + i.val) (by omega), pick 12 (by decide),
    unit (192 + i.val) (by omega), pick (256 + i.val) (by omega), pick (320 + i.val) (by omega),
    pick (384 + i.val) (by omega)]
  by_cases hi : i.val < 12
  · simp only [hi, true_and, ite_true]
    rw [pick i.val (by omega)]
  · simp [hi]

/-- **The lane coefficients combine the three lane factors** into the weighted sum of the witness
columns: `c_A A(ρ₁, r₁) + c_B B′(ρ₁, r₁) + C″(ρ₁, r₁) = ∑_j eq(r₁, j) ∑_c w(c) Z[c, j]`, for any
witness `Z`. -/
theorem laneClaim_eq_columnSum {T : ℕ} (Z : Fin 448 → Fin (2 ^ T) → F128) (ρ₁ : Fin 6 → F128)
    (r₁ : Fin T → F128) (a b : F128) :
    a * twoPartValue ρ₁ r₁ (Tables.laneA Z) + b * twoPartValue ρ₁ r₁ (Tables.laneB theta Z) +
        twoPartValue ρ₁ r₁ (Tables.laneC theta Z) =
      ∑ j, eq r₁ (bits j) * ∑ col, laneWeight ρ₁ a b theta col.val * Z col j := by
  have lhs : a * twoPartValue ρ₁ r₁ (Tables.laneA Z) +
      b * twoPartValue ρ₁ r₁ (Tables.laneB theta Z) + twoPartValue ρ₁ r₁ (Tables.laneC theta Z) =
      ∑ i, ∑ j, ∑ col, eq ρ₁ (bits i) * eq r₁ (bits j) *
        ((a * weight .A i col.val + b * weight .B i col.val + weight .C i col.val) * Z col j) := by
    simp only [twoPartValue, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, sum_column_formWeight]
    ring
  rw [lhs]
  simp only [laneWeight_eq_formSum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun col _ => Finset.sum_congr rfl fun i _ => by ring

/-- The weight of the constant one of the control column is `θ⁴ eq(ρ₁, 1)`, Rust's
`ControlOne`. -/
theorem laneWeight_controlColumn (ρ₁ : Fin 6 → F128) (a b : F128) :
    laneWeight ρ₁ a b theta Lane.controlResidualColumn =
      theta ^ 4 * eq ρ₁ (bits (1 : Fin (2 ^ 6))) := by
  rw [laneWeight, Protocol.Encoding.entry_eq_spec ⟨Lane.controlResidualColumn, by decide⟩]
  change 1 * theta ^ 4 * EvalContext.eqAt ρ₁ 1 = _
  rw [one_mul]
  rfl

/-- **The constant one of the control column cancels** in characteristic two, since the cycle
weights sum to one. -/
private theorem cycleSum_remove_control {T : ℕ} (x : Fin T → F128) (w : Fin 448 → F128)
    (z : Fin 448 → Fin (2 ^ T) → F128) :
    (∑ t, eq x (bits t) * ∑ col, w col *
      (z col t + if col.val = Lane.controlResidualColumn then 1 else 0)) + w 1 =
      ∑ t, eq x (bits t) * ∑ col, w col * z col t := by
  have one : (∑ col : Fin 448, w col *
      (if col.val = Lane.controlResidualColumn then 1 else 0)) = w 1 := by
    have he (col : Fin 448) : col.val = Lane.controlResidualColumn ↔ col = 1 := by
      rw [Fin.ext_iff]; rfl
    simp [he, mul_ite]
  have mass : ∑ t, eq x (bits t) = 1 := by
    simpa only [mleAt, mul_one] using mleAt_const x 1
  simp only [mul_add, Finset.sum_add_distrib, one, ← Finset.sum_mul, mass, one_mul, add_assoc,
    CharTwo.add_self_eq_zero, add_zero]

/-- Move the router sum of the routed witness out of the cycle and column sums. -/
private theorem sum_routers_out {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    (e : ι → F128) (wc : κ → F128) (P : ν → κ → ι → F128) :
    ∑ j, e j * ∑ col, wc col * ∑ ρ, P ρ col j = ∑ ρ, ∑ j, e j * ∑ col, wc col * P ρ col j := by
  simp only [Finset.mul_sum]
  exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

/-- Transpose the cycle sum of one router inside its route sums. -/
private theorem sum_cycles_inside {ι κ σ τ : Type} [Fintype ι] [Fintype κ] [Fintype σ]
    [Fintype τ] (e : ι → F128) (wc : κ → F128) (R : κ → σ → τ → F128)
    (S : σ → ι → F128) (H : τ → ι → F128) :
    (∑ t, e t * ∑ col, wc col * ∑ s, ∑ h, R col s h * S s t * H h t) =
      ∑ col, ∑ s, ∑ h, R col s h * wc col * ∑ t, e t * (S s t * H h t) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun col _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun t _ => ?_
  ring

/-! ## The slot-routing identity of any routes -/

section Routes

variable {nB : LaneRouter → ℕ} (src : (ρ : LaneRouter) → Fin (nB ρ) → Fin 17) {T : ℕ}
  (route : (ρ : LaneRouter) → Fin 448 → Fin (2 ^ nB ρ) → Fin (2 ^ ρ.selectBits) → Bool)
  (S : (ρ : LaneRouter) → Fin (2 ^ nB ρ) → Fin (2 ^ T) → F128)
  (H : (ρ : LaneRouter) → Fin (2 ^ ρ.selectBits) → Fin (2 ^ T) → F128)

/-- **The routed witness** of the routes `route` with sources `S` and selectors `H`:
`Z[c, j] + [c = 1] = ∑_ρ ∑_{s,h} Route_ρ[c, s, h] S_ρ[s, j] H_ρ[h, j]`. -/
def routedWitnessOf (col : Fin 448) (j : Fin (2 ^ T)) : F128 :=
  (∑ ρ, ∑ s, ∑ h, Tables.ofBool (route ρ col s h) * S ρ s j * H ρ h j) +
    if col.val = Lane.controlResidualColumn then 1 else 0

/-- The coefficient `Route_ρ[c, s, h] · w(c)` of the route weight. -/
def routeCoeffOf (ρ₁ : Fin 6 → F128) (c : Fin 2 → F128) (ρ : LaneRouter) (col : Fin 448)
    (s : Fin (2 ^ nB ρ)) (h : Fin (2 ^ ρ.selectBits)) : F128 :=
  Tables.ofBool (route ρ col s h) * laneWeight ρ₁ (c 0) (c 1) theta col.val

/-- The fold table `Fold_ρ[s, h] = ∑_j eq(r₁, j) S_ρ[s, j] H_ρ[h, j]`. -/
def routerFoldOf (r₁ : Fin T → F128) (ρ : LaneRouter) (s : Fin (2 ^ nB ρ))
    (h : Fin (2 ^ ρ.selectBits)) : F128 :=
  ∑ j, eq r₁ (bits j) * (S ρ s j * H ρ h j)

/-- **The slot-routing identity of any routes**: for source slot maps `src` that are disjoint
from the selector slots of each router, the lane factors of the routed witness of any routes
satisfy `c_A A + c_B B′ + C″ + θ⁴ eq(ρ₁, 1) = ∑_u ∑_ρ W_ρ(u) Fold_ρ(u)`. -/
theorem slotRouting_of_routes
    (inj : ∀ ρ, Function.Injective (Fin.append (src ρ) ρ.selectSlot))
    (ρ₁ : Fin 6 → F128) (r₁ : Fin T → F128) (c : Fin 2 → F128) :
    slotClaim ρ₁ c (laneTrueValues (routedWitnessOf route S H) ρ₁ r₁) =
      ∑ k, ∑ ρ, slotWeightTableOf (src ρ) ρ.selectSlot (routeCoeffOf route ρ₁ c ρ) k *
        slotFoldTableOf (src ρ) ρ.selectSlot (routerFoldOf S H r₁ ρ) k := by
  rw [Finset.sum_comm]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun ρ _ =>
    (sum_slotWeightOf_mul_slotFoldOf (inj ρ) _ _).symm)
  rw [slotClaim, ← laneWeight_controlColumn ρ₁ (c 0) (c 1)]
  refine (congrArg (· + _) (laneClaim_eq_columnSum _ ρ₁ r₁ (c 0) (c 1))).trans ?_
  refine (cycleSum_remove_control r₁ (fun col => laneWeight ρ₁ (c 0) (c 1) theta col.val)
    (fun col j => ∑ ρ, ∑ s, ∑ h, Tables.ofBool (route ρ col s h) * S ρ s j * H ρ h j)).trans ?_
  rw [sum_routers_out]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [sum_cycles_inside]
  rfl

end Routes

end BinaryJoltQed.Piop.Stages
