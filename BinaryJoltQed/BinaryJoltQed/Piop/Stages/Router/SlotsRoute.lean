import BinaryJoltQed.Piop.Stages.Router.Slots

/-!
# The route algebra of `router.slots`

This file proves the three facts of the route algebra that the certificate of `router.slots`
uses: the route weight `W_ρ` and the fold `Fold_ρ` are multilinear in the slot point, and the
slot-routing identity holds at the true values of the lane factors. That identity is the paper's
`eq:piop-2a`, obtained from the routing identity `eq:piop-routing`.

The slots of router `ρ` split the 17 coordinates of the slot point into its source slots, its
selector slots and its idle slots (Rust `source_slots_for`, `selector_slots_for` and
`idle_slots_for`, `crates/binary-jolt-verifier/src/public/routes.rs:305-319`). For a
source index `s` and a selector index `h`, the *padded point* `pad(s, h)` is `s` on the source
slots, `h` on the selector slots and zero on the idle slots. One equality weight at the padded
point is the product of the idle factor and the two equality weights of the route weight,

`eq(x, pad(s, h)) = Idle_ρ(x) · eq(x_src, s) · eq(x_sel, h)`,

so the route weight is a sum of equality weights `eq(·, pad(s, h))` and is multilinear. The fold
is the extension of its table renamed onto the router's slots, a polynomial of degree at most one
in each variable. Summing the route weight against the fold over the cube samples the fold at
the padded points, where it is the entry `Fold_ρ[s, h]` of its table. On the other side, the lane
coefficients combine the three lane factors into the weighted sum of the witness columns, the
routed witness is the sum of the router contributions plus the constant one of the control
column, and the constant cancels against `θ⁴ eq(ρ₁, 1)`.

## Main definitions

* `routerSlotMap`: the source slots, then the selector slots, of a router.
* `slotPad`: the padded point of a source and a selector index.
* `slotRouteCoeff`: the coefficient `Route_ρ[c, s, h] · w(c)` of the route weight.
* `slotFoldPoly`: the fold as a polynomial in the 17 slot variables, the extension of its table
  renamed onto the router's slots.

## Main statements

* `eval_eq_mleAt_of_degreeOf_le_one`: a polynomial of degree at most one in each variable is the
  extension of its cube values.
* `slotWeight_eq_sum`: the route weight is a sum of equality weights at the padded points.
* `sum_slotWeight_mul_slotFold`: the cube sum of one router samples its fold at the padded points.
* `slotWeightMultilinear`, `slotFoldMultilinear`, `slotRoutingIdentity`: the three facts.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open MvPolynomial
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (mleAt laneWeight)
open BinaryJoltQed.Protocol.Encoding (theta weight)
open BinaryJoltQed.Protocol.Tables (LaneRouter)
open BinaryJoltQed.Verifier (Admitted)
open BinaryJoltQed.Verifier.Transcript (F128)

variable (admitted : Admitted)

/-! ## Multilinear polynomials -/

/-- **A polynomial of degree at most one in each variable is the extension of its cube
values**: `p(x) = ∑_k eq(x, k) p(k)` at every point `x`. -/
theorem eval_eq_mleAt_of_degreeOf_le_one {n : ℕ} (p : MvPolynomial (Fin n) F128)
    (hp : ∀ i, p.degreeOf i ≤ 1) (x : Fin n → F128) :
    eval x p = mleAt x fun k => eval (bits k) p := by
  have h := eq_MLE_of_degreeOf_le_one_of_eval_zeroOne_eq
    (fun b => eval (bits (finFunctionFinEquiv b)) p) p hp
    fun b => congrArg (eval · p) (funext (Exec.bits_finFunctionFinEquiv b)).symm
  conv_lhs => rw [h]
  rw [Stages.eval_MLE]
  simp only [Equiv.apply_symm_apply]

/-- An injective renaming keeps a bound on the degree in each variable; a variable outside the
image has degree zero. -/
theorem degreeOf_rename_le_of_injective {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (p : MvPolynomial σ F128) {d : ℕ} (hp : ∀ i, p.degreeOf i ≤ d) (j : τ) :
    (rename f p).degreeOf j ≤ d := by
  classical
  by_cases hz : (rename f p).degreeOf j = 0
  · exact hz.le.trans (Nat.zero_le _)
  obtain ⟨i, _, rfl⟩ := mem_vars_rename f p (mem_vars_iff_degreeOf_ne_zero.mpr hz)
  rw [degreeOf_rename_of_injective hf]
  exact hp i

/-- The equality weight is symmetric. -/
private theorem eq_symm' {n : ℕ} (x y : Fin n → F128) : eq x y = eq y x :=
  Finset.prod_congr rfl fun _ _ => by ring

/-- **The equality weight at a point extended by zero** off an injective map `f` is the product
of the factors `1 + x_j` off the image of `f` and the equality weight at `x ∘ f`. -/
theorem eq_extend_zero {m n : ℕ} {f : Fin m → Fin n} (inj : Function.Injective f)
    (x : Fin n → F128) (b : Fin m → F128) :
    eq x (Function.extend f b fun _ => 0) =
      (∏ j, if ∃ i, f i = j then 1 else 1 + x j) * eq (x ∘ f) b := by
  classical
  let used := Finset.univ.image f
  have active (j : Fin n) : (∃ i, f i = j) ↔ j ∈ used := by simp [used]
  let term := fun j => 1 + x j + Function.extend f b (fun _ => 0) j
  have part : (∏ j ∈ used, term j) = eq (x ∘ f) b := by
    rw [Finset.prod_image inj.injOn]
    simp only [eq, term, Function.comp_apply, inj.extend_apply]
  rw [← part, ← Finset.prod_ite_mem_eq used term, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : ∃ i, f i = j
  · rw [ite_eq_left hj, ite_eq_left ((active j).mp hj), one_mul]
  · rw [ite_eq_right hj, ite_eq_right (mt (active j).mpr hj), mul_one]
    simp [Function.extend_apply' _ _ _ hj]

/-! ## The slots of a router and the padded points -/

/-- **The slots of router `ρ`**: its source slots, then its selector slots, the coordinates of
the slot point at which Rust opens its fold, `restriction_for(ρ, x)`
(`crates/binary-jolt-verifier/src/public/routes.rs::restriction_for`, lines 347-368). -/
def routerSlotMap (ρ : LaneRouter) : Fin (ρ.sourceBits + ρ.selectBits) → Fin 17 :=
  Fin.append ρ.sourceSlot ρ.selectSlot

/-- The source and selector slots of a router are distinct. -/
theorem routerSlotMap_injective (ρ : LaneRouter) : Function.Injective (routerSlotMap ρ) := by
  change ∀ i j, routerSlotMap ρ i = routerSlotMap ρ j → i = j
  cases ρ <;> decide

/-- **The padded point** of a source index `s` and a selector index `h` of router `ρ`: the bits
of `s` on the source slots, the bits of `h` on the selector slots and zero on the idle slots. -/
def slotPad (ρ : LaneRouter) (s : Fin (2 ^ ρ.sourceBits)) (h : Fin (2 ^ ρ.selectBits)) :
    Fin 17 → F128 :=
  Function.extend (routerSlotMap ρ) (Fin.append (bits s) (bits h)) fun _ => 0

/-- The padded point reads `s` on the source slots and `h` on the selector slots. -/
theorem slotPad_slots (ρ : LaneRouter) (s : Fin (2 ^ ρ.sourceBits))
    (h : Fin (2 ^ ρ.selectBits)) :
    (fun i => slotPad ρ s h (ρ.sourceSlot i)) = bits s ∧
      (fun i => slotPad ρ s h (ρ.selectSlot i)) = bits h := by
  have read := (routerSlotMap_injective ρ).extend_apply (Fin.append (bits s) (bits h))
    (fun _ => (0 : F128))
  refine ⟨funext fun i => ?_, funext fun i => ?_⟩
  · simpa only [slotPad, routerSlotMap, Fin.append_left] using read (Fin.castAdd _ i)
  · simpa only [slotPad, routerSlotMap, Fin.append_right] using read (Fin.natAdd _ i)

/-- **The idle factor** `Idle_ρ(x)` is the product of `1 + x_j` over the slots `j` that the
router does not read (Rust `idle_slots_for`,
`crates/binary-jolt-verifier/src/public/routes.rs::idle_slots_for`, lines 315-319). -/
theorem prod_idle_eq (ρ₁ : Fin 6 → F128) (c : Fin 2 → F128) (x : Fin 17 → F128)
    (ρ : LaneRouter) :
    (∏ j, if ∃ i, routerSlotMap ρ i = j then 1 else 1 + x j) =
      (slotContext admitted ρ₁ c x).idle ρ := by
  classical
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul]
  cases ρ
  · rw [show Finset.univ.filter (fun j => ¬ ∃ i, routerSlotMap .variant i = j) = {16} by
      decide, Finset.prod_singleton]
    rfl
  · rw [show Finset.univ.filter (fun j => ¬ ∃ i, routerSlotMap .shift i = j) = {15, 16} by
      decide, Finset.prod_insert (by decide), Finset.prod_singleton]
    rfl
  · rw [show Finset.univ.filter (fun j => ¬ ∃ i, routerSlotMap .memory i = j) = {10, 15, 16} by
      decide, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_singleton, ← mul_assoc]
    rfl
  · rw [show Finset.univ.filter (fun j => ¬ ∃ i, routerSlotMap .compare i = j) = ∅ by
      decide, Finset.prod_empty]
    rfl
  · rw [show Finset.univ.filter (fun j => ¬ ∃ i, routerSlotMap .branch i = j) =
        Finset.univ.image fun i : Fin 10 => (⟨7 + i.val, by omega⟩ : Fin 17) by decide,
      Finset.prod_image fun i _ k _ hik => Fin.ext (by simpa using hik)]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [EvalContext.coord, slotContext, dite_eq_left (show 7 + i.val < 17 by omega)]

/-- **One equality weight at the padded point** is the idle factor times the equality weights
at the source and selector slots:
`eq(x, pad(s, h)) = Idle_ρ(x) · eq(x_src, s) · eq(x_sel, h)`. -/
theorem eq_slotPad (ρ₁ : Fin 6 → F128) (c : Fin 2 → F128) (x : Fin 17 → F128) (ρ : LaneRouter)
    (s : Fin (2 ^ ρ.sourceBits)) (h : Fin (2 ^ ρ.selectBits)) :
    eq x (slotPad ρ s h) = (slotContext admitted ρ₁ c x).idle ρ *
      (eq (fun i => x (ρ.sourceSlot i)) (bits s) * eq (fun i => x (ρ.selectSlot i)) (bits h)) := by
  rw [slotPad, eq_extend_zero (routerSlotMap_injective ρ), prod_idle_eq]
  congr 1
  unfold eq
  rw [Fin.prod_univ_add]
  simp only [Function.comp_apply, routerSlotMap, Fin.append_left, Fin.append_right]

/-! ## The route weight and the fold are multilinear -/

/-- **The coefficient of the route weight** at witness column `col`, source index `s` and
selector index `h`: `Route_ρ[col, s, h] · w(col)`, the route bit times the lane weight of the
column at `ρ₁` with the coefficients `c`. -/
def slotRouteCoeff (ρ₁ : Fin 6 → F128) (c : Fin 2 → F128) (ρ : LaneRouter) (col : Fin 448)
    (s : Fin (2 ^ ρ.sourceBits)) (h : Fin (2 ^ ρ.selectBits)) : F128 :=
  Tables.ofBool (Routes.laneRoute admitted.widths admitted.lowestAddress.toBitVec.toNat ρ col s h) *
    laneWeight ρ₁ (c 0) (c 1) theta col.val

/-- **The route weight is a sum of equality weights at the padded points**:
`W_ρ(x) = ∑_{c,s,h} Route_ρ[c, s, h] w(c) eq(pad(s, h), x)`. -/
theorem slotWeight_eq_sum (ρ₁ : Fin 6 → F128) (c : Fin 2 → F128) (x : Fin 17 → F128)
    (ρ : LaneRouter) :
    slotWeight admitted ρ₁ c x ρ =
      ∑ col, ∑ s, ∑ h, slotRouteCoeff admitted ρ₁ c ρ col s h * eq (slotPad ρ s h) x := by
  rw [slotWeight, EvalContext.routeWeight, Finset.mul_sum]
  refine Finset.sum_congr rfl fun col _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [eq_symm' (slotPad ρ s h) x, eq_slotPad admitted ρ₁ c]
  exact (fun a b d e f => by ring : ∀ a b d e f : F128,
    a * (b * d * e * f) = b * d * (a * (e * f))) _ _ _ _ _

/-- **The route weight is multilinear in the slot point**: `W̃_ρ(x) = W_ρ(x)`. -/
theorem slotWeightMultilinear : SlotWeightMultilinear admitted := by
  intro ρ₁ c x ρ
  have table : slotWeightTable admitted ρ₁ c ρ = fun k =>
      ∑ col, ∑ s, ∑ h, slotRouteCoeff admitted ρ₁ c ρ col s h * eq (slotPad ρ s h) (bits k) :=
    funext fun k => slotWeight_eq_sum admitted ρ₁ c (bits k) ρ
  simp only [table, slotWeight_eq_sum, mleAt_sum, mleAt_const_mul, mleAt_eq]

/-- **The fold of router `ρ` as a polynomial** in the 17 slot variables: the extension of its
fold table on its source and selector variables, renamed onto its slots. -/
def slotFoldPoly (w : BitTable admitted) (r₁ : Fin admitted.logT → F128) (ρ : LaneRouter) :
    MvPolynomial (Fin 17) F128 :=
  rename (routerSlotMap ρ) (MLE (twoPart
    (Tables.routerFold admitted.widths (fieldTable w) admitted.pub (fun j => eq r₁ (bits j)) ρ)))

/-- The fold polynomial at `x` is the fold `Fold_ρ(x)`. -/
theorem eval_slotFoldPoly (w : BitTable admitted) (r₁ : Fin admitted.logT → F128)
    (x : Fin 17 → F128) (ρ : LaneRouter) :
    eval x (slotFoldPoly admitted w r₁ ρ) = slotFold admitted w r₁ x ρ := by
  rw [slotFoldPoly, eval_rename, eval_MLE_twoPart]
  simp only [Function.comp_apply, routerSlotMap, Fin.append_left, Fin.append_right]
  rfl

/-- **The fold is multilinear in the slot point**: `F̃old_ρ(x) = Fold_ρ(x)`. -/
theorem slotFoldMultilinear : SlotFoldMultilinear admitted := by
  intro w r₁ x ρ
  have ext := eval_eq_mleAt_of_degreeOf_le_one (slotFoldPoly admitted w r₁ ρ)
    (degreeOf_rename_le_of_injective (routerSlotMap_injective ρ) _ (MLE_degreeOf _)) x
  simp only [eval_slotFoldPoly] at ext
  exact ext.symm

/-- **The fold at a padded point** is the entry of its table, `Fold_ρ(pad(s, h)) = Fold_ρ[s, h]`. -/
theorem slotFold_slotPad (w : BitTable admitted) (r₁ : Fin admitted.logT → F128) (ρ : LaneRouter)
    (s : Fin (2 ^ ρ.sourceBits)) (h : Fin (2 ^ ρ.selectBits)) :
    slotFold admitted w r₁ (slotPad ρ s h) ρ =
      Tables.routerFold admitted.widths (fieldTable w) admitted.pub (fun j => eq r₁ (bits j)) ρ
        s h := by
  rw [slotFold, (slotPad_slots ρ s h).1, (slotPad_slots ρ s h).2, ← mleAt_mleAt, mleAt_bits,
    mleAt_bits]

/-- **The cube sum of one router** samples its fold at the padded points:
`∑_u W_ρ(u) Fold_ρ(u) = ∑_{c,s,h} Route_ρ[c, s, h] w(c) Fold_ρ[s, h]`. -/
theorem sum_slotWeight_mul_slotFold (w : BitTable admitted) (ρ₁ : Fin 6 → F128)
    (c : Fin 2 → F128) (r₁ : Fin admitted.logT → F128) (ρ : LaneRouter) :
    ∑ k, slotWeightTable admitted ρ₁ c ρ k * slotFoldTable admitted w r₁ ρ k =
      ∑ col, ∑ s, ∑ h, slotRouteCoeff admitted ρ₁ c ρ col s h *
        Tables.routerFold admitted.widths (fieldTable w) admitted.pub (fun j => eq r₁ (bits j))
          ρ s h := by
  simp only [← slotFold_slotPad, ← slotFoldMultilinear admitted w r₁, slotWeightTable,
    slotWeight_eq_sum, mleAt, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun col _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact Finset.sum_comm

/-! ## The lane side of the slot-routing identity -/

/-- The lane weight of a column collects its contributions to the three forms in each lane
row: `w(c) = ∑_i eq(ρ₁, i) (c_A weight_A(i, c) + c_B weight_B(i, c) + weight_C(i, c))`. -/
private theorem laneWeight_eq_sum (ρ₁ : Fin 6 → F128) (a b : F128) (col : Fin 448) :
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
private theorem sum_indicator (z : Fin 448 → F128) (n : ℕ) (hn : n < 448) (a : F128) :
    (∑ col : Fin 448, a * (if col.val = n then 1 else 0) * z col) = a * z ⟨n, hn⟩ := by
  have he (col : Fin 448) : col.val = n ↔ col = ⟨n, hn⟩ := by rw [Fin.ext_iff]
  simp [he, mul_ite, ite_mul]

/-- **The form weights of a lane row** read the lane factors: summing the witness columns with
the weights `c_A weight_A + c_B weight_B + weight_C` of row `i` gives `c_A A + c_B B′ + C″`
there. -/
private theorem sum_formWeight {T : ℕ} (Z : Fin 448 → Fin T → F128) (t : Fin T) (i : Fin 64)
    (a b : F128) :
    (∑ col : Fin 448,
      (a * weight .A i col.val + b * weight .B i col.val + weight .C i col.val) * Z col t) =
      a * Tables.laneA Z i t + b * Tables.laneB theta Z i t + Tables.laneC theta Z i t := by
  have pick (n : ℕ) (hn : n < 448) (d : F128) := sum_indicator (fun col => Z col t) n hn d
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
columns: `c_A A(ρ₁, r₁) + c_B B′(ρ₁, r₁) + C″(ρ₁, r₁) = ∑_j eq(r₁, j) ∑_c w(c) Z[c, j]`. -/
private theorem combine_lanes {T : ℕ} (Z : Fin 448 → Fin (2 ^ T) → F128) (ρ₁ : Fin 6 → F128)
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
    rw [← Finset.mul_sum, sum_formWeight]
    ring
  rw [lhs]
  simp only [laneWeight_eq_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun col _ => Finset.sum_congr rfl fun i _ => by ring

/-- The weight of the constant one of the control column is `θ⁴ eq(ρ₁, 1)`, Rust's
`ControlOne`. -/
private theorem control_laneWeight (ρ₁ : Fin 6 → F128) (a b : F128) :
    laneWeight ρ₁ a b theta Lane.controlResidualColumn =
      theta ^ 4 * eq ρ₁ (bits (1 : Fin (2 ^ 6))) := by
  rw [laneWeight, Protocol.Encoding.entry_eq_spec ⟨Lane.controlResidualColumn, by decide⟩]
  change 1 * theta ^ 4 * EvalContext.eqAt ρ₁ 1 = _
  rw [one_mul]
  rfl

/-- **The constant one of the control column cancels**: its weighted sum over the cycles is its
lane weight, since the cycle weights sum to one, and in characteristic two adding it twice
leaves nothing. -/
private theorem remove_control {m : ℕ} (x : Fin m → F128) (w : Fin 448 → F128)
    (z : Fin 448 → Fin (2 ^ m) → F128) :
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
private theorem pull_routers {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    (e : ι → F128) (wc : κ → F128) (P : ν → κ → ι → F128) :
    ∑ j, e j * ∑ col, wc col * ∑ ρ, P ρ col j = ∑ ρ, ∑ j, e j * ∑ col, wc col * P ρ col j := by
  simp only [Finset.mul_sum]
  exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

/-- Transpose the cycle sum of one router inside its route sums. -/
private theorem transpose_routes {ι κ σ τ : Type} [Fintype ι] [Fintype κ] [Fintype σ]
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

/-- **The slot-routing identity**: the paper's `eq:piop-2a` at the true values of the lane
factors, obtained from the routing identity `eq:piop-routing`, which holds here because the model
defines the routed witness by the routes (`Tables.routedWitness`):
`c_A A + c_B B′ + C″ + θ⁴ eq(ρ₁, 1) = ∑_u ∑_ρ W_ρ(u) Fold_ρ(u)`. Rust's verifier checks the
Sum-check that starts from this claim
(`crates/binary-jolt-verifier/src/stages/router/slots/lane.rs::RouterShortLane`, lines 18-29). -/
theorem slotRoutingIdentity : SlotRoutingIdentity admitted := by
  intro w ρ₁ r₁ c
  rw [Finset.sum_comm]
  simp only [sum_slotWeight_mul_slotFold]
  rw [slotClaim, ← control_laneWeight ρ₁ (c 0) (c 1)]
  refine (congrArg (· + _) (combine_lanes (outerLaneWitness w) ρ₁ r₁ (c 0) (c 1))).trans ?_
  refine (remove_control r₁ (fun col => laneWeight ρ₁ (c 0) (c 1) theta col.val)
    (fun col j => ∑ ρ, ∑ s, ∑ h, Tables.ofBool
      (Routes.laneRoute admitted.widths admitted.lowestAddress.toBitVec.toNat ρ col s h) *
        Tables.source admitted.widths (fieldTable w) admitted.pub ρ s j *
        Tables.select admitted.widths (fieldTable w) admitted.pub ρ h j)).trans ?_
  rw [pull_routers]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [transpose_routes]
  rfl

end BinaryJoltQed.Piop.Stages
