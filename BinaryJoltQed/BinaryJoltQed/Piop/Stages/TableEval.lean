import ArkLib.Data.CodingTheory.ProximityGenerator.ZeroEvading
import BinaryJoltQed.Exec.Committed
import BinaryJoltQed.Exec.SparseIo
import BinaryJoltQed.Piop.Stages.Seq

/-!
# Tables at field points, and the draws that test them

A stage member is often a product of the multilinear extensions of a few tables on the Boolean
cube of its window, and its claims are tables read at field points. This file collects the facts
about such products and readings that the stages share.

A table `f` indexed by integers is read at a field point `x` as its multilinear extension
`f̃(x) = ∑_i eq(x, i) f(i)` (`EvalContext.mleAt`). A table on two integer parts, low part first,
is read at `(x, y)` as `twoPartValue x y f = ∑_{i,j} eq(x, i) eq(y, j) f(i, j)`, and a table on
three parts as `threePartValue`. On the cube of `m + n` variables the two-part table is
`twoPart f`, and on `n` variables a one-part table is `onePart f`.

## Main definitions

* `twoPartValue`, `threePartValue`: the extensions of tables on two and three integer parts.
* `onePart`, `twoPart`: tables on one and two integer parts as tables on the cube.
* `onePartProd`, `twoPartProd`: the products of the extensions of lists of such tables.

## Main statements

* `degreeOf_prod_MLE_le`, `cubeSum_prod_MLE`, `eval_prod_MLE`: a product of multilinear
  extensions has degree at most the number of factors in each variable, sums over the cube to the
  sum of the product of the tables, and at a point is the product of the extensions there.
* `eval_MLE_onePart`, `eval_MLE_twoPart`, `sum_onePart`, `sum_twoPart`: one- and two-part tables
  on the cube, read at a point and summed.
* `degreeOf_onePartProd_le`, `cubeSum_onePartProd`, `eval_onePartProd` and their two-part peers:
  the degree, the sum over the cube and the value at a point of a product of a list of tables.
* `mleAt_const`, `mleAt_eq`, `mleAt_add`, `mleAt_const_mul`, `mleAt_mleAt`,
  `twoPartValue_const_left`, `twoPartValue_mleAt`, `mleAt_sum`, `mleAt_mul_const`, `mleAt_bits`:
  rules for reading tables at points.
* `eval_MLE`: the multilinear extension of a table on the cube is the table read at a point.
* `mleAt_lt`, `mleAt_ite_lt`: the comparison tables read at a point.
* `mleAt_append_slice`, `mleAt_append_mul`, `mleAt_append_mul₃`: a table on slices of its index,
  read at a concatenated point, is read slice by slice; `Tables.slice_slice` composes slices.
* `cubeSum_add`, `Hosted.cubeSum_C_mul`, `cubeSum_list_sum`, `degreeOf_list_sum_le`: the sum over
  the cube is additive and commutes with a constant factor, and a sum of polynomials has at most
  their largest degree.
* `prob_mleAt_eq_zero_le`, `prob_dot_eq`, `prob_affine_zero`: a nonzero table vanishes at a
  uniform point with probability at most `n / |F|`, and a uniform combination hides a difference,
  or a nonzero affine function vanishes, with probability at most `1 / |F|`.
* `prob_forall_affine_zero`: a family of affine residuals, not all zero, vanishes together with
  probability at most `1 / |F|`.
* `prob_le_of_not_and`, `prob_le_of_not_imp`: a draw is bounded by the first false claim, and a
  claim the draw does not touch costs nothing.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open MvPolynomial Matrix OracleComp CoreDefinitions
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (mleAt)
open BinaryJoltQed.Verifier.Transcript (F128)
open scoped ENNReal

/-- **A table on two integer parts read at a field point**, low part first:
`∑_{i,j} eq(x, i) eq(y, j) f(i, j)`, the extension of `BooleanTable.ofTwo` at `(x, y)`. -/
def twoPartValue {m n : ℕ} (x : Fin m → F128) (y : Fin n → F128)
    (f : Fin (2 ^ m) → Fin (2 ^ n) → F128) : F128 :=
  ∑ i, ∑ j, eq x (bits i) * eq y (bits j) * f i j

/-- **A table on three integer parts read at a field point**, low part first:
`∑_{i,j,k} eq(x, i) eq(y, j) eq(z, k) f(i, j, k)`. -/
def threePartValue {m n l : ℕ} (x : Fin m → F128) (y : Fin n → F128) (z : Fin l → F128)
    (f : Fin (2 ^ m) → Fin (2 ^ n) → Fin (2 ^ l) → F128) : F128 :=
  ∑ i, ∑ j, ∑ k, eq x (bits i) * eq y (bits j) * eq z (bits k) * f i j k

section Products

variable {n : ℕ}

/-- The multilinear extension of a table on the cube at `x` is the table, indexed low bit
first, read at `x`. -/
theorem eval_MLE (x : Fin n → F128) (f : (Fin n → Fin 2) → F128) :
    eval x (MLE f) = mleAt x fun i => f (finFunctionFinEquiv.symm i) := by
  rw [mleAt, ← finFunctionFinEquiv.sum_comp, MLE_eval]
  refine Finset.sum_congr rfl fun b _ => ?_
  have digits : (bits (finFunctionFinEquiv b) : Fin n → F128) = (b : Fin n → F128) :=
    funext (Exec.bits_finFunctionFinEquiv b)
  rw [Equiv.symm_apply_apply, digits, eq_eq_eqTilde, eqTilde, eqPolynomial_symm]
  rfl

/-- Each variable of a product of multilinear extensions has degree at most the number of
factors. -/
theorem degreeOf_prod_MLE_le {ι : Type} [Fintype ι] (T : ι → (Fin n → Fin 2) → F128)
    (k : Fin n) : (∏ i, MLE (T i)).degreeOf k ≤ Fintype.card ι := by
  refine (degreeOf_prod_le _ _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => MLE_degreeOf _ k).trans ?_
  simp

/-- The grid point `![0, 1] ∘ y` is the Boolean point `y` read in the field. -/
private theorem grid (y : Fin n → Fin 2) :
    (![0, 1] : Fin 2 → F128) ∘ y = fun k => ((y k : ℕ) : F128) := by
  funext k
  change (![0, 1] : Fin 2 → F128) (y k) = _
  generalize y k = b
  fin_cases b <;> simp

/-- **A product of multilinear extensions sums over the cube** to `∑_y ∏_i T_i(y)`. -/
theorem cubeSum_prod_MLE {ι : Type} [Fintype ι] (T : ι → (Fin n → Fin 2) → F128) :
    Hosted.cubeSum (∏ i, MLE (T i)) = ∑ y, ∏ i, T i y := by
  unfold Hosted.cubeSum
  simp only [grid, map_prod]
  exact Finset.sum_congr rfl fun y _ => Finset.prod_congr rfl fun i _ => MLE_eval_zeroOne y _

/-- **A product of multilinear extensions at a point** is the product of the extensions there. -/
theorem eval_prod_MLE {ι : Type} [Fintype ι] (T : ι → (Fin n → Fin 2) → F128)
    (u : Fin n → F128) : eval u (∏ i, MLE (T i)) = ∏ i, eval u (MLE (T i)) :=
  map_prod _ _ _

end Products

section Parts

variable {m n l : ℕ}

/-- **A table on one integer part as a table on the cube**: the value at the Boolean point `y`
is the value at the integer whose bits, least significant first, are `y`. -/
def onePart (f : Fin (2 ^ n) → F128) (y : Fin n → Fin 2) : F128 :=
  f (finFunctionFinEquiv y)

/-- **A table on two integer parts as a table on the cube of `m + n` variables**: the first `m`
coordinates give the low index and the last `n` the high index, as `BooleanTable.ofTwo` reads
them. -/
def twoPart (f : Fin (2 ^ m) → Fin (2 ^ n) → F128) (y : Fin (m + n) → Fin 2) : F128 :=
  f (finFunctionFinEquiv fun i => y (Fin.castAdd n i))
    (finFunctionFinEquiv fun i => y (Fin.natAdd m i))

/-- A one-part table on the cube, at a point, is the table read there. -/
theorem eval_MLE_onePart (f : Fin (2 ^ n) → F128) (u : Fin n → F128) :
    eval u (MLE (onePart f)) = mleAt u f :=
  (eval_MLE u _).trans (Exec.extension_ofOne f u)

/-- **A two-part table on the cube, at a point,** is the two-part reading at the point's low
and high parts. -/
theorem eval_MLE_twoPart (f : Fin (2 ^ m) → Fin (2 ^ n) → F128) (u : Fin (m + n) → F128) :
    eval u (MLE (twoPart f)) =
      twoPartValue (fun i => u (Fin.castAdd n i)) (fun i => u (Fin.natAdd m i)) f := by
  refine (eval_MLE u _).trans ((Exec.extension_ofTwo f u).trans ?_)
  simp only [mleAt, twoPartValue, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A one-part table sums over the cube to the sum over its indices. -/
theorem sum_onePart (f : Fin (2 ^ n) → F128) : ∑ y, onePart f y = ∑ k, f k :=
  finFunctionFinEquiv.sum_comp f

/-- A two-part table sums over the cube to the double sum over its indices. -/
theorem sum_twoPart (f : Fin (2 ^ m) → Fin (2 ^ n) → F128) :
    ∑ y, twoPart f y = ∑ i, ∑ j, f i j := by
  rw [← (Fin.appendEquiv m n).sum_comp, Fintype.sum_prod_type, ← finFunctionFinEquiv.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← finFunctionFinEquiv.sum_comp]
  simp only [twoPart, Fin.appendEquiv_apply, Fin.append_left, Fin.append_right]

/-- **The product of the extensions of a list of one-part tables**, the polynomial of a member
whose summand at cycle `j` is `∏_f f(j)`. A list fixes the order of the factors and lets their
number vary with the member. -/
def onePartProd (fs : List (Fin (2 ^ n) → F128)) : MvPolynomial (Fin n) F128 :=
  (fs.map fun f => MLE (onePart f)).prod

/-- **The product of the extensions of a list of two-part tables** on the cube of `m + n`
variables, low part first. -/
def twoPartProd (fs : List (Fin (2 ^ m) → Fin (2 ^ n) → F128)) :
    MvPolynomial (Fin (m + n)) F128 :=
  (fs.map fun f => MLE (twoPart f)).prod

/-- A product of the extensions of a list of tables has degree at most the length of the list in
each variable. -/
private theorem degreeOf_prod_map_MLE_le {α : Type} (g : α → (Fin n → Fin 2) → F128)
    (fs : List α) (k : Fin n) : ((fs.map fun f => MLE (g f)).prod).degreeOf k ≤ fs.length := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, add_comm]
    exact (degreeOf_mul_le k _ _).trans (Nat.add_le_add (MLE_degreeOf _ k) ih)

/-- A product of the extensions of a list of tables sums over the cube to the sum of the
products of the tables. -/
private theorem cubeSum_prod_map_MLE {α : Type} (g : α → (Fin n → Fin 2) → F128)
    (fs : List α) :
    Hosted.cubeSum (fs.map fun f => MLE (g f)).prod = ∑ y, (fs.map fun f => g f y).prod := by
  unfold Hosted.cubeSum
  simp only [grid, map_list_prod, List.map_map]
  exact Finset.sum_congr rfl fun y _ =>
    congrArg List.prod (List.map_congr_left fun f _ => MLE_eval_zeroOne y (g f))

/-- Each cycle variable of `onePartProd fs` has degree at most the number of factors. -/
theorem degreeOf_onePartProd_le (fs : List (Fin (2 ^ n) → F128)) (k : Fin n) :
    (onePartProd fs).degreeOf k ≤ fs.length :=
  degreeOf_prod_map_MLE_le onePart fs k

/-- Each variable of `twoPartProd fs` has degree at most the number of factors. -/
theorem degreeOf_twoPartProd_le (fs : List (Fin (2 ^ m) → Fin (2 ^ n) → F128))
    (k : Fin (m + n)) : (twoPartProd fs).degreeOf k ≤ fs.length :=
  degreeOf_prod_map_MLE_le twoPart fs k

/-- **`onePartProd fs` sums over the cube** to `∑_j ∏_f f(j)`. -/
theorem cubeSum_onePartProd (fs : List (Fin (2 ^ n) → F128)) :
    Hosted.cubeSum (onePartProd fs) = ∑ j, (fs.map fun f => f j).prod :=
  (cubeSum_prod_map_MLE onePart fs).trans (sum_onePart fun j => (fs.map fun f => f j).prod)

/-- **`twoPartProd fs` sums over the cube** to `∑_{i,j} ∏_f f(i, j)`. -/
theorem cubeSum_twoPartProd (fs : List (Fin (2 ^ m) → Fin (2 ^ n) → F128)) :
    Hosted.cubeSum (twoPartProd fs) = ∑ i, ∑ j, (fs.map fun f => f i j).prod :=
  (cubeSum_prod_map_MLE twoPart fs).trans (sum_twoPart fun i j => (fs.map fun f => f i j).prod)

/-- **`onePartProd fs` at a point** is the product of the tables read there. -/
theorem eval_onePartProd (fs : List (Fin (2 ^ n) → F128)) (u : Fin n → F128) :
    eval u (onePartProd fs) = (fs.map (mleAt u)).prod := by
  rw [onePartProd, map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun f _ => eval_MLE_onePart f u)

/-- **`twoPartProd fs` at a point** is the product of the two-part readings at the point's low
and high parts. -/
theorem eval_twoPartProd (fs : List (Fin (2 ^ m) → Fin (2 ^ n) → F128))
    (u : Fin (m + n) → F128) :
    eval u (twoPartProd fs) =
      (fs.map (twoPartValue (fun i => u (Fin.castAdd n i)) fun i => u (Fin.natAdd m i))).prod := by
  rw [twoPartProd, map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun f _ => eval_MLE_twoPart f u)

/-- A constant table reads as the constant at every point. -/
theorem mleAt_const (x : Fin n → F128) (c : F128) : mleAt x (fun _ => c) = c := by
  have one := Exec.mleAt_one x
  simp only [mleAt, mul_one] at one
  simp only [mleAt, ← Finset.sum_mul, one, one_mul]

/-- The table of equality weights `eq(y, ·)` reads as `eq(y, x)` at `x`. -/
theorem mleAt_eq (x y : Fin n → F128) : mleAt x (fun j => eq y (bits j)) = eq y x := by
  have h := eval_MLE x fun b => eq y (bits (finFunctionFinEquiv b))
  simp only [Equiv.apply_symm_apply] at h
  rw [← h, eq_eq_eqTilde y x]
  refine congrArg (eval x)
    (eq_MLE_of_degreeOf_le_one_of_eval_zeroOne_eq _ _ (eqPolynomial_degreeOf y) ?_).symm
  intro b
  rw [eq_eq_eqTilde]
  exact congrArg (fun z => eqTilde y z) (funext (Exec.bits_finFunctionFinEquiv b)).symm

/-- Reading at a point is additive in the table. -/
theorem mleAt_add (x : Fin n → F128) (f g : Fin (2 ^ n) → F128) :
    mleAt x (fun i => f i + g i) = mleAt x f + mleAt x g := by
  simp only [mleAt, mul_add, Finset.sum_add_distrib]

/-- Reading at a point commutes with a constant factor. -/
theorem mleAt_const_mul (x : Fin n → F128) (c : F128) (f : Fin (2 ^ n) → F128) :
    mleAt x (fun i => c * f i) = c * mleAt x f := by
  simp only [mleAt, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Reading a table of readings is the two-part reading. -/
theorem mleAt_mleAt (x : Fin m → F128) (y : Fin n → F128)
    (f : Fin (2 ^ m) → Fin (2 ^ n) → F128) :
    mleAt x (fun i => mleAt y (f i)) = twoPartValue x y f := by
  simp only [mleAt, twoPartValue, Finset.mul_sum, mul_assoc]

/-- A two-part table that does not depend on its low part reads as its high part. -/
theorem twoPartValue_const_left (x : Fin m → F128) (y : Fin n → F128)
    (g : Fin (2 ^ n) → F128) :
    twoPartValue x y (fun _ j => g j) = mleAt y g := by
  rw [← mleAt_mleAt, mleAt_const]

/-- **Reading the middle part first gives the three-part reading.** -/
theorem twoPartValue_mleAt (x : Fin m → F128) (p : Fin l → F128) (y : Fin n → F128)
    (f : Fin (2 ^ m) → Fin (2 ^ l) → Fin (2 ^ n) → F128) :
    twoPartValue x y (fun i k => mleAt p fun j => f i j k) = threePartValue x p y f := by
  simp only [twoPartValue, threePartValue, mleAt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Reading at a point commutes with a sum of tables. -/
theorem mleAt_sum {ι : Type} [Fintype ι] (x : Fin n → F128) (f : ι → Fin (2 ^ n) → F128) :
    mleAt x (fun k => ∑ i, f i k) = ∑ i, mleAt x (f i) := by
  simp only [mleAt, Finset.mul_sum]
  exact Finset.sum_comm

/-- Reading at a point commutes with a constant factor on the right. -/
theorem mleAt_mul_const (x : Fin n → F128) (f : Fin (2 ^ n) → F128) (c : F128) :
    mleAt x (fun i => f i * c) = mleAt x f * c := by
  simp only [mleAt, Finset.sum_mul, mul_assoc]

/-- A table read at a Boolean point is its entry there. -/
theorem mleAt_bits (j : Fin (2 ^ n)) (f : Fin (2 ^ n) → F128) : mleAt (bits j) f = f j := by
  simp only [mleAt, eq_bits, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

/-- `lt(x, y)` is the two-part reading at `(x, y)` of the indicator of `a < b`. -/
private theorem lt_eq_twoPartValue (x y : Fin n → F128) :
    lt x y = twoPartValue x y fun a b => if a < b then 1 else 0 := by
  refine (lt_eq_MLE x y).trans ((eval_MLE_twoPart
    (fun a b : Fin (2 ^ n) => if a < b then (1 : F128) else 0) (Fin.append x y)).trans ?_)
  simp only [Fin.append_left, Fin.append_right]

/-- **The comparison table `lt(·, r)` reads as `lt(x, r)` at `x`.** -/
theorem mleAt_lt (x r : Fin n → F128) : mleAt x (fun j => lt (bits j) r) = lt x r := by
  simp only [lt_eq_twoPartValue, ← mleAt_mleAt, mleAt_bits]

/-- **The indicator of the cycles after `a` reads as `lt(a, x)` at `x`.** -/
theorem mleAt_ite_lt (a : Fin (2 ^ n)) (x : Fin n → F128) :
    mleAt x (fun j => if a < j then 1 else 0) = lt (bits a) x := by
  simp only [lt_eq_twoPartValue, ← mleAt_mleAt, mleAt_bits]

/-- The sum over the cube is additive. -/
theorem cubeSum_add (f g : MvPolynomial (Fin n) F128) :
    Hosted.cubeSum (f + g) = Hosted.cubeSum f + Hosted.cubeSum g := by
  simp only [Hosted.cubeSum, map_add, Finset.sum_add_distrib]

/-- The sum over the cube commutes with a constant factor. -/
theorem _root_.BinaryJoltQed.Piop.Hosted.cubeSum_C_mul (a : F128) (p : MvPolynomial (Fin n) F128) :
    Hosted.cubeSum (C a * p) = a * Hosted.cubeSum p := by
  simp only [Hosted.cubeSum, map_mul, eval_C, Finset.mul_sum]

/-- **The sum over the cube of a sum of polynomials** is the sum of their sums, as a member whose
polynomial is a sum of products states its claim. -/
theorem cubeSum_list_sum (ps : List (MvPolynomial (Fin n) F128)) :
    Hosted.cubeSum ps.sum = (ps.map Hosted.cubeSum).sum := by
  induction ps with
  | nil => simp only [List.sum_nil, List.map_nil, Hosted.cubeSum, map_zero, Finset.sum_const_zero]
  | cons p ps ih => rw [List.sum_cons, cubeSum_add, ih, List.map_cons, List.sum_cons]

/-- **A sum of polynomials of degree at most `d` in a variable** has degree at most `d` there. -/
theorem degreeOf_list_sum_le (ps : List (MvPolynomial (Fin n) F128)) (k : Fin n) {d : ℕ}
    (h : ∀ p ∈ ps, p.degreeOf k ≤ d) : ps.sum.degreeOf k ≤ d := by
  induction ps with
  | nil => simp only [List.sum_nil, degreeOf_zero, zero_le]
  | cons p ps ih =>
    obtain ⟨hp, hps⟩ := List.forall_mem_cons.mp h
    exact (degreeOf_add_le k _ _).trans (max_le hp (ih hps))

end Parts

/-! ## Tables on slices of their index -/

section Slices

variable {m n : ℕ}

/-- **A slice of a slice is a slice**: bits `a, …, a + b - 1` of the slice `x_{l:l+w}` are bits
`l + a, …, l + a + b - 1` of `x`, when they lie inside the slice (`a + b ≤ w`). -/
theorem _root_.BinaryJoltQed.Protocol.Tables.slice_slice (x l w a b : ℕ) (h : a + b ≤ w) :
    Tables.slice (Tables.slice x l w) a b = Tables.slice x (l + a) b := by
  apply Fin.ext
  show x / 2 ^ l % 2 ^ w / 2 ^ a % 2 ^ b = x / 2 ^ (l + a) % 2 ^ b
  rw [show w = a + (w - a) by omega, pow_add, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : b ≤ w - a)), Nat.div_div_eq_div_mul,
    ← pow_add]

/-- **Reading a table on two slices of its index splits the point**: the table
`j ↦ f(j_{0:m}, j_{m:m+n})` on `m + n` variables, read at `x ‖ y`, is `f` read at `y` in its
high part and then at `x` in its low part. The selector tables of `router.cycles` and the word
tables of its sources are tables of this form, on slices of the slot point. -/
theorem mleAt_append_slice {F : Type} [Field F] [CharP F 2] (x : Fin m → F) (y : Fin n → F)
    (f : Fin (2 ^ m) → Fin (2 ^ n) → F) :
    mleAt (Fin.append x y) (fun j => f (Tables.slice j 0 m) (Tables.slice j m n)) =
      mleAt x fun a => mleAt y (f a) := by
  have hIndex (v : Fin (m + n) → Fin 2) :
      (BooleanTable.index v).val = (BooleanTable.index (BooleanTable.low v)).val +
        2 ^ m * (BooleanTable.index (BooleanTable.high v)).val := by
    simp only [BooleanTable.index, finFunctionFinEquiv_apply, BooleanTable.low, BooleanTable.high]
    rw [Fin.sum_univ_add]
    simp only [Fin.val_castAdd, Fin.val_natAdd, pow_add, mul_left_comm _ (2 ^ m), ← Finset.mul_sum]
  have hTable (j : Fin (2 ^ (m + n))) :
      f (Tables.slice j 0 m) (Tables.slice j m n) =
        (BooleanTable.ofTwo m n f).eval (finFunctionFinEquiv.symm j) := by
    obtain ⟨v, rfl⟩ := finFunctionFinEquiv.surjective j
    erw [Equiv.symm_apply_apply]
    change f (Tables.slice (BooleanTable.index v) 0 m) (Tables.slice (BooleanTable.index v) m n) =
      f (BooleanTable.index (BooleanTable.low v)) (BooleanTable.index (BooleanTable.high v))
    have lo := (BooleanTable.index (BooleanTable.low v)).isLt
    have hi := (BooleanTable.index (BooleanTable.high v)).isLt
    congr 1 <;> apply Fin.ext <;> simp only [Tables.slice, hIndex v]
    · rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lo]
    · rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos m), Nat.div_eq_of_lt lo, zero_add,
        Nat.mod_eq_of_lt hi]
  simp_rw [hTable]
  exact Exec.BooleanTable.extension_ofTwo f x y

/-- **A product of tables on two slices of the index** reads at `x ‖ y` as the product of the
first read at `x` and the second read at `y`. -/
theorem mleAt_append_mul (x : Fin m → F128) (y : Fin n → F128) (f : Fin (2 ^ m) → F128)
    (g : Fin (2 ^ n) → F128) :
    mleAt (Fin.append x y) (fun j => f (Tables.slice j 0 m) * g (Tables.slice j m n)) =
      mleAt x f * mleAt y g :=
  (mleAt_append_slice x y fun a b => f a * g b).trans (by
    simp only [mleAt_const_mul, mleAt_mul_const])

/-- **A product of tables on three slices of the index** reads at `(x ‖ y) ‖ z` as the product
of the three tables read at `x`, `y` and `z`. -/
theorem mleAt_append_mul₃ {a b c : ℕ} (x : Fin a → F128) (y : Fin b → F128) (z : Fin c → F128)
    (f : Fin (2 ^ a) → F128) (g : Fin (2 ^ b) → F128) (k : Fin (2 ^ c) → F128) :
    mleAt (Fin.append (Fin.append x y) z) (fun j =>
      f (Tables.slice j 0 a) * g (Tables.slice j a b) * k (Tables.slice j (a + b) c)) =
      mleAt x f * mleAt y g * mleAt z k := by
  let fg : Fin (2 ^ (a + b)) → F128 := fun u => f (Tables.slice u 0 a) * g (Tables.slice u a b)
  calc _ = mleAt (Fin.append (Fin.append x y) z) (fun j =>
        fg (Tables.slice j 0 (a + b)) * k (Tables.slice j (a + b) c)) := by
        refine congrArg _ (funext fun j => ?_)
        simp only [fg, Tables.slice_slice j 0 (a + b) 0 a (by omega),
          Tables.slice_slice j 0 (a + b) a b le_rfl, Nat.zero_add]
    _ = mleAt (Fin.append x y) fg * mleAt z k := mleAt_append_mul _ z fg k
    _ = _ := congrArg (· * mleAt z k) (mleAt_append_mul x y f g)

end Slices

/-! ## The draws -/

/-- **A nonzero table vanishes at a uniform point with probability at most `n / |F|`**: its
reading is a nonzero multilinear polynomial in `n` variables. -/
theorem prob_mleAt_eq_zero_le {n : ℕ} (f : Fin (2 ^ n) → F128) (h : ¬ ∀ i, f i = 0) :
    Pr{let x ← $ᵗ (Fin n → F128)}[mleAt x f = 0] ≤ (n : ℝ≥0∞) / Fintype.card F128 := by
  let v := f ∘ (finFunctionFinEquiv : (Fin n → Fin 2) ≃ _)
  have nonzero : v ≠ 0 := fun zero => h fun i => by
    simpa [v] using congrFun zero (finFunctionFinEquiv.symm i)
  have value (x : Fin n → F128) : mleAt x f = eqGenerator F128 n x ⬝ᵥ v := by
    rw [mleAt, ← finFunctionFinEquiv.sum_comp]
    refine Finset.sum_congr rfl fun b _ => ?_
    have digits : (bits (finFunctionFinEquiv b) : Fin n → F128) = (b : Fin n → F128) :=
      funext (Exec.bits_finFunctionFinEquiv b)
    rw [digits, eq_eq_eqTilde, eqTilde_eq_prod]
    rfl
  simp_rw [value]
  exact prob_dotProduct_eqGenerator_eq_zero_le v nonzero

/-- **A uniform combination hides a difference with probability at most `1 / |F|`.** -/
theorem prob_dot_eq {n : ℕ} (v w : Fin n → F128) (h : v ≠ w) :
    Pr{let x ← $ᵗ (Fin n → F128)}[x ⬝ᵥ v = x ⬝ᵥ w] ≤ (Fintype.card F128 : ℝ≥0∞)⁻¹ := by
  have bound := prob_dotProduct_independentGenerator_eq_zero (v - w) (sub_ne_zero.mpr h)
  simpa only [independentGenerator, dotProduct_sub, sub_eq_zero, one_div] using bound.le

/-- **A nonzero affine function vanishes at a uniform point with probability at most
`1 / |F|`**: on each line in a direction of nonzero slope it has at most one zero. -/
theorem prob_affine_zero {V : Type} [AddCommGroup V] [Module F128 V] [SampleableType V]
    [Fintype V] (f : V → F128) (aff : ∀ x y t, f (x + t • y) = f x + t * (f y - f 0))
    (h : ¬ ∀ x, f x = 0) :
    Pr{let x ← $ᵗ V}[f x = 0] ≤ (Fintype.card F128 : ℝ≥0∞)⁻¹ := by
  by_cases constant : ∀ y, f y = f 0
  · have never (x : V) : f x ≠ 0 := fun hx => h fun y =>
      (constant y).trans ((constant x).symm.trans hx)
    exact (prEvent_eq_zero_of_forall_not _ _ never).trans_le bot_le
  obtain ⟨y, hy⟩ := not_forall.mp constant
  let shift : V × F128 ≃ V × F128 :=
    { toFun := fun z => (z.1 + z.2 • y, z.2)
      invFun := fun z => (z.1 - z.2 • y, z.2)
      left_inv := by intro z; simp
      right_inv := by intro z; simp }
  rw [← SampleableType.prEvent_uniformSample_fst (β := F128) (fun x => f x = 0),
    ← SampleableType.prEvent_uniformSample_equiv shift (fun z => f z.1 = 0)]
  apply SampleableType.prEvent_uniformSample_prod_le_of_forall_fst
  intro x
  have injective : Function.Injective (fun t : F128 => f (x + t • y)) := by
    intro a b hab
    change f (x + a • y) = f (x + b • y) at hab
    rw [aff, aff] at hab
    exact mul_right_cancel₀ (sub_ne_zero.mpr hy) (add_left_cancel hab)
  have bound := SampleableType.prEvent_uniformSample_apply_eq_le injective 0
  rw [Nat.card_eq_fintype_card] at bound
  exact bound

/-- **A family of affine functions vanishes together at a uniform point with probability at most
`1 / |F|`** unless every member is identically zero. A draw that tests member claims has this
form: the residual of a member that the draw does not combine is a constant, which is affine, and
a false claim makes one residual nonzero. -/
theorem prob_forall_affine_zero {ι V : Type} [AddCommGroup V] [Module F128 V] [SampleableType V]
    [Fintype V] (r : ι → V → F128)
    (aff : ∀ i x y t, r i (x + t • y) = r i x + t * (r i y - r i 0)) (h : ¬ ∀ i x, r i x = 0) :
    Pr{let x ← $ᵗ V}[∀ i, r i x = 0] ≤ (Fintype.card F128 : ℝ≥0∞)⁻¹ := by
  obtain ⟨i, hi⟩ := not_forall.mp h
  exact (prEvent_mono _ _ _ fun _ zero => zero i).trans (prob_affine_zero (r i) (aff i) hi)

/-- **A false conjunction of claims bounds a draw by its first false claim**: a bound `p ≤ ε`
that holds when `A` fails, and when `A` holds and `B` fails, holds when `A ∧ B` fails. A draw of
several independent coefficients, each testing one claim, is bounded this way one claim at a
time. -/
theorem prob_le_of_not_and {A B : Prop} {p ε : ℝ≥0∞} (h : ¬ (A ∧ B)) (left : ¬ A → p ≤ ε)
    (right : A → ¬ B → p ≤ ε) : p ≤ ε :=
  (em A).elim (fun a => right a fun b => h ⟨a, b⟩) left

/-- **A claim that the draw does not touch costs nothing**: if the event at every draw implies
the claim `B`, and the claims `A ∧ B` fail, then a bound on the event that holds when `A` fails
bounds it. If `B` fails the event never holds. -/
theorem prob_le_of_not_imp {α : Type} [SampleableType α] {E : α → Prop} {A B : Prop}
    {ε : ℝ≥0∞} (h : ¬ (A ∧ B)) (needs : ∀ x, E x → B)
    (bound : ¬ A → Pr{let x ← $ᵗ α}[E x] ≤ ε) : Pr{let x ← $ᵗ α}[E x] ≤ ε :=
  prob_le_of_not_and h bound fun _ b =>
    (prEvent_eq_zero_of_forall_not _ _ fun x e => b (needs x e)).trans_le bot_le

end BinaryJoltQed.Piop.Stages
