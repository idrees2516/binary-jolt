/-
The channel theorem's second half, the projection identity in closed form (the
Omelette lane's round 2, `docs/reports/omelette-round2.md`), in core Lean.

THE PROJECTION. Each row-fold stage projects the old moments and the scalar
equation onto the row `(1, alpha, ..., alpha^{t-1})` (the paper's step 3 under
Figure 3). The projection's per-position weight is the truncated geometric chain

  g[i] = sum_{j < t} (alpha * xi_i)^j,   q := alpha * xi_i,

an O(m*t) walk per stage. The closed form replaces it: in characteristic two the
chain times `(q + 1)` telescopes to `q^t + 1`, so for `q != 1` (where `q + 1`
vanishes) the weight reads `g[i] = (q^t + 1)/(q + 1)` — one field element raised
once, one batch inversion for the whole vector, O(m log t) total. The degenerate
position `q = 1` reads its `t` ones as `t` mod 2.

THIS FILE. The identity is proved for every commutative ring of characteristic
two — `CharTwoRing`, six equations and `a + a = 0`, the minimal algebra the
telescoping needs — so it holds for the protocol's `F_2^128` whatever the
polynomial basis. The division reading lives one structure up, `CharTwoField`:
for `q != 1` the chain equals `(q^t + 1) * (q+1)^-1` (`geomSum_eq_inv`). The
degenerate parity is `geomSum_one_even` / `geomSum_one_odd`. Underneath both sits
the integer shadow `geom_nat`: over the naturals the same telescoping overshoots
by exactly the doubled sum — the term characteristic two absorbs.

The differentials at the end: the full grid over the two-element model (`Bool`
with xor and and, every axiom `decide`d), and the integer shadow's own grid. No
`sorry`, no axioms beyond the constructors' fields.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSimpArgs false

namespace BinaryJoltQed.PqSig.Omelette.Projection

/-! ### Commutative rings of characteristic two -/

/-- A commutative ring of characteristic two, the minimal algebra the projection
identity needs: addition and multiplication commutative and associative with the
distributive law, and every element self-inverse (`a + a = 0`). The protocol's
instance is `F_2^128` in the polynomial basis `x^128 + x^7 + x^2 + x + 1`; the
identity below holds for every such ring. -/
class CharTwoRing (α : Type) extends Add α, Mul α, Zero α, One α where
  add_comm : ∀ a b : α, a + b = b + a
  add_assoc : ∀ a b c : α, a + b + c = a + (b + c)
  zero_add : ∀ a : α, 0 + a = a
  mul_comm : ∀ a b : α, a * b = b * a
  mul_assoc : ∀ a b c : α, a * b * c = a * (b * c)
  one_mul : ∀ a : α, 1 * a = a
  left_distrib : ∀ a b c : α, a * (b + c) = a * b + a * c
  add_self : ∀ a : α, a + a = 0

open CharTwoRing

variable {α : Type} [CharTwoRing α]

theorem add_zero (a : α) : a + 0 = a := by rw [add_comm, zero_add]

theorem mul_one (a : α) : a * 1 = a := by rw [mul_comm, one_mul]

theorem add_left_comm (a b c : α) : a + (b + c) = b + (a + c) := by
  rw [← add_assoc, add_comm a b, add_assoc]

theorem right_distrib (a b c : α) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

/-- In characteristic two, `s + y = s` forces `y = 0`: adding `s` to both sides
cancels through `s + s = 0`. -/
theorem add_self_cancel {s y : α} (h : s + y = s) : y = 0 := by
  have e : s + (s + y) = s + s := by rw [h]
  rw [← add_assoc, add_self, zero_add] at e
  exact e

theorem mul_zero (a : α) : a * 0 = 0 := by
  have e : a * (0 + 0) = a * 0 + a * 0 := left_distrib a 0 0
  rw [zero_add] at e
  exact add_self_cancel e.symm

/-! ### The powers and the chain -/

/-- The unrolled field power `q ^ j`. -/
def gpow (q : α) : Nat → α
  | 0 => 1
  | j + 1 => gpow q j * q

instance : Pow α Nat := ⟨fun q j => gpow q j⟩

theorem pow_zero (q : α) : q ^ 0 = 1 := rfl

theorem pow_succ (q : α) (j : Nat) : q ^ (j + 1) = q ^ j * q := rfl

theorem pow_one (q : α) : q ^ 1 = q := by
  rw [pow_succ, pow_zero, one_mul]

/-- The naive projection chain: `geomSum t q = sum_{j < t} q^j`, the verifier's
per-position `g[i]` before the closed form. -/
def geomSum (q : α) : Nat → α
  | 0 => 0
  | t + 1 => geomSum q t + q ^ t

theorem geomSum_succ (q : α) (t : Nat) : geomSum q (t + 1) = geomSum q t + q ^ t := rfl

/-! ### The identity -/

/-- THE PROJECTION IDENTITY, closed form: in characteristic two the chain times
`q + 1` telescopes to `q ^ t + 1` — the multiplicative heart of the lane's
`g[i] = (q^t + 1) / (q + 1)` at `q = alpha * xi_i`, and the equation the
verifier's O(m log t) substitution satisfies identically. -/
theorem add_one_mul_geomSum (q : α) (t : Nat) :
    (q + 1) * geomSum q t = q ^ t + 1 := by
  induction t with
  | zero =>
    show (q + 1) * 0 = 1 + 1
    rw [mul_zero, add_self]
  | succ t ih =>
    show (q + 1) * (geomSum q t + q ^ t) = q ^ (t + 1) + 1
    rw [left_distrib, ih]
    have e2 : (q + 1) * q ^ t = q ^ (t + 1) + q ^ t := by
      rw [right_distrib, one_mul, mul_comm q (q ^ t), ← pow_succ]
    rw [e2]
    simp only [add_assoc, add_comm, add_left_comm]
    rw [← add_assoc, add_self, zero_add]

/-! ### The degenerate position -/

theorem pow_of_one (j : Nat) : (1 : α) ^ j = 1 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ, ih, mul_one]

/-- The degenerate position `q = 1`: the chain is `geomSum t 1 + 1` each step. -/
theorem geomSum_one_succ (t : Nat) : geomSum (1 : α) (t + 1) = geomSum 1 t + 1 := by
  show geomSum 1 t + 1 ^ t = geomSum 1 t + 1
  rw [pow_of_one]

/-- The degenerate reading: at `q = 1` the chain sums `t` ones, which
characteristic two folds to `t` mod 2 — even lengths vanish. -/
theorem geomSum_one_even (k : Nat) : geomSum (1 : α) (2 * k) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [e, geomSum_one_succ, geomSum_one_succ, add_assoc, add_self, add_zero, ih]

/-- The degenerate reading, odd lengths: the chain keeps exactly one `1`. -/
theorem geomSum_one_odd (k : Nat) : geomSum (1 : α) (2 * k + 1) = 1 := by
  induction k with
  | zero =>
    show (0 : α) + 1 = 1
    rw [zero_add]
  | succ k ih =>
    rw [geomSum_one_succ, geomSum_one_even (k + 1), zero_add]

/-! ### The division reading -/

/-- A field of characteristic two: the ring plus inverses, the structure the
closed form's division lives in. The protocol's `F_2^128` is the instance. -/
class CharTwoField (α : Type) extends CharTwoRing α, Inv α where
  mul_inv_cancel : ∀ (a : α), a ≠ 0 → a * a⁻¹ = 1
  zero_ne_one : (0 : α) ≠ 1

open CharTwoField

variable {β : Type} [CharTwoField β]

/-- Only `q = 1` makes the closed form's denominator vanish: `q + 1 = 0` forces
`q = 1` in characteristic two. -/
theorem add_one_ne_zero {q : β} (hq : q ≠ 1) : q + 1 ≠ 0 := by
  intro h
  apply hq
  have e : (q + 1) + 1 = 0 + 1 := by rw [h]
  rw [add_assoc, add_self, add_zero, zero_add] at e
  exact e

/-- The closed form proper: for `q ≠ 1` the naive chain equals
`(q ^ t + 1) * (q + 1)⁻¹` — the lane's `g[i] = (q^t + 1) / (q + 1)`, the
division read off the multiplicative identity through the inverse. -/
theorem geomSum_eq_inv {q : β} (hq : q ≠ 1) (t : Nat) :
    geomSum q t = (q ^ t + 1) * (q + 1)⁻¹ := by
  have hne : q + 1 ≠ 0 := add_one_ne_zero hq
  have hinv : (q + 1)⁻¹ * (q + 1) = 1 := by
    rw [mul_comm, mul_inv_cancel _ hne]
  calc geomSum q t = 1 * geomSum q t := (one_mul _).symm
    _ = ((q + 1)⁻¹ * (q + 1)) * geomSum q t := by rw [hinv]
    _ = (q + 1)⁻¹ * ((q + 1) * geomSum q t) := mul_assoc _ _ _
    _ = (q + 1)⁻¹ * (q ^ t + 1) := by rw [add_one_mul_geomSum]
    _ = (q ^ t + 1) * (q + 1)⁻¹ := mul_comm _ _

/-! ### The moment-projection sum-swap and the g-vector -/

/-- The finite prefix sum `sum_{j < t} f j` over the ring — the shape both the
moment projection and the geometric chain read. -/
def psum (f : Nat → α) : Nat → α
  | 0 => 0
  | t + 1 => psum f t + f t

theorem psum_succ (f : Nat → α) (t : Nat) : psum f (t + 1) = psum f t + f t := rfl

theorem psum_zero (f : Nat → α) : psum f 0 = 0 := rfl

theorem psum_const_zero (t : Nat) : psum (fun _ => (0 : α)) t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [psum_succ, ih, add_zero]

theorem psum_ext {f g : Nat → α} (h : ∀ j, f j = g j) (t : Nat) : psum f t = psum g t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [psum_succ, psum_succ, ih, h t]

theorem psum_add (f g : Nat → α) (t : Nat) :
    psum (fun j => f j + g j) t = psum f t + psum g t := by
  induction t with
  | zero => rw [psum_zero, psum_zero, psum_zero, add_zero]
  | succ t ih =>
    rw [psum_succ, psum_succ, psum_succ, ih]
    simp only [add_assoc, add_comm, add_left_comm]

theorem psum_mul_left (c : α) (f : Nat → α) (t : Nat) :
    psum (fun j => c * f j) t = c * psum f t := by
  induction t with
  | zero => rw [psum_zero, psum_zero, mul_zero]
  | succ t ih => rw [psum_succ, psum_succ, ih, ← left_distrib]

theorem mul_left_comm (a b c : α) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]

/-- Powers commute across the product: `(a * b) ^ j = a ^ j * b ^ j` — the swap
that carries the alpha-weight into the per-position chain. -/
theorem pow_mul_pow (a b : α) (j : Nat) : (a * b) ^ j = a ^ j * b ^ j := by
  induction j with
  | zero => rw [pow_zero, pow_zero, pow_zero, one_mul]
  | succ j ih =>
    rw [pow_succ, pow_succ, pow_succ, ih]
    simp only [mul_assoc, mul_comm, mul_left_comm]

/-- The chain is a prefix sum — `geomSum q t = sum_{j<t} q^j`. -/
theorem geomSum_eq_psum (q : α) (t : Nat) : geomSum q t = psum (fun j => q ^ j) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [geomSum_succ, psum_succ, ih]

theorem sum_map_mul_left (c : α) (l : List α) :
    (l.map (fun x => c * x)).sum = c * l.sum := by
  induction l with
  | nil => rw [List.map_nil, List.sum_nil, mul_zero]
  | cons x l ih => rw [List.map_cons, List.sum_cons, List.sum_cons, ih, ← left_distrib]

theorem sum_map_congr_l {δ : Type} (f g : δ → α) (l : List δ)
    (h : ∀ x, x ∈ l → f x = g x) :
    (l.map f).sum = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have h' : ∀ y, y ∈ l → f y = g y := by
      intro y hy
      exact h y (by simp [hy])
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih h', h x (by simp)]

/-- THE MOMENT-PROJECTION SUM-SWAP: the verifier's projection of the moment
vector onto the row `(1, alpha, ..., alpha^{t-1})` — `sum_{j<t} alpha^j M_j`
with the power moments `M_j = sum_i v_i xi_i^j` — equals the value-weighted
g-vector sum `sum_i v_i g[i]` with `g[i] = geomSum (alpha * xi_i) t`. The swap
exchanges the two summation orders; the g-vector the closed form replaces is
exactly what the sum-swap produces. -/
theorem moment_swap (a : α) (t : Nat) (l : List (α × α)) :
    psum (fun j => a ^ j * (l.map (fun p => p.1 * p.2 ^ j)).sum) t
      = (l.map (fun p => p.1 * geomSum (a * p.2) t)).sum := by
  induction l with
  | nil =>
    have hz : ∀ (j : Nat),
        a ^ j * (([] : List (α × α)).map (fun p => p.1 * p.2 ^ j)).sum = 0 := by
      intro j
      rw [List.map_nil, List.sum_nil, mul_zero]
    rw [psum_ext hz t, psum_const_zero]
    rfl
  | cons p l ih =>
    rw [List.map_cons, List.sum_cons]
    have hpt : ∀ (j : Nat), a ^ j * ((p :: l).map (fun q => q.1 * q.2 ^ j)).sum
        = p.1 * (a * p.2) ^ j + a ^ j * (l.map (fun q => q.1 * q.2 ^ j)).sum := by
      intro j
      rw [List.map_cons, List.sum_cons, left_distrib, pow_mul_pow]
      simp only [mul_assoc, mul_comm, mul_left_comm]
    rw [psum_ext hpt t, psum_add, geomSum_eq_psum, psum_mul_left, ih]

/-- The g-vector of the projection: the per-position weights the fold's cross
check consumes, `g[i] = geomSum (alpha * xi_i) t` — the O(m·t) walk the closed
form replaces. -/
def gvec (a : α) (t : Nat) (l : List (α × α)) : List α :=
  l.map (fun p => geomSum (a * p.2) t)

/-- The g-vector's weighted sum in closed form: away from the degenerate
position, `sum_i v_i g[i]` reads as `sum_i v_i (q_i^t + 1) (q_i + 1)^-1` with
`q_i = alpha * xi_i` — one exponentiation and one batch inversion per position,
the O(m log t) reading of the verifier's dominant term. -/
theorem gvec_closed (a : β) (t : Nat) (l : List (β × β))
    (h : ∀ p, p ∈ l → a * p.2 ≠ 1) :
    (l.map (fun p => p.1 * geomSum (a * p.2) t)).sum
      = (l.map (fun p => p.1 * (((a * p.2) ^ t + 1) * (a * p.2 + 1)⁻¹))).sum := by
  rw [sum_map_congr_l (fun p => p.1 * geomSum (a * p.2) t)
    (fun p => p.1 * (((a * p.2) ^ t + 1) * (a * p.2 + 1)⁻¹)) l
    (fun p hp => by rw [geomSum_eq_inv (h p hp)])]

/-- THE COMPOSED STATEMENT: the moment projection `sum_j alpha^j M_j` equals the
O(m log t) closed-form evaluation directly — the sum-swap followed by the closed
form, the verifier's whole substitution in one identity. -/
theorem moment_projection_closed (a : β) (t : Nat) (l : List (β × β))
    (h : ∀ p, p ∈ l → a * p.2 ≠ 1) :
    psum (fun j => a ^ j * (l.map (fun p => p.1 * p.2 ^ j)).sum) t
      = (l.map (fun p => p.1 * (((a * p.2) ^ t + 1) * (a * p.2 + 1)⁻¹))).sum :=
  (moment_swap a t l).trans (gvec_closed a t l h)

/-! ### The integer shadow -/

/-- The same chain over the naturals, where the telescoping is exact with a
witness: the overshoot is the doubled sum. -/
def geomSumNat (q : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => geomSumNat q t + q ^ t

theorem geom_nat (q t : Nat) :
    (q + 1) * geomSumNat q t + 1 = q ^ t + 2 * geomSumNat q t := by
  induction t with
  | zero =>
    show (q + 1) * 0 + 1 = q ^ 0 + 2 * 0
    have e : q ^ 0 = 1 := rfl
    rw [e]
    omega
  | succ t ih =>
    rw [Nat.add_mul, Nat.one_mul] at ih
    show (q + 1) * (geomSumNat q t + q ^ t) + 1 = q ^ (t + 1) + 2 * (geomSumNat q t + q ^ t)
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]
    rw [Nat.pow_succ]
    have hcomm : q * q ^ t = q ^ t * q := Nat.mul_comm q (q ^ t)
    omega

/-! ### The differentials -/

/-- The two-element model: `Bool` with xor and and, every ring axiom decided. -/
instance boolAdd : Add Bool := ⟨Bool.xor⟩

instance boolMul : Mul Bool := ⟨Bool.and⟩

instance boolZero : Zero Bool := ⟨false⟩

instance boolOne : One Bool := ⟨true⟩

instance : CharTwoRing Bool where
  add_comm := by decide
  add_assoc := by decide
  zero_add := by decide
  mul_comm := by decide
  mul_assoc := by decide
  one_mul := by decide
  left_distrib := by decide
  add_self := by decide

/-- The grid: the identity and the degenerate parity over the two-element ring,
every `t <= 20`, both positions. -/
def projCheck : Bool :=
  (List.range 21).all fun t =>
    ((true + 1) * geomSum true t == true ^ t + 1) &&
      ((false + 1) * geomSum false t == false ^ t + 1) &&
      (geomSum true t == (if t % 2 == 0 then false else true))

theorem proj_check : projCheck = true := by native_decide

/-- The integer shadow's own grid: every `q <= 9`, `t <= 39`. -/
def natShadowCheck : Bool :=
  (List.range 40).all fun t =>
    (List.range 10).all fun q =>
      ((q + 1) * geomSumNat q t + 1 == q ^ t + 2 * geomSumNat q t)

theorem nat_shadow_check : natShadowCheck = true := by native_decide

/-- The two-element field: `Bool` with the identity as its own inverse, the
smallest characteristic-two field — the model the swap grids below run on. -/
instance boolInv : Inv Bool := ⟨fun b => b⟩

instance : CharTwoField Bool where
  inv := fun b => b
  mul_inv_cancel := by decide
  zero_ne_one := by decide

/-- Every list of value-node pairs up to length two over the four Bool pairs —
the grid's population. -/
def shortPairLists : List (List (Bool × Bool)) :=
  let vs : List (Bool × Bool) := [(true, true), (true, false), (false, true), (false, false)]
  [] :: vs.map (fun p => [p]) ++ vs.flatMap (fun p => vs.map (fun q => [p, q]))

/-- The sum-swap grid: the moment projection equals the g-vector weighting for
every list up to length two, every `t <= 20`, both alphas — the swap's own
differential against the naive walk, native as the lane's discipline. -/
def swapCheck : Bool :=
  (List.range 21).all fun t =>
    [true, false].all fun a =>
      shortPairLists.all fun l =>
        psum (fun j => a ^ j * (l.map (fun p => p.1 * p.2 ^ j)).sum) t
          == (l.map (fun p => p.1 * geomSum (a * p.2) t)).sum

theorem swap_check : swapCheck = true := by native_decide

/-- The composed grid: the moment projection equals the closed-form evaluation
directly — on the lists with no degenerate position (no `alpha * xi = 1`, where
the closed form's denominator vanishes and the parity reading takes over) — same
population and radii, native as the others. -/
def gvecCheck : Bool :=
  (List.range 21).all fun t =>
    [true, false].all fun a =>
      shortPairLists.all fun l =>
        if l.all (fun p => a * p.2 != 1) then
          psum (fun j => a ^ j * (l.map (fun p => p.1 * p.2 ^ j)).sum) t
            == (l.map (fun p => p.1 * (((a * p.2) ^ t + 1) * (a * p.2 + 1)⁻¹))).sum
        else true

theorem gvec_check : gvecCheck = true := by native_decide

#eval projCheck
#eval natShadowCheck
#eval swapCheck
#eval gvecCheck

#print axioms BinaryJoltQed.PqSig.Omelette.Projection.add_one_mul_geomSum
#print axioms BinaryJoltQed.PqSig.Omelette.Projection.geomSum_eq_inv
#print axioms BinaryJoltQed.PqSig.Omelette.Projection.geomSum_one_even
#print axioms BinaryJoltQed.PqSig.Omelette.Projection.geomSum_one_odd
#print axioms BinaryJoltQed.PqSig.Omelette.Projection.geom_nat
#print axioms BinaryJoltQed.PqSig.Omelette.Projection.moment_swap
#print axioms BinaryJoltQed.PqSig.Omelette.Projection.gvec_closed
#print axioms BinaryJoltQed.PqSig.Omelette.Projection.moment_projection_closed
#print axioms BinaryJoltQed.PqSig.Omelette.Projection.proj_check
#print axioms BinaryJoltQed.PqSig.Omelette.Projection.nat_shadow_check
#print axioms BinaryJoltQed.PqSig.Omelette.Projection.swap_check
#print axioms BinaryJoltQed.PqSig.Omelette.Projection.gvec_check

end BinaryJoltQed.PqSig.Omelette.Projection
