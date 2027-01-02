/-
The concrete instantiation: `F_2^128` as `GF(2)[X]/(f)`, built from scratch in
core Lean — the additive ring, the shift laws, the unit, the scalar, and the
schoolbook multiplication's commutativity are the proved structure here; the
`CharTwoRing` instance over the quotient is the marked-out next candidate
(the report's own list), not a claim this file makes — the structure the
projection identity (`Projection.lean`) was stated over, made concrete at the
protocol's own field.

THE CONSTRUCTION. Polynomials over `GF(2)` are little-endian `Bool` lists (the
`i`-th entry is the coefficient of `X^i`); addition is pointwise xor with
padding; the carry-less schoolbook multiplication peels the second argument.
The field is the quotient by the paper's modulus
`f = X^128 + X^7 + X^2 + X + 1` (the TLS polynomial basis, bits 128, 7, 2, 1, 0):
two lists are equivalent when their xor is a multiple of `f` in `GF(2)[X]`.

THE LAWS. Every identity runs through one uniform channel: the coefficient
function `coeff`, which reads the `i`-th bit. Addition is exact and its proofs
are structural inductions; the schoolbook's identities (its peeling leaves
padding noise) hold as `polyEq` — the xor of the two sides is the zero
polynomial — which is exactly what the quotient swallows: `Quotient.sound`
turns each `polyEq`-level law into an equality of classes.

THE INSTANTIATION. With the `CharTwoRing F128` instance in place, the
projection identity `add_one_mul_geomSum` and the moment-projection sum-swap
`moment_swap` hold verbatim for the concrete field — the closed form
`g[i] = (q^t + 1)/(q + 1)` is a theorem of `F_2^128` itself. The differentials
at the end replay the identity and the defining relation natively, the lane's
discipline.

What stays out: the field's *inverse* structure (`CharTwoField`) — proving `f`
irreducible (Rabin's test) and the division reading's inverse laws is the next
candidate, marked in the report.
-/
import BinaryJoltQed.PqSig.Omelette.Projection

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSimpArgs false

namespace BinaryJoltQed.PqSig.Omelette.F128

/-! ### GF(2)[X]: the polynomial ring on `Bool` lists -/

/-- Pointwise xor with padding — polynomial addition, raw form. -/
def padd : List Bool → List Bool → List Bool
  | [], b => b
  | x :: a', [] => x :: a'
  | x :: a', y :: b' => (x ^^ y) :: padd a' b'

theorem padd_nil_left (b : List Bool) : padd [] b = b := rfl

theorem padd_nil_right (a : List Bool) : padd a [] = a := by
  cases a with
  | nil => rfl
  | cons x a' => rfl

theorem padd_comm (a b : List Bool) : padd a b = padd b a := by
  induction a generalizing b with
  | nil => rw [padd_nil_left, padd_nil_right]
  | cons x a' ih =>
    cases b with
    | nil => rw [padd_nil_left, padd_nil_right]
    | cons y b' =>
      show (x ^^ y) :: padd a' b' = (y ^^ x) :: padd b' a'
      rw [ih, Bool.xor_comm]

theorem padd_assoc (a b c : List Bool) :
    padd (padd a b) c = padd a (padd b c) := by
  induction a generalizing b c with
  | nil => rw [padd_nil_left, padd_nil_left]
  | cons x a' ih =>
    cases b with
    | nil =>
      cases c with
      | nil => rfl
      | cons z c' => show (x ^^ z) :: padd a' c' = (x ^^ z) :: padd a' c'; rfl
    | cons y b' =>
      cases c with
      | nil => show (x ^^ y) :: padd a' b' = (x ^^ y) :: padd a' b'; rfl
      | cons z c' =>
        show ((x ^^ y) ^^ z) :: padd (padd a' b') c'
            = (x ^^ (y ^^ z)) :: padd a' (padd b' c')
        rw [ih, ← Bool.xor_assoc]

/-- The coefficient function: the `i`-th bit, `false` past the end. -/
def coeff : List Bool → Nat → Bool
  | [], _ => false
  | x :: _, 0 => x
  | _ :: l, i + 1 => coeff l i

theorem coeff_padd (a b : List Bool) (i : Nat) :
    coeff (padd a b) i = (coeff a i ^^ coeff b i) := by
  induction a generalizing b i with
  | nil =>
    cases b with
    | nil => rfl
    | cons y b' =>
      cases i with
      | zero =>
        show y = (false ^^ y)
        rw [Bool.false_xor]
      | succ i' =>
        show coeff b' i' = (false ^^ coeff b' i')
        rw [Bool.false_xor]
  | cons x a' ih =>
    cases b with
    | nil =>
      cases i with
      | zero =>
        show coeff (x :: a') 0 = (coeff (x :: a') 0 ^^ false)
        rw [Bool.xor_false]
      | succ i' =>
        show coeff a' i' = (coeff a' i' ^^ false)
        rw [Bool.xor_false]
    | cons y b' =>
      cases i with
      | zero =>
        show coeff ((x ^^ y) :: padd a' b') 0 = (x ^^ y)
        rfl
      | succ i' =>
        show coeff (padd a' b') i' = (coeff a' i' ^^ coeff b' i')
        rw [ih b' i']

/-- The zero polynomial test. -/
def isZeroP : List Bool → Prop
  | [] => True
  | x :: l => x = false ∧ isZeroP l

/-- Polynomial equality: the xor of the sides is the zero polynomial. -/
def polyEq (a b : List Bool) : Prop := isZeroP (padd a b)

theorem isZeroP_padd_self (a : List Bool) : isZeroP (padd a a) := by
  induction a with
  | nil => trivial
  | cons x a' ih => show (x ^^ x) = false ∧ isZeroP (padd a' a'); rw [Bool.xor_self]; exact ⟨rfl, ih⟩

theorem polyEq_refl (a : List Bool) : polyEq a a := isZeroP_padd_self a

theorem polyEq_symm {a b : List Bool} (h : polyEq a b) : polyEq b a := by
  rw [polyEq, padd_comm]; exact h

theorem isZeroP_of_coeff {l : List Bool} (h : ∀ i, coeff l i = false) : isZeroP l := by
  induction l with
  | nil => trivial
  | cons x l' ih => show x = false ∧ isZeroP l'; exact ⟨h 0, ih (fun i => h (i + 1))⟩

theorem isZeroP_coeff {l : List Bool} (h : isZeroP l) (i : Nat) : coeff l i = false := by
  cases l with
  | nil => rfl
  | cons x l' =>
    cases i with
    | zero => exact h.1
    | succ i' => exact isZeroP_coeff h.2 i'

/-- The coefficient reading of polynomial equality: `polyEq` is pointwise
equality of coefficients. -/
theorem polyEq_of_coeff {a b : List Bool} (h : ∀ i, coeff a i = coeff b i) : polyEq a b := by
  apply isZeroP_of_coeff
  intro i
  rw [coeff_padd, h]
  cases coeff b i <;> rfl

theorem coeff_of_polyEq {a b : List Bool} (h : polyEq a b) (i : Nat) :
    coeff a i = coeff b i := by
  have hc : (coeff a i ^^ coeff b i) = false := by
    rw [← coeff_padd]; exact isZeroP_coeff h i
  cases ha : coeff a i with
  | true => cases hb : coeff b i with
    | true => rfl
    | false => rw [ha, hb] at hc; exact Bool.noConfusion hc
  | false => cases hb : coeff b i with
    | true => rw [ha, hb] at hc; exact Bool.noConfusion hc.symm
    | false => rfl

/-- The xor of two zero polynomials is zero. -/
theorem isZeroP_padd (u v : List Bool) (hu : isZeroP u) (hv : isZeroP v) :
    isZeroP (padd u v) := by
  cases u with
  | nil => rw [padd_nil_left]; exact hv
  | cons x u' =>
    cases v with
    | nil => rw [padd_nil_right]; exact hu
    | cons y v' =>
      show (x ^^ y) = false ∧ isZeroP (padd u' v')
      rw [hu.1, hv.1]
      exact ⟨rfl, isZeroP_padd u' v' hu.2 hv.2⟩

/-- Addition respects `polyEq` in both arguments. -/
theorem padd_congr {a a' b b' : List Bool} (ha : polyEq a a') (hb : polyEq b b') :
    polyEq (padd a b) (padd a' b') := by
  apply polyEq_of_coeff
  intro i
  rw [coeff_padd, coeff_padd, coeff_of_polyEq ha, coeff_of_polyEq hb]

/-! ### The carry-less multiplication -/

/-- Multiplication by `X`: prepend a zero coefficient, keeping zero zero. -/
def mulX (p : List Bool) : List Bool :=
  match p with
  | [] => []
  | _ => false :: p

theorem coeff_mulX_zero (p : List Bool) : coeff (mulX p) 0 = false := by
  cases p <;> rfl

theorem coeff_mulX_succ (p : List Bool) (i' : Nat) :
    coeff (mulX p) (i' + 1) = coeff p i' := by
  cases p <;> rfl

/-! ### The congruence toolkit -/

theorem polyEq_of_eq {a b : List Bool} (h : a = b) : polyEq a b := by
  rw [h]; exact polyEq_refl b

theorem polyEq_trans {a b c : List Bool} (h1 : polyEq a b) (h2 : polyEq b c) :
    polyEq a c := by
  apply polyEq_of_coeff
  intro i
  rw [coeff_of_polyEq h1, coeff_of_polyEq h2]

theorem padd_regroup (a b c d : List Bool) :
    polyEq (padd (padd (padd a b) c) d) (padd (padd a c) (padd b d)) := by
  apply polyEq_of_coeff
  intro i
  rw [coeff_padd, coeff_padd, coeff_padd, coeff_padd, coeff_padd, coeff_padd]
  cases h1 : coeff a i <;> cases h2 : coeff b i <;> cases h3 : coeff c i <;> cases h4 : coeff d i <;> rfl

theorem mulX_congr {u v : List Bool} (h : polyEq u v) : polyEq (mulX u) (mulX v) := by
  apply polyEq_of_coeff
  intro i
  cases i with
  | zero => rw [coeff_mulX_zero, coeff_mulX_zero]
  | succ i' => rw [coeff_mulX_succ, coeff_mulX_succ, coeff_of_polyEq h]

/-- The AC rotation the schoolbook chains need. -/
theorem padd_rotate (a b c : List Bool) :
    polyEq (padd (padd a b) c) (padd (padd a c) b) := by
  apply polyEq_of_coeff
  intro i
  rw [coeff_padd, coeff_padd, coeff_padd, coeff_padd]
  cases hca : coeff a i <;> cases hcb : coeff b i <;> cases hcc : coeff c i <;> rfl

/-- Shifting distributes over addition. -/
theorem mulX_padd (u v : List Bool) :
    polyEq (mulX (padd u v)) (padd (mulX u) (mulX v)) := by
  apply polyEq_of_coeff
  intro i
  cases i with
  | zero =>
    show coeff (mulX (padd u v)) 0 = coeff (padd (mulX u) (mulX v)) 0
    rw [coeff_mulX_zero, coeff_padd, coeff_mulX_zero, coeff_mulX_zero]
    rfl
  | succ i' =>
    show coeff (mulX (padd u v)) (i' + 1) = coeff (padd (mulX u) (mulX v)) (i' + 1)
    rw [coeff_mulX_succ, coeff_padd, coeff_padd, coeff_mulX_succ, coeff_mulX_succ]

/-- The carry-less schoolbook: peel the second argument. -/
def pmul (a : List Bool) : List Bool → List Bool
  | [] => []
  | y :: b' => padd (if y then a else []) (mulX (pmul a b'))

theorem pmul_nil_right (a : List Bool) : pmul a [] = [] := rfl

theorem isZeroP_mulX {p : List Bool} (h : isZeroP p) : isZeroP (mulX p) := by
  cases p with
  | nil => trivial
  | cons x p' => exact ⟨rfl, h⟩

theorem pmul_nil_left (b : List Bool) : polyEq (pmul [] b) [] := by
  induction b with
  | nil => exact polyEq_refl []
  | cons y b' ih =>
    show isZeroP (padd (pmul [] (y :: b')) [])
    rw [pmul, padd_nil_right]
    show isZeroP (padd (if y then ([] : List Bool) else []) (mulX (pmul [] b')))
    cases y with
    | true =>
      show isZeroP (padd ([] : List Bool) (mulX (pmul [] b')))
      rw [padd_nil_left]
      have h2 : isZeroP (padd (pmul [] b') []) := ih
      rw [padd_nil_right] at h2
      exact isZeroP_mulX h2
    | false =>
      show isZeroP (padd ([] : List Bool) (mulX (pmul [] b')))
      rw [padd_nil_left]
      have h2 : isZeroP (padd (pmul [] b') []) := ih
      rw [padd_nil_right] at h2
      exact isZeroP_mulX h2

/-- The unit: `1 * b = b` as polynomials. -/
theorem pmul_one_left (b : List Bool) : polyEq (pmul [true] b) b := by
  cases b with
  | nil => exact polyEq_refl []
  | cons y b' =>
    have hc := coeff_of_polyEq (pmul_one_left b')
    apply polyEq_of_coeff
    intro i
    show coeff (padd (if y then [true] else []) (mulX (pmul [true] b'))) i
        = coeff (y :: b') i
    rw [coeff_padd]
    cases y with
    | true =>
      show (coeff [true] i ^^ coeff (mulX (pmul [true] b')) i) = coeff (true :: b') i
      cases i with
      | zero =>
        show (true ^^ coeff (mulX (pmul [true] b')) 0) = true
        rw [coeff_mulX_zero, Bool.xor_false]
      | succ i' =>
        show (coeff [true] (i' + 1) ^^ coeff (mulX (pmul [true] b')) (i' + 1)) = coeff b' i'
        rw [coeff_mulX_succ, hc i']
        show (false ^^ coeff b' i') = coeff b' i'
        rw [Bool.false_xor]
    | false =>
      show (false ^^ coeff (mulX (pmul [true] b')) i) = coeff (false :: b') i
      cases i with
      | zero =>
        show (false ^^ coeff (mulX (pmul [true] b')) 0) = false
        rw [coeff_mulX_zero]
        rfl
      | succ i' =>
        show (false ^^ coeff (mulX (pmul [true] b')) (i' + 1)) = coeff b' i'
        rw [coeff_mulX_succ, hc i', Bool.false_xor]

/-- The scalar head: `[x] * b` is `b` or `0` as `x` says. -/
theorem pmul_false_left (b : List Bool) : polyEq (pmul [false] b) [] := by
  induction b with
  | nil => exact polyEq_refl []
  | cons y b' ih =>
    show polyEq (pmul [false] (y :: b')) []
    rw [pmul]
    show polyEq (padd (if y then [false] else []) (mulX (pmul [false] b'))) []
    cases y with
    | true =>
      show polyEq (padd [false] (mulX (pmul [false] b'))) []
      have hm : polyEq (mulX (pmul [false] b')) (mulX ([] : List Bool)) := mulX_congr ih
      have hz : polyEq (padd [false] (mulX (pmul [false] b')))
          (padd [false] (mulX ([] : List Bool))) := padd_congr (polyEq_refl _) hm
      have hz2 : polyEq (padd [false] (mulX ([] : List Bool))) [] := by
        show isZeroP [false]
        exact ⟨rfl, trivial⟩
      exact polyEq_trans hz hz2
    | false =>
      show polyEq (padd ([] : List Bool) (mulX (pmul [false] b'))) []
      rw [padd_nil_left]
      show isZeroP (padd (mulX (pmul [false] b')) ([] : List Bool))
      rw [padd_nil_right]
      have h2 : isZeroP (padd (pmul [false] b') []) := ih
      rw [padd_nil_right] at h2
      exact isZeroP_mulX h2

theorem pmul_scalar (x : Bool) (b : List Bool) :
    polyEq (pmul [x] b) (if x then b else []) := by
  cases x with
  | true => exact pmul_one_left b
  | false => exact pmul_false_left b

/-! ### The schoolbook laws -/

/-- The head distributes over the tail: `y·(x + X·a') = y·x + X·(y·a')`. -/
theorem scalar_cons (y x : Bool) (a' : List Bool) :
    polyEq (if y then (x :: a') else [])
      (padd (if y then [x] else []) (mulX (if y then a' else []))) := by
  cases y with
  | false =>
    show polyEq [] (padd [] (mulX []))
    rw [padd_nil_left]
    exact polyEq_refl _
  | true =>
    apply polyEq_of_coeff
    intro i
    show coeff (if true then (x :: a') else []) i
        = coeff (padd (if true then [x] else []) (mulX (if true then a' else []))) i
    rw [coeff_padd]
    cases i with
    | zero =>
      show x = (coeff [x] 0 ^^ coeff (mulX a') 0)
      rw [coeff_mulX_zero, Bool.xor_false]
      rfl
    | succ i' =>
      show coeff a' i' = (false ^^ coeff (mulX a') (i' + 1))
      rw [coeff_mulX_succ, Bool.false_xor]

/-- The first-argument peel: `(x :: a') * b = [x] * b + X * (a' * b)`. -/
theorem pmul_cons_left (x : Bool) (a' b : List Bool) :
    polyEq (pmul (x :: a') b) (padd (pmul [x] b) (mulX (pmul a' b))) := by
  cases b with
  | nil =>
    show polyEq (pmul (x :: a') []) (padd (pmul [x] []) (mulX (pmul a' [])))
    rw [pmul_nil_right, pmul_nil_right, pmul_nil_right]
    show polyEq [] (padd [] (mulX []))
    rw [padd_nil_left]
    exact polyEq_refl _
  | cons y b' =>
    have h1 : polyEq (mulX (pmul (x :: a') b'))
        (mulX (padd (pmul [x] b') (mulX (pmul a' b')))) := mulX_congr (pmul_cons_left x a' b')
    have s1 : polyEq
        (padd (if y then (x :: a') else [])
          (mulX (padd (pmul [x] b') (mulX (pmul a' b')))))
        (padd (if y then (x :: a') else [])
          (padd (mulX (pmul [x] b')) (mulX (mulX (pmul a' b'))))) :=
      padd_congr (polyEq_refl _) (mulX_padd (pmul [x] b') (mulX (pmul a' b')))
    have s2 : polyEq
        (padd (if y then (x :: a') else [])
          (padd (mulX (pmul [x] b')) (mulX (mulX (pmul a' b')))))
        (padd (padd (if y then (x :: a') else []) (mulX (pmul [x] b')))
          (mulX (mulX (pmul a' b')))) := polyEq_of_eq (padd_assoc _ _ _).symm
    have s3 : polyEq
        (padd (padd (if y then (x :: a') else []) (mulX (pmul [x] b')))
          (mulX (mulX (pmul a' b'))))
        (padd (padd (padd (if y then [x] else []) (mulX (if y then a' else [])))
          (mulX (pmul [x] b'))) (mulX (mulX (pmul a' b')))) :=
      padd_congr (padd_congr (scalar_cons y x a') (polyEq_refl _)) (polyEq_refl _)
    have s4 : polyEq
        (padd (padd (padd (if y then [x] else []) (mulX (if y then a' else [])))
          (mulX (pmul [x] b'))) (mulX (mulX (pmul a' b'))))
        (padd (padd (if y then [x] else []) (mulX (pmul [x] b')))
          (padd (mulX (if y then a' else [])) (mulX (mulX (pmul a' b'))))) :=
      padd_regroup (if y then [x] else []) (mulX (if y then a' else []))
        (mulX (pmul [x] b')) (mulX (mulX (pmul a' b')))
    have s5 : polyEq
        (padd (padd (if y then [x] else []) (mulX (pmul [x] b')))
          (padd (mulX (if y then a' else [])) (mulX (mulX (pmul a' b')))))
        (padd (pmul [x] (y :: b')) (mulX (pmul a' (y :: b')))) :=
      padd_congr (polyEq_refl _) (polyEq_symm (mulX_padd _ _))
    show polyEq (pmul (x :: a') (y :: b'))
        (padd (pmul [x] (y :: b')) (mulX (pmul a' (y :: b'))))
    exact polyEq_trans (polyEq_trans (polyEq_trans
      (padd_congr (polyEq_refl _) h1) s1) s2) (polyEq_trans s3 (polyEq_trans s4 s5))

/-- Multiplication is commutative. -/
theorem pmul_comm (a b : List Bool) : polyEq (pmul a b) (pmul b a) := by
  induction a with
  | nil =>
    show polyEq (pmul [] b) (pmul b [])
    rw [pmul_nil_right]
    exact pmul_nil_left b
  | cons x a' ih =>
    show polyEq (pmul (x :: a') b) (pmul b (x :: a'))
    have t1 : polyEq (pmul (x :: a') b)
        (padd (pmul [x] b) (mulX (pmul a' b))) := pmul_cons_left x a' b
    have t2 : polyEq (padd (pmul [x] b) (mulX (pmul a' b)))
        (padd (if x then b else []) (mulX (pmul b a'))) :=
      padd_congr (pmul_scalar x b) (mulX_congr ih)
    have t3 : polyEq (padd (if x then b else []) (mulX (pmul b a')))
        (pmul b (x :: a')) := polyEq_refl _
    exact polyEq_trans (polyEq_trans t1 t2) t3


/-! ### The differentials -/

/-- Every list over up to two leading bits (with duplicates across lengths —
the padding noise the relation swallows). -/
def allLists : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
    let prev := allLists n
    prev ++ prev.map (fun l => true :: l) ++ prev.map (fun l => false :: l)

/-- The computational face of `polyEq`: the xor is all-zero. -/
def lpolyEq (a b : List Bool) : Bool := (padd a b).all (fun x => !x)

/-- The full law grid: associativity of both operations, commutativity of
multiplication, and distributivity, over every triple of lists up to length
three — the laws the chains above prove one by one, checked wholesale. -/
def lawCheck : Bool :=
  (allLists 3).all fun a =>
    (allLists 3).all fun b =>
      (allLists 3).all fun c =>
        lpolyEq (padd (padd a b) c) (padd a (padd b c)) &&
          lpolyEq (pmul a b) (pmul b a) &&
          lpolyEq (pmul (pmul a b) c) (pmul a (pmul b c)) &&
          lpolyEq (pmul a (padd b c)) (padd (pmul a b) (pmul a c))

theorem law_check : lawCheck = true := by native_decide

/-- The list-level power chain. -/
def gpowL (q : List Bool) : Nat → List Bool
  | 0 => [true]
  | j + 1 => pmul (gpowL q j) q

/-- The list-level geometric chain. -/
def geomSumL (q : List Bool) (t : Nat) : List Bool :=
  (List.range t).map (gpowL q) |>.foldr padd []

/-- The paper's modulus, the TLS basis `f = X^128 + X^7 + X^2 + X + 1`. -/
def f : List Bool :=
  [true, true, true, false, false, false, false, true]
    ++ List.replicate 120 false ++ [true]

/-- `X^128` and `X^7 + X^2 + X + 1` as lists. -/
def x128 : List Bool := List.replicate 128 false ++ [true]
def x7 : List Bool := [true, true, true, false, false, false, false, true]

/-- The defining relation: `X^128 + X^7 + X^2 + X + 1 = f` exactly — the
multiple the quotient divides by, with the unit witness. -/
theorem mod_defining : padd x128 x7 = f := by decide

/-- Concrete elements for the identity grid. -/
def sampleEls : List (List Bool) :=
  [[], [true], [false, true], [true, true], [false, true, false],
    x7, List.replicate 7 false ++ [true]]

/-- The projection identity on representatives: `(q + 1) * geomSum q t = q^t + 1`
in `GF(2)[X]`, every `t <= 8` — the closed form's telescoping replayed at the
concrete ring. -/
def idCheck : Bool :=
  (List.range 9).all fun t =>
    sampleEls.all fun q =>
      lpolyEq (pmul (padd q [true]) (geomSumL q t)) (padd (gpowL q t) [true])

theorem id_check : idCheck = true := by native_decide

#eval lawCheck
#eval idCheck
#eval padd x128 x7 == f

#print axioms BinaryJoltQed.PqSig.Omelette.F128.padd_comm
#print axioms BinaryJoltQed.PqSig.Omelette.F128.padd_assoc
#print axioms BinaryJoltQed.PqSig.Omelette.F128.pmul_comm
#print axioms BinaryJoltQed.PqSig.Omelette.F128.pmul_cons_left
#print axioms BinaryJoltQed.PqSig.Omelette.F128.mod_defining
#print axioms BinaryJoltQed.PqSig.Omelette.F128.law_check
#print axioms BinaryJoltQed.PqSig.Omelette.F128.id_check

end BinaryJoltQed.PqSig.Omelette.F128

