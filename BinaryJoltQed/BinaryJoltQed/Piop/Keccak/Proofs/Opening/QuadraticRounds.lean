import BinaryJoltQed.Piop.Keccak.Proofs.Claim
import BinaryJoltQed.Piop.Keccak.Proofs.Layer
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Fintype.BigOperators

/-!
# Sum-check rounds of degree two in each variable

The Keccak GKR tail runs three phases of sum-check rounds. In every phase the summand has
degree at most two in each variable. This module proves completeness and soundness of such
rounds once, for any summand of that shape.

`TailQuadratic f` says that `f` has degree at most two in each variable. `TailLinear f` says
it is affine in each variable. A product of two affine factors is quadratic, and sums and
scalar multiples keep both shapes.

## How to read the main statements

The verifier's running value after the rounds is
`foldRounds (fun k x => quadRound (p k (prefixOf r k.val)) (r k) x) v`. Here `v` is the claimed
Boolean sum, `r` the challenge vector and `p k` the prover's round-`k` message. That message
reads only the challenges before round `k`, through `prefixOf`. The final check compares
the running value with `f r`.

* `TailQuadratic.complete`: for a true sum, some prover passes the final check against every
  challenge vector.
* `TailQuadratic.sound`: for a false sum, every prover passes it with probability at most
  `2 * n / |F|`.
* `tailRound_collision`: the single-round bound behind the soundness statement.

Both statements need characteristic two, because each round recovers its linear coefficient
from the claim.
-/

namespace BinaryJoltQed.Piop.Keccak

open scoped ENNReal

section QuadraticRounds

variable {F : Type} [Field F] {n : ℕ}

/-- **Affine in each variable.** Fixing every coordinate but `i` leaves `a + b * x` in
coordinate `i`. Multilinear extensions and equality weights have this form. A product of two
such functions has degree at most two in each variable, as `TailLinear.mul` states. -/
def TailLinear (f : (Fin n → F) → F) : Prop :=
  ∀ r i, ∃ a b : F, ∀ x, f (Function.update r i x) = a + b * x

/-- **Degree at most two in each variable.** Fixing every coordinate but `i` leaves
`a + b * x + c * x ^ 2` in coordinate `i`. Every summand of the tail's sum-check rounds has
this form, so a round polynomial of degree two describes each round. -/
def TailQuadratic (f : (Fin n → F) → F) : Prop :=
  ∀ r i, ∃ a b c : F, ∀ x, f (Function.update r i x) = a + b * x + c * x ^ 2

variable {f g : (Fin n → F) → F}

/-- **Scaling keeps a function affine in each variable.** Multiplying by a constant `c`
scales both coefficients `a` and `b`. -/
theorem TailLinear.mul_const (hf : TailLinear f) (c : F) :
    TailLinear (fun r => f r * c) := by
  intro r i
  obtain ⟨a, b, h⟩ := hf r i
  exact ⟨a * c, b * c, fun x => by simp only [h]; ring⟩

/-- **Finite sums keep a function affine in each variable.** If every summand `u j` is affine
in each variable, so is their sum over `j`. -/
theorem TailLinear.sum {ι : Type} [Fintype ι] {u : ι → (Fin n → F) → F}
    (h : ∀ j, TailLinear (u j)) : TailLinear (fun r => ∑ j, u j r) := by
  intro r i
  choose a b he using fun j => h j r i
  exact ⟨∑ j, a j, ∑ j, b j, fun x => by simp only [he, Finset.sum_add_distrib, Finset.sum_mul]⟩

/-- **Equality weights are affine in each variable.** The weight `eqAt r b` is a product with
one factor per coordinate of `r`. Coordinate `i` occurs in only one factor, `r i` or
`1 - r i`. -/
theorem TailLinear.eqAt (n b : ℕ) :
    TailLinear (fun r : Fin n → F => Keccak.eqAt r b) := by
  intro r i
  let w (s : Fin n → F) (j : Fin n) := if b.testBit j.val then s j else 1 - s j
  let d := ∏ j ∈ Finset.univ.erase i, w r j
  have hw (x : F) : Keccak.eqAt (Function.update r i x) b =
      d * (if b.testBit i.val then x else 1 - x) := by
    change (∏ j, w (Function.update r i x) j) = _
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    congr 1
    · apply Finset.prod_congr rfl
      intro j hj
      simp [w, (Finset.mem_erase.mp hj).1]
    · simp [w]
  by_cases h : b.testBit i.val
  · exact ⟨0, d, fun x => by simp [hw, h]⟩
  · exact ⟨d, -d, fun x => by simp [hw, h, mul_add, sub_eq_add_neg]⟩

/-- **Two affine factors give degree two.** If `f` and `g` are affine in each variable, then
`f * g` has degree at most two in each variable. This is how every summand of the tail gets its
degree bound. -/
theorem TailLinear.mul (hf : TailLinear f) (hg : TailLinear g) :
    TailQuadratic (fun r => f r * g r) := by
  intro r i
  obtain ⟨a, b, h⟩ := hf r i
  obtain ⟨c, d, k⟩ := hg r i
  exact ⟨a * c, a * d + b * c, b * d, fun x => by simp only [h, k]; ring⟩

/-- Scaling preserves the quadratic bound. -/
private theorem TailQuadratic.mul_const (hf : TailQuadratic f) (d : F) :
    TailQuadratic (fun r => f r * d) := by
  intro r i
  obtain ⟨a, b, c, h⟩ := hf r i
  exact ⟨a * d, b * d, c * d, fun x => by simp only [h]; ring⟩

/-- **Scaling on the left keeps degree two.** Multiplying by a constant `d` scales all three
coefficients. -/
theorem TailQuadratic.const_mul (d : F) (hf : TailQuadratic f) :
    TailQuadratic (fun r => d * f r) := by
  simpa only [mul_comm d] using hf.mul_const d

/-- **Finite sums keep degree two.** If every summand `u j` has degree at most two in each
variable, so does their sum over `j`. -/
theorem TailQuadratic.sum {ι : Type} [Fintype ι] {u : ι → (Fin n → F) → F}
    (h : ∀ j, TailQuadratic (u j)) : TailQuadratic (fun r => ∑ j, u j r) := by
  intro r i
  choose a b c he using fun j => h j r i
  exact ⟨∑ j, a j, ∑ j, b j, ∑ j, c j, fun x => by
    simp only [he, Finset.sum_add_distrib, Finset.sum_mul]⟩

/-- The first round polynomial sums over every remaining Boolean coordinate. -/
private def tailRoundSum (f : (Fin (n + 1) → F) → F) (x : F) : F :=
  ∑ b : Fin (2 ^ n), f (Fin.cons x (bitPoint F n b.val))

/-- The Boolean sum splits by parity of the index, hence by the first coordinate. -/
private theorem tailRoundSum_split (f : (Fin (n + 1) → F) → F) :
    ∑ b : Fin (2 ^ (n + 1)), f (bitPoint F (n + 1) b.val) =
      tailRoundSum f 0 + tailRoundSum f 1 := by
  let e : Fin (2 ^ n) × Fin 2 ≃ Fin (2 ^ (n + 1)) :=
    finProdFinEquiv.trans (finCongr (pow_succ 2 n).symm)
  have h (p : Fin (2 ^ n) × Fin 2) : bitPoint F (n + 1) (e p).val =
      Fin.cons (if p.2.val = 1 then 1 else 0) (bitPoint F n p.1.val) := by
    have he : (e p).val = p.2.val + 2 * p.1.val := rfl
    funext j
    cases j using Fin.cases with
    | zero =>
      simp only [he, bitPoint, Fin.cons_zero, Fin.val_zero, Nat.testBit_zero, decide_eq_true_eq]
      rw [show (p.2.val + 2 * p.1.val) % 2 = p.2.val by omega]
    | succ j =>
      simp only [he, bitPoint, Fin.cons_succ, Fin.val_succ, Nat.testBit_succ]
      rw [show (p.2.val + 2 * p.1.val) / 2 = p.1.val by omega]
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp only [h, Fin.sum_univ_two, Finset.sum_add_distrib]
  rfl

/-- Binding the first coordinate leaves a quadratic function of the others. -/
private theorem TailQuadratic.bindFirst {f : (Fin (n + 1) → F) → F}
    (hf : TailQuadratic f) (x : F) : TailQuadratic (fun r : Fin n → F => f (Fin.cons x r)) := by
  intro r i
  obtain ⟨a, b, c, h⟩ := hf (Fin.cons x r) i.succ
  exact ⟨a, b, c, fun t => by simp only [Fin.cons_update, h]⟩

/-- Summing out the other coordinates preserves the quadratic bound in the first. -/
private theorem TailQuadratic.firstRound {f : (Fin (n + 1) → F) → F}
    (hf : TailQuadratic f) : ∃ a b c, ∀ x, tailRoundSum f x = a + b * x + c * x ^ 2 := by
  have h (y : Fin (2 ^ n)) :
      ∃ a b c, ∀ x : F, f (Fin.cons x (bitPoint F n y.val)) = a + b * x + c * x ^ 2 := by
    obtain ⟨a, b, c, he⟩ := hf (Fin.cons 0 (bitPoint F n y.val)) 0
    refine ⟨a, b, c, fun x => (congrArg f ?_).trans (he x)⟩
    funext i
    cases i using Fin.cases <;> simp
  choose a b c he using h
  exact ⟨∑ j, a j, ∑ j, b j, ∑ j, c j, fun x => by
    simp only [tailRoundSum, he, Finset.sum_add_distrib, Finset.sum_mul]⟩

/-- An adaptive strategy for a sequence of quadratic rounds. -/
private abbrev TailStrategy (n : ℕ) (F : Type) := Fin n → (Fin n → F) → Fin 2 → F

/-- The verifier's running value at the end of a sequence of quadratic rounds. -/
private def tailFold (p : TailStrategy n F) (v : F) (r : Fin n → F) : F :=
  foldRounds (fun k x => quadRound (p k (prefixOf r k.val)) (r k) x) v

/-- A strategy after the first challenge has been fixed. -/
private def tailRest (p : TailStrategy (n + 1) F) (x : F) : TailStrategy n F :=
  fun k r => p k.succ (Fin.cons x r)

/-- The prefix seen by a later round includes the fixed first challenge. -/
private theorem tailFold_cons (p : TailStrategy (n + 1) F) (v x : F) (r : Fin n → F) :
    tailFold p v (Fin.cons x r) = tailFold (tailRest p x) (quadRound (p 0 0) x v) r := by
  have h (k : Fin n) :
      prefixOf (Fin.cons x r) k.succ.val = Fin.cons x (prefixOf r k.val) := by
    funext i
    cases i using Fin.cases <;> simp [prefixOf]
  have h0 : prefixOf (Fin.cons x r) 0 = 0 := by funext i; simp [prefixOf]
  simp only [tailFold, foldRounds, List.finRange_succ, List.foldl_cons, List.foldl_map,
    Fin.val_zero, h0, h, Fin.cons_zero, Fin.cons_succ, tailRest]

/-- **Completeness of degree-two rounds.** Let `v` be the true Boolean sum of `f`. Then some
prover `p` passes the final check `foldRounds ... v = f r` against every challenge vector `r`.
Read `p k` as the round-`k` message: the coefficients of `1` and `x ^ 2`. It may depend on the
earlier challenges through `prefixOf`. `f` must have degree at most two in each variable, so
that each round polynomial is a quadratic. The field has characteristic two, because the
verifier recovers the coefficient of `x` from the claim.
`crates/binary-jolt-keccak-gkr/src/transcript.rs:278`, `sumcheck` -/
theorem TailQuadratic.complete [CharP F 2] (hf : TailQuadratic f) {v : F}
    (hv : v = ∑ b : Fin (2 ^ n), f (bitPoint F n b.val)) :
    ∃ p : Fin n → (Fin n → F) → Fin 2 → F, ∀ r : Fin n → F,
      foldRounds (fun k x => quadRound (p k (prefixOf r k.val)) (r k) x) v = f r := by
  change ∃ p : TailStrategy n F, ∀ r, tailFold p v r = f r
  induction n generalizing v with
  | zero =>
    refine ⟨0, fun r => ?_⟩
    simpa [tailFold, foldRounds, Subsingleton.elim (bitPoint F 0 0) r] using hv
  | succ n ih =>
    obtain ⟨a, b, c, h⟩ := hf.firstRound
    have hv' : v = a + (a + b + c) := by
      simpa [h] using hv.trans (tailRoundSum_split f)
    have hstep (x : F) : quadRound ![a, c] x v = tailRoundSum f x := by
      rw [hv', quadRound_eq, h]
    choose p hp using fun x => ih (hf.bindFirst x) (hstep x)
    let q : TailStrategy (n + 1) F :=
      Fin.cons (fun _ => ![a, c]) (fun i r => p (r 0) i (Fin.tail r))
    refine ⟨q, fun r => ?_⟩
    have hq (x : F) : tailRest q x = p x := by
      funext i s
      simp [tailRest, q]
    rw [← Fin.cons_self_tail r, tailFold_cons, hq]
    exact hp _ _

/-! ### An explicit prover for sums of products of two affine factors -/

/-- **An affine function is fixed by its values at `0` and `1`.** In the first coordinate, the
value at `x` is the value at `0` plus `x` times the step from `0` to `1`. -/
theorem TailLinear.cons_eq {f : (Fin (n + 1) → F) → F} (hf : TailLinear f) (x : F)
    (y : Fin n → F) :
    f (Fin.cons x y) = f (Fin.cons 0 y) + x * (f (Fin.cons 1 y) - f (Fin.cons 0 y)) := by
  obtain ⟨a, b, h⟩ := hf (Fin.cons 0 y) 0
  have h' (t : F) : f (Fin.cons t y) = a + b * t := by
    simpa [Fin.update_cons_zero] using h t
  rw [h' x, h' 0, h' 1]
  ring

/-- **Binding the first coordinate keeps a function affine.** Fixing the first coordinate at `x`
leaves a function of the others that is affine in each of them. -/
theorem TailLinear.bindFirst {f : (Fin (n + 1) → F) → F} (hf : TailLinear f) (x : F) :
    TailLinear (fun r : Fin n → F => f (Fin.cons x r)) := by
  intro r i
  obtain ⟨a, b, h⟩ := hf (Fin.cons x r) i.succ
  exact ⟨a, b, fun t => by simp only [Fin.cons_update, h]⟩

section Products

variable {ι : Type} [Fintype ι]

/-- **The first round polynomial of a sum of products, at `x`.** It sums `A j * B j` over the
factor index `j` and over the Boolean values of the coordinates after the first. The first
coordinate is `x`. -/
def productRoundSum (A B : ι → (Fin (n + 1) → F) → F) (x : F) : F :=
  ∑ b : Fin (2 ^ n), ∑ j,
    A j (Fin.cons x (bitPoint F n b.val)) * B j (Fin.cons x (bitPoint F n b.val))

/-- **The `x ^ 2` coefficient of the first round polynomial of a sum of products.** Each factor
is affine in the first coordinate. So `A j * B j` has `x ^ 2` coefficient `ΔA * ΔB`, the product
of the two steps from `0` to `1`. No interpolation is needed. -/
def productSquareCoeff (A B : ι → (Fin (n + 1) → F) → F) : F :=
  ∑ b : Fin (2 ^ n), ∑ j,
    (A j (Fin.cons 1 (bitPoint F n b.val)) - A j (Fin.cons 0 (bitPoint F n b.val))) *
      (B j (Fin.cons 1 (bitPoint F n b.val)) - B j (Fin.cons 0 (bitPoint F n b.val)))

/-- **The honest prover of degree-two rounds for the summand `∑ j, A j r * B j r`.** Round `k`
reads the challenges before `k`. Its message is the round polynomial's coefficients of `1` and
`x ^ 2`: the value at `0`, then the sum of `ΔA * ΔB` (`productSquareCoeff`).

Read the Lean as a recursion on the number of rounds. Round `0` sends the first round's message.
The later rounds are the prover for the summand with its first coordinate bound to the first
challenge. `productProver_complete` needs each factor affine in each variable.
`crates/binary-jolt-keccak-gkr/src/backend.rs:559` (`ProvingClaim::prove_tail`) -/
def productProver :
    (n : ℕ) → (A B : ι → (Fin n → F) → F) → Fin n → (Fin n → F) → Fin 2 → F
  | 0, _, _ => fun k => k.elim0
  | n + 1, A, B => Fin.cons (fun _ => ![productRoundSum A B 0, productSquareCoeff A B])
      fun k r => productProver n (fun j s => A j (Fin.cons (r 0) s))
        (fun j s => B j (Fin.cons (r 0) s)) k (Fin.tail r)

/-- The first round polynomial of a sum of products is a quadratic whose `x ^ 2` coefficient
is `productSquareCoeff`. -/
private theorem productRoundSum_eq {A B : ι → (Fin (n + 1) → F) → F}
    (hA : ∀ j, TailLinear (A j)) (hB : ∀ j, TailLinear (B j)) :
    ∃ c, ∀ x, productRoundSum A B x =
      productRoundSum A B 0 + c * x + productSquareCoeff A B * x ^ 2 := by
  let A0 (j : ι) (b : Fin (2 ^ n)) := A j (Fin.cons 0 (bitPoint F n b.val))
  let B0 (j : ι) (b : Fin (2 ^ n)) := B j (Fin.cons 0 (bitPoint F n b.val))
  let dA (j : ι) (b : Fin (2 ^ n)) := A j (Fin.cons 1 (bitPoint F n b.val)) - A0 j b
  let dB (j : ι) (b : Fin (2 ^ n)) := B j (Fin.cons 1 (bitPoint F n b.val)) - B0 j b
  refine ⟨∑ b : Fin (2 ^ n), ∑ j, (A0 j b * dB j b + dA j b * B0 j b), fun x => ?_⟩
  have eA (j : ι) (b : Fin (2 ^ n)) : A j (Fin.cons x (bitPoint F n b.val)) =
      A0 j b + x * dA j b := (hA j).cons_eq x _
  have eB (j : ι) (b : Fin (2 ^ n)) : B j (Fin.cons x (bitPoint F n b.val)) =
      B0 j b + x * dB j b := (hB j).cons_eq x _
  unfold productRoundSum productSquareCoeff
  simp only [eA, eB, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [A0, B0, dA, dB]
  ring

/-- **Completeness of the explicit prover.** Let the summand be `∑ j, A j r * B j r`, with every
factor affine in each variable, and let `v` be its true Boolean sum. Then `productProver` passes
the final check against every challenge vector `r`. It is an explicit witness for
`TailQuadratic.complete`. The field has characteristic two, because the verifier recovers the
coefficient of `x` from the claim.
`crates/binary-jolt-keccak-gkr/src/transcript.rs:278`, `sumcheck` -/
theorem productProver_complete [CharP F 2] {A B : ι → (Fin n → F) → F}
    (hA : ∀ j, TailLinear (A j)) (hB : ∀ j, TailLinear (B j)) {v : F}
    (hv : v = ∑ b : Fin (2 ^ n), ∑ j, A j (bitPoint F n b.val) * B j (bitPoint F n b.val))
    (r : Fin n → F) :
    foldRounds (fun k x => quadRound (productProver n A B k (prefixOf r k.val)) (r k) x) v =
      ∑ j, A j r * B j r := by
  change tailFold (productProver n A B) v r = _
  induction n generalizing v with
  | zero =>
    simpa [tailFold, foldRounds, Subsingleton.elim (bitPoint F 0 0) r] using hv
  | succ n ih =>
    obtain ⟨c, hc⟩ := productRoundSum_eq hA hB
    have h1 : productRoundSum A B 1 = productRoundSum A B 0 + c + productSquareCoeff A B := by
      rw [hc 1]
      ring
    have hv' : v = productRoundSum A B 0 +
        (productRoundSum A B 0 + c + productSquareCoeff A B) :=
      calc v = productRoundSum A B 0 + productRoundSum A B 1 :=
            hv.trans (tailRoundSum_split fun r => ∑ j, A j r * B j r)
        _ = _ := by rw [h1]
    have hstep (x : F) : quadRound ![productRoundSum A B 0, productSquareCoeff A B] x v =
        productRoundSum A B x := by
      rw [hv', quadRound_eq, hc x]
    have hrest (x : F) : tailRest (productProver (n + 1) A B) x =
        productProver n (fun j s => A j (Fin.cons x s)) (fun j s => B j (Fin.cons x s)) := by
      funext k s
      simp [tailRest, productProver]
    rw [← Fin.cons_self_tail r, tailFold_cons, hrest]
    exact ih (fun j => (hA j).bindFirst _) (fun j => (hB j).bindFirst _) (hstep _) _

end Products

open Polynomial in
/-- **A tail round from a wrong value.** Let `v` differ from the true sum
`a + (a + b + c)` of the quadratic `a + b * x + c * x ^ 2` at zero and one. Then the verifier's
round polynomial `quadRound p x v` equals the quadratic for at most a `2 / |F|` share of `x`.
The difference is a nonzero polynomial of degree at most two. The field has characteristic two,
as in the protocol. -/
theorem tailRound_collision [Fintype F] [CharP F 2] (p : Fin 2 → F)
    (a b c v : F) (hv : v ≠ a + (a + b + c)) :
    uniformProb Finset.univ (fun x => quadRound p x v = a + b * x + c * x ^ 2) ≤
      2 / (Fintype.card F : ℝ≥0∞) := by
  classical
  let P : Polynomial F := C (p 0 - a) + C (v + p 1 - b) * X + C (p 1 - c) * X ^ 2
  have evalP (x : F) : P.eval x = quadRound p x v - (a + b * x + c * x ^ 2) := by
    simp only [P, eval_add, eval_C, eval_mul, eval_pow, eval_X, quadRound]
    ring
  have hp : P ≠ 0 := by
    intro h
    apply hv
    have he (x : F) : quadRound p x v = a + b * x + c * x ^ 2 :=
      sub_eq_zero.mp (by rw [← evalP, h, eval_zero])
    have ht : quadRound p 0 v + quadRound p 1 v = v := by
      unfold quadRound
      linear_combination (p 0 + p 1) * CharTwo.two_eq_zero (R := F)
    simpa using ht.symm.trans (congrArg₂ (· + ·) (he 0) (he 1))
  have hd : P.natDegree ≤ 2 := by
    apply natDegree_add_le_of_degree_le
    · apply natDegree_add_le_of_degree_le
      · simp
      · exact (natDegree_C_mul_le _ _).trans (by simp)
    · exact (natDegree_C_mul_le _ _).trans (by simp)
  unfold uniformProb
  rw [Finset.card_univ]
  apply ENNReal.div_le_div_right
  rw [← show ((2 : ℕ) : ℝ≥0∞) = 2 by simp, Nat.cast_le]
  refine (card_le_degree_of_subset_roots (p := P) ?_).trans hd
  intro x hx
  exact (mem_roots hp).mpr (show P.eval x = 0 by
    rw [evalP, (Finset.mem_filter.mp hx).2, sub_self])

omit [Field F] in
/-- Splitting off coordinate zero preserves the uniform measure on challenge vectors. -/
private theorem uniformProb_cons [Fintype F] [DecidableEq F] (P : (Fin (n + 1) → F) → Prop) :
    uniformProb Finset.univ P =
      uniformProb (Finset.univ ×ˢ Finset.univ) (fun p : F × (Fin n → F) => P (Fin.cons p.1 p.2)) := by
  let e := Fin.consEquiv (fun _ : Fin (n + 1) => F)
  rw [Finset.univ_product_univ]
  unfold uniformProb
  have h := Fintype.card_congr e
  rw [Finset.card_univ, Finset.card_univ, h]
  congr 2
  exact (Finset.card_equiv e fun x => by simp [e]).symm

/-- **Soundness of degree-two rounds.** Let `v` differ from the Boolean sum of `f`. Then any
prover `p` passes the final check `foldRounds ... v = f r` for at most a `2 * n / |F|` share of
challenge vectors `r`. Each round costs at most `2 / |F|`, the bound of
`tailRound_collision`. `f` must have degree at most two in each variable, and the field has
characteristic two, as in `TailQuadratic.complete`.
`crates/binary-jolt-keccak-gkr/src/transcript.rs:278`, `sumcheck` -/
theorem TailQuadratic.sound [Fintype F] [DecidableEq F] [CharP F 2]
    (hf : TailQuadratic f) {v : F} (hv : v ≠ ∑ b : Fin (2 ^ n), f (bitPoint F n b.val))
    (p : Fin n → (Fin n → F) → Fin 2 → F) :
    uniformProb Finset.univ (fun r : Fin n → F =>
      foldRounds (fun k x => quadRound (p k (prefixOf r k.val)) (r k) x) v = f r) ≤
        ((2 * n : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
  change uniformProb Finset.univ (fun r => tailFold p v r = f r) ≤ _
  induction n generalizing v with
  | zero =>
    have h (r : Fin 0 → F) : tailFold p v r ≠ f r := by
      simpa [tailFold, foldRounds, Subsingleton.elim (bitPoint F 0 0) r] using hv
    simp [uniformProb, h]
  | succ n ih =>
    obtain ⟨a, b, c, h⟩ := hf.firstRound
    have hv' : v ≠ a + (a + b + c) := by
      rw [tailRoundSum_split] at hv
      simpa [h] using hv
    rw [uniformProb_cons, show 2 * (n + 1) = 2 + 2 * n by omega, Nat.cast_add, ENNReal.add_div]
    refine uniformProb_prod _ (by simpa using tailRound_collision (p 0 0) a b c v hv') ?_
    intro x hx
    simp only [tailFold_cons]
    apply ih (hf.bindFirst x)
    exact fun he => hx (he.trans (h x))

end QuadraticRounds

end BinaryJoltQed.Piop.Keccak
