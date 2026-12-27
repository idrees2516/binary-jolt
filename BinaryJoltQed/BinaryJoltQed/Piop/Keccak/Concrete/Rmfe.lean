import BinaryJoltQed.Piop.Keccak.Concrete.Params

/-!
# A kernel check that the verifier's packing is correct

The Keccak GKR assumes `Rmfe.Correct` for its packing: embeddings have at most `embedBits`
coefficients, and projecting a product of two embeddings gives the AND of the embedded bits.
This module proves it for Rust's packing `packing` by a computation that the Lean kernel runs.

The second property ranges over $2^{32}$ pairs of inputs, too many to try one by one. Both sides
are bilinear in the two inputs, so the $16 \cdot 16$ pairs of unit vectors decide it. The checker
`Rmfe.check` computes, for unit vectors `i` and `j` and output bit `k`, the projected bit with
Boolean operations on the masks. `Rmfe.correct_of_check` proves that a passing check gives
`Rmfe.Correct`, for any packing.

## Main definitions

* `Rmfe.parityBelow`: the parity of the true values among the first `n` values of a predicate.
* `Rmfe.productCoefficient`: one coefficient of the product of two binary polynomials.
* `Rmfe.unitProjection`: one bit of the projected product of two unit embeddings.
* `Rmfe.check`: the Boolean check of the degree bound and of all unit products.

## Main results

* `Rmfe.correct_of_check`: a packing that passes the check is correct.
* `packing_check`: the verifier's packing passes the check, by kernel evaluation.
* `packing_correct`: the verifier's packing is correct.
-/

namespace BinaryJoltQed.Piop.Keccak

namespace Rmfe

/-- A Boolean as a bit of `ZMod 2`: `true` is 1 and `false` is 0. -/
def bitOf (p : Bool) : ZMod 2 := if p then 1 else 0

/-- The parity of the true values among `f 0, ..., f (n - 1)`. The kernel evaluates it by
recursion on `n`. -/
def parityBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n + 1 => xor (parityBelow f n) (f n)

/-- Coefficient `c` of the product of the binary polynomials whose coefficient masks are `x` and
`y`: the parity of the pairs `t + (c - t) = c` with both bits set. It matches `polyMul` of
`Defs/Params.lean` (`crates/binary-jolt-keccak-gkr/src/rmfe.rs:81`, `pmul`). -/
def productCoefficient (x y c : ℕ) : Bool :=
  parityBelow (fun t => x.testBit t && y.testBit (c - t)) (c + 1)

/-- Bit `k` of the projection of the product of the embeddings of unit vectors `i` and `j`.
It is the parity of the product coefficients that the mask `project k` selects
(`crates/binary-jolt-keccak-gkr/src/rmfe.rs:255`, `Rmfe::project`). -/
def unitProjection (rmfe : Rmfe) (k i j : Fin 16) : Bool :=
  parityBelow (fun c => (rmfe.project k).testBit c &&
    productCoefficient (rmfe.embed i) (rmfe.embed j) c) rmfe.productBits

/-- The Boolean check of a packing. Each embedding mask lies below `2 ^ embedBits`. For unit
vectors `i` and `j`, bit `k` of the projected product is set exactly when `i = j = k`. Rust's
test `product_of_embeddings_projects_to_and` checks the same unit products
(`crates/binary-jolt-keccak-gkr/src/rmfe.rs:269`). -/
def check (rmfe : Rmfe) : Bool :=
  (List.finRange 16).all (fun i => decide (rmfe.embed i < 2 ^ rmfe.embedBits)) &&
    (List.finRange 16).all fun k => (List.finRange 16).all fun i => (List.finRange 16).all
      fun j => decide (rmfe.unitProjection k i j = (decide (i = k) && decide (j = k)))

/-- `bitOf` turns AND into multiplication. -/
theorem bitOf_and (p q : Bool) : bitOf (p && q) = bitOf p * bitOf q := by
  cases p <;> cases q <;> decide

/-- `bitOf` turns exclusive or into addition. -/
theorem bitOf_xor (p q : Bool) : bitOf (xor p q) = bitOf p + bitOf q := by
  cases p <;> cases q <;> decide

/-- A sum of bits in `ZMod 2` is the parity of the true values. This links the sums of
`Defs/Params.lean` to the Boolean recursion that the kernel evaluates. -/
theorem sum_bitOf (f : ℕ → Bool) (n : ℕ) :
    ∑ c : Fin n, bitOf (f c) = bitOf (parityBelow f n) := by
  induction n with
  | zero => simp [parityBelow, bitOf]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, parityBelow, bitOf_xor]

variable (rmfe : Rmfe)

/-- Coefficient `t` of an embedding is the sum of the inputs whose unit embeddings have that
coefficient. -/
theorem embedding_eq (a : Fin 16 → ZMod 2) (t : ℕ) :
    rmfe.embedding a t = ∑ i, a i * bitOf ((rmfe.embed i).testBit t) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : (rmfe.embed i).testBit t <;> simp [bitOf, h]

/-- The product of two embeddings is bilinear in the inputs. Coefficient `c` sums
`a i * b j` over the unit pairs whose product has that coefficient. -/
theorem polyMul_embedding (a b : Fin 16 → ZMod 2) (c : ℕ) :
    polyMul (rmfe.embedding a) (rmfe.embedding b) c =
      ∑ i, ∑ j, a i * b j * bitOf (productCoefficient (rmfe.embed i) (rmfe.embed j) c) := by
  simp only [polyMul, embedding_eq, productCoefficient, ← sum_bitOf, bitOf_and, Finset.mul_sum,
    Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
  ring

/-- The projected product of two embeddings is bilinear in the inputs. Bit `k` sums
`a i * b j` over the unit pairs whose projected product has bit `k` set. -/
theorem projectBit_polyMul_embedding (a b : Fin 16 → ZMod 2) (k : Fin 16) :
    rmfe.projectBit k (polyMul (rmfe.embedding a) (rmfe.embedding b)) =
      ∑ i, ∑ j, a i * b j * bitOf (rmfe.unitProjection k i j) := by
  have select (c : ℕ) (x : ZMod 2) :
      (if (rmfe.project k).testBit c then x else 0) = bitOf ((rmfe.project k).testBit c) * x := by
    by_cases h : (rmfe.project k).testBit c <;> simp [bitOf, h]
  simp only [projectBit, select, polyMul_embedding, unitProjection, ← sum_bitOf, bitOf_and,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => ?_
  ring

/-- Unit products with bit `k` set only at `i = j = k` select `a k * b k`. -/
private theorem sum_unit (a b : Fin 16 → ZMod 2) (k : Fin 16) :
    ∑ i, ∑ j, a i * b j * bitOf (decide (i = k) && decide (j = k)) = a k * b k := by
  rw [Finset.sum_eq_single k (fun i _ hi => by simp [bitOf, hi]) (by simp)]
  rw [Finset.sum_eq_single k (fun j _ hj => by simp [bitOf, hj]) (by simp)]
  simp [bitOf]

/-- A packing that passes `check` is correct. Both sides of the AND property are bilinear in the
two inputs, so the unit vectors decide it. The degree bound follows from the mask bound. -/
theorem correct_of_check (h : rmfe.check = true) : rmfe.Correct := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_const,
    decide_eq_true_eq] at h
  obtain ⟨hdeg, hunit⟩ := h
  refine ⟨fun i b hb => ?_, fun a b k => ?_⟩
  · by_contra hlt
    have hpow : 2 ^ rmfe.embedBits ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    exact absurd (hdeg i) (by have := Nat.ge_two_pow_of_testBit hb; omega)
  · rw [projectBit_polyMul_embedding]
    simp only [hunit]
    exact sum_unit a b k

end Rmfe

namespace Concrete

/-- The verifier's packing passes the Boolean check. The Lean kernel evaluates the check: it
runs `16 ^ 3` projected unit products of 47 coefficients each. -/
theorem packing_check : packing.check = true := by
  decide +kernel

/-- The verifier's packing is correct: each embedding has at most 24 coefficients, and the
projection of a product of embeddings is the AND of the embedded bits. Every theorem of
`Piop/Keccak/` that assumes `params.rmfe.Correct` applies to it
(`crates/binary-jolt-keccak-gkr/src/verify.rs:35`, `RMFE_EMBED`). -/
theorem packing_correct : packing.Correct :=
  packing.correct_of_check packing_check

end Concrete

end BinaryJoltQed.Piop.Keccak
