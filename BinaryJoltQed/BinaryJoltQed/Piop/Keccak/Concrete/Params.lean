import BinaryJoltQed.Piop.Keccak.Defs.Params
import BinaryJoltQed.Piop.Field
import Mathlib.Algebra.Polynomial.Roots

/-!
# The Keccak GKR parameters that Rust fixes

The Keccak GKR of `Piop/Keccak/` is proved for any field of characteristic two and any packing.
Rust makes three fixed choices, and this module writes them as Lean values.

* The field is the GHASH field $\mathbb{F}_{2^{128}} = \mathbb{F}_2[X]/(X^{128} + X^7 + X^2 + X + 1)$,
  the field of the rest of the verifier.
* The packing of sixteen instances is the verifier's table of bit masks.
* Bit $z$ of a lane word weighs $X^z$, and the product point lies outside the subfield of order
  $2^{64}$.

## Main definitions

* `packing`: the embedding of sixteen bits and its projection, as the verifier's bit masks.
* `polynomialX`: the element $X$ of the GHASH field.
* `productPoints`: the elements outside the subfield of order $2^{64}$.
* `ghashParams`: the three choices together, as parameters of the reduction.

## Main results

* `subfield_card_le`: at most $2^{64}$ elements satisfy $s^{2^{64}} = s$.
* `productPoints_card`: at least $2^{128} - 2^{64}$ product points remain.
-/

namespace BinaryJoltQed.Piop.Keccak.Concrete

open BF128Ghash Polynomial

/-- The packing of sixteen instances that the verifier uses. An embedding has 24 coefficients.
Entry `i` of `embed` is the embedding of unit vector `i`, as a bit mask of coefficients. Entry `k`
of `project` is the mask of product coefficients whose parity is output bit `k`. The masks are
the verifier's constants, an independent copy of the prover's table in `rmfe.rs:74`.
(`crates/binary-jolt-keccak-gkr/src/verify.rs:35`, `RMFE_EMBED`;
`crates/binary-jolt-keccak-gkr/src/verify.rs:39`, `RMFE_PROJECT`;
`crates/binary-jolt-keccak-gkr/src/rmfe.rs:19`, `EMBED_BITS`.) -/
def packing : Rmfe where
  embedBits := 24
  embed := ![0x40c50b, 0x7f79f2, 0x4b4e0a, 0x72740c, 0x5357da, 0x1d1c9e, 0x04be6e, 0x785246,
    0x097cdc, 0x109e7e, 0x1f1454, 0x213cfc, 0x4cfcc8, 0x775770, 0x187386, 0x818a16]
  project := ![0x1, 0x7fffffffffff, 0x274e9d3a74e9, 0x1d3a74e9d3a7, 0x65cb972e5cb9,
    0x5cb972e5cb97, 0x6690aec7cd21, 0x5d8f9a42bb1f, 0x73485763e690, 0x3750967c6ea1,
    0x12cf8dd4259f, 0x1ba84b3e3750, 0x0ad0c9f715a1, 0x064fb8ad0c9f, 0x456864fb8ad0,
    0x400000000000]

/-- The element $X$ of the GHASH field. Its polynomial-basis word is 2.
Rust weighs bit `z` of a lane word by `F128::from_raw(1 << z)`, which is $X^z$
(`crates/binary-jolt-keccak-gkr/src/protocol.rs:80`, `first_claim`;
`crates/binary-jolt-keccak-gkr/src/claims.rs:52`, `WORD_TAIL`). -/
def polynomialX : ConcreteBF128Ghash := ofBitVec 2

/-- The product points: the elements $s$ with $s^{2^{64}} \neq s$. These are the elements outside
the subfield of order $2^{64}$, which contains every proper subfield. Rust draws at most four
points and keeps the first one outside that subfield. It rejects if all four lie inside. If the
draws are independent and uniform, an accepted point is uniform on this set. The set alone does
not bound the chance that all four draws fail
(`crates/binary-jolt-keccak-gkr/src/transcript.rs:126`, `PRODUCT_REDRAWS`;
`crates/binary-jolt-keccak-gkr/src/transcript.rs:130`, `product_point`). -/
noncomputable def productPoints : Finset ConcreteBF128Ghash :=
  Finset.univ.filter fun s => s ^ 2 ^ 64 ≠ s

/-- The parameters of the Keccak GKR that Rust fixes: the verifier's packing, the word basis $X$,
and the product points outside the subfield of order $2^{64}$. The field is the GHASH field
(`crates/binary-jolt-keccak-gkr/src/verify.rs:35`, `RMFE_EMBED`;
`crates/binary-jolt-keccak-gkr/src/claims.rs:51`, `WORD_TAIL`;
`crates/binary-jolt-keccak-gkr/src/transcript.rs:130`, `product_point`). -/
noncomputable def ghashParams : Params ConcreteBF128Ghash where
  rmfe := packing
  wordBasis := polynomialX
  productPoints := productPoints

/-- At most $2^{64}$ elements of the GHASH field satisfy $s^{2^{64}} = s$. They are roots of
$X^{2^{64}} - X$, a nonzero polynomial of degree $2^{64}$. -/
theorem subfield_card_le :
    (Finset.univ.filter fun s : ConcreteBF128Ghash => s ^ 2 ^ 64 = s).card ≤ 2 ^ 64 := by
  have hp : 1 < 2 ^ 64 := by norm_num
  calc _ ≤ (X ^ 2 ^ 64 - X : ConcreteBF128Ghash[X]).roots.toFinset.card := by
        refine Finset.card_le_card fun s hs => ?_
        rw [Finset.mem_filter] at hs
        rw [Multiset.mem_toFinset, mem_roots (X_pow_sub_X_ne_zero hp)]
        show eval s (X ^ 2 ^ 64 - X) = 0
        rw [eval_sub, eval_pow, eval_X, hs.2, sub_self]
    _ ≤ Multiset.card (X ^ 2 ^ 64 - X : ConcreteBF128Ghash[X]).roots :=
        Multiset.toFinset_card_le _
    _ ≤ (X ^ 2 ^ 64 - X : ConcreteBF128Ghash[X]).natDegree := card_roots' _
    _ = 2 ^ 64 := natDegree_X_pow_sub_X hp

/-- At least $2^{128} - 2^{64}$ elements are product points. The layer error divides by this
count. The bound reads `2 ^ 128 - 2 ^ 64 ≤ productPoints.card`. -/
theorem productPoints_card : 2 ^ 128 - 2 ^ 64 ≤ productPoints.card := by
  have hcard : Fintype.card ConcreteBF128Ghash = 2 ^ 128 := field_card_eq_two_pow_128
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset ConcreteBF128Ghash)) (fun s : ConcreteBF128Ghash => s ^ 2 ^ 64 = s)
  rw [Finset.card_univ, hcard] at hsplit
  have hle := subfield_card_le
  have heq : productPoints.card =
      (Finset.univ.filter fun s : ConcreteBF128Ghash => ¬ s ^ 2 ^ 64 = s).card := by
    simp only [productPoints, ne_eq]
  omega

end BinaryJoltQed.Piop.Keccak.Concrete
