import BinaryJoltQed.Piop.Binary.Defs.CommittedPointer

/-!
# The span scales and the suffix correction, as the verifier computes them

The record point $\rho$ has $n = \lceil \log_2 B \rceil$ coordinates for the capacity $B$. The
capacity splits into aligned spans, one per set bit of $B$, widest first. The verifier computes
one scale per span: the mass of $\mathrm{eq}(\rho, \cdot)$ on the ranks of that span. It does so
without summing over ranks. It walks the high coordinates once, from the most significant down.

A span of $2^\ell$ ranks starts where the earlier spans end. Its ranks agree with the start on
all bits from $\ell$ up, and bit $\ell$ of the start is zero. The verifier keeps a running
prefix: the product of the factors of the bits above the current span. The scale of the span is
the prefix times the factors of the zero bits down to bit $\ell$. The next span has a one at
bit $\ell$, so the prefix then takes the factor $\rho_\ell$ there.

In characteristic two, $1 - \rho_i = 1 + \rho_i$, and Rust writes the factor of a zero bit as
$1 + \rho_i$. This file does the same.

The verifier adds the suffix correction $S \cdot W$ to a read of the auxiliary group only when
the capacity has more than one span. Here $S = 1 + \sum_k \sigma_k$ over the span scales.

## Main definitions

* `pointCoordinate`: a coordinate of the record point, zero past its end.
* `spanScalesFrom`, `spanScales`: the span scales, in Rust's order.
* `verifierSuffixMass`: one plus the sum of the span scales.
* `CommittedPointer.suffixCorrection`: the correction the verifier adds to a read of the
  auxiliary group.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive Verifier.Transcript

/-- **Coordinate `i` of a point**, and zero past its last coordinate.

How to read it: Rust slices the point by position. This function names position `i` directly.
The zero branch is never read for a point of the right length. -/
def pointCoordinate {n : ℕ} (point : Fin n → F128) (i : ℕ) : F128 :=
  if h : i < n then point ⟨i, h⟩ else 0

/-- **The span scales of the spans `logs`**, given the running prefix.

The span of $2^\ell$ ranks, with the first `top` coordinates still unconsumed, has scale
$\pi \cdot \prod_{\ell < i < \mathrm{top}} (1 + x_i) \cdot (1 + x_\ell)$, where $\pi$ is the
prefix. The next span starts with prefix $\pi \cdot \prod_{\ell < i < \mathrm{top}} (1 + x_i)
\cdot x_\ell$, and only the first $\ell$ coordinates stay unconsumed.

How to read it: `x` gives the coordinates by position. `logs` lists the span exponents, widest
first. `top` is the length of the unconsumed low part of the point. `pre` is the prefix.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/pieces.rs::RecordPieces::new` -/
def spanScalesFrom (x : ℕ → F128) : List ℕ → ℕ → F128 → List F128
  | [], _, _ => []
  | log :: rest, top, pre =>
    let reached := pre * ∏ i ∈ Finset.Ico (log + 1) top, (1 + x i)
    let next := reached * x log
    (reached + next) :: spanScalesFrom x rest log next

/-- **The span scales of a capacity** at the record point, one per span, widest first.

A capacity with one span is a power of two. Its one span covers the whole cube, so its scale is
one. Otherwise the verifier walks the spans from prefix one over all $n$ coordinates.

How to read it: `Full.capacitySpans` lists the span exponents, widest first. Rust counts the
spans as the set bits of the capacity. It rejects a point whose length is not
$\lceil \log_2 B \rceil$, so the theorems take the point at that length.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/pieces.rs::RecordPieces::new` -/
def spanScales (capacity : ℕ) {n : ℕ} (point : Fin n → F128) : List F128 :=
  if (Full.capacitySpans capacity).length = 1 then [1]
  else spanScalesFrom (pointCoordinate point) (Full.capacitySpans capacity) n 1

/-- **The suffix mass as the verifier computes it**: $1 + \sum_k \sigma_k$ over the span
scales. It equals `CommittedPointer.suffixMass`, the mass past the capacity
(`CommittedPointer.suffixMass_eq_verifierSuffixMass`).
`pieces.rs::RecordPieces::suffix_mass` -/
def verifierSuffixMass (capacity : ℕ) {n : ℕ} (point : Fin n → F128) : F128 :=
  1 + (spanScales capacity point).sum

namespace CommittedPointer

variable {O : OracleBundle} {logT : ℕ} (pointer : CommittedPointer O logT)

/-- **The suffix correction that the verifier adds** to a read of the stored pointer: the
suffix mass times the dead weight, when the capacity has more than one span, and zero otherwise.

How to read it: the read has column weights `weight` and is taken at `point`. The read is of
the auxiliary group, and the pointer is stored, so Rust's other two guards hold. Rust counts the
spans as the span scales. The correction agrees with `suffixMass * deadWeight` at every positive
capacity (`CommittedPointer.suffixCorrection_eq`).
`crates/binary-jolt-verifier/src/stages/link/binary.rs::BinaryRecordShape::read_claims` -/
def suffixCorrection {n : ℕ} (weight : ℕ → F128) (point : Fin n → F128) : F128 :=
  if 1 < (spanScales pointer.family.capacity point).length then
    verifierSuffixMass pointer.family.capacity point * pointer.deadWeight weight
  else 0

end CommittedPointer

end BinaryJoltQed.Piop.Binary
