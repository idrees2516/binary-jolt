import BinaryJoltQed.Piop.Binary.Defs.ReadClaims
import BinaryJoltQed.Piop.Binary.Proofs.SpanScales

/-!
# The tensor claim of a pointer read holds exactly when the reported value is the logical read

The verifier hands the cycle reduction a claim about committed cells only. This file proves that
the claim holds exactly when the prover reported the read over the whole logical cube. So the
verifier's public correction loses nothing and adds nothing.

## Main statements

* `CommittedPointer.readValue_eq`: the read over the logical cube is the constant plus
  `logicalRead`.
* `CommittedPointer.readClaimValue_eq`: the claim value with the correction always applied.
* `CommittedPointer.readClaimHolds_iff`: the tensor claim holds exactly when the reported value
  is the read over the logical cube.
-/

namespace BinaryJoltQed.Piop.Binary.CommittedPointer

open Interactive Verifier.Transcript
open Integer (cubeWeight)

variable {O : OracleBundle} {logT : ℕ} (pointer : CommittedPointer O logT)

/-- In characteristic two, moving a summand across an equation keeps its sign. -/
private theorem eq_add_iff_add_eq {a b c : F128} : a = b + c ↔ a + c = b := by
  rw [← CharTwo.sub_eq_add, eq_sub_iff_add_eq]

/-- **The read over the logical cube is the constant plus the logical read**:
$k + \sum_{i < 2^n} \mathrm{eq}(\rho, i) R_w(i)$.

How to read it: `point` has $n = \lceil \log_2 B \rceil$ coordinates, so the equality weights
of the cube sum to one and the constant comes out whole. -/
theorem readValue_eq (data : O.Data) (read : PointerRead)
    (point : Fin (Full.clog2 pointer.family.capacity) → F128) :
    pointer.readValue data read point =
      read.constant + pointer.logicalRead data read.weight point := by
  unfold readValue logicalRead
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [show Full.domainHeight pointer.family.capacity = 2 ^ Full.clog2 pointer.family.capacity
    from rfl, Integer.sum_cubeWeight_eq_one, one_mul]

/-- **The claim value with the correction always applied**: $v + k + S \cdot W$.

How to read it: Rust skips the correction for a capacity of one span. There the suffix mass is
zero, so skipping changes nothing (`suffixCorrection_eq`). The capacity is positive, as Rust
requires. -/
theorem readClaimValue_eq (hcapacity : 0 < pointer.family.capacity) (read : PointerRead)
    (output : F128) (point : Fin (Full.clog2 pointer.family.capacity) → F128) :
    pointer.readClaimValue read output point =
      output + read.constant + pointer.suffixMass point * pointer.deadWeight read.weight := by
  rw [readClaimValue, pointer.suffixCorrection_eq hcapacity]

/-- **The tensor claim holds exactly when the reported value is the logical read**:
$\sum_{i < B} \mathrm{eq}(\rho, i) C_w(i) = v + k + S \cdot W$ if and only if
$v = k + \sum_{i < 2^n} \mathrm{eq}(\rho, i) R_w(i)$.

How to read it: the left side is the claim that the cycle reduction checks against the
commitment. The right side says that the prover reported the read over the logical cube, with
the public suffix past the capacity. The proof combines `logicalRead_eq_committedRead_add` with
`readClaimValue_eq`.
`crates/binary-jolt-verifier/src/stages/link/binary.rs::BinaryRecordShape::read_claims` -/
theorem readClaimHolds_iff (hcapacity : 0 < pointer.family.capacity) (data : O.Data)
    (read : PointerRead) (output : F128)
    (point : Fin (Full.clog2 pointer.family.capacity) → F128) :
    pointer.ReadClaimHolds data read output point ↔
      output = pointer.readValue data read point := by
  rw [ReadClaimHolds, pointer.readClaimValue_eq hcapacity, readValue_eq,
    logicalRead_eq_committedRead_add, eq_add_iff_add_eq, add_comm read.constant,
    eq_add_iff_add_eq (a := output), eq_comm]

end BinaryJoltQed.Piop.Binary.CommittedPointer
