import BinaryJoltQed.Piop.Binary.Defs.SpanScales

/-!
# The tensor claims of the stored pointer's reads

At the record member's final point $\rho$, the prover reports one value per read of the record
pointer (`RecordReduction.ReadsHold`). Each read of the auxiliary group is linear: a weight
$w_c$ on each auxiliary column $c$ and a public constant $k$. The record check claims the read
over the logical cube of $2^n$ ranks, $k + \sum_{i < 2^n} \mathrm{eq}(\rho, i) R_w(i)$.

The cycle reduction can only check reads of committed cells, and those stop at the capacity
$B$. So the verifier turns the reported value $v$ into the tensor claim
$$\sum_{i < B} \mathrm{eq}(\rho, i) \, C_w(i) = v + k + S \cdot W,$$
where $C_w$ reads the committed cells and $S \cdot W$ is the suffix correction. It skips the
correction when the capacity has one span. The constant is removed by adding it, since the
field has characteristic two.

## Main definitions

* `PointerRead`: a linear read of the auxiliary group, with its weights and constant.
* `CommittedPointer.readValue`: the read over the logical cube, the value an honest prover
  reports.
* `CommittedPointer.readClaimValue`: the value of the tensor claim that the verifier forms.
* `CommittedPointer.ReadClaimHolds`: the tensor claim that the cycle reduction checks.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive Verifier.Transcript

/-- **A linear read of the auxiliary group**: weight `weight c` on auxiliary column `c`, plus
the public constant `constant`.

How to read it: Rust's `BinaryRead` also names its group. Every read here is of the auxiliary
group, which holds the stored pointer. The record reduction's direct, mirrored and padding reads
of the pointer all have this form.
`crates/binary-jolt-verifier/src/stages/link/binary.rs::BinaryRead` -/
structure PointerRead where
  /-- The weight of each auxiliary column. -/
  weight : ℕ → F128
  /-- The public constant. -/
  constant : F128

namespace CommittedPointer

variable {O : OracleBundle} {logT : ℕ} (pointer : CommittedPointer O logT)

/-- **The read over the logical cube**: $k + \sum_{i < 2^n} \mathrm{eq}(\rho, i) R_w(i)$, the
constant plus the logical read.

How to read it: this is the multilinear extension of the read's record table at `point`. It
is the value an honest prover reports for the read at the member's final point.
`crates/binary-jolt-verifier/src/stages/link/binary.rs::BinaryRead::evaluate` -/
def readValue {n : ℕ} (data : O.Data) (read : PointerRead) (point : Fin n → F128) : F128 :=
  ∑ record ∈ Finset.range (Full.domainHeight pointer.family.capacity),
    Integer.cubeWeight point record * (read.constant + pointer.recordRead data read.weight record)

/-- **The value of the tensor claim that the verifier forms** from the reported value `output`:
$v + k + S \cdot W$, with the correction skipped for a capacity of one span.

How to read it: `point` is the record endpoint. Rust forms one claim per read, in the order of
the reads.
`crates/binary-jolt-verifier/src/stages/link/binary.rs::BinaryRecordShape::read_claims` -/
def readClaimValue {n : ℕ} (read : PointerRead) (output : F128) (point : Fin n → F128) : F128 :=
  output + read.constant + pointer.suffixCorrection read.weight point

/-- **The tensor claim that the cycle reduction checks**: the read of the committed cells
below the capacity equals the claim value the verifier formed.
`crates/binary-jolt-verifier/src/stages/link/binary.rs::BinaryRecordShape::read_claims` -/
def ReadClaimHolds {n : ℕ} (data : O.Data) (read : PointerRead) (output : F128)
    (point : Fin n → F128) : Prop :=
  pointer.committedRead data read.weight point = pointer.readClaimValue read output point

end CommittedPointer

end BinaryJoltQed.Piop.Binary
