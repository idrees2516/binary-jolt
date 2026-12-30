import BinaryJoltQed.Piop.Integer.Bridge.Defs.Records
import BinaryJoltQed.Piop.Integer.Bridge.Proofs.RecordPolynomials

/-!
# The record member at a record vertex

The record member of the pointer certificate multiplies, at each record, the live-record mask by
the product of the record's digit reads. At a Boolean vertex the live mask is the indicator of a
live record. The certificate reads each digit of a record pointer directly, reads each mirrored
digit through its reflection, and reads the padding indicator last; only the reflected reads and
the padding read carry the mirror coefficients. So the direct digit reads, and the digit product
built from them, are the same at every choice of mirror coefficients. At a record vertex the
record summand is therefore the weighted digit product plus the weighted pointer residual.

## Main statements

* `liveMask_vertex`: at a Boolean vertex the live mask is the live-record indicator.
* `PointerCertificateView.readTable_digit`: a direct digit read at mirror coefficients `μ` equals
  the read at `μ = 0`.
* `eval_recordSummand_vertex`: the record summand at a record vertex.
-/
noncomputable section

namespace BinaryJoltQed.Piop.Integer.Bridge

open MvPolynomial
open Verifier.Transcript (F128)
open Interactive (OracleBundle)

/-- **At a Boolean vertex the live mask is the live-record indicator.** The premise
`live ≤ 2 ^ n` keeps every live record inside the cube. -/
lemma liveMask_vertex {n : ℕ} (i : Fin (2 ^ n)) {live : ℕ} (h : live ≤ 2 ^ n) :
    eval (bitVertex i) (liveMask n live) = if i.val < live then 1 else 0 := by
  rw [eval_liveMask, liveMass_eq_sum _ h]
  have hvertex := eval_tableExtension_vertex (fun j : Fin (2 ^ n) =>
    if j.val < live then 1 else 0) i
  simpa only [eval_tableExtension, multilinearAt, mul_ite, mul_one, mul_zero] using hvertex

variable {O : OracleBundle} {view : BridgeView O} (certificate : PointerCertificateView view)

/-- **A direct digit read does not depend on the mirror coefficients**: the read of digit `u`
of the record at `record` is the same at mirror coefficients `mirror` as at zero, because only
the reflected reads and the padding read carry mirror coefficients. Rust builds a digit read
from the chunk's own equality coefficients
(`crates/binary-jolt-verifier/src/stages/link/pointer.rs:54-70`, `AuxRead::digit`). -/
theorem PointerCertificateView.readTable_digit (data : O.Data) (cycles : Fin view.logT → F128)
    (mirror : Fin certificate.mirrorCount → F128) (u : Fin certificate.digitCount)
    (record : Fin (2 ^ view.logRecords)) :
    certificate.readTable data cycles mirror (certificate.digit u) record =
      certificate.readTable data cycles 0 (certificate.digit u) record := by
  have hne : certificate.digit u ≠ Fin.last certificate.mirrorCount := by
    intro heq
    have h := congrArg Fin.val heq
    simp only [PointerCertificateView.digit_eq, Fin.val_castAdd, Fin.val_last,
      PointerCertificateView.mirrorCount] at h
    omega
  simp only [PointerCertificateView.readTable_eq, PointerCertificateView.readConstant_eq,
    PointerCertificateView.readWeight_eq, PointerCertificateView.valueWeight_eq, ite_eq_right hne]

variable (weights : Fin view.sourceCount → Fin (2 ^ view.logRecords) → Fin (2 ^ wordBits) → F128)
  (bits : Fin wordBits → F128) (cycles : Fin view.logT → F128)
  (draws : Fin (pointerDrawCount view certificate) → F128) (data : O.Data)

/-- **The record summand at a record vertex** `i` is
`(Ω_c(i, r_bit) + β · [i < live]) · ∏_u D_u(i) + eq(τ, i) · res_μ(i)`: the weighted digit
product plus the weighted pointer residual, with every digit read at mirror coefficients zero.
No certified pointer is assumed. Rust forms the summand in
`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs:345-366`. -/
theorem eval_recordSummand_vertex (i : Fin (2 ^ view.logRecords)) :
    eval (bitVertex i) (recordSummand view certificate weights bits cycles draws data) =
      (recordWeightTable weights bits (gatherCoefficients draws) i +
        coverageCoefficient draws * (if i.val < view.live then 1 else 0)) *
          digitProduct certificate data cycles i +
      cubeWeight (certificatePoint draws) i *
        pointerResidual certificate data cycles (mirrorCoefficients draws) i := by
  simp only [recordSummand, pointerResidual, PointerCertificateView.residual_eq, map_add, map_mul,
    map_prod, map_one, map_sum, aeval_X, aeval_C, algebraMap_eq, eval_C, eval_X, Option.elim,
    eval_tableExtension_vertex, liveMask_vertex _ view.live_le, digitProduct,
    certificate.readTable_digit data cycles (mirrorCoefficients draws)]

end BinaryJoltQed.Piop.Integer.Bridge
