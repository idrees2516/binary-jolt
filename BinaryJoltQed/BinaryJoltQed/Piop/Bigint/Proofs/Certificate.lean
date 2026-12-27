import BinaryJoltQed.Piop.Bigint.Defs.Terminal
import BinaryJoltQed.Piop.Integer.Bridge.Proofs.PointerSoundness

/-!
# Soundness and completeness of an Xbigint class's pointer certificate

A class's certificate is the shared affine pointer certificate of `Integer.Bridge.PointerLayout`
at the class's pointer, with the class's live count as the live prefix
(`pointerCertified_iff`). So the shared results give both properties directly.

A pointer passes at a cycle point when every record's residual vanishes there, for every mirror
draw (`PointerCertified`). A one-hot pointer passes at every cycle point (`certificateComplete`).
A pointer that is not one-hot passes on at most a $2 \log T / q$ fraction of the cycle points,
for $q = 2^{128}$ (`certificateSound`). The residual has degree at most two in each of the
$\log T$ cycle coordinates, so Schwartz–Zippel gives this error.

## Main statements

* `RecordReduction.pointerCertified_iff`: the class certificate is the shared certificate.
* `RecordReduction.certificateComplete`: a one-hot pointer always passes.
* `RecordReduction.certificateSound`: a pointer that is not one-hot rarely passes.
-/

namespace BinaryJoltQed.Piop.Bigint.RecordReduction

open Interactive Verifier.Transcript

variable {O : OracleBundle} (R : RecordReduction O)

/-- **The class certificate is the shared pointer certificate** at the class's pointer and live
count. Both name the same residual, so this holds by definition.
`bigint_record/terminal.rs::PointerCertificate::bigint` -/
theorem pointerCertified_iff (data : O.Data) (cycle : Fin R.logT → F128) :
    R.PointerCertified data cycle ↔ R.pointer.Certified R.live data cycle :=
  Iff.rfl

/-- **Completeness of the certificate**: a one-hot pointer, zero on dead records, passes the
certificate at every cycle point. -/
theorem certificateComplete : R.CertificateComplete :=
  fun data cycle hOne => R.pointer.certified_of_oneHot R.live data hOne cycle

/-- **Soundness of the certificate**: if the pointer is not one-hot, at most
$2 \log T \cdot q^{\log T - 1}$ of the $q^{\log T}$ cycle points pass, for $q = 2^{128}$.

How to read it: the count of passing points is at most `certificateError` times $q^{\log T}$.
The shared count `PointerLayout.card_certified_le` gives it after $q$ is cancelled. -/
theorem certificateSound : R.CertificateSound := by
  intro data hNot
  classical
  have hCard := R.pointer.card_certified_le R.live data hNot
  rw [field_card_eq_two_pow_128] at hCard
  have hSet : ({cycle | R.PointerCertified data cycle} : Set (Fin R.logT → F128)).ncard =
      (Finset.univ.filter fun point => R.pointer.Certified R.live data point).card := by
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext point
    simp only [Set.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    exact R.pointerCertified_iff data point
  have hq : (0 : ℚ) < 2 ^ 128 := by positivity
  have hCast : ((Finset.univ.filter fun point => R.pointer.Certified R.live data point).card : ℚ) *
      2 ^ 128 ≤ 2 * R.logT * (2 ^ 128 : ℚ) ^ R.logT := by
    exact_mod_cast hCard
  rw [hSet, certificateError, div_mul_eq_mul_div, le_div_iff₀ hq]
  exact hCast

end BinaryJoltQed.Piop.Bigint.RecordReduction
