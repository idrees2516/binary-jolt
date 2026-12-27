import BinaryJoltQed.Piop.Binary.Defs.Certificate
import BinaryJoltQed.Piop.Binary.Proofs.MirrorDigit

/-!
# Soundness of the mirror certificate

This file proves the converse of `certified_of_encodes`, up to a small error over the cycle
point.

* The certificate holds for every vector of mirror draws. Draws that are zero except at one
  position isolate one term: the mirror check of one digit (`certified_mirror`), or the padding
  read of one digit on a dead record (`certified_padding`).
* One-hot digits that pass the certificate decode to trace cycles, with cycle zero on dead
  records (`decodes_of_recordOneHot`).
* If the digits do not decode, a nonzero polynomial in the
  cycle point, of degree at most two in each coordinate, vanishes wherever the certificate holds
  (`exists_certificateResidual`). It is one failing digit's mirror residual, fixed by the data.
* So the certificate holds at a uniform cycle point while the digits fail to decode on at most
  $2 \log T \cdot q^{\log T - 1}$ points (`card_certifiedUndecoded_le`). As a probability this
  is `certificateError` (`certifiedUndecoded_le_certificateError`).
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive Verifier.Transcript
open Integer (cubeWeight)

variable {O : OracleBundle} {logT : ℕ}

namespace DigitLayout

variable (layout : DigitLayout logT)

/-- **The draw vector that is one at `position` and zero elsewhere.** It isolates one term of
the certificate residual. -/
def unitDraws (position : ℕ) (_hPosition : position < layout.mirrorDrawCount) :
    Fin layout.mirrorDrawCount → F128 :=
  fun index => if index.val = position then 1 else 0

/-- Reading a unit draw vector gives one at its position and zero elsewhere. -/
theorem drawAt_unitDraws {position : ℕ} (hPosition : position < layout.mirrorDrawCount)
    (index : ℕ) :
    drawAt (layout.unitDraws position hPosition) index = if index = position then 1 else 0 := by
  unfold drawAt unitDraws
  split_ifs with h1 h2 h2 <;> first | rfl | omega

/-- **The mirror coefficients of a unit draw vector**: the vector that is one at draw $2u$
gives mirror coefficient one to digit $u$ and zero to every other digit. -/
theorem mirrorOf_unitDraws_mirror (digit : Fin layout.digitCount)
    (hPosition : 2 * digit.val < layout.mirrorDrawCount) (other : Fin layout.digitCount) :
    layout.mirrorOf (layout.unitDraws (2 * digit.val) hPosition) other =
      if other = digit then 1 else 0 := by
  rw [mirrorOf, drawAt_unitDraws]
  exact if_congr ⟨fun h => Fin.ext (by omega), fun h => by rw [h]⟩ rfl rfl

/-- The vector that is one at draw $2u$ gives every padding coefficient zero. -/
theorem paddingOf_unitDraws_mirror (digit : Fin layout.digitCount)
    (hPosition : 2 * digit.val < layout.mirrorDrawCount) (other : Fin layout.digitCount) :
    layout.paddingOf (layout.unitDraws (2 * digit.val) hPosition) other = 0 := by
  rw [paddingOf, drawAt_unitDraws, ite_eq_right (by omega)]

/-- The vector that is one at draw $2u + 1$ gives every mirror coefficient zero. -/
theorem mirrorOf_unitDraws_padding (digit : Fin layout.digitCount)
    (hPosition : 2 * digit.val + 1 < layout.mirrorDrawCount) (other : Fin layout.digitCount) :
    layout.mirrorOf (layout.unitDraws (2 * digit.val + 1) hPosition) other = 0 := by
  rw [mirrorOf, drawAt_unitDraws, ite_eq_right (by omega)]

/-- **The padding coefficients of a unit draw vector**: the vector that is one at draw
$2u + 1$ gives padding coefficient one to digit $u$ and zero to every other digit. -/
theorem paddingOf_unitDraws_padding (digit : Fin layout.digitCount)
    (hPosition : 2 * digit.val + 1 < layout.mirrorDrawCount) (other : Fin layout.digitCount) :
    layout.paddingOf (layout.unitDraws (2 * digit.val + 1) hPosition) other =
      if other = digit then 1 else 0 := by
  rw [paddingOf, drawAt_unitDraws]
  exact if_congr ⟨fun h => Fin.ext (by omega), fun h => by rw [h]⟩ rfl rfl

/-- **A sum over the mirrored digits picks out one digit**: weighing the term of each mirrored
digit by its indicator leaves the term of `digit`. -/
theorem sum_mirrored_indicator (digit : Fin layout.digitCount)
    (term : Fin layout.digitCount → F128) :
    ∑ position : Fin layout.mirrored.length,
        (if layout.mirrored.get position = digit then 1 else 0) *
          term (layout.mirrored.get position) = term digit := by
  have hMem : digit ∈ layout.mirrored := List.mem_finRange _
  obtain ⟨position, hPosition⟩ := List.get_of_mem hMem
  have hNodup : layout.mirrored.Nodup := List.nodup_finRange _
  rw [Finset.sum_eq_single position]
  · rw [hPosition, ite_eq_left rfl, one_mul]
  · intro other _ hOther
    rw [ite_eq_right fun h => hOther (hNodup.get_inj_iff.mp (h.trans hPosition.symm)), zero_mul]
  · simp

/-- **Any digit values give one cycle**: digits $d_u < 2^{w_u}$ are the digits of one cycle
below $2^{\log T}$. -/
theorem exists_cycle (value : Fin layout.digitCount → ℕ)
    (hValue : ∀ digit, value digit < 2 ^ layout.width digit) :
    ∃ cycle < 2 ^ logT, ∀ digit, layout.digitOf cycle digit = value digit := by
  let vertex : Fin logT → Fin 2 := fun k =>
    if (value (layout.coordinates.symm k).1).testBit (layout.coordinates.symm k).2 then 1 else 0
  refine ⟨(finFunctionFinEquiv vertex).val, (finFunctionFinEquiv vertex).isLt, fun digit => ?_⟩
  apply Nat.eq_of_testBit_eq
  intro j
  rw [digitOf, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hj : j < layout.width digit
  · have hk := layout.coordinate_val digit ⟨j, hj⟩
    rw [decide_eq_true hj, Bool.true_and, show j + layout.start digit =
      (layout.coordinates ⟨digit, ⟨j, hj⟩⟩).val by rw [hk, Nat.add_comm], testBit_finFunctionFinEquiv]
    have hBit : vertex (layout.coordinates ⟨digit, ⟨j, hj⟩⟩) =
        if (value digit).testBit j then 1 else 0 :=
      congrArg (fun q : (Σ d, Fin (layout.width d)) =>
        if (value q.1).testBit q.2 then (1 : Fin 2) else 0) (layout.coordinates.symm_apply_apply _)
    rw [hBit]
    cases (value digit).testBit j <;> simp
  · rw [decide_eq_false hj, Bool.false_and]
    exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (hValue digit)
      (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hj)))).symm

end DigitLayout

namespace DigitPointer

variable (pointer : DigitPointer O logT)

/-- **A one-hot digit whose zero indicator is one is zero.** -/
theorem value_eq_zero_of_zero_indicator {value : ℕ}
    (hZero : (if (0 : ℕ) = value then (1 : F128) else 0) = 1) : value = 0 := by
  by_contra hNe
  rw [ite_eq_right (Ne.symm hNe)] at hZero
  exact zero_ne_one hZero

/-- **The certificate checks each digit**: if it holds at $r$, then every digit $u$ of every
record satisfies $D_u(r)\,\bar D_u(r) = \prod_h r_{u,h}(1 + r_{u,h})$.

Why: the draws that are one at the digit's mirror coefficient and zero elsewhere leave only this
digit's mirror term in the residual. -/
theorem certified_mirror {data : O.Data} {point : Fin logT → F128} {logRecords live : ℕ}
    (hCertified : pointer.Certified data point logRecords live) {record : ℕ}
    (hRecord : record < 2 ^ logRecords) (digit : Fin pointer.layout.digitCount) :
    pointer.directRead data point digit record * pointer.mirroredRead data point digit record =
      Protocol.mirrorTarget (pointer.layout.chunkPoint point digit) := by
  have hFit : 2 * digit.val < pointer.layout.mirrorDrawCount := by
    have := digit.isLt; unfold DigitLayout.mirrorDrawCount; omega
  have h := hCertified (pointer.layout.unitDraws (2 * digit.val) hFit) ⟨record, hRecord⟩
  simp only [residual, paddingRead, pointer.layout.mirrorOf_unitDraws_mirror digit hFit,
    pointer.layout.paddingOf_unitDraws_mirror digit hFit, zero_mul, Finset.sum_const_zero,
    mul_zero, add_zero] at h
  rw [pointer.layout.sum_mirrored_indicator digit fun other =>
    Protocol.mirrorTarget (pointer.layout.chunkPoint point other) +
      pointer.directRead data point other record * pointer.mirroredRead data point other record,
    add_comm] at h
  exact (add_eq_zero_iff_eq_neg.mp h).trans (CharTwo.neg_eq _)

/-- **The certificate clears dead records**: if it holds, every digit of a record at or past
`live` stores one at value zero.

Why: the draws that are one at the digit's padding coefficient and zero elsewhere leave only
this digit's padding term $1 + s_{u,0}$, and a dead record weighs it by $1 + 0 = 1$. -/
theorem certified_padding {data : O.Data} {point : Fin logT → F128} {logRecords live : ℕ}
    (hCertified : pointer.Certified data point logRecords live) {record : ℕ}
    (hRecord : record < 2 ^ logRecords) (hDead : live ≤ record)
    (digit : Fin pointer.layout.digitCount) :
    pointer.stored data record digit ⟨0, Nat.two_pow_pos _⟩ = 1 := by
  have hFit : 2 * digit.val + 1 < pointer.layout.mirrorDrawCount := by
    have := digit.isLt; unfold DigitLayout.mirrorDrawCount; omega
  have h := hCertified (pointer.layout.unitDraws (2 * digit.val + 1) hFit) ⟨record, hRecord⟩
  simp only [residual, paddingRead, pointer.layout.mirrorOf_unitDraws_padding digit hFit,
    pointer.layout.paddingOf_unitDraws_padding digit hFit, zero_mul, Finset.sum_const_zero,
    zero_add, ite_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ite_eq_right (not_lt.mpr hDead), add_zero] at h
  rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq] at h
  exact h.symm

/-- **One-hot digits that pass the certificate decode to trace cycles.** If every digit of the
first $2^m$ records is one-hot and the certificate holds at some point, the digits name cycles
inside the trace, with cycle zero on dead records.

Why the certificate is needed: it forces the digits of a dead record to zero. -/
theorem decodes_of_recordOneHot {data : O.Data} {point : Fin logT → F128} {logRecords live : ℕ}
    (hOneHot : ∀ record < 2 ^ logRecords, pointer.RecordOneHot data record)
    (hCertified : pointer.Certified data point logRecords live) :
    pointer.Decodes data logRecords live := by
  choose value hValue using fun (record : Fin (2 ^ logRecords)) digit =>
    hOneHot record.val record.isLt digit
  choose cycleOf hCycleLt hDigits using fun record : Fin (2 ^ logRecords) =>
    pointer.layout.exists_cycle (value record) fun digit => (hValue record digit).1
  refine ⟨fun record => if h : record < 2 ^ logRecords ∧ record < live then
    cycleOf ⟨record, h.1⟩ else 0, fun record hRecord => ?_, fun record hDead => ?_⟩
  · dsimp only
    by_cases hLive : record < live
    · have hPick : (if h : record < 2 ^ logRecords ∧ record < live then
          cycleOf ⟨record, h.1⟩ else 0) = cycleOf ⟨record, hRecord⟩ := dite_eq_left ⟨hRecord, hLive⟩
      simp only [hPick]
      refine ⟨hCycleLt _, fun digit entry => ?_⟩
      rw [hDigits]
      exact (hValue ⟨record, hRecord⟩ digit).2 entry
    · have hPick : (if h : record < 2 ^ logRecords ∧ record < live then
          cycleOf ⟨record, h.1⟩ else 0) = 0 := dite_eq_right fun h => hLive h.2
      simp only [hPick]
      refine ⟨Nat.two_pow_pos _, fun digit entry => ?_⟩
      obtain ⟨hLt, hStored⟩ := hValue ⟨record, hRecord⟩ digit
      have hOne := pointer.certified_padding hCertified hRecord (not_lt.mp hLive) digit
      rw [hStored] at hOne
      have hZero := value_eq_zero_of_zero_indicator hOne
      rw [hStored entry, hZero]
      simp [DigitLayout.digitOf]
  · dsimp only
    exact dite_eq_right fun h => absurd h.2 (not_lt.mpr hDead)

/-- **A digit that is not one-hot passes its mirror check rarely**: on at most
$2w q^{\log T - 1}$ of the $q^{\log T}$ cycle points, for a digit of width $w$. The count is multiplied by $q$. -/
theorem card_mirrorBad_le (data : O.Data) (record : ℕ) (digit : Fin pointer.layout.digitCount)
    (hNot : ¬ pointer.DigitOneHot data record digit) :
    (Finset.univ.filter fun point : Fin logT → F128 =>
      pointer.directRead data point digit record * pointer.mirroredRead data point digit record =
        Protocol.mirrorTarget (pointer.layout.chunkPoint point digit)).card *
        Fintype.card F128 ≤
      2 * pointer.layout.width digit * Fintype.card F128 ^ logT := by
  have hChunk (point : Fin logT → F128) : pointer.layout.chunkPoint point digit =
      point ∘ fun j => pointer.layout.coordinates ⟨digit, j⟩ :=
    funext (pointer.layout.chunk_eq point digit)
  have hInjective : Function.Injective fun j => pointer.layout.coordinates ⟨digit, j⟩ :=
    fun a b h => eq_of_heq (Sigma.mk.inj (pointer.layout.coordinates.injective h)).2
  simp only [directRead, mirroredRead, hChunk]
  exact card_mirrorHolds_le _ hInjective (pointer.stored data record digit) hNot

open MvPolynomial in
/-- **Renaming along an injective map keeps a degree bound in each variable.** A variable outside
the image has degree zero. -/
theorem degreeOf_rename_le {m n : ℕ} {f : Fin m → Fin n} (hf : Function.Injective f)
    {p : MvPolynomial (Fin m) F128} {d : ℕ} (hp : ∀ j, p.degreeOf j ≤ d) (i : Fin n) :
    (rename f p).degreeOf i ≤ d := by
  classical
  by_cases hi : ∃ j, f j = i
  · obtain ⟨j, rfl⟩ := hi
    rw [degreeOf_rename_of_injective hf]
    exact hp j
  · rw [degreeOf_def, degrees_rename_of_injective hf, Multiset.count_eq_zero.mpr]
    · exact Nat.zero_le _
    rw [Multiset.mem_map]
    rintro ⟨j, -, hj⟩
    exact hi ⟨j, hj⟩

open Classical MvPolynomial in
/-- **A failed decoding gives one nonzero residual in the cycle point.** Suppose the digits of
the first $2^m$ records do not decode. Then a nonzero
polynomial $p$ in the $\log T$ cycle coordinates, of degree at most two in each, vanishes at
every point where the certificate holds.

How to read it: $p$ depends only on the committed data, not on the cycle point. It is the mirror
residual of one digit that is not one-hot. If every digit is one-hot, no point passes the
certificate, and $p = 1$. A round-by-round argument can carry $p$ through the rounds that draw
the cycle point. Degree two fits the per-round degree of any Sum-check of degree two or more.

No premise on the stored indicators is needed: every digit carries a mirror.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::MirrorCertificate::residual` -/
theorem exists_certificateResidual (data : O.Data) (logRecords live : ℕ)
    (hUndecoded : ¬ pointer.Decodes data logRecords live) :
    ∃ p : MvPolynomial (Fin logT) F128, (∀ i, p.degreeOf i ≤ 2) ∧ p ≠ 0 ∧
      ∀ point, pointer.Certified data point logRecords live → eval point p = 0 := by
  by_cases hAll : ∀ record < 2 ^ logRecords, pointer.RecordOneHot data record
  · exact ⟨1, fun i => by simp, one_ne_zero, fun point hCertified =>
      absurd (pointer.decodes_of_recordOneHot hAll hCertified) hUndecoded⟩
  obtain ⟨record, hRecord, hBad⟩ : ∃ record < 2 ^ logRecords, ¬ pointer.RecordOneHot data record := by
    simpa only [not_forall, exists_prop] using hAll
  obtain ⟨digit, hDigit⟩ : ∃ digit, ¬ pointer.DigitOneHot data record digit := by
    simpa only [RecordOneHot, not_forall] using hBad
  have hInjective : Function.Injective fun j => pointer.layout.coordinates ⟨digit, j⟩ :=
    fun a b h => eq_of_heq (Sigma.mk.inj (pointer.layout.coordinates.injective h)).2
  refine ⟨rename (fun j => pointer.layout.coordinates ⟨digit, j⟩)
      (OneHotMirror.mirrorResidual (digitTable (pointer.stored data record digit))),
    degreeOf_rename_le hInjective (OneHotMirror.degreeOf_mirrorResidual_le _),
    (map_ne_zero_iff _ (rename_injective _ hInjective)).mpr (mirrorResidual_ne_zero _ hDigit),
    fun point hCertified => ?_⟩
  have hChunk : pointer.layout.chunkPoint point digit =
      point ∘ fun j => pointer.layout.coordinates ⟨digit, j⟩ :=
    funext (pointer.layout.chunk_eq point digit)
  have h := pointer.certified_mirror hCertified hRecord digit
  simp only [directRead, mirroredRead, hChunk] at h
  rw [eval_rename, eval_mirrorResidual, h, sub_self]

open Classical MvPolynomial in
/-- **Soundness of the mirror certificate.** For any committed data, the certificate holds
while the digits of the first $2^m$ records fail to decode on at most
$2 \log T \cdot q^{\log T - 1}$ of the $q^{\log T}$ cycle points. The count is multiplied by $q$.

How to read it: the cycle point is the uniform point $r_3$ of the cycle join, drawn after the
digits are committed. `Decodes` is what the record reduction's trace language needs. The bound
does not grow with the number of records: the residual of `exists_certificateResidual` is fixed
before the point is drawn.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::MirrorCertificate::residual` -/
theorem card_certifiedUndecoded_le (data : O.Data) (logRecords live : ℕ) :
    (Finset.univ.filter fun point : Fin logT → F128 =>
      pointer.Certified data point logRecords live ∧
        ¬ pointer.Decodes data logRecords live).card * Fintype.card F128 ≤
      2 * logT * Fintype.card F128 ^ logT := by
  by_cases hDecodes : pointer.Decodes data logRecords live
  · simp [hDecodes]
  obtain ⟨p, hDegree, hp, hVanish⟩ :=
    pointer.exists_certificateResidual data logRecords live hDecodes
  have hTotal : p.totalDegree ≤ 2 * logT := by
    have h := totalDegree_le_card_mul_of_mem_restrictDegree _ 2
      ((mem_restrictDegree_iff_degreeOf_le _ _).mpr hDegree)
    rw [Fintype.card_fin] at h
    omega
  have bound := schwartz_zippel_counting p hp (fun _ => Finset.univ) (2 * logT)
    (Fintype.card F128) hTotal (fun _ => le_rfl)
  simp only [Fintype.piFinset_univ, Finset.card_univ, Finset.prod_const, Fintype.card_fin] at bound
  refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card fun point hPoint => ?_)) bound
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hPoint ⊢
  exact hVanish point hPoint.1

open Classical in
/-- **The certificate's error as a probability**: over a uniform cycle point, the certificate
holds while the digits fail to decode with probability at most `certificateError`, that is
$2 \log T / q$. -/
theorem certifiedUndecoded_le_certificateError (data : O.Data) (logRecords live : ℕ) :
    ((Finset.univ.filter fun point : Fin logT → F128 =>
      pointer.Certified data point logRecords live ∧
        ¬ pointer.Decodes data logRecords live).card : ℚ) / Fintype.card F128 ^ logT ≤
      certificateError logT := by
  have hq : (0 : ℚ) < Fintype.card F128 := by exact_mod_cast Fintype.card_pos
  have hCount := pointer.card_certifiedUndecoded_le data logRecords live
  have hCast : (((Finset.univ.filter fun point : Fin logT → F128 =>
      pointer.Certified data point logRecords live ∧
        ¬ pointer.Decodes data logRecords live).card : ℕ) : ℚ) * Fintype.card F128 ≤
      2 * logT * (Fintype.card F128 : ℚ) ^ logT := by
    exact_mod_cast hCount
  rw [certificateError, div_le_div_iff₀ (pow_pos hq _) hq]
  calc _ ≤ 2 * logT * (Fintype.card F128 : ℚ) ^ logT := hCast
    _ = _ := by ring

end DigitPointer

end BinaryJoltQed.Piop.Binary
