import BinaryJoltQed.Piop.Binary.Defs.Records
import BinaryJoltQed.Piop.Integer.Bridge.Proofs.Record

/-!
# The binary record member: reads, degree, terminal and cube sum

This file evaluates the record member of `RecordReduction`.

* `readTable_direct` and its siblings name the read at each wire position.
* `summand_degree`: the summand meets the degree $\max(d + 1, 3)$ in every record variable.
* `terminal_eq`: the Rust terminal is the summand at the final point, given the true reads.
* `cubeSum_summand`: the cube sum is the input claim of the honest claims plus the certificate
  residuals interpolated at $\tau$.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary.RecordReduction

open Interactive Verifier.Transcript Piop.Hosted MvPolynomial
open Integer (cubeWeight multilinearAt)
open Integer.Bridge (wordBits tableExtension liveMask liveMass bitVertex eval_tableExtension
  eval_tableExtension_vertex degreeOf_tableExtension cubeSum_eq_sum eval_liveMask liveMask_vertex
  degreeOf_liveMask eval_equality_table)

variable {O : OracleBundle} (R : RecordReduction O) (data : O.Data)
  (bitPoint : Fin wordBits → F128) (cyclePoint writePoint : Fin R.logT → F128)
  (draws : Fin R.drawCount → F128)

/-! ## The reads by wire position -/

/-- The read at position $u < d$ is the direct read of digit $u$ at $r_3$. -/
theorem readTable_direct (digit : Fin R.digitCount) (record : ℕ) :
    R.readTable data bitPoint cyclePoint writePoint draws digit record =
      R.pointer.directRead data cyclePoint digit record := by
  unfold readTable
  rw [dite_eq_left digit.isLt]

/-- The read at position $d + j$ is the mirrored read of the $j$-th mirrored digit. -/
theorem readTable_mirrored (position : Fin R.mirrorCount) (record : ℕ) :
    R.readTable data bitPoint cyclePoint writePoint draws (R.digitCount + position) record =
      R.pointer.mirroredRead data cyclePoint (R.pointer.layout.mirrored.get position) record := by
  have hMirror : R.digitCount + position.val - R.digitCount < R.mirrorCount := by omega
  have hIndex : (⟨R.digitCount + position.val - R.digitCount, hMirror⟩ : Fin R.mirrorCount) =
      position := Fin.ext (by simp)
  unfold readTable
  rw [dite_eq_right (by omega), dite_eq_left hMirror, hIndex]

/-- The read after the mirrored reads is the padding read. -/
theorem readTable_padding (record : ℕ) :
    R.readTable data bitPoint cyclePoint writePoint draws (R.digitCount + R.mirrorCount) record =
      R.pointer.paddingRead data (R.pointer.layout.paddingOf (mirrorDraws draws)) record := by
  unfold readTable
  rw [dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_left rfl]

/-- The write reads are the direct reads at $r_5$. -/
theorem readTable_write (digit : Fin R.digitCount) (record : ℕ) :
    R.readTable data bitPoint cyclePoint writePoint draws
        (R.digitCount + R.mirrorCount + 1 + digit) record =
      R.pointer.directRead data writePoint digit record := by
  have hWrite : R.digitCount + R.mirrorCount + 1 + digit.val -
      (R.digitCount + R.mirrorCount + 1) < R.digitCount := by omega
  have hIndex : (⟨_, hWrite⟩ : Fin R.digitCount) = digit := Fin.ext (by simp)
  unfold readTable
  rw [dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_right (by omega),
    dite_eq_left hWrite, hIndex]

/-- The last read is the committed word at the word-bit point. -/
theorem readTable_word (record : ℕ) :
    R.readTable data bitPoint cyclePoint writePoint draws
        (R.digitCount + R.mirrorCount + 1 + R.digitCount) record =
      bitWeight (R.word data) bitPoint record := by
  unfold readTable
  rw [dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_right (by omega),
    dite_eq_right (by omega)]

/-- Without a write term the write coefficient is zero. -/
theorem writeCoefficient_of_not (hWrites : R.writes = false) :
    writeCoefficient draws = 0 := by
  have : IsEmpty (Fin R.writeCount) := by
    simp only [writeCount, hWrites, Bool.false_eq_true, ↓reduceIte]
    infer_instance
  exact Fintype.sum_empty _

/-! ## Degree -/

/-- **The record member meets its degree bound**: each record variable occurs with degree at
most $\max(d + 1, 3)$ in the summand. -/
theorem summand_degree (coordinate : Fin R.logRecords) :
    (R.summand bitPoint cyclePoint writePoint draws data).degreeOf coordinate ≤ R.degree := by
  have hRead (position : ℕ) : (R.extension (R.readTable data bitPoint cyclePoint writePoint
      draws position)).degreeOf coordinate ≤ 1 := degreeOf_tableExtension _ _
  have hProd (f : Fin R.digitCount → ℕ) : (∏ digit, R.extension (R.readTable data bitPoint
      cyclePoint writePoint draws (f digit))).degreeOf coordinate ≤ R.digitCount := by
    refine (degreeOf_prod_le _ _ _).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.univ) fun digit _ => hRead (f digit)
  have hLive : (liveMask R.logRecords R.live).degreeOf coordinate ≤ 1 :=
    degreeOf_liveMask R.live_le coordinate
  unfold summand
  dsimp only
  refine (degreeOf_add_le _ _ _).trans
    (max_le ((degreeOf_add_le _ _ _).trans (max_le ?_ ?_)) ?_)
  · refine (degreeOf_mul_le _ _ _).trans ((Nat.add_le_add (degreeOf_tableExtension _ _)
      (show _ ≤ 2 from ?_)).trans (le_max_right _ _))
    refine (degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
    · refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun position _ => ?_)
      refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_add_le _ _ _).trans
        (max_le (by simp [degreeOf_C]) ?_))
      exact (degreeOf_mul_le _ _ _).trans (Nat.add_le_add (hRead _) (hRead _))
    · refine (degreeOf_mul_le _ _ _).trans (Nat.add_le_add ?_ (hRead _))
      exact (degreeOf_add_le _ _ _).trans (max_le (by
        rw [show (1 : MvPolynomial (Fin R.logRecords) F128) = C 1 from C_1.symm, degreeOf_C]
        exact Nat.zero_le _) hLive)
  · refine (degreeOf_mul_le _ _ _).trans ((Nat.add_le_add ((degreeOf_add_le _ _ _).trans
      (max_le (degreeOf_tableExtension _ _) ((degreeOf_C_mul_le _ _ _).trans hLive)))
      (hProd fun digit => digit)).trans ?_)
    exact (Nat.add_comm _ _).le.trans (le_max_left _ _)
  · exact (degreeOf_C_mul_le _ _ _).trans ((degreeOf_mul_le _ _ _).trans
      ((Nat.add_le_add (hProd fun digit => R.digitCount + R.mirrorCount + 1 + digit)
        (hRead _)).trans (le_max_left _ _)))

/-- The degree cap never changes the record member's summand. -/
theorem member_summand :
    (R.member bitPoint cyclePoint writePoint draws).summand data =
      R.summand bitPoint cyclePoint writePoint draws data :=
  ite_eq_left (R.summand_degree data bitPoint cyclePoint writePoint draws)

/-! ## The terminal -/

/-- The certificate terms in the order of `MirrorCertificate::terms`. -/
private theorem certificate_terms {ι : Type} [Fintype ι] (equality padding live : F128)
    (mirror target direct reflected : ι → F128) :
    equality * (∑ k, mirror k * (target k + direct k * reflected k) + (1 + live) * padding) =
      ∑ k, mirror k * equality * direct k * reflected k + (∑ k, mirror k * target k) * equality +
        equality * padding + equality * padding * live := by
  have h : equality * ∑ k, mirror k * (target k + direct k * reflected k) =
      ∑ k, mirror k * equality * direct k * reflected k +
        (∑ k, mirror k * target k) * equality := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [mul_add, h]
  ring

/-- The equality polynomial is symmetric. -/
private theorem pointEq_comm {n : ℕ} (x y : Fin n → F128) :
    Integer.Records.pointEq x y = Integer.Records.pointEq y x :=
  Finset.prod_congr rfl fun _ _ => by ring

/-- **The Rust terminal is the summand at the final point**: when the host reports the true
reads at the point $\rho$, the terminal value is the summand evaluated at $\rho$. -/
theorem terminal_eq (point : Fin R.logRecords → F128)
    (host : HostView R.logRecords R.readCount) (hPoint : host.windowPoint = point)
    (hReads : R.ReadsHold data bitPoint cyclePoint writePoint draws point host.ownOutputs) :
    (R.member bitPoint cyclePoint writePoint draws).expectedFinalClaim host =
      eval point ((R.member bitPoint cyclePoint writePoint draws).summand data) := by
  have hValue (position : ℕ) (h : position < R.readCount) :
      valueAt host.ownOutputs position = multilinearAt point fun record : Fin _ =>
        R.readTable data bitPoint cyclePoint writePoint draws position record := by
    rw [valueAt, dite_eq_left h, hReads]
    rfl
  have hCount : R.digitCount + R.mirrorCount + 1 ≤ R.readCount := by
    unfold readCount; omega
  have hDirect (digit : Fin R.digitCount) := hValue digit (by omega)
  have hMirror (position : Fin R.mirrorCount) := hValue (R.digitCount + position) (by omega)
  have hPadding := hValue (R.digitCount + R.mirrorCount) (by omega)
  have hEquality : multilinearAt point (fun record : Fin (2 ^ R.logRecords) =>
      cubeWeight (recordPoint draws) record) =
        Integer.Records.pointEq point (recordPoint draws) := by
    rw [← eval_tableExtension, eval_equality_table, pointEq_comm]
  rw [member_summand]
  change R.terminal bitPoint cyclePoint draws host.windowPoint host.ownOutputs = _
  rw [hPoint]
  simp only [terminal, summand, extension, map_add, map_mul, map_sum, map_prod, map_one, eval_C,
    eval_tableExtension, eval_liveMask, hEquality, hDirect, hMirror, hPadding]
  rw [certificate_terms]
  cases hWrites : R.writes
  · rw [writeCoefficient_of_not R draws hWrites, zero_mul, zero_mul]
    ring
  · have hWide : R.readCount = R.digitCount + R.mirrorCount + 1 + (R.digitCount + 1) := by
      simp [readCount, hWrites]
    have hWrite (digit : Fin R.digitCount) :=
      hValue (R.digitCount + R.mirrorCount + 1 + digit) (by omega)
    have hWord := hValue (R.digitCount + R.mirrorCount + 1 + R.digitCount) (by omega)
    simp only [hWrite, hWord]
    ring

/-! ## The cube sum -/

/-- **The claims that the committed digits give**: each pushed weight, the count and the high
increment as record sums of the digit products. -/
def honestInput : RecordInput R.sources.length where
  pushed source := ∑ record : Fin (2 ^ R.logRecords),
    bitWeight (R.weight R.sources[source]) bitPoint record *
      R.pointer.digitProduct data cyclePoint record
  count := ∑ record : Fin (2 ^ R.logRecords),
    R.liveIndicator record * R.pointer.digitProduct data cyclePoint record
  highIncrement := ∑ record : Fin (2 ^ R.logRecords),
    R.pointer.digitProduct data writePoint record * bitWeight (R.word data) bitPoint record

/-- At a record vertex the summand is the record's certificate residual, weighted by
$\mathrm{eq}(\tau, i)$, plus its weighted pointer factor and its write term. -/
theorem eval_summand_vertex (record : Fin (2 ^ R.logRecords)) :
    eval (bitVertex record) (R.summand bitPoint cyclePoint writePoint draws data) =
      cubeWeight (recordPoint draws) record * R.pointer.residual data cyclePoint
          (R.pointer.layout.mirrorOf (mirrorDraws draws))
          (R.pointer.layout.paddingOf (mirrorDraws draws)) (R.liveIndicator record) record +
        (R.mixedWeight draws bitPoint record + countCoefficient draws * R.liveIndicator record) *
          R.pointer.digitProduct data cyclePoint record +
        writeCoefficient draws * (R.pointer.digitProduct data writePoint record *
          bitWeight (R.word data) bitPoint record) := by
  simp only [summand, extension, map_add, map_mul, map_sum, map_prod, map_one, eval_C,
    eval_tableExtension_vertex, liveMask_vertex _ R.live_le, readTable_direct,
    readTable_mirrored, readTable_padding, readTable_write, readTable_word,
    DigitPointer.residual, DigitPointer.digitProduct, liveIndicator]

/-- **The cube sum of the summand**: the input claim of the honest claims plus the certificate
residuals interpolated at $\tau$. -/
theorem cubeSum_summand :
    cubeSum (R.summand bitPoint cyclePoint writePoint draws data) =
      R.inputClaim draws (R.honestInput data bitPoint cyclePoint writePoint) +
        multilinearAt (recordPoint draws) fun record =>
          R.pointer.residual data cyclePoint (R.pointer.layout.mirrorOf (mirrorDraws draws))
            (R.pointer.layout.paddingOf (mirrorDraws draws)) (R.liveIndicator record) record := by
  have hMix : ∑ record : Fin (2 ^ R.logRecords),
      R.mixedWeight draws bitPoint record * R.pointer.digitProduct data cyclePoint record =
      ∑ source, mixAt draws source *
        (R.honestInput data bitPoint cyclePoint writePoint).pushed source := by
    simp only [mixedWeight, honestInput, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  rw [cubeSum_eq_sum]
  simp only [eval_summand_vertex, add_mul, Finset.sum_add_distrib, hMix]
  simp only [inputClaim, honestInput, multilinearAt, Finset.mul_sum, mul_assoc]
  ring

end BinaryJoltQed.Piop.Binary.RecordReduction
