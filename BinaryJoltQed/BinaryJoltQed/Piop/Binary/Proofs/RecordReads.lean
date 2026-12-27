import BinaryJoltQed.Piop.Binary.Defs.RecordReads
import BinaryJoltQed.Piop.Binary.Proofs.ReadClaims
import BinaryJoltQed.Piop.Binary.Proofs.RecordMember

/-!
# The record reduction's packed claims are the verifier's tensor claims

For a stored pointer, each pointer read of the record reduction is a linear read of the
auxiliary columns (`CommittedPointer.directPointerRead` and its siblings). This file proves that
the packed claims of the record reduction hold exactly when the tensor claims that the verifier
forms from them hold. So the cycle reduction checks the record reduction's reads, the public
suffix included.

## Main statements

* `CommittedPointer.recordRead_digitWeight`: a read with the weights of one digit reads that
  digit's stored indicators.
* `CommittedPointer.readClaimHolds_iff_multilinearAt`: a tensor claim holds exactly when the
  reported value is the extension of the read's record table.
* `RecordReduction.readsHold_iff_readClaimsHold`: the packed claims hold exactly when the
  verifier's tensor claims hold.
* `RecordReduction.terminal_eq_of_readClaimsHold`: the Rust terminal is the summand at the final
  point, given the verifier's tensor claims.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive Verifier.Transcript Piop.Hosted
open Integer (cubeWeight multilinearAt)
open Integer.Bridge (wordBits)

namespace CommittedPointer

variable {O : OracleBundle} {logT : ℕ} (pointer : CommittedPointer O logT)

/-! ## The column weights of one digit -/

/-- Every column of a digit lies before the first column of each later digit. -/
private theorem column_lt_of_lt {digit later : Fin pointer.layout.digitCount} (hlt : digit < later)
    (entry : Fin (2 ^ pointer.layout.width digit)) :
    pointer.column digit entry < ∑ earlier ∈ Finset.Iio later, 2 ^ pointer.layout.width earlier := by
  have hsub : Finset.Iic digit ⊆ Finset.Iio later := fun x hx =>
    Finset.mem_Iio.mpr (lt_of_le_of_lt (Finset.mem_Iic.mp hx) hlt)
  have hle := Finset.sum_le_sum_of_subset (f := fun earlier => 2 ^ pointer.layout.width earlier)
    hsub
  rw [Finset.Iic_eq_cons_Iio, Finset.sum_cons] at hle
  unfold column
  omega

/-- Two columns are equal only for the same digit. -/
private theorem digit_eq_of_column_eq {digit other : Fin pointer.layout.digitCount}
    {entry : Fin (2 ^ pointer.layout.width digit)} {value : Fin (2 ^ pointer.layout.width other)}
    (h : pointer.column digit entry = pointer.column other value) : digit = other := by
  rcases lt_trichotomy digit other with hlt | heq | hgt
  · have := pointer.column_lt_of_lt hlt entry
    unfold column at h this
    omega
  · exact heq
  · have := pointer.column_lt_of_lt hgt value
    unfold column at h this
    omega

/-- **The digit weights at a column**: the coefficient of the value when the column belongs to
the digit, and zero otherwise. -/
theorem digitWeight_column (digit : Fin pointer.layout.digitCount) (coefficient : ℕ → F128)
    (other : Fin pointer.layout.digitCount) (value : Fin (2 ^ pointer.layout.width other)) :
    pointer.digitWeight digit coefficient (pointer.column other value) =
      if digit = other then coefficient value.val else 0 := by
  unfold digitWeight
  split_ifs with hdigit
  · subst hdigit
    rw [Finset.sum_eq_single value]
    · rw [ite_eq_left rfl]
    · intro entry _ hne
      refine ite_eq_right fun h => hne (Fin.ext ?_)
      unfold column at h
      omega
    · exact fun h => absurd (Finset.mem_univ _) h
  · exact Finset.sum_eq_zero fun entry _ =>
      ite_eq_right fun h => hdigit (pointer.digit_eq_of_column_eq h)

/-- **A read with the weights of one digit reads that digit's stored indicators**:
$\sum_v c_v s_{i, u, v}$.

How to read it: distinct digit values have distinct columns, so no other digit contributes. -/
theorem recordRead_digitWeight (data : O.Data) (digit : Fin pointer.layout.digitCount)
    (coefficient : ℕ → F128) (record : ℕ) :
    pointer.recordRead data (pointer.digitWeight digit coefficient) record =
      storedRead coefficient (pointer.toDigitPointer.stored data record digit) := by
  unfold recordRead storedRead
  simp only [digitWeight_column]
  rw [Finset.sum_eq_single digit]
  · refine Finset.sum_congr rfl fun entry _ => ?_
    rw [ite_eq_left rfl]
    rfl
  · intro other _ hne
    exact Finset.sum_eq_zero fun _ _ => by rw [ite_eq_right (Ne.symm hne), zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- **A record read is linear in the weights**: the read of a sum of weights is the sum of the
reads. -/
theorem recordRead_sum {ι : Type} (s : Finset ι) (data : O.Data) (weight : ι → ℕ → F128)
    (record : ℕ) :
    pointer.recordRead data (fun c => ∑ i ∈ s, weight i c) record =
      ∑ i ∈ s, pointer.recordRead data (weight i) record := by
  unfold recordRead
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun digit _ => ?_
  exact Finset.sum_comm

/-! ## The three pointer reads -/

/-- The direct pointer read reads the direct read of the digit. -/
theorem directPointerRead_read (data : O.Data) (point : Fin logT → F128)
    (digit : Fin pointer.layout.digitCount) (record : ℕ) :
    (pointer.directPointerRead point digit).constant +
        pointer.recordRead data (pointer.directPointerRead point digit).weight record =
      pointer.toDigitPointer.directRead data point digit record := by
  rw [directPointerRead, zero_add, recordRead_digitWeight]
  rfl

/-- The mirrored pointer read reads the mirrored read of the digit. -/
theorem mirroredPointerRead_read (data : O.Data) (point : Fin logT → F128)
    (digit : Fin pointer.layout.digitCount) (record : ℕ) :
    (pointer.mirroredPointerRead point digit).constant +
        pointer.recordRead data (pointer.mirroredPointerRead point digit).weight record =
      pointer.toDigitPointer.mirroredRead data point digit record := by
  rw [mirroredPointerRead, zero_add, recordRead_digitWeight]
  rfl

/-- The padding pointer read reads the padding read $\sum_u \beta''_u (1 + s_{i,u,0})$. -/
theorem paddingPointerRead_read (data : O.Data) (padding : Fin pointer.layout.digitCount → F128)
    (record : ℕ) :
    (pointer.paddingPointerRead padding).constant +
        pointer.recordRead data (pointer.paddingPointerRead padding).weight record =
      pointer.toDigitPointer.paddingRead data padding record := by
  rw [paddingPointerRead]
  dsimp only
  rw [recordRead_sum]
  simp only [recordRead_digitWeight]
  unfold DigitPointer.paddingRead storedRead
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun digit _ => ?_
  rw [Finset.sum_eq_single ⟨0, Nat.two_pow_pos _⟩]
  · beta_reduce
    rw [ite_eq_left rfl, mul_add, mul_one]
  · intro entry _ hne
    beta_reduce
    rw [ite_eq_right fun h => hne (Fin.ext h), zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-! ## The tensor claim of a read table -/

/-- **The read over the logical cube is the extension of the read table**, when the record point
has $\lceil \log_2 B \rceil$ coordinates.

How to read it: `table` is the read's record table, the constant plus the record read. -/
theorem readValue_eq_multilinearAt {n : ℕ} (hn : n = Full.clog2 pointer.family.capacity)
    (data : O.Data) (read : PointerRead) (table : ℕ → F128)
    (htable : ∀ record, read.constant + pointer.recordRead data read.weight record = table record)
    (point : Fin n → F128) :
    pointer.readValue data read point = multilinearAt point fun record : Fin (2 ^ n) =>
      table record := by
  subst hn
  unfold readValue multilinearAt
  simp only [htable]
  exact Finset.sum_range fun record => cubeWeight point record * table record

/-- **A tensor claim holds exactly when the reported value is the extension of the read
table** at the record point.

Why the premises: Rust's `RecordPieces::new` rejects a capacity of zero, and it requires the
record point to have $\lceil \log_2 B \rceil$ coordinates.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/pieces.rs::RecordPieces::new` -/
theorem readClaimHolds_iff_multilinearAt (hcapacity : 0 < pointer.family.capacity) {n : ℕ}
    (hn : n = Full.clog2 pointer.family.capacity) (data : O.Data) (read : PointerRead)
    (output : F128) (table : ℕ → F128)
    (htable : ∀ record, read.constant + pointer.recordRead data read.weight record = table record)
    (point : Fin n → F128) :
    pointer.ReadClaimHolds data read output point ↔
      output = multilinearAt point fun record : Fin (2 ^ n) => table record := by
  subst hn
  rw [pointer.readClaimHolds_iff hcapacity, pointer.readValue_eq_multilinearAt rfl data read table
    htable]

end CommittedPointer

namespace RecordReduction

variable {O : OracleBundle} (R : RecordReduction O) (data : O.Data)
  (bitPoint : Fin wordBits → F128) (cyclePoint writePoint : Fin R.logT → F128)
  (draws : Fin R.drawCount → F128)

/-! ## The reads of a stored pointer by wire position -/

section Transport

variable {logT : ℕ} (pointer : CommittedPointer O logT) (data : O.Data)

/-- A direct read of a pointer equal to the stored pointer is the stored pointer's. -/
private theorem directRead_transport {digits : DigitPointer O logT}
    (h : digits = pointer.toDigitPointer) (point : Fin logT → F128) (j : ℕ)
    (hj : j < digits.layout.digitCount) (hj' : j < pointer.layout.digitCount) (record : ℕ) :
    digits.directRead data point ⟨j, hj⟩ record =
      pointer.toDigitPointer.directRead data point ⟨j, hj'⟩ record := by
  subst h
  rfl

/-- A mirrored read of a pointer equal to the stored pointer is the stored pointer's. -/
private theorem mirroredRead_transport {digits : DigitPointer O logT}
    (h : digits = pointer.toDigitPointer) (point : Fin logT → F128) (j : ℕ)
    (hj : j < digits.layout.mirrored.length) (hj' : j < pointer.layout.digitCount)
    (record : ℕ) :
    digits.mirroredRead data point (digits.layout.mirrored.get ⟨j, hj⟩) record =
      pointer.toDigitPointer.mirroredRead data point ⟨j, hj'⟩ record := by
  subst h
  have hget : pointer.toDigitPointer.layout.mirrored.get ⟨j, hj⟩ = ⟨j, hj'⟩ :=
    Fin.ext (by simp [DigitLayout.mirrored])
  rw [hget]

/-- A padding read of a pointer equal to the stored pointer is the stored pointer's. -/
private theorem paddingRead_transport {digits : DigitPointer O logT}
    (h : digits = pointer.toDigitPointer) (draws : Fin digits.layout.mirrorDrawCount → F128)
    (record : ℕ) :
    digits.paddingRead data (digits.layout.paddingOf draws) record =
      pointer.toDigitPointer.paddingRead data
        (fun digit => DigitLayout.drawAt draws (2 * digit.val + 1)) record := by
  subst h
  rfl

end Transport

/-- A stored pointer has the stored pointer's digit count. -/
private theorem digitCount_of_stored {pointer : CommittedPointer O R.logT}
    (hStored : R.pointer = pointer.toDigitPointer) : R.digitCount = pointer.layout.digitCount := by
  show R.pointer.layout.digitCount = _
  rw [hStored]
  rfl

/-- A stored pointer mirrors every digit. -/
private theorem mirrorCount_of_stored {pointer : CommittedPointer O R.logT}
    (hStored : R.pointer = pointer.toDigitPointer) : R.mirrorCount = pointer.layout.digitCount := by
  show R.pointer.layout.mirrored.length = _
  rw [hStored]
  exact List.length_finRange

/-- Read $u < d$ of a stored pointer is the direct read of digit $u$ at $r_3$. -/
theorem readTable_direct_of_stored (pointer : CommittedPointer O R.logT)
    (hStored : R.pointer = pointer.toDigitPointer) (digit : Fin pointer.layout.digitCount)
    (record : ℕ) :
    R.readTable data bitPoint cyclePoint writePoint draws digit record =
      pointer.toDigitPointer.directRead data cyclePoint digit record := by
  have hj : digit.val < R.digitCount := (R.digitCount_of_stored hStored).symm ▸ digit.isLt
  exact (R.readTable_direct data bitPoint cyclePoint writePoint draws ⟨digit.val, hj⟩ record).trans
    (directRead_transport pointer data hStored cyclePoint digit.val hj digit.isLt record)

/-- Read $d + u$ of a stored pointer is the mirrored read of digit $u$. -/
theorem readTable_mirrored_of_stored (pointer : CommittedPointer O R.logT)
    (hStored : R.pointer = pointer.toDigitPointer) (digit : Fin pointer.layout.digitCount)
    (record : ℕ) :
    R.readTable data bitPoint cyclePoint writePoint draws
        (pointer.layout.digitCount + digit) record =
      pointer.toDigitPointer.mirroredRead data cyclePoint digit record := by
  have hj : digit.val < R.mirrorCount := (R.mirrorCount_of_stored hStored).symm ▸ digit.isLt
  rw [show pointer.layout.digitCount + digit.val = R.digitCount + digit.val by
    rw [R.digitCount_of_stored hStored]]
  exact (R.readTable_mirrored data bitPoint cyclePoint writePoint draws ⟨digit.val, hj⟩
    record).trans (mirroredRead_transport pointer data hStored cyclePoint digit.val hj digit.isLt
      record)

/-- Read $2d$ of a stored pointer is the padding read. -/
theorem readTable_padding_of_stored (pointer : CommittedPointer O R.logT)
    (hStored : R.pointer = pointer.toDigitPointer) (record : ℕ) :
    R.readTable data bitPoint cyclePoint writePoint draws
        (pointer.layout.digitCount + pointer.layout.digitCount) record =
      pointer.toDigitPointer.paddingRead data (fun digit => paddingCoefficient draws digit)
        record := by
  rw [show pointer.layout.digitCount + pointer.layout.digitCount = R.digitCount + R.mirrorCount by
    rw [R.digitCount_of_stored hStored, R.mirrorCount_of_stored hStored]]
  exact (R.readTable_padding data bitPoint cyclePoint writePoint draws record).trans
    (paddingRead_transport pointer data hStored (mirrorDraws draws) record)

/-- Read $2d + 1 + u$ of a stored pointer is the direct read of digit $u$ at $r_5$. -/
theorem readTable_write_of_stored (pointer : CommittedPointer O R.logT)
    (hStored : R.pointer = pointer.toDigitPointer) (digit : Fin pointer.layout.digitCount)
    (record : ℕ) :
    R.readTable data bitPoint cyclePoint writePoint draws
        (pointer.layout.digitCount + pointer.layout.digitCount + 1 + digit) record =
      pointer.toDigitPointer.directRead data writePoint digit record := by
  have hj : digit.val < R.digitCount := (R.digitCount_of_stored hStored).symm ▸ digit.isLt
  rw [show pointer.layout.digitCount + pointer.layout.digitCount + 1 + digit.val =
      R.digitCount + R.mirrorCount + 1 + digit.val by
    rw [R.digitCount_of_stored hStored, R.mirrorCount_of_stored hStored]]
  exact (R.readTable_write data bitPoint cyclePoint writePoint draws ⟨digit.val, hj⟩ record).trans
    (directRead_transport pointer data hStored writePoint digit.val hj digit.isLt record)

/-- Read $3d + 1$ of a stored pointer is the word read. -/
theorem readTable_word_of_stored (pointer : CommittedPointer O R.logT)
    (hStored : R.pointer = pointer.toDigitPointer) (record : ℕ) :
    R.readTable data bitPoint cyclePoint writePoint draws
        (pointer.layout.digitCount + pointer.layout.digitCount + 1 + pointer.layout.digitCount)
        record =
      bitWeight (R.word data) bitPoint record := by
  rw [show pointer.layout.digitCount + pointer.layout.digitCount + 1 + pointer.layout.digitCount =
      R.digitCount + R.mirrorCount + 1 + R.digitCount by
    rw [R.digitCount_of_stored hStored, R.mirrorCount_of_stored hStored]]
  exact R.readTable_word data bitPoint cyclePoint writePoint draws record

/-! ## The packed claims as tensor claims -/

/-- The packed claims, one reported value per wire position. -/
private theorem readsHold_iff_forall (point : Fin R.logRecords → F128)
    (values : Fin R.readCount → F128) :
    R.ReadsHold data bitPoint cyclePoint writePoint draws point values ↔
      ∀ position < R.readCount, valueAt values position =
        multilinearAt point fun record : Fin (2 ^ R.logRecords) =>
          R.readTable data bitPoint cyclePoint writePoint draws position record := by
  unfold ReadsHold
  constructor
  · intro h position hposition
    rw [valueAt, dite_eq_left hposition, h]
    rfl
  · intro h
    funext position
    have := h position position.isLt
    rw [valueAt, dite_eq_left position.isLt] at this
    exact this

/-- The wire positions split into the direct, mirrored, padding, write and word reads. -/
private theorem forall_lt_readCount_iff (P : ℕ → Prop) {d m : ℕ} (hd : R.digitCount = d)
    (hm : R.mirrorCount = m) :
    (∀ position < R.readCount, P position) ↔
      (∀ j < d, P j) ∧ (∀ j < m, P (d + j)) ∧ P (d + m) ∧
        (R.writes = true → (∀ j < d, P (d + m + 1 + j)) ∧ P (d + m + 1 + d)) := by
  have hcount : R.readCount = d + m + 1 + if R.writes then d + 1 else 0 := by
    rw [readCount, hd, hm]
  rw [hcount]
  constructor
  · intro h
    refine ⟨fun j hj => h j (by omega), fun j hj => h _ (by omega), h _ (by omega),
      fun hw => ⟨fun j hj => h _ ?_, h _ ?_⟩⟩ <;> simp only [hw, ↓reduceIte] <;> omega
  · rintro ⟨hDirect, hMirror, hPadding, hWrite⟩ position hposition
    by_cases h1 : position < d
    · exact hDirect position h1
    by_cases h2 : position < d + m
    · have := hMirror (position - d) (by omega)
      rwa [Nat.add_sub_cancel' (by omega)] at this
    by_cases h3 : position = d + m
    · exact h3 ▸ hPadding
    cases hw : R.writes
    · simp only [hw, Bool.false_eq_true, ↓reduceIte] at hposition
      omega
    · simp only [hw, ↓reduceIte] at hposition
      obtain ⟨hWriteDirect, hWord⟩ := hWrite hw
      by_cases h4 : position < d + m + 1 + d
      · have := hWriteDirect (position - (d + m + 1)) (by omega)
        rwa [Nat.add_sub_cancel' (by omega)] at this
      · have hlast : position = d + m + 1 + d := by omega
        exact hlast ▸ hWord

/-- **The packed claims hold exactly when the verifier's tensor claims hold**, for a stored
pointer.

How to read it: `ReadsHold` says each reported read is the extension of its read table at the
member's final point. `ReadClaimsHold` says each pointer read's tensor claim on the committed
cells holds, with Rust's public suffix correction. The word read is the same on both sides.

Why the premises: `hStored` says the record reduction reads the stored pointer. `hCapacity` and
`hRounds` are the checks of Rust's `RecordPieces::new`: a positive capacity, and a record point
of $\lceil \log_2 B \rceil$ coordinates.
`crates/binary-jolt-verifier/src/stages/link/binary.rs::BinaryRecordShape::read_claims`,
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/pieces.rs::RecordPieces::new` -/
theorem readsHold_iff_readClaimsHold (pointer : CommittedPointer O R.logT)
    (hStored : R.pointer = pointer.toDigitPointer) (hCapacity : 0 < pointer.family.capacity)
    (hRounds : R.logRecords = Full.clog2 pointer.family.capacity)
    (point : Fin R.logRecords → F128) (values : Fin R.readCount → F128) :
    R.ReadsHold data bitPoint cyclePoint writePoint draws point values ↔
      R.ReadClaimsHold pointer data bitPoint cyclePoint writePoint draws point values := by
  have hClaim (read : PointerRead) (table : ℕ → F128)
      (htable : ∀ record, read.constant + pointer.recordRead data read.weight record = table record)
      (output : F128) :
      output = (multilinearAt point fun record : Fin (2 ^ R.logRecords) => table record) ↔
        pointer.ReadClaimHolds data read output point :=
    (pointer.readClaimHolds_iff_multilinearAt hCapacity hRounds data read output table
      htable point).symm
  rw [readsHold_iff_forall, forall_lt_readCount_iff R _ (R.digitCount_of_stored hStored)
    (R.mirrorCount_of_stored hStored), ReadClaimsHold]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (imp_congr_right fun _ => and_congr ?_ ?_)))
  · rw [Fin.forall_iff]
    refine forall_congr' fun j => forall_congr' fun hj => hClaim _ _ (fun record => ?_) _
    exact (pointer.directPointerRead_read data cyclePoint ⟨j, hj⟩ record).trans
      (R.readTable_direct_of_stored data bitPoint cyclePoint writePoint draws pointer hStored
        ⟨j, hj⟩ record).symm
  · rw [Fin.forall_iff]
    refine forall_congr' fun j => forall_congr' fun hj => hClaim _ _ (fun record => ?_) _
    exact (pointer.mirroredPointerRead_read data cyclePoint ⟨j, hj⟩ record).trans
      (R.readTable_mirrored_of_stored data bitPoint cyclePoint writePoint draws pointer hStored
        ⟨j, hj⟩ record).symm
  · refine hClaim _ _ (fun record => ?_) _
    exact (pointer.paddingPointerRead_read data _ record).trans
      (R.readTable_padding_of_stored data bitPoint cyclePoint writePoint draws pointer hStored
        record).symm
  · rw [Fin.forall_iff]
    refine forall_congr' fun j => forall_congr' fun hj => hClaim _ _ (fun record => ?_) _
    exact (pointer.directPointerRead_read data writePoint ⟨j, hj⟩ record).trans
      (R.readTable_write_of_stored data bitPoint cyclePoint writePoint draws pointer hStored
        ⟨j, hj⟩ record).symm
  · simp only [R.readTable_word_of_stored data bitPoint cyclePoint writePoint draws pointer
      hStored]

/-- **The Rust terminal is the summand at the final point, given the verifier's tensor
claims**, for a stored pointer.

How to read it: this is `terminal_eq` with its premise `ReadsHold` replaced by the tensor claims
that the cycle reduction checks (`readsHold_iff_readClaimsHold`). The premises are the same
otherwise. -/
theorem terminal_eq_of_readClaimsHold (pointer : CommittedPointer O R.logT)
    (hStored : R.pointer = pointer.toDigitPointer) (hCapacity : 0 < pointer.family.capacity)
    (hRounds : R.logRecords = Full.clog2 pointer.family.capacity)
    (point : Fin R.logRecords → F128) (host : HostView R.logRecords R.readCount)
    (hPoint : host.windowPoint = point)
    (hClaims : R.ReadClaimsHold pointer data bitPoint cyclePoint writePoint draws point
      host.ownOutputs) :
    (R.member bitPoint cyclePoint writePoint draws).expectedFinalClaim host =
      MvPolynomial.eval point ((R.member bitPoint cyclePoint writePoint draws).summand data) :=
  R.terminal_eq data bitPoint cyclePoint writePoint draws point host hPoint
    ((R.readsHold_iff_readClaimsHold data bitPoint cyclePoint writePoint draws pointer hStored
      hCapacity hRounds point host.ownOutputs).2 hClaims)

end RecordReduction

end BinaryJoltQed.Piop.Binary
