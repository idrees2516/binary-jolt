import BinaryJoltQed.Piop.Binary.Defs.StoredRecords
import BinaryJoltQed.Piop.Binary.Proofs.RecordReads
import BinaryJoltQed.Piop.Binary.Proofs.PointerCapacity

/-!
# The record reduction of a stored pointer: its reads are the verifier's tensor claims

For the record reduction that reads a stored pointer (`CommittedPointer.recordReduction`), the
reads and the terminal need no premise that ties the reduction to the pointer. The pointer and
the round count hold by definition. The positive capacity comes from the placement.

## Main statements

* `CommittedPointer.recordReduction_readsHold_iff`: the packed claims hold exactly when the
  verifier's tensor claims hold.
* `CommittedPointer.recordReduction_terminal_eq`: the Rust terminal is the summand at the final
  point, given the verifier's tensor claims.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary.CommittedPointer

open Interactive Verifier.Transcript Piop.Hosted
open Integer.Bridge (wordBits)
open VirtualOperands (SourceId Weight)

variable {O : OracleBundle} {logT : ℕ} (pointer : CommittedPointer O logT)
  {live : ℕ} (hLive : live ≤ pointer.family.capacity) (word : O.Data → Weight F128)
  (sources : List SourceId) (weight : SourceId → Weight F128) (writes : Bool)
  {placement : Full.Placement} {logKRam logKBytecode : ℕ} {entries : Full.Epoch1.RecordEntries}
  {gf : Bool}

/-- The reduction reads the stored pointer. -/
theorem recordReduction_pointer :
    (pointer.recordReduction hLive word sources weight writes).pointer = pointer.toDigitPointer :=
  rfl

/-- The reduction's record point has $\lceil \log_2 B \rceil$ coordinates. -/
theorem recordReduction_logRecords :
    (pointer.recordReduction hLive word sources weight writes).logRecords = Full.clog2 pointer.family.capacity :=
  rfl

/-- **The packed claims of a stored pointer's record reduction hold exactly when the verifier's
tensor claims hold.**

How to read it: this is `RecordReduction.readsHold_iff_readClaimsHold` for the reduction that
reads the stored pointer. Its premises on the pointer and the round count hold by definition.

Why the premise: `hPlaced` says the pointer's family and rectangles are those that the
placement gives for the family `gf`. So the capacity is positive
(`capacity_pos_of_binaryRectsOf`), as Rust's `RecordPieces::new` requires.
`crates/binary-jolt-verifier/src/stages/link/binary.rs::BinaryRecordShape::read_claims` -/
theorem recordReduction_readsHold_iff
    (hPlaced : Full.Epoch1.binaryRectsOf placement logT logKRam logKBytecode entries gf =
      some (pointer.family, pointer.rects))
    (data : O.Data) (bitPoint : Fin wordBits → F128) (cyclePoint writePoint : Fin logT → F128)
    (draws : Fin (pointer.recordReduction hLive word sources weight writes).drawCount → F128)
    (point : Fin (Full.clog2 pointer.family.capacity) → F128)
    (values : Fin (pointer.recordReduction hLive word sources weight writes).readCount → F128) :
    (pointer.recordReduction hLive word sources weight writes).ReadsHold data bitPoint cyclePoint
        writePoint draws point values ↔
      (pointer.recordReduction hLive word sources weight writes).ReadClaimsHold pointer data
        bitPoint cyclePoint writePoint draws point values :=
  RecordReduction.readsHold_iff_readClaimsHold (pointer.recordReduction hLive word sources weight writes) data bitPoint cyclePoint
    writePoint draws pointer (pointer.recordReduction_pointer hLive word sources weight writes)
    (pointer.capacity_pos_of_binaryRectsOf hPlaced)
    (pointer.recordReduction_logRecords hLive word sources weight writes) point values

/-- **The Rust terminal of a stored pointer's record reduction is the summand at the final
point**, given the verifier's tensor claims.

How to read it: this is `RecordReduction.terminal_eq_of_readClaimsHold` for the reduction that
reads the stored pointer. `host` is the member's view of the host, and `hPoint` says its window
point is `point`.

Why the premise: `hPlaced` gives the positive capacity, as in
`recordReduction_readsHold_iff`.
`crates/binary-jolt-verifier/src/stages/link/binary.rs::BinaryRecordShape::read_claims` -/
theorem recordReduction_terminal_eq
    (hPlaced : Full.Epoch1.binaryRectsOf placement logT logKRam logKBytecode entries gf =
      some (pointer.family, pointer.rects))
    (data : O.Data) (bitPoint : Fin wordBits → F128) (cyclePoint writePoint : Fin logT → F128)
    (draws : Fin (pointer.recordReduction hLive word sources weight writes).drawCount → F128)
    (point : Fin (Full.clog2 pointer.family.capacity) → F128)
    (host : HostView (Full.clog2 pointer.family.capacity)
      (pointer.recordReduction hLive word sources weight writes).readCount)
    (hPoint : host.windowPoint = point)
    (hClaims : (pointer.recordReduction hLive word sources weight writes).ReadClaimsHold pointer
      data bitPoint cyclePoint writePoint draws point host.ownOutputs) :
    ((pointer.recordReduction hLive word sources weight writes).member bitPoint cyclePoint
        writePoint draws).expectedFinalClaim host =
      MvPolynomial.eval point (((pointer.recordReduction hLive word sources weight writes).member
        bitPoint cyclePoint writePoint draws).summand data) :=
  RecordReduction.terminal_eq_of_readClaimsHold (pointer.recordReduction hLive word sources weight writes) data bitPoint cyclePoint
    writePoint draws pointer (pointer.recordReduction_pointer hLive word sources weight writes)
    (pointer.capacity_pos_of_binaryRectsOf hPlaced)
    (pointer.recordReduction_logRecords hLive word sources weight writes) point host hPoint hClaims

end BinaryJoltQed.Piop.Binary.CommittedPointer
