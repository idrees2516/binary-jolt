import BinaryJoltQed.Piop.Binary.Defs.PlacedView
import BinaryJoltQed.Piop.Binary.Proofs.RecordReads
import BinaryJoltQed.Piop.Binary.Proofs.WordClaim

/-!
# The placed record reduction reads Rust's tensor claims without premises

`RecordReduction.readClaimsHold_iff_storedClaimsHold` turns the tensor claims of a record
reduction into Rust's claims on the committed cells. It needs three premises: the logical word
is the placed word (`hWord`), the write term is the family's (`hWrites`), and the record
dimension is the capacity's (`hRounds`). The reduction on the placement
(`RecordReduction.ofPlacement`) fixes all three, so here they hold by definition.

## Main statements

* `BinaryKind.writes_ofGf`: the kind of a family has the write term exactly for Xgf128.
* `RecordReduction.ofPlacement_word`, `RecordReduction.ofPlacement_writes`,
  `RecordReduction.ofPlacement_logRecords`: the three premises for the placed reduction.
* `CommittedPointer.wordRead_iff_wordClaimHolds_onCapacity`: the word read over the capacity's
  record cube is the word claim.
* `RecordReduction.ofPlacement_readClaimsHold_iff_storedClaimsHold`: the placed reduction's
  tensor claims are Rust's tensor claims on the committed cells.
* `RecordReduction.readsHold_iff_storedClaimsHold`,
  `RecordReduction.ofPlacement_readsHold_iff_storedClaimsHold`: the reported reads, in wire
  order, are true exactly when Rust's claims on the committed cells hold.

## Scope of the claim equivalences

`StoredClaimsHold` and `ReadClaimsHold` locate each read by the digit count of the committed
pointer's layout. The wire length `readCount` counts by the digits that the reduction reads.
When the two layouts differ, both predicates can skip reported values or read zero past the
end. So an equivalence between them speaks of the same offsets, not of the wire. The wire-level
statements start from `ReadsHold` and ask the reduction to read the committed pointer.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive Verifier.Transcript
open Integer (multilinearAt)
open Integer.Bridge (wordBits)

variable {O : OracleBundle}

/-- **The kind of a family has the write term exactly for Xgf128.** -/
theorem BinaryKind.writes_ofGf (gf : Bool) : (BinaryKind.ofGf gf).writes = gf := by
  cases gf <;> rfl

namespace RecordReduction

variable (base : BinaryView O) (pointer : CommittedPointer O base.logT)
  (hLive : base.live ≤ 2 ^ Full.clog2 pointer.family.capacity)
  (rho sigma : Fin (Full.clog2 pointer.family.capacity) → F128) (lambdas : Fin 5 → F128)

/-- **The placed reduction reads the placed word.** -/
theorem ofPlacement_word :
    (ofPlacement base pointer hLive rho sigma lambdas).word = pointer.placedWord :=
  rfl

/-- **The placed reduction has the write term exactly for an Xgf128 family.** -/
theorem ofPlacement_writes :
    (ofPlacement base pointer hLive rho sigma lambdas).writes = pointer.family.gf :=
  BinaryKind.writes_ofGf _

/-- **The placed reduction has the capacity's record dimension.** -/
theorem ofPlacement_logRecords :
    (ofPlacement base pointer hLive rho sigma lambdas).logRecords =
      Full.clog2 pointer.family.capacity :=
  rfl

/-- **The placed reduction reads the committed pointer's stored digits.** -/
theorem ofPlacement_pointer :
    (ofPlacement base pointer hLive rho sigma lambdas).pointer = pointer.toDigitPointer :=
  rfl

end RecordReduction

namespace CommittedPointer

variable {logT : ℕ} (pointer : CommittedPointer O logT)

/-- **The word read over the capacity's record cube is the word claim.** A reported value is
the extension of the placed word at $(r_{\mathrm{bit}}, \rho)$ exactly when the word claim on
the committed cells holds.

How to read it: this is `wordRead_iff_wordClaimHolds` with the record point taken in the cube
of $2^{\lceil \log_2 B \rceil}$ ranks. Its premise on the dimension then holds by definition.
`crates/binary-jolt-verifier/src/stages/link/binary/gf.rs::reads` -/
theorem wordRead_iff_wordClaimHolds_onCapacity (data : O.Data) (bitPoint : Fin wordBits → F128)
    (point : Fin (Full.clog2 pointer.family.capacity) → F128) (output : F128) :
    output = multilinearAt point (fun record : Fin (2 ^ Full.clog2 pointer.family.capacity) =>
        RecordReduction.bitWeight (pointer.placedWord data) bitPoint record) ↔
      pointer.WordClaimHolds data bitPoint point output :=
  pointer.wordRead_iff_wordClaimHolds data bitPoint rfl point output

end CommittedPointer

namespace RecordReduction

variable (base : BinaryView O) (pointer : CommittedPointer O base.logT)
  (hLive : base.live ≤ 2 ^ Full.clog2 pointer.family.capacity)
  (rho sigma : Fin (Full.clog2 pointer.family.capacity) → F128) (lambdas : Fin 5 → F128)

/-- **The placed reduction's tensor claims are Rust's tensor claims on the committed cells.**

How to read it: `ReadClaimsHold` reads the reduction's logical word and asks the write term
when the reduction has one. `StoredClaimsHold` reads the committed word cells and asks the
write term for an Xgf128 family. For the placed reduction these agree with no premise. Its word
is the placed word, its write term is the family's, and its record dimension is the capacity's.
`crates/binary-jolt-verifier/src/stages/link/binary/gf.rs::reads` -/
theorem ofPlacement_readClaimsHold_iff_storedClaimsHold (data : O.Data)
    (bitPoint : Fin wordBits → F128) (cyclePoint writePoint : Fin base.logT → F128)
    (draws : Fin (ofPlacement base pointer hLive rho sigma lambdas).drawCount → F128)
    (point : Fin (Full.clog2 pointer.family.capacity) → F128)
    (values : Fin (ofPlacement base pointer hLive rho sigma lambdas).readCount → F128) :
    (ofPlacement base pointer hLive rho sigma lambdas).ReadClaimsHold pointer data bitPoint
        cyclePoint writePoint draws point values ↔
      (ofPlacement base pointer hLive rho sigma lambdas).StoredClaimsHold pointer data bitPoint
        cyclePoint writePoint draws point values :=
  readClaimsHold_iff_storedClaimsHold (ofPlacement base pointer hLive rho sigma lambdas) pointer
    data bitPoint cyclePoint writePoint draws point values
    (ofPlacement_writes base pointer hLive rho sigma lambdas) rfl rfl

end RecordReduction

namespace RecordReduction

variable (R : RecordReduction O)

/-- **The reported reads are true exactly when Rust's claims on the committed cells hold**, for
a reduction that reads a stored pointer.

How to read it: `ReadsHold` says each reported value, in wire order, is its read table's
extension at the final point. `StoredClaimsHold` locates the reads by the digit count of
`pointer.layout`, while `R.readCount` counts them by `R.pointer`. The two agree only when the
reduction reads `pointer`. This statement asks it (`hStored`), so it speaks of every reported
value. `readClaimsHold_iff_storedClaimsHold` alone compares two predicates with the same
offsets, and says nothing about the wire when the layouts differ.

Why the premises: `hStored` says the reduction reads the stored pointer. `hCapacity` and
`hRounds` are the checks of Rust's `RecordPieces::new`. `hWrites` and `hWord` tie the write term
and the word to the family.
`crates/binary-jolt-verifier/src/stages/link/binary/gf.rs::reads`,
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/pieces.rs::RecordPieces::new` -/
theorem readsHold_iff_storedClaimsHold (pointer : CommittedPointer O R.logT) (data : O.Data)
    (bitPoint : Fin wordBits → F128) (cyclePoint writePoint : Fin R.logT → F128)
    (draws : Fin R.drawCount → F128) (point : Fin R.logRecords → F128)
    (values : Fin R.readCount → F128) (hStored : R.pointer = pointer.toDigitPointer)
    (hCapacity : 0 < pointer.family.capacity)
    (hRounds : R.logRecords = Full.clog2 pointer.family.capacity)
    (hWrites : R.writes = pointer.family.gf) (hWord : R.word data = pointer.placedWord data) :
    R.ReadsHold data bitPoint cyclePoint writePoint draws point values ↔
      R.StoredClaimsHold pointer data bitPoint cyclePoint writePoint draws point values :=
  (R.readsHold_iff_readClaimsHold data bitPoint cyclePoint writePoint draws pointer hStored
    hCapacity hRounds point values).trans
    (R.readClaimsHold_iff_storedClaimsHold pointer data bitPoint cyclePoint writePoint draws point
      values hWrites hWord hRounds)

variable (base : BinaryView O) (pointer : CommittedPointer O base.logT)
  (hLive : base.live ≤ 2 ^ Full.clog2 pointer.family.capacity)
  (rho sigma : Fin (Full.clog2 pointer.family.capacity) → F128) (lambdas : Fin 5 → F128)

/-- **For the placed reduction, the reported reads are true exactly when Rust's claims on the
committed cells hold.** Only a positive capacity is asked; every other premise of
`readsHold_iff_storedClaimsHold` holds by definition.

Why the premise: Rust's `RecordPieces::new` rejects a zero capacity. A placed family has a
positive one (`CommittedPointer.ofPlacement_capacity_pos`).
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/pieces.rs::RecordPieces::new` -/
theorem ofPlacement_readsHold_iff_storedClaimsHold (hCapacity : 0 < pointer.family.capacity)
    (data : O.Data) (bitPoint : Fin wordBits → F128)
    (cyclePoint writePoint : Fin base.logT → F128)
    (draws : Fin (ofPlacement base pointer hLive rho sigma lambdas).drawCount → F128)
    (point : Fin (Full.clog2 pointer.family.capacity) → F128)
    (values : Fin (ofPlacement base pointer hLive rho sigma lambdas).readCount → F128) :
    (ofPlacement base pointer hLive rho sigma lambdas).ReadsHold data bitPoint cyclePoint
        writePoint draws point values ↔
      (ofPlacement base pointer hLive rho sigma lambdas).StoredClaimsHold pointer data bitPoint
        cyclePoint writePoint draws point values :=
  readsHold_iff_storedClaimsHold (ofPlacement base pointer hLive rho sigma lambdas) pointer data
    bitPoint cyclePoint writePoint draws point values rfl hCapacity rfl
    (ofPlacement_writes base pointer hLive rho sigma lambdas) rfl

end RecordReduction

end BinaryJoltQed.Piop.Binary
