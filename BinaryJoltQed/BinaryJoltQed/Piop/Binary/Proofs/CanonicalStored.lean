import BinaryJoltQed.Piop.Binary.Proofs.Canonical
import BinaryJoltQed.Piop.Binary.Proofs.StoredBytecode

/-!
# The canonical segments for a stored pointer

The two canonical segment theorems of `Proofs/Canonical.lean` take the view and the digit
pointer as separate inputs. They need `hDecoded`: the view's pointers are the cycles the digits
decode to. Their final claims are the bytecode batch's abstract `Done`.

Here the digits are the stored pointer's (`CommittedPointer.toDigitPointer`), and the view is
the one whose pointers are the decoded cycles (`BinaryView.decodedBy`). So `hDecoded` holds by
`BinaryView.pointerDecoded_decodedBy`. The final claims become the stored pointer's tensor
claims (`RecordReduction.ReadClaimsHold`), with the batch's other output claims and the
claims handed to the openings (`BinaryHost.BytecodeBatch.done_iff_readClaimsHold`).

## Main statements

* `checked_storedZbcSegment`: the Zbc segment for a stored pointer.
* `checked_storedGfSegment`: the Xgf128 segment for a stored pointer.

## The premises that remain

Every premise of the canonical theorems but `hDecoded` remains, with three more.
* `hSplit`: the batch's output claims split into the record member's reads and the rest.
  `BinaryHost.BytecodeBatch` leaves its output language abstract, so no field gives this split.
  The hosted batch has this form (`hostOutputLanguage`).
* `hPlaced`: the pointer's family and rectangles are those of an admitted placement.
  `CommittedPointer` does not record where its rectangles come from.
* `hRounds`: the view's record dimension is $\lceil \log_2 B \rceil$ for the capacity $B$.
  The view fixes its own record dimension, and nothing ties it to the pointer's family.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open scoped ENNReal
open Interactive Verifier.Transcript Piop.Hosted
open Router.Slots (Checked Errors)
open Constraints.Run (CarrylessRecord CarrylessRow GfRecord GfSources GfProductHolds)

variable {O : OracleBundle} (base : BinaryView O) (pointer : CommittedPointer O base.logT)
  {outerSpec joinSpec bytecodeSpec : OracleProtocolSpec}
  [Choreo.HasUniformChallenges outerSpec] [Choreo.HasUniformChallenges joinSpec]
  [Choreo.HasUniformChallenges bytecodeSpec]
  {placement : Full.Placement} {logKRam logKBytecode : ℕ} {entries : Full.Epoch1.RecordEntries}
  {gf : Bool}

/-- **Soundness of the Zbc segment for a stored pointer.** Read the record pointers from the
stored pointer's digits. Suppose some live record breaks the carry-less product equation. Then
an accepting run ends with true final claims only after a bad draw. The final claims are the
batch's other output claims `Rest`, the stored pointer's tensor claims and the claims handed to
the openings.

How to read it: the view is `base.decodedBy pointer.toDigitPointer`, the view `base` with its
pointers replaced by the cycles that the stored digits decode to. The conclusion is
`checked_canonicalZbcSegment` at that view, with `Done` unfolded by `done_iff_readClaimsHold`.

Why the premises: those shared with `checked_canonicalZbcSegment` are listed in its module.
`hSplit`, `hPlaced` and `hRounds` are those of `done_iff_readClaimsHold`, and the module
docstring says why each remains.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::prepare` -/
theorem checked_storedZbcSegment (hKind : base.kind = .carryless)
    (records : ℕ → CarrylessRecord) (rows : ℕ → CarrylessRow)
    {preSpec afterSpec : OracleProtocolSpec}
    [Choreo.HasUniformChallenges preSpec] [Choreo.HasUniformChallenges afterSpec]
    {stage : CycleStage O}
    (host : BinaryHost (base.decodedBy pointer.toDigitPointer)
      ((base.decodedBy pointer.toDigitPointer).canonicalDrawCount pointer.toDigitPointer)
      outerSpec (stage.joinSpec preSpec afterSpec) bytecodeSpec)
    (link : host.CycleJoin stage) (ports : link.PortExit) (linkError : ℝ≥0∞)
    (agree : stage.batch.TerminalAgrees) (contract : stage.native.OutputContract)
    (linkSound : Router.Cycles.LinkPhaseSound linkError stage.phase stage.native stage.hosted)
    (batch : BinaryHost.BytecodeBatch (view := base.decodedBy pointer.toDigitPointer)
      pointer.toDigitPointer base.kind.writes host)
    (x : host.Input) (data : O.Data) (start : Prop)
    (hColumns : ∀ record < base.live, (base.decodedBy pointer.toDigitPointer).CarrylessColumns
      data record (records record) (rows record))
    {outerOk : host.Outer → Prop} {outerErr : Errors outerSpec}
    (preErr : Errors preSpec) (afterErr : Errors afterSpec)
    (hOuter : host.OuterSound x data start outerOk outerErr)
    (hPre : link.PreSound ports pointer.toDigitPointer data outerOk preErr)
    (hosted opened : host.Joined → O.Data → Prop)
    (hRead : ports.ReadChecksMemory afterErr fun z d => hosted z d ∧ opened z d)
    (hHosts : batch.HostsPorts ports hosted)
    {Rest : host.Output → O.Data → Prop} {sigma : host.Output → Fin base.logRecords → F128}
    {lambdas : host.Output → Fin 5 → F128}
    {draws : (w : host.Output) → Fin ((base.decodedBy pointer.toDigitPointer).records
      pointer.toDigitPointer base.kind.writes (host.endpoint (batch.report w).1) (sigma w)
      (lambdas w)).drawCount → F128}
    {point : host.Output → Fin base.logRecords → F128}
    {values : (w : host.Output) → Fin ((base.decodedBy pointer.toDigitPointer).records
      pointer.toDigitPointer base.kind.writes (host.endpoint (batch.report w).1) (sigma w)
      (lambdas w)).readCount → F128}
    (hSplit : batch.RecordReadsSplit Rest sigma lambdas draws point values)
    (hPlaced : Full.Epoch1.binaryRectsOf placement base.logT logKRam logKBytecode entries gf =
      some (pointer.family, pointer.rects))
    (hRounds : base.logRecords = Full.clog2 pointer.family.capacity) :
    Checked (segment (view := base.decodedBy pointer.toDigitPointer) pointer.toDigitPointer
        base.kind.writes host x) data
      ((∀ record < base.live, (records record).ProductHolds (rows record)) ∧ start)
      (fun w out =>
        (Rest w out ∧
          ((base.decodedBy pointer.toDigitPointer).records pointer.toDigitPointer
            base.kind.writes (host.endpoint (batch.report w).1) (sigma w)
            (lambdas w)).ReadClaimsHold pointer out
            (host.bitPoint (batch.report w).2) (host.cyclePoint (batch.report w).2)
            (host.writePoint (batch.report w).2) (draws w) (point w) (values w)) ∧
          link.CheckedClaims opened (batch.report w).1 (batch.report w).2 out)
      (segmentErrors base.logRecords
        ((base.decodedBy pointer.toDigitPointer).canonicalDrawCount pointer.toDigitPointer)
        outerErr (stage.joinErrors linkError preErr afterErr) batch.err) :=
  (checked_canonicalZbcSegment (view := base.decodedBy pointer.toDigitPointer)
    pointer.toDigitPointer hKind records rows host link ports linkError agree contract linkSound
    batch x data start hColumns preErr afterErr hOuter
    (base.pointerDecoded_decodedBy pointer.toDigitPointer) hPre
    hosted opened hRead hHosts).weaken id
    fun w out h => (BinaryHost.BytecodeBatch.done_iff_readClaimsHold
      (view := base.decodedBy pointer.toDigitPointer) pointer hSplit hPlaced hRounds _ w out).mpr
        h

/-- **Soundness of the Xgf128 segment for a stored pointer.** Read the record pointers from the
stored pointer's digits. Suppose some live record breaks the field product equation. Then an
accepting run ends with true final claims only after a bad draw. The final claims are the
batch's other output claims `Rest`, the stored pointer's tensor claims and the claims handed to
the openings.

How to read it: the view is `base.decodedBy pointer.toDigitPointer`, the view `base` with its
pointers replaced by the cycles that the stored digits decode to. The conclusion is
`checked_canonicalGfSegment` at that view, with `Done` unfolded by `done_iff_readClaimsHold`.

Why the premises: those shared with `checked_canonicalGfSegment` are listed in its module.
`hSplit`, `hPlaced` and `hRounds` are those of `done_iff_readClaimsHold`, and the module
docstring says why each remains.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::prepare` -/
theorem checked_storedGfSegment (hKind : base.kind = .gf128)
    (records : ℕ → GfRecord) (sources : ℕ → GfSources)
    {preSpec afterSpec : OracleProtocolSpec}
    [Choreo.HasUniformChallenges preSpec] [Choreo.HasUniformChallenges afterSpec]
    {stage : CycleStage O}
    (host : BinaryHost (base.decodedBy pointer.toDigitPointer)
      ((base.decodedBy pointer.toDigitPointer).canonicalDrawCount pointer.toDigitPointer)
      outerSpec (stage.joinSpec preSpec afterSpec) bytecodeSpec)
    (link : host.CycleJoin stage) (ports : link.PortExit) (linkError : ℝ≥0∞)
    (agree : stage.batch.TerminalAgrees) (contract : stage.native.OutputContract)
    (linkSound : Router.Cycles.LinkPhaseSound linkError stage.phase stage.native stage.hosted)
    (batch : BinaryHost.BytecodeBatch (view := base.decodedBy pointer.toDigitPointer)
      pointer.toDigitPointer base.kind.writes host)
    (x : host.Input) (data : O.Data) (start : Prop)
    (hColumns : ∀ record < base.live, (base.decodedBy pointer.toDigitPointer).GfColumns
      data record (records record) (sources record))
    {outerOk : host.Outer → Prop} {outerErr : Errors outerSpec}
    (preErr : Errors preSpec) (afterErr : Errors afterSpec)
    (hOuter : host.OuterSound x data start outerOk outerErr)
    (hPre : link.PreSound ports pointer.toDigitPointer data outerOk preErr)
    (hosted opened : host.Joined → O.Data → Prop)
    (hRead : ports.ReadChecksMemory afterErr fun z d => hosted z d ∧ opened z d)
    (hHosts : batch.HostsPorts ports hosted)
    {Rest : host.Output → O.Data → Prop} {sigma : host.Output → Fin base.logRecords → F128}
    {lambdas : host.Output → Fin 5 → F128}
    {draws : (w : host.Output) → Fin ((base.decodedBy pointer.toDigitPointer).records
      pointer.toDigitPointer base.kind.writes (host.endpoint (batch.report w).1) (sigma w)
      (lambdas w)).drawCount → F128}
    {point : host.Output → Fin base.logRecords → F128}
    {values : (w : host.Output) → Fin ((base.decodedBy pointer.toDigitPointer).records
      pointer.toDigitPointer base.kind.writes (host.endpoint (batch.report w).1) (sigma w)
      (lambdas w)).readCount → F128}
    (hSplit : batch.RecordReadsSplit Rest sigma lambdas draws point values)
    (hPlaced : Full.Epoch1.binaryRectsOf placement base.logT logKRam logKBytecode entries gf =
      some (pointer.family, pointer.rects))
    (hRounds : base.logRecords = Full.clog2 pointer.family.capacity) :
    Checked (segment (view := base.decodedBy pointer.toDigitPointer) pointer.toDigitPointer
        base.kind.writes host x) data
      ((∀ record < base.live, GfProductHolds (sources record) (records record)) ∧ start)
      (fun w out =>
        (Rest w out ∧
          ((base.decodedBy pointer.toDigitPointer).records pointer.toDigitPointer
            base.kind.writes (host.endpoint (batch.report w).1) (sigma w)
            (lambdas w)).ReadClaimsHold pointer out
            (host.bitPoint (batch.report w).2) (host.cyclePoint (batch.report w).2)
            (host.writePoint (batch.report w).2) (draws w) (point w) (values w)) ∧
          link.CheckedClaims opened (batch.report w).1 (batch.report w).2 out)
      (segmentErrors base.logRecords
        ((base.decodedBy pointer.toDigitPointer).canonicalDrawCount pointer.toDigitPointer)
        outerErr (stage.joinErrors linkError preErr afterErr) batch.err) :=
  (checked_canonicalGfSegment (view := base.decodedBy pointer.toDigitPointer)
    pointer.toDigitPointer hKind records sources host link ports linkError agree contract linkSound
    batch x data start hColumns preErr afterErr hOuter
    (base.pointerDecoded_decodedBy pointer.toDigitPointer) hPre
    hosted opened hRead hHosts).weaken id
    fun w out h => (BinaryHost.BytecodeBatch.done_iff_readClaimsHold
      (view := base.decodedBy pointer.toDigitPointer) pointer hSplit hPlaced hRounds _ w out).mpr
        h

end BinaryJoltQed.Piop.Binary
