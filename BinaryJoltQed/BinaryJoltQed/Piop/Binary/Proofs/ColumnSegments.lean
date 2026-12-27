import BinaryJoltQed.Piop.Binary.Proofs.ColumnWords
import BinaryJoltQed.Piop.Binary.Proofs.TiledSegments

/-!
# The segments of a placed family, with the records read from its columns

`checked_tiledZbcSegment` and `checked_tiledGfSegment` take the typed records as inputs, with a
premise `hColumns` that ties them to the view's columns. This file passes the records that the
view's columns hold (`Defs/ColumnWords.lean`). Then `hColumns` holds by
`PlacedBinaryFamily.carrylessColumns` and `PlacedBinaryFamily.gfColumns`. The only column premise
left is `BinaryView.SourcesBoolean` of the base view: its trace columns hold Boolean words.

## Main statements

* `checked_columnZbcSegment`: the Zbc segment, for the records read from the columns.
* `checked_columnGfSegment`: the Xgf128 segment, for the records read from the columns.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open scoped ENNReal
open Interactive Verifier.Transcript Piop.Hosted
open Router.Slots (Checked Errors)
open Constraints.Run (GfProductHolds)

variable {O : OracleBundle} {table : O.Data → ℕ × ℕ → Bool}
  {outerSpec joinSpec bytecodeSpec : OracleProtocolSpec}
  [Choreo.HasUniformChallenges outerSpec] [Choreo.HasUniformChallenges joinSpec]
  [Choreo.HasUniformChallenges bytecodeSpec]

/-- **Soundness of the Zbc segment of a placed family, for the records its columns hold.**
Read each live record's operation from its class, its complementary word from its committed
column, and its `Rs1Value`, `Rs2Value` and `RdOut` words from the trace at its cycle. Suppose
some live record so read breaks the carry-less product equation. Then an accepting run ends with
true final claims only after a bad draw.

How to read it: this is `checked_tiledZbcSegment` with `records` and `rows` the record and row
read from the family's view (`BinaryView.carrylessRecordAt`, `BinaryView.carrylessRowAt`).

Why the premises: `hTrace` replaces `hColumns`. It says the base view's trace columns hold
Boolean words. The class and committed-word parts of `hColumns` need no premise. The other
premises are those of `checked_tiledZbcSegment`.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::prepare`
-/
theorem checked_columnZbcSegment
    (base : BinaryView O) (family : PlacedBinaryFamily O table base.logT false)
    {preSpec afterSpec : OracleProtocolSpec}
    [Choreo.HasUniformChallenges preSpec] [Choreo.HasUniformChallenges afterSpec]
    {stage : CycleStage O}
    (host : BinaryHost ((base.onPlacedFamily family).decodedBy family.pointer.toDigitPointer)
      (((base.onPlacedFamily family).decodedBy family.pointer.toDigitPointer).canonicalDrawCount
        family.pointer.toDigitPointer)
      outerSpec (stage.joinSpec preSpec afterSpec) bytecodeSpec)
    (link : host.CycleJoin stage) (ports : link.PortExit) (linkError : ℝ≥0∞)
    (agree : stage.batch.TerminalAgrees) (contract : stage.native.OutputContract)
    (linkSound : Router.Cycles.LinkPhaseSound linkError stage.phase stage.native stage.hosted)
    (batch : BinaryHost.BytecodeBatch
      (view := (base.onPlacedFamily family).decodedBy family.pointer.toDigitPointer)
      family.pointer.toDigitPointer (base.onPlacedFamily family).kind.writes host)
    (x : host.Input) (data : O.Data) (start : Prop) (hTrace : base.SourcesBoolean data)
    {outerOk : host.Outer → Prop} {outerErr : Errors outerSpec}
    (preErr : Errors preSpec) (afterErr : Errors afterSpec)
    (hOuter : host.OuterSound x data start outerOk outerErr)
    (hPre : link.PreSound ports family.pointer.toDigitPointer data outerOk preErr)
    (hosted opened : host.Joined → O.Data → Prop)
    (hRead : ports.ReadChecksMemory afterErr fun z d => hosted z d ∧ opened z d)
    (hHosts : batch.HostsPorts ports hosted)
    {Rest : host.Output → O.Data → Prop}
    {sigma : host.Output → Fin (Full.clog2 family.pointer.family.capacity) → F128}
    {lambdas : host.Output → Fin 5 → F128}
    {draws : (w : host.Output) → Fin (((base.onPlacedFamily family).decodedBy
      family.pointer.toDigitPointer).records family.pointer.toDigitPointer
      (base.onPlacedFamily family).kind.writes (host.endpoint (batch.report w).1) (sigma w)
      (lambdas w)).drawCount → F128}
    {point : host.Output → Fin (Full.clog2 family.pointer.family.capacity) → F128}
    {values : (w : host.Output) → Fin (((base.onPlacedFamily family).decodedBy
      family.pointer.toDigitPointer).records family.pointer.toDigitPointer
      (base.onPlacedFamily family).kind.writes (host.endpoint (batch.report w).1) (sigma w)
      (lambdas w)).readCount → F128}
    (hSplit : batch.RecordReadsSplit Rest sigma lambdas draws point values) :
    Checked (segment
        (view := (base.onPlacedFamily family).decodedBy family.pointer.toDigitPointer)
        family.pointer.toDigitPointer (base.onPlacedFamily family).kind.writes host x) data
      ((∀ record < family.census.live,
        (((base.onPlacedFamily family).decodedBy family.pointer.toDigitPointer).carrylessRecordAt
          data record).ProductHolds
          (((base.onPlacedFamily family).decodedBy family.pointer.toDigitPointer).carrylessRowAt
            data record)) ∧ start)
      (fun w out =>
        (Rest w out ∧
          (((base.onPlacedFamily family).decodedBy family.pointer.toDigitPointer).records
            family.pointer.toDigitPointer (base.onPlacedFamily family).kind.writes
            (host.endpoint (batch.report w).1) (sigma w) (lambdas w)).StoredClaimsHold
            family.pointer out (host.bitPoint (batch.report w).2)
            (host.cyclePoint (batch.report w).2) (host.writePoint (batch.report w).2) (draws w)
            (point w) (values w)) ∧
          link.CheckedClaims opened (batch.report w).1 (batch.report w).2 out)
      (segmentErrors (Full.clog2 family.pointer.family.capacity)
        (((base.onPlacedFamily family).decodedBy family.pointer.toDigitPointer).canonicalDrawCount
          family.pointer.toDigitPointer)
        outerErr (stage.joinErrors linkError preErr afterErr) batch.err) :=
  checked_tiledZbcSegment base family _ _ host link ports linkError agree contract linkSound
    batch x data start
    (PlacedBinaryFamily.carrylessColumns base family family.pointer.toDigitPointer data hTrace)
    preErr afterErr hOuter hPre hosted opened hRead hHosts hSplit

/-- **Soundness of the Xgf128 segment of a placed family, for the records its columns hold.**
Read each live record's operation from its class, its high increment from its committed column,
and its source words and `ADVICE` selector from the trace at its cycle. Suppose some live record
so read breaks the field product equation. Then an accepting run ends with true final claims
only after a bad draw.

How to read it: this is `checked_tiledGfSegment` with `records` and `sources` the record and
sources read from the family's view (`BinaryView.gfRecordAt`, `BinaryView.gfSourcesAt`).

Why the premises: `hTrace` replaces `hColumns`, as for Zbc. The other premises are those of
`checked_tiledGfSegment`.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::prepare`
-/
theorem checked_columnGfSegment
    (base : BinaryView O) (family : PlacedBinaryFamily O table base.logT true)
    {preSpec afterSpec : OracleProtocolSpec}
    [Choreo.HasUniformChallenges preSpec] [Choreo.HasUniformChallenges afterSpec]
    {stage : CycleStage O}
    (host : BinaryHost ((base.onPlacedFamily family).decodedBy family.pointer.toDigitPointer)
      (((base.onPlacedFamily family).decodedBy family.pointer.toDigitPointer).canonicalDrawCount
        family.pointer.toDigitPointer)
      outerSpec (stage.joinSpec preSpec afterSpec) bytecodeSpec)
    (link : host.CycleJoin stage) (ports : link.PortExit) (linkError : ℝ≥0∞)
    (agree : stage.batch.TerminalAgrees) (contract : stage.native.OutputContract)
    (linkSound : Router.Cycles.LinkPhaseSound linkError stage.phase stage.native stage.hosted)
    (batch : BinaryHost.BytecodeBatch
      (view := (base.onPlacedFamily family).decodedBy family.pointer.toDigitPointer)
      family.pointer.toDigitPointer (base.onPlacedFamily family).kind.writes host)
    (x : host.Input) (data : O.Data) (start : Prop) (hTrace : base.SourcesBoolean data)
    {outerOk : host.Outer → Prop} {outerErr : Errors outerSpec}
    (preErr : Errors preSpec) (afterErr : Errors afterSpec)
    (hOuter : host.OuterSound x data start outerOk outerErr)
    (hPre : link.PreSound ports family.pointer.toDigitPointer data outerOk preErr)
    (hosted opened : host.Joined → O.Data → Prop)
    (hRead : ports.ReadChecksMemory afterErr fun z d => hosted z d ∧ opened z d)
    (hHosts : batch.HostsPorts ports hosted)
    {Rest : host.Output → O.Data → Prop}
    {sigma : host.Output → Fin (Full.clog2 family.pointer.family.capacity) → F128}
    {lambdas : host.Output → Fin 5 → F128}
    {draws : (w : host.Output) → Fin (((base.onPlacedFamily family).decodedBy
      family.pointer.toDigitPointer).records family.pointer.toDigitPointer
      (base.onPlacedFamily family).kind.writes (host.endpoint (batch.report w).1) (sigma w)
      (lambdas w)).drawCount → F128}
    {point : host.Output → Fin (Full.clog2 family.pointer.family.capacity) → F128}
    {values : (w : host.Output) → Fin (((base.onPlacedFamily family).decodedBy
      family.pointer.toDigitPointer).records family.pointer.toDigitPointer
      (base.onPlacedFamily family).kind.writes (host.endpoint (batch.report w).1) (sigma w)
      (lambdas w)).readCount → F128}
    (hSplit : batch.RecordReadsSplit Rest sigma lambdas draws point values) :
    Checked (segment
        (view := (base.onPlacedFamily family).decodedBy family.pointer.toDigitPointer)
        family.pointer.toDigitPointer (base.onPlacedFamily family).kind.writes host x) data
      ((∀ record < family.census.live, GfProductHolds
        (((base.onPlacedFamily family).decodedBy family.pointer.toDigitPointer).gfSourcesAt
          data record)
        (((base.onPlacedFamily family).decodedBy family.pointer.toDigitPointer).gfRecordAt
          data record)) ∧ start)
      (fun w out =>
        (Rest w out ∧
          (((base.onPlacedFamily family).decodedBy family.pointer.toDigitPointer).records
            family.pointer.toDigitPointer (base.onPlacedFamily family).kind.writes
            (host.endpoint (batch.report w).1) (sigma w) (lambdas w)).StoredClaimsHold
            family.pointer out (host.bitPoint (batch.report w).2)
            (host.cyclePoint (batch.report w).2) (host.writePoint (batch.report w).2) (draws w)
            (point w) (values w)) ∧
          link.CheckedClaims opened (batch.report w).1 (batch.report w).2 out)
      (segmentErrors (Full.clog2 family.pointer.family.capacity)
        (((base.onPlacedFamily family).decodedBy family.pointer.toDigitPointer).canonicalDrawCount
          family.pointer.toDigitPointer)
        outerErr (stage.joinErrors linkError preErr afterErr) batch.err) :=
  checked_tiledGfSegment base family _ _ host link ports linkError agree contract linkSound
    batch x data start
    (PlacedBinaryFamily.gfColumns base family family.pointer.toDigitPointer data hTrace)
    preErr afterErr hOuter hPre hosted opened hRead hHosts hSplit

end BinaryJoltQed.Piop.Binary
