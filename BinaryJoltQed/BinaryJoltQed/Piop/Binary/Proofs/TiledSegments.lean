import BinaryJoltQed.Piop.Binary.Defs.TiledView
import BinaryJoltQed.Piop.Binary.Proofs.CanonicalPlaced
import BinaryJoltQed.Piop.Binary.Proofs.TiledView

/-!
# The canonical segments of a placed family with its class tiles

`checked_placedZbcSegment` and `checked_placedGfSegment` take two premises about the placement
and the live count. `hPlaced` says the pointer's family and rectangles are the placement's.
`hLive` says the base view's live records fit the record cube of the capacity.

Here the pointer is the placed family's pointer (`PlacedBinaryFamily.pointer`), so `hPlaced`
holds. The view is `BinaryView.onPlacedFamily`: its live count and classes come from the class
tiles of the statement, so `hLive` holds too. The two corollaries below drop both premises.

## Main statements

* `checked_tiledZbcSegment`: the Zbc segment of a placed family, with no placement premise.
* `checked_tiledGfSegment`: the Xgf128 segment of a placed family, with no placement premise.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open scoped ENNReal
open Interactive Verifier.Transcript Piop.Hosted
open Router.Slots (Checked Errors)
open Constraints.Run (CarrylessRecord CarrylessRow GfRecord GfSources GfProductHolds)

variable {O : OracleBundle} {table : O.Data → ℕ × ℕ → Bool}
  {outerSpec joinSpec bytecodeSpec : OracleProtocolSpec}
  [Choreo.HasUniformChallenges outerSpec] [Choreo.HasUniformChallenges joinSpec]
  [Choreo.HasUniformChallenges bytecodeSpec]

/-- **Soundness of the Zbc segment of a placed family with its class tiles.** Read the record
pointers from the committed digits of the placed Zbc family. Suppose some live record breaks
the carry-less product equation. Then an accepting run ends with true final claims only after
a bad draw. The final claims are the batch's other output claims `Rest`, Rust's claims on the
committed cells and the claims handed to the openings.

How to read it: the view is `BinaryView.onPlacedFamily`, with its pointers replaced by the
cycles that the stored digits decode to. Its live count and classes are the statement's class
tiles. The conclusion is `checked_placedZbcSegment` for that view and the family's pointer.

Why the premises: the theorem has no separate premise on the placement or the live count. The
proof fields of `family` carry them: `present` says the placement holds the family, and `valid`
is the header reader's count check. From these, the placed family's pointer sits on its
placement (`PlacedBinaryFamily.binaryRectsOf_pointer`), and its live records fit the record
cube (`PlacedBinaryFamily.live_le`). What remains:
* The proof fields of `family`: the header reader's check on the entries, that the placement
  holds the family, and that the placement has a pointer of a searched digit count. The digit
  layout and the cells are not inputs: they come from the placement and the committed table.
  `PlacedBinaryFamily.ofAdmitted` builds `family` from admission of the placement.
* `hColumns`: each live record's typed record is read from the view's columns. It fixes what
  the product relation in the conclusion means. For the records and rows read from the view
  (`BinaryView.carrylessRecordAt`, `BinaryView.carrylessRowAt`), it holds by
  `PlacedBinaryFamily.carrylessColumns`. The class part comes from the census and the
  committed-word part from the committed table. The source parts read the base view's trace
  columns at the decoded cycle. They need `BinaryView.SourcesBoolean`: those columns hold
  Boolean 64-bit words. No admission fact gives that; it belongs to the trace table and its
  commitment.
* `hOuter`, `hPre`, `agree`, `contract` and `linkSound`: the host's certificates. They cover the
  outer product zero-check, the split before the join and the cycle join. The module docstring
  of `Proofs/Canonical.lean` says what discharges each.
* `hosted`, `opened`, `hRead`, `hHosts`: `memory.read` and the port families of the bytecode
  batch check the port exit's claims inside the segment (`checked_segment_checkingPorts`).
  Neither premise is proved for the host's steps.
* `hSplit`: the bytecode batch's output claims split into the record member's reads and the
  rest. `BinaryHost.BytecodeBatch` leaves its output language abstract.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::prepare`
-/
theorem checked_tiledZbcSegment
    (base : BinaryView O) (family : PlacedBinaryFamily O table base.logT false)
    (records : ℕ → CarrylessRecord) (rows : ℕ → CarrylessRow)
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
    (x : host.Input) (data : O.Data) (start : Prop)
    (hColumns : ∀ record < family.census.live,
      ((base.onPlacedFamily family).decodedBy family.pointer.toDigitPointer).CarrylessColumns
        data record (records record) (rows record))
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
      ((∀ record < family.census.live, (records record).ProductHolds (rows record)) ∧ start)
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
  checked_placedZbcSegment (base.onPlacedFamily family) family.pointer family.live_le
    family.binaryRectsOf_pointer records rows host link ports linkError agree contract linkSound
    batch x data start hColumns preErr afterErr hOuter hPre hosted opened hRead hHosts hSplit

/-- **Soundness of the Xgf128 segment of a placed family with its class tiles.** Read the
record pointers from the committed digits of the placed Xgf128 family. Suppose some live record
breaks the field product equation. Then an accepting run ends with true final claims only after
a bad draw. The final claims are the batch's other output claims `Rest`, Rust's claims on the
committed cells and the claims handed to the openings.

How to read it: the view is `BinaryView.onPlacedFamily`, with its pointers replaced by the
cycles that the stored digits decode to. Its live count and classes are the statement's class
tiles. The conclusion is `checked_placedGfSegment` for that view and the family's pointer.

Why the premises: the theorem has no separate premise on the placement or the live count. The
proof fields of `family` carry them: `present` says the placement holds the family, and `valid`
is the header reader's count check. From these, the placed family's pointer sits on its
placement (`PlacedBinaryFamily.binaryRectsOf_pointer`), and its live records fit the record
cube (`PlacedBinaryFamily.live_le`). What remains:
* The proof fields of `family`: the header reader's check on the entries, that the placement
  holds the family, and that the placement has a pointer of a searched digit count. The digit
  layout and the cells are not inputs: they come from the placement and the committed table.
  `PlacedBinaryFamily.ofAdmitted` builds `family` from admission of the placement.
* `hColumns`: each live record's typed record is read from the view's columns. It fixes what
  the product relation in the conclusion means. For the records and rows read from the view
  (`BinaryView.gfRecordAt`, `BinaryView.gfSourcesAt`), it holds by
  `PlacedBinaryFamily.gfColumns`. The class part comes from the census and the
  committed-word part from the committed table. The source parts read the base view's trace
  columns at the decoded cycle. They need `BinaryView.SourcesBoolean`: those columns hold
  Boolean 64-bit words. No admission fact gives that; it belongs to the trace table and its
  commitment.
* `hOuter`, `hPre`, `agree`, `contract` and `linkSound`: the host's certificates. They cover the
  outer product zero-check, the split before the join and the cycle join. The module docstring
  of `Proofs/Canonical.lean` says what discharges each.
* `hosted`, `opened`, `hRead`, `hHosts`: `memory.read` and the port families of the bytecode
  batch check the port exit's claims inside the segment (`checked_segment_checkingPorts`).
  Neither premise is proved for the host's steps.
* `hSplit`: the bytecode batch's output claims split into the record member's reads and the
  rest. `BinaryHost.BytecodeBatch` leaves its output language abstract.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::prepare`
-/
theorem checked_tiledGfSegment
    (base : BinaryView O) (family : PlacedBinaryFamily O table base.logT true)
    (records : ℕ → GfRecord) (sources : ℕ → GfSources)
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
    (x : host.Input) (data : O.Data) (start : Prop)
    (hColumns : ∀ record < family.census.live,
      ((base.onPlacedFamily family).decodedBy family.pointer.toDigitPointer).GfColumns
        data record (records record) (sources record))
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
      ((∀ record < family.census.live, GfProductHolds (sources record) (records record)) ∧
        start)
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
  checked_placedGfSegment (base.onPlacedFamily family) family.pointer family.live_le
    family.binaryRectsOf_pointer records sources host link ports linkError agree contract
    linkSound batch x data start hColumns preErr afterErr hOuter hPre
    hosted opened hRead hHosts hSplit

end BinaryJoltQed.Piop.Binary
