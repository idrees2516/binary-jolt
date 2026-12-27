import BinaryJoltQed.Piop.Binary.Defs.PlacedView
import BinaryJoltQed.Piop.Binary.Proofs.CanonicalStored
import BinaryJoltQed.Piop.Binary.Proofs.PlacedPointer
import BinaryJoltQed.Piop.Binary.Proofs.PlacedRecords

/-!
# The canonical segments on the placement

The stored segments of `Proofs/CanonicalStored.lean` take an arbitrary view. So they need
`hRounds`, the view's record dimension is the capacity's, and their kind is a premise. Their
final claims read the view's logical word.

Here the view is the view on the placement (`BinaryView.onPlacement`). It takes its kind,
record dimension and committed word from the pointer's family. So `hRounds` and the kind hold
by definition, and the final claims become Rust's claims on the committed cells
(`RecordReduction.StoredClaimsHold`).

## Main statements

* `checked_placedZbcSegment`: the Zbc segment on the placement.
* `checked_placedGfSegment`: the Xgf128 segment on the placement.

## The premises that remain

* `hPlaced`: the pointer's family and rectangles are what `binaryRectsOf` looks up for the
  family `gf`. It is only a lookup. The lookup fails, and Rust has no pointer, for an absent
  family, an incomplete run of rectangles, or a Keccak partition with no segments. Admission
  (`Full.Epoch1.PlacementAdmitted`) gives other facts: the rectangles have the segment sizes,
  and the placement has a pointer of a searched digit count. The theorems here use neither. Two
  agreement facts stay separate from the lookup. The digit layout must be the placement's, so
  that its columns fit the auxiliary width. The cells must be the committed table at the cells
  the placement names. `PlacedBinaryFamily` gives both (`PlacedBinaryFamily.layout_fits`,
  `PlacedBinaryFamily.pointer_cell_eq`). `CommittedPointer.ofPlacement` meets `hPlaced`
  (`CommittedPointer.binaryRectsOf_ofPlacement`) for any layout and cells.
* `hLive`: the live records fit in the capacity's record cube (`BinaryView.onPlacement`).
  Rust takes the live count from the class tiles. The model does not tie them to the capacity.

The facts that turn the view's tensor claims into `StoredClaimsHold` hold by definition of the
view on the placement. Its kind is the family's (`BinaryView.onPlacement_kind`, from `hPlaced`),
so the write term is the family's GF flag. Its word is the placed word. Its record dimension is
$\lceil \log_2 B \rceil$.
* `hSplit`: the batch's output claims split into the record member's reads and the rest.
  `BinaryHost.BytecodeBatch` leaves its output language abstract.
* `hColumns` and the host's certificates, as in `Proofs/Canonical.lean`.

## The output language the bytecode batch should fix

Rust's `memory.bytecode` batch keeps two parts apart. The first is the reported values. These are
the native output claims of the bytecode read-address check, then each hosted member's outputs,
the record member among them. The streaming verifier reads each member's values from the proof,
and the verifier appends them to the transcript in member order. The second part is one
endpoint per hosted member, from the terminal check. An endpoint holds only metadata: the
member's point and its weight, the coefficient times the idle scale. The verifier then
pairs each binary product's endpoint point with that member's values (`ProductClaims::finish`).

So the batch's output language should be the hosted one, `hostOutputLanguage`, for the
`memory.bytecode` native part and its hosted members. It asks the native values at the native
point and each member's outputs at its own point. The record member is not deferred, so no
residual is asked of it. With that language, `hSplit` holds with `Rest` the native claims, the
other members' claims and the terminal condition on the rest of the host. That condition is the
terminal check: the batch's final value is the sum over members of coefficient, idle scale and
expected final claim. Rust's batch engine defers no member: every hosted member's term enters
the sum, and no endpoint carries a residual.
`bytecode/verify.rs::verify_batch`,
`crates/binary-jolt-verifier/src/stages/engine.rs::verify`,
`crates/binary-jolt-verifier/src/stages/engine.rs::Endpoint`,
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open scoped ENNReal
open Interactive Verifier.Transcript Piop.Hosted
open Router.Slots (Checked Errors)
open Constraints.Run (CarrylessRecord CarrylessRow GfRecord GfSources GfProductHolds)
open Integer.Bridge (wordBits)

variable {O : OracleBundle} (base : BinaryView O) (pointer : CommittedPointer O base.logT)
  (hLive : base.live ≤ 2 ^ Full.clog2 pointer.family.capacity)
  {outerSpec joinSpec bytecodeSpec : OracleProtocolSpec}
  [Choreo.HasUniformChallenges outerSpec] [Choreo.HasUniformChallenges joinSpec]
  [Choreo.HasUniformChallenges bytecodeSpec]
  {placement : Full.Placement} {logKRam logKBytecode : ℕ} {entries : Full.Epoch1.RecordEntries}

/-- **On the placement, the tensor claims of any record reduction of the decoded view are
Rust's claims on the committed cells.** The reduction is the one the stored segments end with.
-/
theorem BinaryView.onPlacement_readClaimsHold_iff (data : O.Data)
    (rho sigma : Fin (Full.clog2 pointer.family.capacity) → F128) (lambdas : Fin 5 → F128)
    (bitPoint : Fin wordBits → F128) (cyclePoint writePoint : Fin base.logT → F128)
    (draws : Fin (((base.onPlacement pointer hLive).decodedBy pointer.toDigitPointer).records
      pointer.toDigitPointer (base.onPlacement pointer hLive).kind.writes rho sigma
      lambdas).drawCount → F128)
    (point : Fin (Full.clog2 pointer.family.capacity) → F128)
    (values : Fin (((base.onPlacement pointer hLive).decodedBy pointer.toDigitPointer).records
      pointer.toDigitPointer (base.onPlacement pointer hLive).kind.writes rho sigma
      lambdas).readCount → F128) :
    (((base.onPlacement pointer hLive).decodedBy pointer.toDigitPointer).records
        pointer.toDigitPointer (base.onPlacement pointer hLive).kind.writes rho sigma
        lambdas).ReadClaimsHold pointer data bitPoint cyclePoint writePoint draws point values ↔
      (((base.onPlacement pointer hLive).decodedBy pointer.toDigitPointer).records
        pointer.toDigitPointer (base.onPlacement pointer hLive).kind.writes rho sigma
        lambdas).StoredClaimsHold pointer data bitPoint cyclePoint writePoint draws point
        values :=
  RecordReduction.readClaimsHold_iff_storedClaimsHold
    (((base.onPlacement pointer hLive).decodedBy pointer.toDigitPointer).records
      pointer.toDigitPointer (base.onPlacement pointer hLive).kind.writes rho sigma lambdas)
    pointer data bitPoint cyclePoint writePoint draws point values (BinaryKind.writes_ofGf _) rfl
    rfl

/-- **The view on the placement has the kind of its family.** -/
theorem BinaryView.onPlacement_kind {gf : Bool}
    (hPlaced : Full.Epoch1.binaryRectsOf placement base.logT logKRam logKBytecode entries gf =
      some (pointer.family, pointer.rects)) :
    (base.onPlacement pointer hLive).kind = BinaryKind.ofGf gf := by
  show BinaryKind.ofGf pointer.family.gf = _
  rw [Full.Epoch1.gf_of_binaryRectsOf hPlaced]

/-- **Soundness of the Zbc segment on the placement.** Read the record pointers from the
committed digits of the placed Zbc family. Suppose some live record breaks the carry-less
product equation. Then an accepting run ends with true final claims only after a bad draw. The
final claims are the batch's other output claims `Rest`, Rust's claims on the committed cells
and the claims handed to the openings.

How to read it: the view is the view on the placement with its pointers replaced by the cycles
that the stored digits decode to. The conclusion is `checked_storedZbcSegment` at that view,
with the tensor claims read on the committed cells.

Why the premises: `hPlaced` says the placement's lookup for the Zbc family returns the
pointer's family and rectangles. It is a lookup only. `hLive` is the
premise of `BinaryView.onPlacement`. `hSplit` stays because the bytecode batch leaves its output
language abstract. The others are those of `checked_canonicalZbcSegment`. The module docstring
says why each remains.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::prepare` -/
theorem checked_placedZbcSegment
    (hPlaced : Full.Epoch1.binaryRectsOf placement base.logT logKRam logKBytecode entries false =
      some (pointer.family, pointer.rects))
    (records : ℕ → CarrylessRecord) (rows : ℕ → CarrylessRow)
    {preSpec afterSpec : OracleProtocolSpec}
    [Choreo.HasUniformChallenges preSpec] [Choreo.HasUniformChallenges afterSpec]
    {stage : CycleStage O}
    (host : BinaryHost ((base.onPlacement pointer hLive).decodedBy pointer.toDigitPointer)
      (((base.onPlacement pointer hLive).decodedBy pointer.toDigitPointer).canonicalDrawCount
        pointer.toDigitPointer)
      outerSpec (stage.joinSpec preSpec afterSpec) bytecodeSpec)
    (link : host.CycleJoin stage) (ports : link.PortExit) (linkError : ℝ≥0∞)
    (agree : stage.batch.TerminalAgrees) (contract : stage.native.OutputContract)
    (linkSound : Router.Cycles.LinkPhaseSound linkError stage.phase stage.native stage.hosted)
    (batch : BinaryHost.BytecodeBatch
      (view := (base.onPlacement pointer hLive).decodedBy pointer.toDigitPointer)
      pointer.toDigitPointer (base.onPlacement pointer hLive).kind.writes host)
    (x : host.Input) (data : O.Data) (start : Prop)
    (hColumns : ∀ record < base.live,
      ((base.onPlacement pointer hLive).decodedBy pointer.toDigitPointer).CarrylessColumns
        data record (records record) (rows record))
    {outerOk : host.Outer → Prop} {outerErr : Errors outerSpec}
    (preErr : Errors preSpec) (afterErr : Errors afterSpec)
    (hOuter : host.OuterSound x data start outerOk outerErr)
    (hPre : link.PreSound ports pointer.toDigitPointer data outerOk preErr)
    (hosted opened : host.Joined → O.Data → Prop)
    (hRead : ports.ReadChecksMemory afterErr fun z d => hosted z d ∧ opened z d)
    (hHosts : batch.HostsPorts ports hosted)
    {Rest : host.Output → O.Data → Prop}
    {sigma : host.Output → Fin (Full.clog2 pointer.family.capacity) → F128}
    {lambdas : host.Output → Fin 5 → F128}
    {draws : (w : host.Output) → Fin (((base.onPlacement pointer hLive).decodedBy
      pointer.toDigitPointer).records pointer.toDigitPointer
      (base.onPlacement pointer hLive).kind.writes (host.endpoint (batch.report w).1) (sigma w)
      (lambdas w)).drawCount → F128}
    {point : host.Output → Fin (Full.clog2 pointer.family.capacity) → F128}
    {values : (w : host.Output) → Fin (((base.onPlacement pointer hLive).decodedBy
      pointer.toDigitPointer).records pointer.toDigitPointer
      (base.onPlacement pointer hLive).kind.writes (host.endpoint (batch.report w).1) (sigma w)
      (lambdas w)).readCount → F128}
    (hSplit : batch.RecordReadsSplit Rest sigma lambdas draws point values) :
    Checked (segment (view := (base.onPlacement pointer hLive).decodedBy pointer.toDigitPointer)
        pointer.toDigitPointer (base.onPlacement pointer hLive).kind.writes host x) data
      ((∀ record < base.live, (records record).ProductHolds (rows record)) ∧ start)
      (fun w out =>
        (Rest w out ∧
          (((base.onPlacement pointer hLive).decodedBy pointer.toDigitPointer).records
            pointer.toDigitPointer (base.onPlacement pointer hLive).kind.writes
            (host.endpoint (batch.report w).1) (sigma w) (lambdas w)).StoredClaimsHold pointer
            out (host.bitPoint (batch.report w).2) (host.cyclePoint (batch.report w).2)
            (host.writePoint (batch.report w).2) (draws w) (point w) (values w)) ∧
          link.CheckedClaims opened (batch.report w).1 (batch.report w).2 out)
      (segmentErrors (Full.clog2 pointer.family.capacity)
        (((base.onPlacement pointer hLive).decodedBy pointer.toDigitPointer).canonicalDrawCount
          pointer.toDigitPointer)
        outerErr (stage.joinErrors linkError preErr afterErr) batch.err) :=
  (checked_storedZbcSegment (base.onPlacement pointer hLive) pointer
    (BinaryView.onPlacement_kind base pointer hLive hPlaced) records rows host link ports
    linkError agree contract linkSound batch x data start hColumns preErr afterErr hOuter hPre
    hosted opened hRead hHosts
    hSplit hPlaced rfl).weaken id
    fun _w out h => ⟨⟨h.1.1, (BinaryView.onPlacement_readClaimsHold_iff base pointer hLive out
      _ _ _ _ _ _ _ _ _).mpr h.1.2⟩, h.2⟩

/-- **Soundness of the Xgf128 segment on the placement.** Read the record pointers from the
committed digits of the placed Xgf128 family. Suppose some live record breaks the field product
equation. Then an accepting run ends with true final claims only after a bad draw. The final
claims are the batch's other output claims `Rest`, Rust's claims on the committed cells and the
claims handed to the openings.

How to read it: the view is the view on the placement with its pointers replaced by the cycles
that the stored digits decode to. The conclusion is `checked_storedGfSegment` at that view,
with the tensor claims read on the committed cells. These include the word claim on the
committed word group.

Why the premises: `hPlaced` says the placement's lookup for the Xgf128 family returns the
pointer's family and rectangles. It is a lookup only. `hLive` is the
premise of `BinaryView.onPlacement`. `hSplit` stays because the bytecode batch leaves its output
language abstract. The others are those of `checked_canonicalGfSegment`. The module docstring
says why each remains.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::prepare` -/
theorem checked_placedGfSegment
    (hPlaced : Full.Epoch1.binaryRectsOf placement base.logT logKRam logKBytecode entries true =
      some (pointer.family, pointer.rects))
    (records : ℕ → GfRecord) (sources : ℕ → GfSources)
    {preSpec afterSpec : OracleProtocolSpec}
    [Choreo.HasUniformChallenges preSpec] [Choreo.HasUniformChallenges afterSpec]
    {stage : CycleStage O}
    (host : BinaryHost ((base.onPlacement pointer hLive).decodedBy pointer.toDigitPointer)
      (((base.onPlacement pointer hLive).decodedBy pointer.toDigitPointer).canonicalDrawCount
        pointer.toDigitPointer)
      outerSpec (stage.joinSpec preSpec afterSpec) bytecodeSpec)
    (link : host.CycleJoin stage) (ports : link.PortExit) (linkError : ℝ≥0∞)
    (agree : stage.batch.TerminalAgrees) (contract : stage.native.OutputContract)
    (linkSound : Router.Cycles.LinkPhaseSound linkError stage.phase stage.native stage.hosted)
    (batch : BinaryHost.BytecodeBatch
      (view := (base.onPlacement pointer hLive).decodedBy pointer.toDigitPointer)
      pointer.toDigitPointer (base.onPlacement pointer hLive).kind.writes host)
    (x : host.Input) (data : O.Data) (start : Prop)
    (hColumns : ∀ record < base.live,
      ((base.onPlacement pointer hLive).decodedBy pointer.toDigitPointer).GfColumns
        data record (records record) (sources record))
    {outerOk : host.Outer → Prop} {outerErr : Errors outerSpec}
    (preErr : Errors preSpec) (afterErr : Errors afterSpec)
    (hOuter : host.OuterSound x data start outerOk outerErr)
    (hPre : link.PreSound ports pointer.toDigitPointer data outerOk preErr)
    (hosted opened : host.Joined → O.Data → Prop)
    (hRead : ports.ReadChecksMemory afterErr fun z d => hosted z d ∧ opened z d)
    (hHosts : batch.HostsPorts ports hosted)
    {Rest : host.Output → O.Data → Prop}
    {sigma : host.Output → Fin (Full.clog2 pointer.family.capacity) → F128}
    {lambdas : host.Output → Fin 5 → F128}
    {draws : (w : host.Output) → Fin (((base.onPlacement pointer hLive).decodedBy
      pointer.toDigitPointer).records pointer.toDigitPointer
      (base.onPlacement pointer hLive).kind.writes (host.endpoint (batch.report w).1) (sigma w)
      (lambdas w)).drawCount → F128}
    {point : host.Output → Fin (Full.clog2 pointer.family.capacity) → F128}
    {values : (w : host.Output) → Fin (((base.onPlacement pointer hLive).decodedBy
      pointer.toDigitPointer).records pointer.toDigitPointer
      (base.onPlacement pointer hLive).kind.writes (host.endpoint (batch.report w).1) (sigma w)
      (lambdas w)).readCount → F128}
    (hSplit : batch.RecordReadsSplit Rest sigma lambdas draws point values) :
    Checked (segment (view := (base.onPlacement pointer hLive).decodedBy pointer.toDigitPointer)
        pointer.toDigitPointer (base.onPlacement pointer hLive).kind.writes host x) data
      ((∀ record < base.live, GfProductHolds (sources record) (records record)) ∧ start)
      (fun w out =>
        (Rest w out ∧
          (((base.onPlacement pointer hLive).decodedBy pointer.toDigitPointer).records
            pointer.toDigitPointer (base.onPlacement pointer hLive).kind.writes
            (host.endpoint (batch.report w).1) (sigma w) (lambdas w)).StoredClaimsHold pointer
            out (host.bitPoint (batch.report w).2) (host.cyclePoint (batch.report w).2)
            (host.writePoint (batch.report w).2) (draws w) (point w) (values w)) ∧
          link.CheckedClaims opened (batch.report w).1 (batch.report w).2 out)
      (segmentErrors (Full.clog2 pointer.family.capacity)
        (((base.onPlacement pointer hLive).decodedBy pointer.toDigitPointer).canonicalDrawCount
          pointer.toDigitPointer)
        outerErr (stage.joinErrors linkError preErr afterErr) batch.err) :=
  (checked_storedGfSegment (base.onPlacement pointer hLive) pointer
    (BinaryView.onPlacement_kind base pointer hLive hPlaced) records sources host link ports
    linkError agree contract linkSound batch x data start hColumns preErr afterErr hOuter hPre
    hosted opened hRead hHosts
    hSplit hPlaced rfl).weaken id
    fun _w out h => ⟨⟨h.1.1, (BinaryView.onPlacement_readClaimsHold_iff base pointer hLive out
      _ _ _ _ _ _ _ _ _).mpr h.1.2⟩, h.2⟩

end BinaryJoltQed.Piop.Binary
