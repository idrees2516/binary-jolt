import BinaryJoltQed.Piop.Binary.Defs.HostedBytecode
import BinaryJoltQed.Piop.Binary.Proofs.StoredBytecode
import BinaryJoltQed.Piop.Binary.Proofs.TiledSegments

/-!
# The hosted bytecode batch splits off the record member's reads

The placed and tiled segment theorems take a premise `hSplit`. It says the bytecode batch's
output claims split into the record member's reads and the other claims. This file proves that
premise for a batch whose output language is the hosted one
(`BinaryHost.BytecodeBatch.HostedOutput`). The other claims are the native claims, the other
members' claims and the residual claim.

## Main statements

* `BinaryHost.BytecodeBatch.HostedOutput.recordReadsSplit`: a hosted output language meets
  `RecordReadsSplit`.
* `checked_placedZbcSegment_of_hosted`, `checked_placedGfSegment_of_hosted`,
  `checked_tiledZbcSegment_of_hosted`, `checked_tiledGfSegment_of_hosted`: the segment theorems
  with the hosted output language in place of `hSplit`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open scoped ENNReal
open Interactive Verifier.Transcript Piop.Hosted
open Router.Slots (Checked Errors)
open Constraints.Run (CarrylessRecord CarrylessRow GfRecord GfSources GfProductHolds)

section Split

variable {O : OracleBundle} {view : BinaryView O}
  {outerSpec joinSpec bytecodeSpec : OracleProtocolSpec} [Choreo.HasUniformChallenges bytecodeSpec]
  {digits : DigitPointer O view.logT} {writes : Bool}
  {host : BinaryHost view (view.recordDrawCount digits writes) outerSpec joinSpec bytecodeSpec}
  {batch : host.BytecodeBatch digits writes}
  {sigma : host.Output → Fin view.logRecords → F128} {lambdas : host.Output → Fin 5 → F128}
  {draws : (w : host.Output) → Fin (view.records digits writes
    (host.endpoint (batch.report w).1) (sigma w) (lambdas w)).drawCount → F128}

/-- **Reindexing a vector along equal lengths.** A vector `f` equals `g` read through the cast
of indices exactly when `f` read through the reverse cast equals `g`. -/
theorem fin_eq_comp_cast_iff {a b : ℕ} (c : a = b) (f : Fin a → F128) (g : Fin b → F128) :
    f = (fun i => g (Fin.cast c i)) ↔ (fun i => f (Fin.cast c.symm i)) = g := by
  subst c
  exact Iff.rfl

namespace BinaryHost.BytecodeBatch.HostedOutput

variable (H : batch.HostedOutput sigma lambdas draws)

/-- **The record member's hosted claim is its reads claim.** In the hosted output language, the
record member's reported outputs are its true outputs at its point. That holds exactly when its
reported reads are true at its point (`RecordReduction.ReadsHold`).

How to read it: the two sides differ only by the casts of the window length and the output
count, which `window_eq` and `count_eq` give. -/
theorem record_claim_iff (w : host.Output) (data : O.Data) :
    (H.hosted w).2.2.2.1 H.record = (H.members w H.record).outputs data
        (tailPoint (H.shapes.get H.record).windowLength (H.hosted w).1) ↔
      (view.records digits writes (host.endpoint (batch.report w).1) (sigma w)
        (lambdas w)).ReadsHold data (host.bitPoint (batch.report w).2)
        (host.cyclePoint (batch.report w).2) (host.writePoint (batch.report w).2) (draws w)
        (H.point w) (H.values w) := by
  have hOut := funext (H.record_outputs w data
    (tailPoint (H.shapes.get H.record).windowLength (H.hosted w).1))
  rw [hOut]
  exact fin_eq_comp_cast_iff (H.count_eq w) _ _

/-- **A hosted output language splits off the record member's reads.** The other claims are
`Rest`: the native claims, the other members' claims and the residual claim. The record
member's point and reads are read from the hosted output.

How to read it: the hosted output language asks every member's outputs at its point. Take the
record member out of that list; its part is `ReadsHold` by `record_claim_iff`.
`crates/binary-jolt-verifier/src/stages/mod.rs::append_output_values` -/
theorem recordReadsSplit : batch.RecordReadsSplit H.Rest sigma lambdas draws H.point H.values := by
  intro w out
  refine (H.language_eq w out).trans ?_
  refine Iff.trans ?_ (and_congr_right' (H.record_claim_iff w out))
  simp only [hostOutputLanguage, Set.mem_ofPred_eq, Rest]
  constructor
  · rintro ⟨hNative, hMembers, hResidual⟩
    exact ⟨⟨hNative, fun member _ => hMembers member, hResidual⟩, hMembers H.record⟩
  · rintro ⟨⟨hNative, hOthers, hResidual⟩, hRecord⟩
    refine ⟨hNative, fun member => ?_, hResidual⟩
    by_cases hMember : member = H.record
    · subst hMember
      exact hRecord
    · exact hOthers member hMember

end BinaryHost.BytecodeBatch.HostedOutput

end Split

section Placed

variable {O : OracleBundle} (base : BinaryView O) (pointer : CommittedPointer O base.logT)
  (hLive : base.live ≤ 2 ^ Full.clog2 pointer.family.capacity)
  {outerSpec joinSpec bytecodeSpec : OracleProtocolSpec}
  [Choreo.HasUniformChallenges outerSpec] [Choreo.HasUniformChallenges joinSpec]
  [Choreo.HasUniformChallenges bytecodeSpec]
  {placement : Full.Placement} {logKRam logKBytecode : ℕ} {entries : Full.Epoch1.RecordEntries}

/-- **Soundness of the Zbc segment on the placement, with the hosted bytecode batch.** It is
`checked_placedZbcSegment` with the premise `hSplit` proved. The bytecode batch's output
language is the hosted one (`output`). The other output claims are the hosted ones beside the
record member's reads.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::Bytecode::outputs` -/
theorem checked_placedZbcSegment_of_hosted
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
    {sigma : host.Output → Fin (Full.clog2 pointer.family.capacity) → F128}
    {lambdas : host.Output → Fin 5 → F128}
    {draws : (w : host.Output) → Fin (((base.onPlacement pointer hLive).decodedBy
      pointer.toDigitPointer).records pointer.toDigitPointer
      (base.onPlacement pointer hLive).kind.writes (host.endpoint (batch.report w).1) (sigma w)
      (lambdas w)).drawCount → F128}
    (output : batch.HostedOutput sigma lambdas draws) :
    Checked (segment (view := (base.onPlacement pointer hLive).decodedBy pointer.toDigitPointer)
        pointer.toDigitPointer (base.onPlacement pointer hLive).kind.writes host x) data
      ((∀ record < base.live, (records record).ProductHolds (rows record)) ∧ start)
      (fun w out =>
        (output.Rest w out ∧
          (((base.onPlacement pointer hLive).decodedBy pointer.toDigitPointer).records
            pointer.toDigitPointer (base.onPlacement pointer hLive).kind.writes
            (host.endpoint (batch.report w).1) (sigma w) (lambdas w)).StoredClaimsHold pointer
            out (host.bitPoint (batch.report w).2) (host.cyclePoint (batch.report w).2)
            (host.writePoint (batch.report w).2) (draws w) (output.point w) (output.values w)) ∧
          link.CheckedClaims opened (batch.report w).1 (batch.report w).2 out)
      (segmentErrors (Full.clog2 pointer.family.capacity)
        (((base.onPlacement pointer hLive).decodedBy pointer.toDigitPointer).canonicalDrawCount
          pointer.toDigitPointer)
        outerErr (stage.joinErrors linkError preErr afterErr) batch.err) :=
  checked_placedZbcSegment base pointer hLive hPlaced records rows host link ports linkError
    agree contract linkSound batch x data start hColumns preErr afterErr hOuter hPre
    hosted opened hRead hHosts
    output.recordReadsSplit

/-- **Soundness of the Xgf128 segment on the placement, with the hosted bytecode batch.** It is
`checked_placedGfSegment` with the premise `hSplit` proved. The bytecode batch's output
language is the hosted one (`output`). The other output claims are the hosted ones beside the
record member's reads.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::Bytecode::outputs` -/
theorem checked_placedGfSegment_of_hosted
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
    {sigma : host.Output → Fin (Full.clog2 pointer.family.capacity) → F128}
    {lambdas : host.Output → Fin 5 → F128}
    {draws : (w : host.Output) → Fin (((base.onPlacement pointer hLive).decodedBy
      pointer.toDigitPointer).records pointer.toDigitPointer
      (base.onPlacement pointer hLive).kind.writes (host.endpoint (batch.report w).1) (sigma w)
      (lambdas w)).drawCount → F128}
    (output : batch.HostedOutput sigma lambdas draws) :
    Checked (segment (view := (base.onPlacement pointer hLive).decodedBy pointer.toDigitPointer)
        pointer.toDigitPointer (base.onPlacement pointer hLive).kind.writes host x) data
      ((∀ record < base.live, GfProductHolds (sources record) (records record)) ∧ start)
      (fun w out =>
        (output.Rest w out ∧
          (((base.onPlacement pointer hLive).decodedBy pointer.toDigitPointer).records
            pointer.toDigitPointer (base.onPlacement pointer hLive).kind.writes
            (host.endpoint (batch.report w).1) (sigma w) (lambdas w)).StoredClaimsHold pointer
            out (host.bitPoint (batch.report w).2) (host.cyclePoint (batch.report w).2)
            (host.writePoint (batch.report w).2) (draws w) (output.point w) (output.values w)) ∧
          link.CheckedClaims opened (batch.report w).1 (batch.report w).2 out)
      (segmentErrors (Full.clog2 pointer.family.capacity)
        (((base.onPlacement pointer hLive).decodedBy pointer.toDigitPointer).canonicalDrawCount
          pointer.toDigitPointer)
        outerErr (stage.joinErrors linkError preErr afterErr) batch.err) :=
  checked_placedGfSegment base pointer hLive hPlaced records sources host link ports linkError
    agree contract linkSound batch x data start hColumns preErr afterErr hOuter hPre
    hosted opened hRead hHosts
    output.recordReadsSplit
end Placed

section Tiled

variable {O : OracleBundle} {table : O.Data → ℕ × ℕ → Bool}
  {outerSpec joinSpec bytecodeSpec : OracleProtocolSpec}
  [Choreo.HasUniformChallenges outerSpec] [Choreo.HasUniformChallenges joinSpec]
  [Choreo.HasUniformChallenges bytecodeSpec]

/-- **Soundness of the Zbc segment of a placed family with its class tiles, with the hosted
bytecode batch.** It is `checked_tiledZbcSegment` with the premise `hSplit` proved. The
bytecode batch's output language is the hosted one (`output`). The other output claims are the
hosted ones beside the record member's reads.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::Bytecode::outputs` -/
theorem checked_tiledZbcSegment_of_hosted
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
    {sigma : host.Output → Fin (Full.clog2 family.pointer.family.capacity) → F128}
    {lambdas : host.Output → Fin 5 → F128}
    {draws : (w : host.Output) → Fin (((base.onPlacedFamily family).decodedBy
      family.pointer.toDigitPointer).records family.pointer.toDigitPointer
      (base.onPlacedFamily family).kind.writes (host.endpoint (batch.report w).1) (sigma w)
      (lambdas w)).drawCount → F128}
    (output : batch.HostedOutput sigma lambdas draws) :
    Checked (segment
        (view := (base.onPlacedFamily family).decodedBy family.pointer.toDigitPointer)
        family.pointer.toDigitPointer (base.onPlacedFamily family).kind.writes host x) data
      ((∀ record < family.census.live, (records record).ProductHolds (rows record)) ∧ start)
      (fun w out =>
        (output.Rest w out ∧
          (((base.onPlacedFamily family).decodedBy family.pointer.toDigitPointer).records
            family.pointer.toDigitPointer (base.onPlacedFamily family).kind.writes
            (host.endpoint (batch.report w).1) (sigma w) (lambdas w)).StoredClaimsHold
            family.pointer out (host.bitPoint (batch.report w).2)
            (host.cyclePoint (batch.report w).2) (host.writePoint (batch.report w).2) (draws w)
            (output.point w) (output.values w)) ∧
          link.CheckedClaims opened (batch.report w).1 (batch.report w).2 out)
      (segmentErrors (Full.clog2 family.pointer.family.capacity)
        (((base.onPlacedFamily family).decodedBy family.pointer.toDigitPointer).canonicalDrawCount
          family.pointer.toDigitPointer)
        outerErr (stage.joinErrors linkError preErr afterErr) batch.err) :=
  checked_tiledZbcSegment base family records rows host link ports linkError agree contract
    linkSound batch x data start hColumns preErr afterErr hOuter hPre
    hosted opened hRead hHosts output.recordReadsSplit

/-- **Soundness of the Xgf128 segment of a placed family with its class tiles, with the hosted
bytecode batch.** It is `checked_tiledGfSegment` with the premise `hSplit` proved. The
bytecode batch's output language is the hosted one (`output`). The other output claims are the
hosted ones beside the record member's reads.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::Bytecode::outputs` -/
theorem checked_tiledGfSegment_of_hosted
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
    {sigma : host.Output → Fin (Full.clog2 family.pointer.family.capacity) → F128}
    {lambdas : host.Output → Fin 5 → F128}
    {draws : (w : host.Output) → Fin (((base.onPlacedFamily family).decodedBy
      family.pointer.toDigitPointer).records family.pointer.toDigitPointer
      (base.onPlacedFamily family).kind.writes (host.endpoint (batch.report w).1) (sigma w)
      (lambdas w)).drawCount → F128}
    (output : batch.HostedOutput sigma lambdas draws) :
    Checked (segment
        (view := (base.onPlacedFamily family).decodedBy family.pointer.toDigitPointer)
        family.pointer.toDigitPointer (base.onPlacedFamily family).kind.writes host x) data
      ((∀ record < family.census.live, GfProductHolds (sources record) (records record)) ∧
        start)
      (fun w out =>
        (output.Rest w out ∧
          (((base.onPlacedFamily family).decodedBy family.pointer.toDigitPointer).records
            family.pointer.toDigitPointer (base.onPlacedFamily family).kind.writes
            (host.endpoint (batch.report w).1) (sigma w) (lambdas w)).StoredClaimsHold
            family.pointer out (host.bitPoint (batch.report w).2)
            (host.cyclePoint (batch.report w).2) (host.writePoint (batch.report w).2) (draws w)
            (output.point w) (output.values w)) ∧
          link.CheckedClaims opened (batch.report w).1 (batch.report w).2 out)
      (segmentErrors (Full.clog2 family.pointer.family.capacity)
        (((base.onPlacedFamily family).decodedBy family.pointer.toDigitPointer).canonicalDrawCount
          family.pointer.toDigitPointer)
        outerErr (stage.joinErrors linkError preErr afterErr) batch.err) :=
  checked_tiledGfSegment base family records sources host link ports linkError agree contract
    linkSound batch x data start hColumns preErr afterErr hOuter hPre
    hosted opened hRead hHosts output.recordReadsSplit
end Tiled

end BinaryJoltQed.Piop.Binary
