import BinaryJoltQed.Piop.Binary.Defs.Canonical
import BinaryJoltQed.Piop.Binary.Proofs.ZbcComponent
import BinaryJoltQed.Piop.Binary.Proofs.HostSteps

/-!
# The canonical record reduction: agreement, completeness and soundness

This file shows that the canonical record reduction of `Defs/Canonical.lean` leaves the caller
no choice. It then runs completeness and soundness through that reduction.

* **Agreement.** Each field of `canonicalRecords` is the view's datum: the record dimension, the
  live count, the word, the sources, the weights and the write flag (`canonicalRecords_sources`
  and its siblings). The live indicator is the class tiles' (`canonicalRecords_liveIndicator`).
  Digits that encode the view's pointers read $\mathrm{eq}(r, p_i)$
  (`canonicalRecords_digitProduct`). On typed records the word is the complementary word for
  Zbc and the high increment for Xgf128 (`canonicalRecords_word_carryless`,
  `canonicalRecords_word_gf`).
* **Completeness** (`binary_complete`). Take data that satisfies the component's relation. Then
  four checks pass for every challenge: the product zero-check, the gather residual, the
  canonical record reduction with the honest claims `honestClaims`, and the packed read.
* **Soundness.** The record draw of the canonical reduction has error $(m + 1)/q$
  (`canonicalRecords_round_by_round_sound`). A true input binds the Xgf128 high increment to the
  committed word (`highIncrement_of_inputLanguage`). Run the segment with the canonical
  reduction. A live record that breaks its typed product relation then passes only after a bad
  draw: `checked_canonicalZbcSegment` for Zbc, `checked_canonicalGfSegment` for Xgf128.
* **The premises of the two canonical theorems**, and what discharges each.
  * `link`, `agree`, `contract`, `linkSound`: the host's router steps run the configured cycle
    join, which is sound (`configured_round_by_round_sound`). The join's openings check its
    output claims later.
    `crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles`.
  * `batch`: the `memory.bytecode` batch with the record member, sound by its own field. It
    meets the segment's bytecode premise (`BinaryHost.BytecodeBatch.checked_of_input`).
    `crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::prepare`.
  * `hOuter`: the outer batch's product zero-check (`BinaryHost.OuterSound`).
    `crates/binary-jolt-verifier/src/stages/hosted/gf.rs::ProductHost`.
  * `ports`: the memory claim and the increment claims that the bridge sends after the gather
    residual (`BinaryHost.CycleJoin.PortExit`). Without ported providers there are none
    (`BinaryHost.CycleJoin.noPorts`).
    `crates/binary-jolt-verifier/src/bitz/bridge/ports/prefix.rs::PortExit::trace`.
  * `hPre`: the slot batch and the split before the join carry the gather residual into the
    join's input. The join takes the gather residual plus the port exit's claims. So a nonzero
    residual makes the join's input or a port exit claim false
    (`BinaryHost.CycleJoin.PreSound`).
    `crates/binary-jolt-verifier/src/verifier/lanes.rs::PrefixContinuation::traced`.
  * `hDecoded`: the view's pointers are the cycles the digits decode to
    (`BinaryView.PointerDecoded`). No verifier stage checks it. It fixes what the relation
    means, and the view `decodedBy` meets it (`BinaryView.pointerDecoded_decodedBy`).
  * `hosted`, `opened`, `hRead`, `hHosts`: the segment checks the port exit's claims itself
    (`checked_segment_checkingPorts`). `memory.read` checks the memory claim inside the step
    after the join (`BinaryHost.CycleJoin.PortExit.ReadChecksMemory`), and the port families of
    the bytecode batch check the increment claims (`BinaryHost.BytecodeBatch.HostsPorts`).
    `hosted` and `opened` are the claims that the step after the join hands to the batch and to
    the openings. Neither premise is proved for the host's steps.
    `crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamReadPorts::read_memory`,
    `batch/pipeline.rs::PortBatchInputs::new`.
  * The final claims hand three claims to the openings
    (`BinaryHost.CycleJoin.CheckedClaims`): the join's output claims, `opened` and the packed
    claim. The join's openings check its output claims, and the packed opening checks the
    packed claim.
    `crates/binary-jolt-verifier/src/stages/link/binary/gf.rs::packed_claim`.
  The reduced claims of the join need no premise. The record draw checks them against the
  committed digits and words, wherever they come from.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open scoped ENNReal
open Interactive Verifier.Transcript Piop.Hosted
open Integer (cubeWeight multilinearAt)
open Integer.Bridge (wordBits)
open VirtualOperands (SourceId)
open Router.Slots (Checked Errors)
open Constraints.Run (CarrylessRecord CarrylessRow GfRecord GfSources GfProductHolds
  gfSourceOrder)

variable {O : OracleBundle}

namespace BinaryView

variable (view : BinaryView O) (digits : DigitPointer O view.logT)
  (rho sigma : Fin view.logRecords → F128) (lambdas : Fin 5 → F128)

/-! ## Agreement with the view -/

/-- The canonical reduction runs over the view's trace exponent. -/
@[simp] theorem canonicalRecords_logT :
    (view.canonicalRecords digits rho sigma lambdas).logT = view.logT := rfl

/-- The canonical reduction runs over the view's record dimension. -/
@[simp] theorem canonicalRecords_logRecords :
    (view.canonicalRecords digits rho sigma lambdas).logRecords = view.logRecords := rfl

/-- The canonical reduction's live count is the view's. -/
@[simp] theorem canonicalRecords_live :
    (view.canonicalRecords digits rho sigma lambdas).live = view.live := rfl

/-- The canonical reduction reads the committed digits of the record pointers. -/
@[simp] theorem canonicalRecords_pointer :
    (view.canonicalRecords digits rho sigma lambdas).pointer = digits := rfl

/-- The canonical reduction's word is the view's committed word. -/
@[simp] theorem canonicalRecords_word :
    (view.canonicalRecords digits rho sigma lambdas).word = view.committed := rfl

/-- **The canonical sources are the kind's gather sources**, in wire order.
`crates/binary-jolt-verifier/src/bitz/bridge/gf.rs::sources` -/
@[simp] theorem canonicalRecords_sources :
    (view.canonicalRecords digits rho sigma lambdas).sources = view.kind.sources := rfl

/-- **The canonical weight of each source is its gather weight** at $(\rho, \sigma, \lambda)$.
Its product claims read the kind's role tables.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::prepare`
(`Omega::add_scaled`) -/
@[simp] theorem canonicalRecords_weight :
    (view.canonicalRecords digits rho sigma lambdas).weight = view.gatherWeight rho sigma lambdas :=
  rfl

/-- The canonical write flag is the kind's. -/
@[simp] theorem canonicalRecords_writes :
    (view.canonicalRecords digits rho sigma lambdas).writes = view.kind.writes := rfl

/-- **The canonical reduction has the write term exactly for Xgf128.**
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::prepare` -/
theorem canonicalRecords_writes_iff :
    (view.canonicalRecords digits rho sigma lambdas).writes = true ↔ view.kind = .gf128 := by
  show view.kind.writes = true ↔ view.kind = .gf128
  cases view.kind <;> simp [BinaryKind.writes]

/-- The canonical draw count is the count of the component's segment. -/
theorem canonicalRecords_drawCount :
    (view.canonicalRecords digits rho sigma lambdas).drawCount = view.canonicalDrawCount digits :=
  rfl

/-- **The live indicator is the class tiles'**: record $i$ is live exactly when the public tiles
give it a class.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::register` -/
theorem canonicalRecords_liveIndicator (record : ℕ) :
    (view.canonicalRecords digits rho sigma lambdas).liveIndicator record =
      if (view.classOf record).isSome then 1 else 0 :=
  ite_congr (propext (view.classOf_isSome record).symm) (fun _ => rfl) fun _ => rfl

/-- **Digits that encode the view's pointers read the pointer factor**: the product of the
direct reads of record $i$ at a point $r$ is $\mathrm{eq}(r, p_i)$.

Why the premise is there: `hEncodes` is the third part of the component's relation. Without it
the digits could name other cycles than the view's pointers. -/
theorem canonicalRecords_digitProduct (data : O.Data)
    (hEncodes : digits.Encodes data view.logRecords (view.pointer data))
    (point : Fin view.logT → F128) (record : ℕ) (hRecord : record < 2 ^ view.logRecords) :
    (view.canonicalRecords digits rho sigma lambdas).pointer.digitProduct data point record =
      cubeWeight point (view.pointer data record) :=
  digits.digitProduct_of_encodes data view.logRecords (view.pointer data) hEncodes point record
    hRecord

/-- **The canonical Zbc reduction**: it reads the five Zbc sources in wire order and has no
write term.
`crates/binary-jolt-verifier/src/bitz/bridge/gf.rs::ZBC_SOURCES` -/
theorem canonicalRecords_carryless (hKind : view.kind = .carryless) :
    (view.canonicalRecords digits rho sigma lambdas).sources =
        [.rs1Value, .rs2Value, .rdOut, .advice, .imm] ∧
      (view.canonicalRecords digits rho sigma lambdas).writes = false := by
  rw [canonicalRecords_sources, canonicalRecords_writes, hKind]
  exact ⟨rfl, rfl⟩

/-- **The canonical Xgf128 reduction**: it reads the nine record sources in wire order and has
the write term.
`crates/binary-jolt-verifier/src/bitz/bridge/gf.rs::SOURCES` -/
theorem canonicalRecords_gf128 (hKind : view.kind = .gf128) :
    (view.canonicalRecords digits rho sigma lambdas).sources = gfSourceOrder.map gfSourceId ∧
      (view.canonicalRecords digits rho sigma lambdas).writes = true := by
  rw [canonicalRecords_sources, canonicalRecords_writes, hKind]
  exact ⟨rfl, rfl⟩

/-- **On a typed Zbc record the canonical word is its complementary word.**

Why the premise is there: `CarrylessColumns` is the dictionary between the view's columns and
the typed record. -/
theorem canonicalRecords_word_carryless {data : O.Data} {record : ℕ} {r : CarrylessRecord}
    {row : CarrylessRow} (hColumns : view.CarrylessColumns data record r row) :
    (view.canonicalRecords digits rho sigma lambdas).word data record = bitColumn r.complement :=
  hColumns.committed

/-- **On a typed Xgf128 record the canonical word is its high increment.**

Why the premise is there: `GfColumns` is the dictionary between the view's columns and the
typed record. -/
theorem canonicalRecords_word_gf {data : O.Data} {record : ℕ} {r : GfRecord} {s : GfSources}
    (hColumns : view.GfColumns data record r s) :
    (view.canonicalRecords digits rho sigma lambdas).word data record =
      bitColumn r.highIncrement := hColumns.committed

/-- **Zbc drops the high increment**: its reduced claims carry zero there. -/
theorem recordClaims_highIncrement_carryless (hKind : view.kind = .carryless)
    (pushed : Fin view.kind.sources.length → F128) (count highIncrement : F128) :
    (view.recordClaims pushed count highIncrement).highIncrement = 0 := by
  show (if view.kind.writes then highIncrement else 0) = 0
  simp [hKind, BinaryKind.writes]

/-- **Xgf128 keeps the high increment** that `memory.value` reports. -/
theorem recordClaims_highIncrement_gf (hKind : view.kind = .gf128)
    (pushed : Fin view.kind.sources.length → F128) (count highIncrement : F128) :
    (view.recordClaims pushed count highIncrement).highIncrement = highIncrement := by
  show (if view.kind.writes then highIncrement else 0) = highIncrement
  simp [hKind, BinaryKind.writes]

/-! ## Completeness -/

/-- **The honest claims are the honest stage outputs** for the view's pointers: on data that
satisfies the component's relation, they lie in the canonical reduction's trace language. -/
theorem honestClaims_mem_traceLanguage (data : O.Data) (hRelation : view.Relation digits data)
    (bitPoint : Fin wordBits → F128) (cyclePoint writePoint : Fin view.logT → F128) :
    (view.honestClaims rho sigma lambdas bitPoint cyclePoint writePoint data, data) ∈
      (view.canonicalRecords digits rho sigma lambdas).traceLanguage bitPoint cyclePoint
        writePoint fun data => view.pointer data := by
  obtain ⟨-, -, hEncodes, hDead⟩ := hRelation
  simp only [RecordReduction.traceLanguage]
  exact ⟨hEncodes, hDead, fun _ => rfl, rfl, fun hWrites => ite_eq_left hWrites⟩

/-- **The packed read opens the committed part**: its true value is $\tilde H(\rho)$, the honest
fourth output of the product zero-check.
`crates/binary-jolt-verifier/src/stages/link/binary/gf.rs::packed_claim` -/
theorem packedRead_eq_output (data : O.Data) :
    view.packedRead data rho = productOutputs view data rho 3 := by
  show _ = multilinearAt rho (view.recordTable (view.high data))
  simp only [multilinearAt, recordTable]
  rw [Fin.sum_univ_eq_sum_range (fun i => cubeWeight rho i * view.high data i)]
  rfl

/-- **Completeness of the binary component over the canonical reduction.** On data that
satisfies the component's relation, for every challenge:

* the product zero-check sums to zero at every zero-check point `zeroPoint`;
* the gather residual is zero when the product claims are the honest outputs at $\rho$;
* the canonical record reduction's input claim from the honest claims is its cube sum;
* the packed read is the honest fourth output $\tilde H(\rho)$.

How to read it: Rust draws three points of $m$ coordinates. `zeroPoint` comes before the outer
batch. The product endpoint `rho` comes from its rounds. The membership point `tau` comes from the
gather phase. `bitPoint`, `cyclePoint` and `writePoint` are $r_{\mathrm{bit}}$, $r_3$ and $r_5$.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::prepare` -/
theorem binary_complete (data : O.Data) (hRelation : view.Relation digits data)
    (zeroPoint tau : Fin view.logRecords → F128) (bitPoint : Fin wordBits → F128)
    (cyclePoint writePoint : Fin view.logT → F128)
    (draws : Fin (view.canonicalRecords digits rho tau lambdas).drawCount → F128) :
    cubeSum (productPolynomial view zeroPoint data) = 0 ∧
      view.gatherResidual rho tau (productOutputs view data rho) lambdas data = 0 ∧
      (view.canonicalRecords digits rho tau lambdas).inputClaim draws
          (view.honestClaims rho tau lambdas bitPoint cyclePoint writePoint data) =
        cubeSum ((view.canonicalRecords digits rho tau lambdas).summand bitPoint cyclePoint
          writePoint draws data) ∧
      view.packedRead data rho = productOutputs view data rho 3 := by
  obtain ⟨hZero, -, hGather, hRecord⟩ := view.segment_claims_complete digits view.kind.writes data
    hRelation zeroPoint rho tau lambdas _ bitPoint cyclePoint writePoint
    (view.honestClaims_mem_traceLanguage digits rho tau lambdas data hRelation bitPoint cyclePoint
      writePoint) draws
  exact ⟨hZero, hGather, hRecord, view.packedRead_eq_output rho data⟩

/-! ## Soundness -/

/-- **Round-by-round soundness of the canonical record draw**, with error $(m + 1)/q$. -/
theorem canonicalRecords_round_by_round_sound (bitPoint : Fin wordBits → F128)
    (cyclePoint writePoint : Fin view.logT → F128) :
    (Choreo.oracleVerifier (view.canonicalRecords digits rho sigma lambdas).reduce).rbrSoundness
      ((view.canonicalRecords digits rho sigma lambdas).inputLanguage bitPoint cyclePoint
        writePoint)
      ((view.canonicalRecords digits rho sigma lambdas).outputLanguage bitPoint cyclePoint
        writePoint)
      (view.canonicalRecords digits rho sigma lambdas).rbrError :=
  (view.canonicalRecords digits rho sigma lambdas).reduce_round_by_round_sound bitPoint cyclePoint
    writePoint

/-- **A true input binds the Xgf128 high increment**: the claim that `memory.value` reports is
the committed word read through the digits at $(r_{\mathrm{bit}}, r_5)$.

Why the premises are there: `hKind` turns the write term on. `hInput` is the input language
that the canonical record draw checks. -/
theorem highIncrement_of_inputLanguage (hKind : view.kind = .gf128)
    {bitPoint : Fin wordBits → F128} {cyclePoint writePoint : Fin view.logT → F128}
    {pushed : Fin view.kind.sources.length → F128} {count highIncrement : F128} {data : O.Data}
    (hInput : (view.recordClaims pushed count highIncrement, data) ∈
      (view.canonicalRecords digits rho sigma lambdas).inputLanguage bitPoint cyclePoint
        writePoint) :
    highIncrement = ∑ record : Fin (2 ^ view.logRecords),
      digits.digitProduct data writePoint record *
        RecordReduction.bitWeight (view.committed data) bitPoint record := by
  obtain ⟨-, -, hHigh, -⟩ := hInput
  exact (view.recordClaims_highIncrement_gf hKind pushed count highIncrement).symm.trans
    (hHigh ((view.canonicalRecords_writes_iff digits rho sigma lambdas).2 hKind))

/-- **The component's relation gives the typed Xgf128 relation.** Take an Xgf128 view whose
columns at each live record are a typed record and its sources. If the component's relation
holds, every live record satisfies the field product equation.

Why each premise is there. `hKind` selects the Xgf128 roles. `hColumns` says the columns are
the typed words, which `residual_eq_zero_iff_gfProductHolds` needs. `GfColumns.of_honest` shows
that honest rows satisfy it.
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::terminal` -/
theorem gfHolds_of_relation (hKind : view.kind = .gf128) (data : O.Data)
    (records : ℕ → GfRecord) (sources : ℕ → GfSources)
    (hColumns : ∀ record < view.live,
      view.GfColumns data record (records record) (sources record))
    (hRelation : view.Relation digits data) :
    ∀ record < view.live, GfProductHolds (sources record) (records record) := fun record hLive =>
  (view.residual_eq_zero_iff_gfProductHolds data record _ _ hKind (hColumns record hLive)).mp
    (hRelation.1 record (lt_of_lt_of_le hLive view.live_le))

end BinaryView

section Segment

variable {view : BinaryView O} (digits : DigitPointer O view.logT)
  {outerSpec joinSpec bytecodeSpec : OracleProtocolSpec}
  [Choreo.HasUniformChallenges outerSpec] [Choreo.HasUniformChallenges joinSpec]
  [Choreo.HasUniformChallenges bytecodeSpec]

/-- **Soundness of the Zbc segment over the canonical reduction.** Take a Zbc view whose columns
at each live record are a typed record and its row. Run the segment with the canonical record
reduction. Suppose some live record breaks the carry-less product equation. Then the bytecode
batch's final claims hold on an accepting run only after a bad draw. Those claims are its
output claims and the claims it hands to the openings
(`BinaryHost.CycleJoin.CheckedClaims`).

How to read it: the premises are listed in the module docstring, with what discharges each.
`hKind` and `hColumns` turn the component's relation into the typed relation
(`zbcHolds_of_relation`).
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::prepare` -/
theorem checked_canonicalZbcSegment (hKind : view.kind = .carryless)
    (records : ℕ → CarrylessRecord) (rows : ℕ → CarrylessRow)
    {preSpec afterSpec : OracleProtocolSpec}
    [Choreo.HasUniformChallenges preSpec] [Choreo.HasUniformChallenges afterSpec]
    {stage : CycleStage O}
    (host : BinaryHost view (view.canonicalDrawCount digits) outerSpec
      (stage.joinSpec preSpec afterSpec) bytecodeSpec)
    (link : host.CycleJoin stage) (ports : link.PortExit) (linkError : ℝ≥0∞)
    (agree : stage.batch.TerminalAgrees) (contract : stage.native.OutputContract)
    (linkSound : Router.Cycles.LinkPhaseSound linkError stage.phase stage.native stage.hosted)
    (batch : host.BytecodeBatch digits view.kind.writes)
    (x : host.Input) (data : O.Data) (start : Prop)
    (hColumns : ∀ record < view.live,
      view.CarrylessColumns data record (records record) (rows record))
    {outerOk : host.Outer → Prop} {outerErr : Errors outerSpec}
    (preErr : Errors preSpec) (afterErr : Errors afterSpec)
    (hOuter : host.OuterSound x data start outerOk outerErr)
    (hDecoded : view.PointerDecoded digits)
    (hPre : link.PreSound ports digits data outerOk preErr)
    (hosted opened : host.Joined → O.Data → Prop)
    (hRead : ports.ReadChecksMemory afterErr fun z d => hosted z d ∧ opened z d)
    (hHosts : batch.HostsPorts ports hosted) :
    Checked (segment digits view.kind.writes host x) data
      ((∀ record < view.live, (records record).ProductHolds (rows record)) ∧ start)
      (batch.Done (link.CheckedClaims opened))
      (segmentErrors view.logRecords (view.canonicalDrawCount digits)
        outerErr (stage.joinErrors linkError preErr afterErr) batch.err) :=
  (checked_segment_checkingPorts (digits := digits) (writes := view.kind.writes) link ports
    linkError agree contract linkSound batch hosted opened x data start preErr afterErr hOuter
    hDecoded hPre hRead hHosts).weaken
    (fun h => ⟨view.zbcHolds_of_relation hKind digits data records rows hColumns h.1, h.2⟩)
    fun _ _ h => h

/-- **Soundness of the Xgf128 segment over the canonical reduction.** Take an Xgf128 view whose
columns at each live record are a typed record and its sources. Run the segment with the
canonical record reduction. Suppose some live record breaks the field product equation. Then
the bytecode batch's final claims hold on an accepting run only after a bad draw. Those claims
are its output claims and the claims it hands to the openings
(`BinaryHost.CycleJoin.CheckedClaims`).

How to read it: the premises are listed in the module docstring, with what discharges each.
The record draw binds the high increment to the committed word read at $r_5$
(`highIncrement_of_inputLanguage`). So the theorem holds wherever the high increment and $r_5$
come from. In Rust they come from `memory.value`.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::prepare`,
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`,
`crates/binary-jolt-verifier/src/stages/memory/value/verify.rs::Output::r_5` -/
theorem checked_canonicalGfSegment (hKind : view.kind = .gf128)
    (records : ℕ → GfRecord) (sources : ℕ → GfSources)
    {preSpec afterSpec : OracleProtocolSpec}
    [Choreo.HasUniformChallenges preSpec] [Choreo.HasUniformChallenges afterSpec]
    {stage : CycleStage O}
    (host : BinaryHost view (view.canonicalDrawCount digits) outerSpec
      (stage.joinSpec preSpec afterSpec) bytecodeSpec)
    (link : host.CycleJoin stage) (ports : link.PortExit) (linkError : ℝ≥0∞)
    (agree : stage.batch.TerminalAgrees) (contract : stage.native.OutputContract)
    (linkSound : Router.Cycles.LinkPhaseSound linkError stage.phase stage.native stage.hosted)
    (batch : host.BytecodeBatch digits view.kind.writes)
    (x : host.Input) (data : O.Data) (start : Prop)
    (hColumns : ∀ record < view.live,
      view.GfColumns data record (records record) (sources record))
    {outerOk : host.Outer → Prop} {outerErr : Errors outerSpec}
    (preErr : Errors preSpec) (afterErr : Errors afterSpec)
    (hOuter : host.OuterSound x data start outerOk outerErr)
    (hDecoded : view.PointerDecoded digits)
    (hPre : link.PreSound ports digits data outerOk preErr)
    (hosted opened : host.Joined → O.Data → Prop)
    (hRead : ports.ReadChecksMemory afterErr fun z d => hosted z d ∧ opened z d)
    (hHosts : batch.HostsPorts ports hosted) :
    Checked (segment digits view.kind.writes host x) data
      ((∀ record < view.live, GfProductHolds (sources record) (records record)) ∧ start)
      (batch.Done (link.CheckedClaims opened))
      (segmentErrors view.logRecords (view.canonicalDrawCount digits)
        outerErr (stage.joinErrors linkError preErr afterErr) batch.err) :=
  (checked_segment_checkingPorts (digits := digits) (writes := view.kind.writes) link ports
    linkError agree contract linkSound batch hosted opened x data start preErr afterErr hOuter
    hDecoded hPre hRead hHosts).weaken
    (fun h => ⟨view.gfHolds_of_relation digits hKind data records sources hColumns h.1, h.2⟩)
    fun _ _ h => h

end Segment

end BinaryJoltQed.Piop.Binary
