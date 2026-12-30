import BinaryJoltQed.Piop.Hosted.Defs.Protocol
import BinaryJoltQed.Piop.Integer.Bridge.Defs.Records
import BinaryJoltQed.Piop.Integer.Bridge.Defs.Replay
import BinaryJoltQed.Piop.Integer.Defs.Cycle
import BinaryJoltQed.Piop.Integer.Defs.SparseBatch
import BinaryJoltQed.Piop.Integer.Defs.Stage
import BinaryJoltQed.Piop.Integer.Records.Defs.Protocol

/-!
# From the front's claims to the sparse checks and record draws

The sparse prologue and the coverage and preparation phases replay their draws. The routing of
the front's claims into the prologue and the outer batch's integer members are in
`Piop/Integer/Defs/SparseBatch.lean`.

## Main definitions

* `runSparse`, `runCoverage` and `runPreparation` replay the three sets of draws.
* `runEmptyCoverage` and `runEmptyPreparation` check the two empty cases.

## Main results

The statements are in `Piop/Integer/PhaseStatements.lean`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Integer

open Interactive Hosted Records Bridge Verifier.Transcript

-- keep: (b) a phase nonce at the exclusive bound is a wire error.
example : phaseNonce 4 (some 512) = .fail (.wire .proofShape) := by rfl

/-- Draw each comparison, decoder and sign extension at its declared vector lengths.
The verifier draws the auxiliary coefficients last.
`crates/binary-jolt-verifier/src/bitz/sparse.rs::SparsePrologue::verify` -/
def runSparse (shape : SparseShape) (nonce : Option UInt64) :
    FS ReplayFailure (Fin shape.drawCount → F128) := do
  let check : FS ReplayFailure Unit :=
    if shape.prologueLoss = 0 then
      if nonce.isSome then failWith (.wire .proofShape) else pure ()
    else phaseNonce shape.prologueLoss nonce
  check
  drawGrouped shape.drawLengths (by
    have total := shape.drawLengths_sum
    rw [List.sum_eq_foldr] at total
    exact total)

/-- The stream validates the nonce before the duplex absorbs the raw sparse tag.
Only a nonzero loss requires the tag.
`crates/binary-jolt-verifier/src/verifier/outer.rs::verify_outer_stream`,
`crates/binary-jolt-verifier/src/bitz/sparse.rs::PROLOGUE_TAG`,
`crates/binary-jolt-verifier/src/bitz/sparse.rs::SparsePrologue::verify` -/
def runSparseDuplex (shape : SparseShape) (nonce : Option UInt64) (duplex : Duplex) :=
  match runSparse shape nonce with
  | .fail error => Except.error (Failure.stage error)
  | program => program.runDuplex
      (if shape.prologueLoss = 0 then duplex else duplex.absorb "bitz.sparse.hosted.v1".toUTF8)

variable {bundle : OracleBundle} (view : BridgeView bundle)

/-- Draw the membership point and derive both public membership values.
The verifier draws one coefficient for every registered claim.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs::RegisteredCoverage::register` -/
def runCoverage (values : Fin view.registration.endpointCount → F128) (nonce : Option UInt64) :
    FS ReplayFailure (CoverageOutput view.logRecords view.sourceCount
      view.registration.endpointCount) := do
  phaseNonce view.logRecords nonce
  let point ← drawRoundPoint view.logRecords
  let coefficients ← drawRoundPoint (view.registration.endpointCount + 2)
  pure ⟨point, coefficients, gatherValue view.registration view.live point coefficients values⟩

/-- Check and absorb the count before drawing the pointer, mirror and read coefficients.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs::RegisteredCoverage::prepare` -/
def runPreparation (certificate : PointerCertificateView view) {readCount : ℕ}
    (input : RecordPreparationInput view.sourceCount readCount) (contribution : F128)
    (nonce : Option UInt64) :
    FS ReplayFailure (RecordPreparation view certificate readCount) := do
  unless contribution + input.otherCounts = input.advice do failWith (.check "advice coverage")
  absorbMsg (.fields #[contribution])
  phaseNonce (view.logRecords + 3) nonce
  let pointer ← drawRoundPoint (pointerDrawCount view certificate)
  let reads ← drawRoundPoint readCount
  pure ⟨contribution, pointer, reads⟩

/-- Without an M table there is no source for a native endpoint. -/
def runEmptyCoverage (endpointCount : ℕ) : FS ReplayFailure Unit := do
  unless endpointCount = 0 do failWith (.check "native endpoints require a live M table")

/-- Even without a gather, the other counts must account for the entire advice value.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles` -/
def runEmptyPreparation {sourceCount readCount : ℕ}
    (input : RecordPreparationInput sourceCount readCount) : FS ReplayFailure Unit := do
  unless 0 + input.otherCounts = input.advice do failWith (.check "advice coverage")

/-- **The integer members attached to one native batch.** The empty case covers the
ordinary router without a gather and the bytecode batch without an M table. A single
record still contributes a member, even though its window has length zero.
`crates/binary-jolt-verifier/src/hosting.rs::Hosting::before_bigint_records` -/
inductive IntegerMembers {nativeShape : NativeShape} (native : NativePart bundle nativeShape) :
    {shapes : List MemberShape} → HostedMembers bundle shapes → Prop where
  /-- No live arithmetic member. -/
  | absent : IntegerMembers native noMembers
  /-- The outer batch, with the sparse and auxiliary members in prologue order. -/
  | outer (shape : SparseShape) (input : PrologueInput shape)
      (sources : bundle.Data → SparseSources shape) (draws : Fin shape.drawCount → F128)
      (batch : SparseBatch bundle) (valid : shape.WellFormed)
      (represents : batch.Represents shape input sources draws) :
      IntegerMembers native batch.members
  /-- The cycle gather reuses the native values at the same point. -/
  | cycles (bridge : BridgeView bundle) (plan : CyclePlan bridge)
      (weights : Fin bridge.sourceCount → Fin (2 ^ bridge.logRecords) → Fin (2 ^ wordBits) → F128)
      (pending : PendingCycleClaim bridge.sourceCount)
      (agrees : plan.NativeTablesAgree pending native) :
      IntegerMembers native (singleMember (plan.member weights pending))
  /-- The bytecode batch includes the record polynomial and pointer certificate. -/
  | bytecode (bridge : BridgeView bundle) (certificate : PointerCertificateView bridge)
      (weights : Fin bridge.sourceCount → Fin (2 ^ bridge.logRecords) → Fin (2 ^ wordBits) → F128)
      (bitPoint : Fin wordBits → F128) (cyclePoint : Fin bridge.logT → F128)
      (draws : Fin (pointerDrawCount bridge certificate) → F128) :
      IntegerMembers native
        (singleMember (recordMember bridge certificate weights bitPoint cyclePoint draws))

/-- The router source of a primitive M leaf. The other three kinds close through
the advice commitment or the decoder.
`crates/binary-jolt-verifier/src/bitz/leaves/source.rs::source_correspondence` -/
def RecordSource.router : RecordSource → Option CycleSource
  | .word .rs1 => some .rs1
  | .word .rs2 => some .rs2
  | .word .rd => some .rdOut
  | .flag .zeroDivisor => some .shouldBranch
  | .flag .overflow => some .jalrLowBit
  | .flag .keysDiffer => some .keysDiffer
  | .word .advice | .quotient | .gap => none

/-- Map a primitive weight from local record indices to the committed tiles.
A rank belonging to another class, or beyond the live prefix, has weight zero.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs::RegisteredCoverage::register` -/
def registeredLeafWeight (stage : IntegerStage) (piece : Fin stage.sources.pieceCount)
    (weight : Fin (2 ^ stage.plan.system.logBits) → F128)
    (rank : Fin (2 ^ view.logRecords)) (bit : Fin (2 ^ wordBits)) : F128 :=
  let entry := stage.catalogue.entry piece
  if rank.val < view.live then
    sourceSum stage.plan weight entry fun _ index column =>
      if stage.plan.rankRecord rank = some (entry.1, index) ∧ column = bit.val then 1 else 0
  else 0

end BinaryJoltQed.Piop.Integer
