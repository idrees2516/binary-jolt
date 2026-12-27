import BinaryJoltQed.Piop.Binary.Proofs.HostSteps
import BinaryJoltQed.Piop.Binary.Proofs.RecordReads
import BinaryJoltQed.Piop.Binary.Proofs.PointerCapacity

/-!
# The bytecode batch's record reads as the stored pointer's tensor claims

The `memory.bytecode` batch ends with the record member's reported reads. Its output claims say
those reads are true: each is the extension of its read table at the member's final point
(`RecordReduction.ReadsHold`). For a stored pointer, every read except the word read is a read
of the pointer. So the batch's output claims are the stored pointer's tensor claims
(`RecordReduction.ReadClaimsHold`), which the cycle reduction checks.

`BinaryHost.BytecodeBatch` leaves its output claims abstract. `BinaryHost.BytecodeBatch.RecordReadsSplit`
names the record member's part of them. The hosted batch has this form: its output language
asks each member's reported outputs to be the member's outputs at its window point
(`hostOutputLanguage`).

## Main definitions

* `BinaryHost.BytecodeBatch.RecordReadsSplit`: the batch's output claims split into the record
  member's reads and the other claims.

## Main statements

* `BinaryHost.BytecodeBatch.done_iff_readClaimsHold`: for a stored pointer, the batch's final
  claims hold exactly when the other claims, the tensor claims and the carried claims hold.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive Verifier.Transcript Piop.Hosted
open Router.Slots (Checked Errors)

variable {O : OracleBundle} {view : BinaryView O} {outerSpec joinSpec bytecodeSpec : OracleProtocolSpec}
  [Choreo.HasUniformChallenges bytecodeSpec]

section Split

variable {digits : DigitPointer O view.logT} {writes : Bool}
  {host : BinaryHost view (view.recordDrawCount digits writes) outerSpec joinSpec bytecodeSpec}
  (batch : host.BytecodeBatch digits writes)

/-- **The record member's reads among the bytecode batch's output claims.** A true output claim
is a true read claim of the record member plus the other claims `Rest`.

How to read it: for each output `w`, `sigma w` and `lambdas w` are the gather draw, `draws w`
the record draw, `point w` the member's final point and `values w` its reported reads.
`report w` gives the outer output and the join's output. The record member at `w` is
`view.records digits writes` at the outer endpoint and the gather draw. Its reads are at the
join's points.

Why it holds: the batch's output keeps the draws and the reads, so they are functions of `w`.
Rust's hosted batch appends each member's outputs to the transcript and defers them to the
openings. The hosted output language asks each to be the member's output at its point.
`crates/binary-jolt-verifier/src/stages/engine.rs::verify`,
`crates/binary-jolt-verifier/src/stages/mod.rs::append_output_values`,
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::prepare` -/
def BinaryHost.BytecodeBatch.RecordReadsSplit (Rest : host.Output → O.Data → Prop)
    (sigma : host.Output → Fin view.logRecords → F128) (lambdas : host.Output → Fin 5 → F128)
    (draws : (w : host.Output) → Fin (view.records digits writes (host.endpoint (batch.report w).1)
      (sigma w) (lambdas w)).drawCount → F128)
    (point : host.Output → Fin view.logRecords → F128)
    (values : (w : host.Output) → Fin (view.records digits writes (host.endpoint (batch.report w).1)
      (sigma w) (lambdas w)).readCount → F128) : Prop :=
  ∀ w (out : O.Data), (w, out) ∈ batch.outputLanguage ↔ Rest w out ∧
    (view.records digits writes (host.endpoint (batch.report w).1) (sigma w) (lambdas w)).ReadsHold
      out (host.bitPoint (batch.report w).2) (host.cyclePoint (batch.report w).2)
      (host.writePoint (batch.report w).2) (draws w) (point w) (values w)

end Split

namespace BinaryHost.BytecodeBatch

variable {writes : Bool} (pointer : CommittedPointer O view.logT)
  {host : BinaryHost view (view.recordDrawCount pointer.toDigitPointer writes) outerSpec joinSpec
    bytecodeSpec}
  {batch : host.BytecodeBatch pointer.toDigitPointer writes}
  {placement : Full.Placement} {logKRam logKBytecode : ℕ} {entries : Full.Epoch1.RecordEntries}
  {gf : Bool} {Rest : host.Output → O.Data → Prop} {sigma : host.Output → Fin view.logRecords → F128}
  {lambdas : host.Output → Fin 5 → F128}
  {draws : (w : host.Output) → Fin (view.records pointer.toDigitPointer writes
    (host.endpoint (batch.report w).1) (sigma w) (lambdas w)).drawCount → F128}
  {point : host.Output → Fin view.logRecords → F128}
  {values : (w : host.Output) → Fin (view.records pointer.toDigitPointer writes
    (host.endpoint (batch.report w).1) (sigma w) (lambdas w)).readCount → F128}

/-- **For a stored pointer, the bytecode batch's final claims are the stored pointer's tensor
claims**, with the other output claims and the carried claims.

How to read it: `Done` asks the output claims and the carried claims. The output claims are
`Rest` and the record member's `ReadsHold`. For the stored pointer, `ReadsHold` is
`ReadClaimsHold` (`RecordReduction.readsHold_iff_readClaimsHold`). The member's reads are the
direct, mirrored and padding reads of the pointer, the direct reads at $r_5$ with the write
term, and the word read.

Why the premises: `hPlaced` gives a positive capacity. `hRounds` says the view's record
dimension is $\lceil \log_2 B \rceil$, the length that Rust's `RecordPieces::new` accepts.
The view fixes its record dimension, so this premise stays.
`crates/binary-jolt-verifier/src/stages/link/binary.rs::BinaryRecordShape::read_claims`,
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/pieces.rs::RecordPieces::new` -/
theorem done_iff_readClaimsHold
    (hSplit : batch.RecordReadsSplit Rest sigma lambdas draws point values)
    (hPlaced : Full.Epoch1.binaryRectsOf placement view.logT logKRam logKBytecode entries gf =
      some (pointer.family, pointer.rects))
    (hRounds : view.logRecords = Full.clog2 pointer.family.capacity)
    (carried : host.Outer → host.Joined → O.Data → Prop) (w : host.Output) (out : O.Data) :
    batch.Done carried w out ↔
      (Rest w out ∧
        (view.records pointer.toDigitPointer writes (host.endpoint (batch.report w).1)
          (sigma w) (lambdas w)).ReadClaimsHold pointer out
          (host.bitPoint (batch.report w).2) (host.cyclePoint (batch.report w).2)
          (host.writePoint (batch.report w).2) (draws w) (point w) (values w)) ∧
        carried (batch.report w).1 (batch.report w).2 out := by
  rw [BinaryHost.BytecodeBatch.Done, hSplit]
  exact and_congr_left' (and_congr_right' (RecordReduction.readsHold_iff_readClaimsHold
    (view.records pointer.toDigitPointer writes (host.endpoint (batch.report w).1)
      (sigma w) (lambdas w))
    out _ _ _ (draws w) pointer rfl (pointer.capacity_pos_of_binaryRectsOf hPlaced) hRounds
    (point w) (values w)))

end BinaryHost.BytecodeBatch

end BinaryJoltQed.Piop.Binary
