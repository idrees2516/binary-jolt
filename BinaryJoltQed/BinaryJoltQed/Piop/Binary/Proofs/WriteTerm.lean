import BinaryJoltQed.Piop.Binary.Proofs.Component
import BinaryJoltQed.Piop.Binary.Proofs.HighIncrement

/-!
# The Xgf128 write term certifies the high increment

`memory.value` opens the high increment `IncHi` at $(r_{\mathrm{bit}}, r_5)$. Rust passes that
value to the Xgf128 record reduction as the claim $I$ of its write term. The reduction then
checks $I = \sum_i \mathrm{eq}(r_5, p_i)\, W_i(r_{\mathrm{bit}})$ through the committed digits.

This file states that check as a soundness certificate of the record phase. If the high
increment is not certified at the host's points, the record phase accepts only after a bad draw.

## Main definitions

* `BinaryHost.HighHandOver`: the host's record input carries the extension of a high increment
  table at $(r_{\mathrm{bit}}, r_5)$.

## Main statements

* `checked_recordPhase_highCertified`: with the hand-over, the record phase certifies the high
  increment at the host's points.

## What is not proved here

`HighHandOver` is a premise. It is what `memory.value` must hand over: its `IncHi` output claim
is the extension of the table its pair identity uses. No theorem yet gives that from the value
stage's output language.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open scoped ENNReal
open Interactive Interaction PFunctor OracleComp Verifier.Transcript Piop.Hosted
open Router.Slots (Checked Errors)

variable {O : OracleBundle} {view : BinaryView O}
  {outerSpec joinSpec bytecodeSpec : OracleProtocolSpec}

/-- **The value stage hands over the high increment.** The high-increment claim of the host's
record input is the extension of the table `high` at $(r_{\mathrm{bit}}, r_5)$.

How to read it: `recordInput`, `bitPoint` and `writePoint` read the reduced claims,
$r_{\mathrm{bit}}$ and $r_5$ from the join's output `z`. `high` is the high increment table of
the pair identity.

Why it is a named statement: Rust passes the value stage's `IncHi` opening on unchanged. The
statement that this opening is the extension of `high` belongs to `memory.value`.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`,
`stages/memory/value/val_evaluation.rs::RegistersValEvaluation::derive_opening_points`,
`:162` -/
def BinaryHost.HighHandOver {drawCount : ℕ}
    (host : BinaryHost view drawCount outerSpec joinSpec bytecodeSpec)
    (high : Fin 64 → Fin (2 ^ view.logT) → F128) (z : host.Joined) : Prop :=
  (host.recordInput z).highIncrement = highExtension high (host.bitPoint z) (host.writePoint z)

variable [Choreo.HasUniformChallenges outerSpec] [Choreo.HasUniformChallenges joinSpec]
  [Choreo.HasUniformChallenges bytecodeSpec] (digits : DigitPointer O view.logT)

/-- **The Xgf128 record phase certifies the high increment.** Suppose the value stage hands over
the high increment table `high`. If `high` is not certified at the host's points
$(r_{\mathrm{bit}}, r_5)$, or the join's facts `joinOk` fail, then the bytecode batch accepts
with `done` only after a bad record draw or a bad draw inside the batch.

How to read it: this is `checked_recordPhase` for the canonical reduction, with its initial
test read through the write term. The error table is that of `checked_recordPhase`.

Why each premise is there: `hKind` turns the write term on. `hHand` says the write term's claim
is the extension of `high`. `hBytecode` is the bytecode batch's certificate, as in
`checked_recordPhase`.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::prepare`,
`crates/binary-jolt-verifier/src/stages/link/binary/gf.rs::RecordReduction::new` -/
theorem checked_recordPhase_highCertified (hKind : view.kind = .gf128)
    (host : BinaryHost view (view.recordDrawCount digits view.kind.writes) outerSpec joinSpec
      bytecodeSpec)
    (data : O.Data) {joinOk : host.Joined → Prop} {done : host.Output → O.Data → Prop}
    {bytecodeErr : Errors bytecodeSpec} (y : host.Outer) (sigma : Fin view.logRecords → F128)
    (lambdas : Fin 5 → F128) (z : host.Joined) {high : Fin 64 → Fin (2 ^ view.logT) → F128}
    (hHand : host.HighHandOver high z)
    (hBytecode : ∀ draws : Fin (view.records digits view.kind.writes (host.endpoint y) sigma
        lambdas).drawCount → F128,
      Checked (host.bytecode y sigma lambdas z draws) data
        ((view.records digits view.kind.writes (host.endpoint y) sigma lambdas).inputClaim draws
            (host.recordInput z) =
          cubeSum ((view.records digits view.kind.writes (host.endpoint y) sigma lambdas).summand
            (host.bitPoint z) (host.cyclePoint z) (host.writePoint z) draws data) ∧
          joinOk z ∧ True)
        (fun w out => done w out ∧ True) bytecodeErr) :
    Checked (recordPhase digits view.kind.writes host y sigma lambdas z) data
      (view.HighCertified digits data high (host.bitPoint z) (host.writePoint z) ∧ joinOk z) done
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles _ (fun _ => bytecodeSpec)
        (fun _ => ((view.logRecords + 1 : ℕ) : ℝ≥0∞) / Fintype.card F128) fun _ =>
          bytecodeErr) := by
  refine (checked_recordPhase digits view.kind.writes host data y sigma lambdas z
    hBytecode).weaken ?_ fun _ _ h => h
  rintro ⟨hInput, hOk⟩
  refine ⟨hHand.symm.trans (hInput.2.2.1 ?_), hOk⟩
  exact (view.canonicalRecords_writes_iff digits (host.endpoint y) sigma lambdas).2 hKind

end BinaryJoltQed.Piop.Binary
