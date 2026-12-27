import BinaryJoltQed.Piop.Bigint.Proofs.GatherWeight

/-!
# The record member's terminal with the registered gather weight

The terminal and member theorems of `Proofs/Terminal.lean` take the membership tensors as a
free input. Here the tensors are the ones the verifier registers for the class
(`RecordReduction.registeredMembership`). The terminal's weight is then the extension of the
registered record weight (`terminal_registered`). The terminal is still the member's summand
at the final point on honest reads (`terminal_registered_eq_eval_memberSummand`).

## Main statements

* `RecordReduction.terminal_registered`: the terminal with the registered weight's extension.
* `RecordReduction.terminal_registered_eq_eval_summand`: the terminal is the raw summand.
* `RecordReduction.terminal_registered_eq_eval_memberSummand`: the terminal is the member's
  summand.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Bigint.RecordReduction

open MvPolynomial Interactive Verifier.Transcript
open Integer (multilinearAt)
open Integer.Bridge (wordBits)

variable {O : OracleBundle} (R : RecordReduction O)

/-- **The terminal with the registered tensors**: Rust's expected final claim, with the
membership weight replaced by the extension at $\rho$ of the registered record weight.

How to read it: `gather` holds the class's registration point and gather coefficients.
`bitPoint` is the cycle's word-bit point, which Rust passes to `bigint_terminal`.
`binary-jolt-verifier/src/bitz/bridge/bigint_record.rs::BigintRecordReduction::terminal` -/
theorem terminal_registered (cycle : Fin R.logT → F128) (draws : ClassDraws R)
    (gather : GatherDraws R) (bitPoint : Fin wordBits → F128) (point : Fin R.logRecords → F128)
    (values : Fin R.outputCount → F128) :
    R.terminal cycle draws (R.registeredMembership gather draws bitPoint) point values =
      R.terminalClaim values (multilinearAt point (R.registeredRecordWeight gather draws bitPoint))
        (Integer.Records.pointEq draws.tau point) (R.mirrorConstant cycle draws.mirror) := by
  rw [terminal, R.membershipWeight_registered]

/-- **With the registered tensors the terminal is the raw record summand** at the final point,
given honest opened values. This is `terminal_eq_eval_summand` for the registered tensors.

Why the premise: `hReads` says the opened values are the honest folded reads at `point`.
`binary-jolt-verifier/src/bitz/bridge/bigint_record.rs::BigintRecordReduction::terminal` -/
theorem terminal_registered_eq_eval_summand (data : O.Data) (cycle : Fin R.logT → F128)
    (draws : ClassDraws R) (gather : GatherDraws R) (bitPoint : Fin wordBits → F128)
    (point : Fin R.logRecords → F128) (values : Fin R.outputCount → F128)
    (hReads : R.ReadsHold data cycle draws.mirror point values) :
    R.terminal cycle draws (R.registeredMembership gather draws bitPoint) point values =
      eval point (R.summand cycle draws (R.registeredMembership gather draws bitPoint) data) :=
  R.terminal_eq_eval_summand data cycle draws _ point values hReads

/-- **With the registered tensors the terminal is the member's summand** at the final point,
given honest opened values. This is `terminal_eq_eval_memberSummand` for the registered
tensors.

Why the premise: `hReads` says the opened values are the honest folded reads at `point`.
`binary-jolt-verifier/src/bitz/bridge/bigint_record.rs::BigintRecordReduction::terminal` -/
theorem terminal_registered_eq_eval_memberSummand (data : O.Data) (cycle : Fin R.logT → F128)
    (draws : ClassDraws R) (gather : GatherDraws R) (bitPoint : Fin wordBits → F128)
    (point : Fin R.logRecords → F128) (values : Fin R.outputCount → F128)
    (hReads : R.ReadsHold data cycle draws.mirror point values) :
    R.terminal cycle draws (R.registeredMembership gather draws bitPoint) point values =
      eval point ((R.member cycle draws (R.registeredMembership gather draws bitPoint)).summand
        data) :=
  R.terminal_eq_eval_memberSummand data cycle draws _ point values hReads

end BinaryJoltQed.Piop.Bigint.RecordReduction
