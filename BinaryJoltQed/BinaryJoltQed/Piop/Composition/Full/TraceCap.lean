import BinaryJoltQed.Piop.Composition.Full.Hosted
import BinaryJoltQed.Spec.Full.Epoch1.Admission

/-!
# Premises that ask an admitted descriptor to match every raw shape

A raw shape can have any trace exponent, but an admitted descriptor has at most 32
(`ExponentRange.trace`, the bound of the Lean catalogue). Rust's decoder is stricter: it rejects
a trace exponent above 31 (`crates/binary-jolt-verifier/src/proof.rs:348`, which calls
`crates/binary-jolt-arith/src/trace_exponent.rs:48-53`, `TraceExponent::try_from`, with
`LOG_T_MAX = 31` at `crates/binary-jolt-arith/src/lib.rs:51`). Both bounds exclude 33. Two
families of premises ask for an admitted descriptor with the trace exponent of every shape they
range over, so they cannot hold.

* The premise `batch` of `fullSpanPathErrorLe_of_reduction` and `fullPathErrorLe_of_reduction`
  ranges over supported shapes. It asks, at every supported shape, that the cycle reduction's
  descriptor have the ledger's trace exponent, which is the shape's. A public shape with no add-on, no advice and trace exponent 33
  is supported at every support, so the premise fails at every support, and both theorems are
  vacuous.
* `HostLayout.logT_eq` ranges over raw shapes, with no support guard, and asks the same at
  every raw shape, so `HostLayout` has no value, and `fullHostedPathErrorLe`, `FullHostedComplete` and `FullHostedRbrKnowledgeSound` are vacuous.

`HostLayout.widths_eq` fails for a second reason, which this file does not prove: a raw shape
with `logKRam = 0` and two RAM chunks has RAM widths `[0, 0]`, while admission asks their sum to
be at least five (`ExponentRange.ram`).

## Main results

* `exists_supportedShape_logT_gt`: every support allows a shape with trace exponent 33.
* `FullProtocolParts.not_reductionBatchHasShape_of_logT`: no batch has the reduction's shape at
  a trace exponent above 32.
* `FullProtocolParts.not_forall_reductionBatchHasShape`: the premise `batch` fails at every
  support.
* `HostLayout.instIsEmpty`: no value of `HostLayout` exists.
-/

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor
open Reduce.Cycles (TableView BatchShape)
open Spec.Full.Epoch1 (Shape)

/-- A public shape with no add-on and no advice and trace exponent 33. Start from an admitted
public shape and change `logT` to 33, keeping only support: the result is supported at every
flag set but no longer admitted, since admission caps the trace exponent. -/
private theorem exists_public_logT :
    ∃ s : Shape, s.configuration = ⟨false, false, false, false, false, false⟩ ∧
      s.program.mode = .publicProgram ∧ s.advice.isSome = false ∧ s.logT = 33 := by
  obtain ⟨s, cfg, mode, advice, -⟩ :=
    Spec.Full.Epoch1.exists_admitted ⟨false, false, false, false, false, false⟩ .publicProgram
      false fun h => Bool.noConfusion h
  exact ⟨{ s with logT := 33 }, cfg, mode, advice, rfl⟩

/-- **Every support allows a shape with trace exponent 33**: a public program with no add-on
and no advice uses no feature that a flag covers. -/
theorem exists_supportedShape_logT_gt (support : SupportFlags) :
    ∃ s : Shape, SupportedShape support s ∧ 32 < s.logT := by
  obtain ⟨s, cfg, mode, advice, logT⟩ := exists_public_logT
  refine ⟨s, ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩,
    logT ▸ Nat.lt_succ_self 32⟩
  · rw [mode] at h
    cases h
  · rw [advice] at h
    cases h
  all_goals
    rw [cfg] at h
    cases h

namespace FullProtocolParts

/-- **No batch has the reduction's shape at a trace exponent above 32.** The batch's descriptor
is admitted, so its trace exponent is at most 32, and `ReductionBatchHasShape.logT` asks it to be
the ledger's, which is the shape's.
`crates/binary-jolt-verifier/src/proof.rs::read_trace_exponent` -/
theorem not_reductionBatchHasShape_of_logT (P : FullProtocolParts) {admitted : Verifier.Admitted}
    {O : OracleBundle} (view : TableView admitted O) (shape : BatchShape admitted) {s : Shape}
    (large : 32 < s.logT) : ¬ ReductionBatchHasShape view shape (P.ledger s) (P.batches s) :=
  fun h => by
    have le : admitted.logT ≤ 32 := admitted.dims.trace.2
    rw [h.logT] at le
    exact Nat.not_le.2 large le

/-- **The premise `batch` of `fullPathErrorLe_of_reduction` fails at every support**: the
support allows a shape with trace exponent 33 (`exists_supportedShape_logT_gt`), where no batch
has the reduction's shape. -/
theorem not_forall_reductionBatchHasShape (P : FullProtocolParts) (support : SupportFlags)
    {admitted : Shape → Verifier.Admitted} {O : Shape → OracleBundle}
    (view : ∀ s, TableView (admitted s) (O s)) (shape : ∀ s, BatchShape (admitted s)) :
    ¬ ∀ s, SupportedShape support s →
      ReductionBatchHasShape (view s) (shape s) (P.ledger s) (P.batches s) := fun batch =>
  let ⟨s, supported, large⟩ := exists_supportedShape_logT_gt support
  P.not_reductionBatchHasShape_of_logT (view s) (shape s) large (batch s supported)

end FullProtocolParts

/-- **No host layout exists.** At a shape with trace exponent 33, `logT_eq` asks the admitted
descriptor of the layout to have trace exponent 33, and an admitted descriptor has at most 32.
`crates/binary-jolt-verifier/src/proof.rs::read_trace_exponent` -/
instance HostLayout.instIsEmpty : IsEmpty HostLayout where
  false L := by
    obtain ⟨s, -, -, -, logT⟩ := exists_public_logT
    have le : (L.admitted s).logT ≤ 32 := (L.admitted s).dims.trace.2
    rw [L.logT_eq, logT] at le
    exact Nat.not_succ_le_self 32 le

end BinaryJoltQed.Piop.Composition.Full
