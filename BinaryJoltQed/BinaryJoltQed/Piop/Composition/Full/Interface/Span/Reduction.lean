import BinaryJoltQed.Piop.Composition.Full.Interface.Host.ReductionSpan
import BinaryJoltQed.Piop.Composition.Full.Interface.Span.Headline

/-!
# The span map of a wire with the joint draw of the cycle reduction

The cycle reduction draws its member coefficients as one challenge that takes the native row and
one row per family group with a claim. Every other priced challenge of the verifier takes one
row. When the host's `reduce.cycles` stage is the reduction's protocol at the shape's dimensions
(`ReductionBatchHasShape`), the full wire is the stages' segments, and its span map
`reductionWireSpan` is the joint span on the reduction's segment and the unit span on every
other segment and on the closing script. It is valid (`validSpan_reductionWireSpan`).

At that span map the ledger prices the full wire when every other segment is exactly priced by its
rows and the ledger lists the stages' rows in order, the reduction's rows at its stage
(`spanPricedBy_of_reduction`, at one shape). The path bound follows at every supported shape
(`FullProtocolParts.fullSpanPathErrorLe_of_reduction`). The reduction's rows price its segment
exactly at the joint span with no further premise (`reductionEvents_spanExactlyPricedBy`).

## Main definitions

* `ReductionBatchHasShape`: the host's cycle reduction is the reduction's protocol.
* `reductionRowSegments`: the rows and span maps of a stage's segments.
* `reductionWireSpan`: the span map of the full wire.

## Main results

* `validSpan_reductionWireSpan`: the span map is valid.
* `spanPricedBy_of_reduction`: the ledger prices the full wire at that span map, at one shape.
* `FullProtocolParts.fullSpanPathErrorLe_of_reduction`: the path bound at that span map.
* `FullProtocolParts.fullPathErrorLe_of_reduction`: `FullPathErrorLe` for parts whose span map is
  that span map.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor
open Ledger.Full (FullShape)
open Reduce.Cycles (TableView BatchShape reduceCyclesProtocolSpec)
open Spec.Full.Epoch1 (Shape slotSpanLogBits)
open Schedule

/-- Validity moves along an equality of protocols and a matching span map. -/
theorem ValidSpan.of_heq {p q : OracleProtocolSpec} (h : p = q) {w : SpanMap p}
    {w' : SpanMap q} (span : HEq w w') (valid : ValidSpan oracleRoles q w') :
    ValidSpan oracleRoles p w := by
  subst h
  obtain rfl := eq_of_heq span
  exact valid

/-- **Valid span maps of segments and of a rest give a valid span map of all of them.** -/
theorem validSpan_appendAllSpan {rest : OracleProtocolSpec} {w : SpanMap rest}
    (valid : ValidSpan oracleRoles rest w) :
    ∀ segs : List (Σ p : OracleProtocolSpec, SpanMap p),
      (∀ x ∈ segs, ValidSpan oracleRoles x.1 x.2) →
      ValidSpan oracleRoles (appendAll (segs.map Sigma.fst) rest) (appendAllSpan segs w)
  | [], _ => valid
  | x :: xs, each => validSpan_append (each x (List.mem_cons_self ..)) fun _ =>
    validSpan_appendAllSpan valid xs fun y mem => each y (List.mem_cons_of_mem _ mem)

section Batch

variable {I : Type} {B : OracleBundle} {σ : Type} {admitted : Verifier.Admitted}
  {O : OracleBundle}

/-- **The host's cycle reduction is the reduction's protocol at the shape's dimensions.** The
stage `reduce.cycles` of the host's batches draws the member coefficients as one challenge, then
runs the host batch of the native part and the family members (`reduceCyclesProtocolSpec`), and
nothing else (`wire`). Its trace length is the ledger shape's (`logT`).

This is not proved: the host's batches are a field of the parts, and no module builds the stage
from the shape yet. Rust's stage: `crates/binary-jolt-verifier/src/verifier/openings.rs:101`
(`reduce::verify_stream`); the native draw
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::draw_family`, `:301`, then the
family draws (`:306-317`,
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/hosted.rs:124-131`), with no prover
message between them. -/
structure ReductionBatchHasShape (view : TableView admitted O) (shape : BatchShape admitted)
    (full : FullShape) (host : HostBatches I B σ) : Prop where
  /-- The batch's trace length is the ledger shape's. No admitted descriptor has a trace
  exponent above 32, so this fails at every ledger shape with a larger one
  (`FullProtocolParts.not_reductionBatchHasShape_of_logT`). -/
  logT : admitted.logT = full.base.logT
  /-- The stage's wire is the reduction's protocol, then the rest. -/
  wire : (host.step .reduceCycles).toRawStep.WireIs [reduceCyclesProtocolSpec view shape]

variable (view : TableView admitted O) (shape : BatchShape admitted) (full : FullShape)

/-- **The rows and span maps of a stage's segments.** At `reduce.cycles` the one segment is the
reduction's protocol with the reduction's rows, at the joint span of $1 + f$ rows for the member
coefficients. At every other stage the segments `segs st` keep their rows and take the unit
span. -/
def reductionRowSegments (segs : Stage → List (List Ledger.Full.Event × OracleProtocolSpec))
    (st : Stage) : List (List Ledger.Full.Event × Σ p : OracleProtocolSpec, SpanMap p) :=
  if st = .reduceCycles then
    [(full.reductionEvents, ⟨reduceCyclesProtocolSpec view shape,
      jointSpan (1 + (reductionFamilyCounts full).countP (· ≠ 0)) _ _⟩)]
  else (segs st).map fun x => (x.1, ⟨x.2, unitSpan oracleRoles x.2⟩)

/-- **The stages' wires are their segments.** At `reduce.cycles` this is the hypothesis on the
host's batch: the stage always runs. -/
theorem wireIs_reductionRowSegments (facts : DerivedFacts) (s : Shape) (host : HostBatches I B σ)
    (ext : Extensions I B σ) (segs : Stage → List (List Ledger.Full.Event × OracleProtocolSpec))
    (h : ReductionBatchHasShape view shape full host)
    (wire : ∀ st ∈ Stage.body, st ≠ .reduceCycles →
      (guardedStep facts s host ext st).toRawStep.WireIs ((segs st).map Prod.snd)) :
    ∀ st ∈ Stage.body, (guardedStep facts s host ext st).toRawStep.WireIs
      ((reductionRowSegments view shape full segs st).map (·.2.1)) := by
  intro st mem
  unfold reductionRowSegments
  by_cases red : st = .reduceCycles
  · subst red
    rw [ite_eq_left rfl]
    exact h.wire
  · rw [ite_eq_right red, List.map_map]
    exact wire st mem red

/-- **The span map of the full wire with the joint draw of the cycle reduction.** It is the
joint span on the reduction's segment, and the unit span on every other segment and on the
closing script. -/
def reductionWireSpan (facts : DerivedFacts) (s : Shape) (host : HostBatches I B σ)
    (ext : Extensions I B σ) (segs : Stage → List (List Ledger.Full.Event × OracleProtocolSpec))
    (h : ReductionBatchHasShape view shape full host)
    (wire : ∀ st ∈ Stage.body, st ≠ .reduceCycles →
      (guardedStep facts s host ext st).toRawStep.WireIs ((segs st).map Prod.snd)) :
    SpanMap (fullWire facts s host ext) :=
  cast (by rw [fullWire_eq_appendAll_spans facts s host ext _
      (wireIs_reductionRowSegments view shape full facts s host ext segs h wire)])
    (appendAllSpan ((Stage.body.flatMap (reductionRowSegments view shape full segs)).map Prod.snd)
      (unitSpan oracleRoles host.closeWire))

/-- The span map is the segments' span maps in stage order, then the unit span. -/
theorem reductionWireSpan_heq (facts : DerivedFacts) (s : Shape) (host : HostBatches I B σ)
    (ext : Extensions I B σ) (segs : Stage → List (List Ledger.Full.Event × OracleProtocolSpec))
    (h : ReductionBatchHasShape view shape full host)
    (wire : ∀ st ∈ Stage.body, st ≠ .reduceCycles →
      (guardedStep facts s host ext st).toRawStep.WireIs ((segs st).map Prod.snd)) :
    HEq (reductionWireSpan view shape full facts s host ext segs h wire)
      (appendAllSpan ((Stage.body.flatMap (reductionRowSegments view shape full segs)).map
        Prod.snd) (unitSpan oracleRoles host.closeWire)) :=
  cast_heq _ _

/-- **The span map of the full wire is valid**: a priced challenge takes at least one row, and
no other node takes any. The joint span gives the member coefficients $1 + f \ge 1$ rows. -/
theorem validSpan_reductionWireSpan (facts : DerivedFacts) (s : Shape)
    (host : HostBatches I B σ) (ext : Extensions I B σ)
    (segs : Stage → List (List Ledger.Full.Event × OracleProtocolSpec))
    (h : ReductionBatchHasShape view shape full host)
    (wire : ∀ st ∈ Stage.body, st ≠ .reduceCycles →
      (guardedStep facts s host ext st).toRawStep.WireIs ((segs st).map Prod.snd)) :
    ValidSpan oracleRoles (fullWire facts s host ext)
      (reductionWireSpan view shape full facts s host ext segs h wire) := by
  refine ValidSpan.of_heq (fullWire_eq_appendAll_spans facts s host ext _
    (wireIs_reductionRowSegments view shape full facts s host ext segs h wire))
    (reductionWireSpan_heq view shape full facts s host ext segs h wire)
    (validSpan_appendAllSpan (validSpan_unitSpan oracleRoles _) _ fun x mem => ?_)
  obtain ⟨y, y_mem, rfl⟩ := List.mem_map.1 mem
  obtain ⟨st, -, y_mem⟩ := List.mem_flatMap.1 y_mem
  unfold reductionRowSegments at y_mem
  split at y_mem
  · obtain rfl := List.mem_singleton.1 y_mem
    exact (reductionEvents_spanExactlyPricedBy view shape full h.logT).priced.valid
  · obtain ⟨z, -, rfl⟩ := List.mem_map.1 y_mem
    exact validSpan_unitSpan oracleRoles _

/-- **The ledger prices the full wire at the span map with the joint draw, at one shape.**

* the host's cycle reduction is the reduction's protocol at `view` and `shape` (`batch`);
* every other body stage's wire is the segments `segs st` (`wire`), each exactly priced by its
  rows (`exact`);
* the rows `tail` price the closing script (`close`);
* the ledger lists the stages' rows in order, the reduction's rows at `reduce.cycles`
  (`ledger_eq`);
* the span map `w` is the joint span on the reduction's segment and the unit span elsewhere
  (`span_eq`; `reductionWireSpan_heq` gives it for `reductionWireSpan`).

Then every challenge's run of rows lies inside the ledger, so on every path the challenge errors
sum to at most the ledger total (`sum_spanLedgerError_le`). The reduction's rows price its segment
exactly at the joint span with no premise beyond `batch` (`reductionEvents_spanExactlyPricedBy`).
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::draw_family`, `:301` (the native
draw), `:306-317` (the family call), `:371` (`verify_in`: the native draw with no family),
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/hosted.rs:124-131`
(the family draws) -/
theorem spanPricedBy_of_reduction (facts : DerivedFacts) (s : Shape) (host : HostBatches I B σ)
    (ext : Extensions I B σ) (segs : Stage → List (List Ledger.Full.Event × OracleProtocolSpec))
    (tail : List Ledger.Full.Event) (batch : ReductionBatchHasShape view shape full host)
    (wire : ∀ st ∈ Stage.body, st ≠ .reduceCycles →
      (guardedStep facts s host ext st).toRawStep.WireIs ((segs st).map Prod.snd))
    (exact : ∀ st ∈ Stage.body, st ≠ .reduceCycles → ∀ x ∈ segs st,
      ExactlyPricedBy x.1 x.2)
    (close : PricedBy tail host.closeWire)
    (ledger_eq : full.schedule =
      (Stage.body.flatMap (reductionRowSegments view shape full segs)).flatMap Prod.fst ++ tail)
    {w : SpanMap (fullWire facts s host ext)}
    (span_eq : HEq w (appendAllSpan
      ((Stage.body.flatMap (reductionRowSegments view shape full segs)).map Prod.snd)
      (unitSpan oracleRoles host.closeWire))) :
    SpanPricedBy full.schedule (fullWire facts s host ext) w := by
  refine fullWire_spanPricedBy_of_eq facts s host ext (reductionRowSegments view shape full segs)
    (wireIs_reductionRowSegments view shape full facts s host ext segs batch wire)
    (fun st mem x x_mem => ?_) tail (unitSpan oracleRoles _)
    (spanPricedBy_unitSpan_iff.2 close) span_eq ledger_eq
  unfold reductionRowSegments at x_mem
  split at x_mem
  · obtain rfl := List.mem_singleton.1 x_mem
    exact reductionEvents_spanExactlyPricedBy view shape full batch.logT
  · obtain ⟨y, y_mem, rfl⟩ := List.mem_map.1 x_mem
    exact spanExactlyPricedBy_unitSpan_iff.2 (exact st mem ‹_› y y_mem)

end Batch

namespace FullProtocolParts

variable {P : FullProtocolParts} {mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors}
  {support : SupportFlags}

/-- **The path bound at the span map with the joint draw of the cycle reduction.** At each
supported shape `s` the premises of `spanPricedBy_of_reduction` hold at `view s`, `shape s`,
`segs s` and `tail s`. Then on every path the challenge errors at `w` sum to at most the ledger
total.

**The premise `batch` cannot hold, so the theorem is vacuous**
(`FullProtocolParts.not_forall_reductionBatchHasShape`, `TraceCap.lean`). `batch` is asked at
every supported shape, and `ReductionBatchHasShape.logT` forces `(admitted s).logT` to equal the
shape's trace exponent, which the ledger reads from the shape. A public shape with no add-on, no
advice and trace exponent 33 is supported at every support, and no admitted descriptor has a
trace exponent above 32 (`ExponentRange.trace`). The admission guards of the conclusion do not
restrict `batch`.
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
theorem fullSpanPathErrorLe_of_reduction {admitted : Shape → Verifier.Admitted}
    {O : Shape → OracleBundle} (view : ∀ s, TableView (admitted s) (O s))
    (shape : ∀ s, BatchShape (admitted s))
    (segs : Shape → Stage → List (List Ledger.Full.Event × OracleProtocolSpec))
    (tail : Shape → List Ledger.Full.Event)
    (batch : ∀ s, SupportedShape support s →
      ReductionBatchHasShape (view s) (shape s) (P.ledger s) (P.batches s))
    (wire : ∀ s, SupportedShape support s → ∀ st ∈ Stage.body, st ≠ .reduceCycles →
      (guardedStep s.derivedFacts s (P.batches s) (P.extensions s) st).toRawStep.WireIs
        ((segs s st).map Prod.snd))
    (exact : ∀ s, SupportedShape support s → ∀ st ∈ Stage.body, st ≠ .reduceCycles →
      ∀ x ∈ segs s st, ExactlyPricedBy x.1 x.2)
    (close : ∀ s, SupportedShape support s → PricedBy (tail s) (P.batches s).closeWire)
    (ledger_eq : ∀ s, SupportedShape support s → (P.ledger s).schedule =
      (Stage.body.flatMap (reductionRowSegments (view s) (shape s) (P.ledger s) (segs s))).flatMap
        Prod.fst ++ tail s)
    {w : ∀ s, SpanMap (P.wire s)}
    (span_eq : ∀ s, SupportedShape support s → HEq (w s)
      (appendAllSpan ((Stage.body.flatMap
        (reductionRowSegments (view s) (shape s) (P.ledger s) (segs s))).map Prod.snd)
        (unitSpan oracleRoles (P.batches s).closeWire))) :
    P.FullSpanPathErrorLe mirrors support w := by
  rintro s supported _ _ ⟨⟨⟩, path⟩
  rw [spanNodeError, sum_withMessageError]
  exact sum_spanLedgerError_le (spanPricedBy_of_reduction (view s) (shape s) (P.ledger s)
    s.derivedFacts s (P.batches s) (P.extensions s) (segs s) (tail s) (batch s supported)
    (wire s supported) (exact s supported) (close s supported) (ledger_eq s supported)
    (span_eq s supported)) path

/-- **The full path bound for parts whose span map is the one with the joint draw.** This is
`fullSpanPathErrorLe_of_reduction` at the parts' span map `P.wireSpan`, so each challenge takes
the error of its run of rows, and the member coefficients the errors of all $1 + f$ of theirs.

**The premise `batch` cannot hold, so the theorem is vacuous**
(`FullProtocolParts.not_forall_reductionBatchHasShape`, `TraceCap.lean`). `batch` is asked at
every supported shape, and `ReductionBatchHasShape.logT` forces `(admitted s).logT` to equal the
shape's trace exponent, which the ledger reads from the shape. A public shape with no add-on, no
advice and trace exponent 33 is supported at every support, and no admitted descriptor has a
trace exponent above 32 (`ExponentRange.trace`). The admission guards of the conclusion do not
restrict `batch`.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs:301`, `:306-317`,
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
theorem fullPathErrorLe_of_reduction {admitted : Shape → Verifier.Admitted}
    {O : Shape → OracleBundle} (view : ∀ s, TableView (admitted s) (O s))
    (shape : ∀ s, BatchShape (admitted s))
    (segs : Shape → Stage → List (List Ledger.Full.Event × OracleProtocolSpec))
    (tail : Shape → List Ledger.Full.Event)
    (batch : ∀ s, SupportedShape support s →
      ReductionBatchHasShape (view s) (shape s) (P.ledger s) (P.batches s))
    (wire : ∀ s, SupportedShape support s → ∀ st ∈ Stage.body, st ≠ .reduceCycles →
      (guardedStep s.derivedFacts s (P.batches s) (P.extensions s) st).toRawStep.WireIs
        ((segs s st).map Prod.snd))
    (exact : ∀ s, SupportedShape support s → ∀ st ∈ Stage.body, st ≠ .reduceCycles →
      ∀ x ∈ segs s st, ExactlyPricedBy x.1 x.2)
    (close : ∀ s, SupportedShape support s → PricedBy (tail s) (P.batches s).closeWire)
    (ledger_eq : ∀ s, SupportedShape support s → (P.ledger s).schedule =
      (Stage.body.flatMap (reductionRowSegments (view s) (shape s) (P.ledger s) (segs s))).flatMap
        Prod.fst ++ tail s)
    (span_eq : ∀ s, SupportedShape support s → HEq (P.wireSpan s)
      (appendAllSpan ((Stage.body.flatMap
        (reductionRowSegments (view s) (shape s) (P.ledger s) (segs s))).map Prod.snd)
        (unitSpan oracleRoles (P.batches s).closeWire))) :
    FullPathErrorLe P mirrors support :=
  fullSpanPathErrorLe_of_reduction view shape segs tail batch wire exact close ledger_eq span_eq

end FullProtocolParts

end BinaryJoltQed.Piop.Composition.Full
