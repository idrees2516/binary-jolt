import BinaryJoltQed.Piop.Composition.Full.Headline
import BinaryJoltQed.Piop.Composition.Full.Interface.PathBound
import BinaryJoltQed.Piop.Composition.Full.Interface.Span.Append
import BinaryJoltQed.Piop.Composition.Full.Interface.Span.PathBound
import BinaryJoltQed.Piop.Composition.Full.Interface.WireChain

/-!
# The full path bound at a span map of the wire

At a span map `w` of the wire each challenge takes the errors of its run of ledger nodes
(`FullProtocolParts.spanNodeError`), and the top path bound is the bound at the parts' span map
(`FullPathErrorLe`). The path bound holds when each stage's segments are exactly priced at their
own span maps and `w` is the span map that the segments compose to
(`fullSpanPathErrorLe_of_segments`). That last premise is what keeps the span map honest: the
runs are fixed by the segments, so a wrong span cannot move one stage's rows onto another stage.
At the unit span the error is the ledger error by position (`spanNodeError_unitSpan`), and
unit-span segments give the path bound at the unit span (`fullPathErrorLe_of_unitSegments`).

## Main results

* `fullWire_spanPricedBy_of_eq`: segments priced at their span maps price the full wire.
* `FullProtocolParts.fullSpanPathErrorLe_of_segments`: such segments give the path bound.
* `FullProtocolParts.fullSpanPathErrorLe_unitSpan_iff`: for parts whose span map is the unit
  span, the bound at the unit span is `FullPathErrorLe`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor.FreeM
open Spec.Full.Epoch1 (Shape slotSpanLogBits)
open Schedule

/-- Span pricing moves along an equality of protocols and a matching span map. -/
theorem SpanPricedBy.of_heq {events : List Ledger.Full.Event} {p q : OracleProtocolSpec}
    (h : p = q) {w : SpanMap p} {w' : SpanMap q} (span : HEq w w')
    (priced : SpanPricedBy events q w') : SpanPricedBy events p w := by
  subst h
  obtain rfl := eq_of_heq span
  exact priced

/-- The unit spans of equal protocols are equal. -/
theorem heq_unitSpan {p q : OracleProtocolSpec} (h : p = q) :
    HEq (unitSpan oracleRoles p) (unitSpan oracleRoles q) := by
  subst h
  rfl

section Wire

variable {I : Type} {B : OracleBundle} {σ : Type}

/-- **The full wire is its segments, with their span maps, then the closing wire.** -/
theorem fullWire_eq_appendAll_spans (facts : DerivedFacts) (s : Shape)
    (host : HostBatches I B σ) (ext : Extensions I B σ)
    (segs : Stage → List (List Ledger.Full.Event × Σ p : OracleProtocolSpec, SpanMap p))
    (wire : ∀ st ∈ Stage.body,
      (guardedStep facts s host ext st).toRawStep.WireIs ((segs st).map (·.2.1))) :
    fullWire facts s host ext =
      appendAll (((Stage.body.flatMap segs).map Prod.snd).map Sigma.fst) host.closeWire := by
  rw [fullWire_eq_appendAll facts s host ext _ wire, List.map_map, List.map_flatMap]
  rfl

/-- **Segments priced at their span maps price the full wire** at the span map they compose to.

* `segs st` lists the segments of the body stage `st`, each with its rows and its span map. Its
  protocol specs are the stage's wire (`wire`).
* Each segment uses exactly its own rows on every path, at its span map (`exact`).
* The rows `tail` price the closing script at `tailSpan` (`close`).
* The wire's span map `w` is the segments' span maps composed in order, then `tailSpan`
  (`span_eq`), and the ledger is the segments' rows in order, then `tail` (`ledger_eq`). -/
theorem fullWire_spanPricedBy_of_eq (facts : DerivedFacts) (s : Shape)
    (host : HostBatches I B σ) (ext : Extensions I B σ)
    (segs : Stage → List (List Ledger.Full.Event × Σ p : OracleProtocolSpec, SpanMap p))
    (wire : ∀ st ∈ Stage.body,
      (guardedStep facts s host ext st).toRawStep.WireIs ((segs st).map (·.2.1)))
    (exact : ∀ st ∈ Stage.body, ∀ x ∈ segs st, SpanExactlyPricedBy x.1 x.2.1 x.2.2)
    (tail : List Ledger.Full.Event) (tailSpan : SpanMap host.closeWire)
    (close : SpanPricedBy tail host.closeWire tailSpan) {w : SpanMap (fullWire facts s host ext)}
    (span_eq : HEq w (appendAllSpan ((Stage.body.flatMap segs).map Prod.snd) tailSpan))
    {ledger : List Ledger.Full.Event}
    (ledger_eq : ledger = (Stage.body.flatMap segs).flatMap Prod.fst ++ tail) :
    SpanPricedBy ledger (fullWire facts s host ext) w := by
  subst ledger_eq
  refine SpanPricedBy.of_heq (fullWire_eq_appendAll_spans facts s host ext segs wire) span_eq
    (spanPricedBy_appendAll close _ fun x mem => ?_)
  obtain ⟨st, st_mem, x_mem⟩ := List.mem_flatMap.1 mem
  exact exact st st_mem x x_mem

end Wire

namespace FullProtocolParts

variable (P : FullProtocolParts) (s : Shape)

/-- At the unit span each challenge after the witness message takes the ledger error of the node
at its position. -/
theorem spanNodeError_unitSpan :
    P.spanNodeError s (unitSpan oracleRoles (P.wire s)) =
      withMessageError s (ledgerError (P.ledger s).schedule (P.wire s)) := by
  rw [spanNodeError, spanLedgerError_unitSpan]

variable {P} {mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors} {support : SupportFlags}

/-- **For parts whose span map is the unit span, the bound at the unit span is
`FullPathErrorLe`.** -/
theorem fullSpanPathErrorLe_unitSpan_iff
    (unit : ∀ s, P.wireSpan s = unitSpan oracleRoles (P.wire s)) :
    P.FullSpanPathErrorLe mirrors support (fun s => unitSpan oracleRoles (P.wire s)) ↔
      FullPathErrorLe P mirrors support := by
  rw [FullPathErrorLe, show P.wireSpan = fun s => unitSpan oracleRoles (P.wire s) from funext unit]

/-- **Segments priced exactly at their span maps give the full path bound** at the span map
they compose to. At each supported shape `s`:

* `segs s st` lists the segments of the body stage `st` with their rows and span maps, and the
  stage's wire is those segments (`wire`);
* each segment draws exactly its own rows on every path, at its span map (`exact`);
* the rows `tail s` price the closing script at `tailSpan s` (`close`);
* the wire's span map is the segments' span maps in stage order, then `tailSpan s` (`span_eq`);
* the ledger lists the segments' rows in stage order, then `tail s` (`ledger_eq`).

`span_eq` and `exact` fix where each challenge's run of rows starts: a segment's runs start right
after the rows of the segments before it, whatever the span maps inside those segments.
`crates/binary-jolt-verifier/src/grinding.rs::PhaseTable::from_statement_schedule`,
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
theorem fullSpanPathErrorLe_of_segments {w : ∀ s, SpanMap (P.wire s)}
    (segs : Shape → Stage → List (List Ledger.Full.Event × Σ p : OracleProtocolSpec, SpanMap p))
    (tail : Shape → List Ledger.Full.Event) (tailSpan : ∀ s, SpanMap (P.batches s).closeWire)
    (wire : ∀ s, SupportedShape support s → ∀ st ∈ Stage.body,
      (guardedStep s.derivedFacts s (P.batches s) (P.extensions s) st).toRawStep.WireIs
        ((segs s st).map (·.2.1)))
    (exact : ∀ s, SupportedShape support s → ∀ st ∈ Stage.body, ∀ x ∈ segs s st,
      SpanExactlyPricedBy x.1 x.2.1 x.2.2)
    (close : ∀ s, SupportedShape support s →
      SpanPricedBy (tail s) (P.batches s).closeWire (tailSpan s))
    (span_eq : ∀ s, SupportedShape support s →
      HEq (w s) (appendAllSpan ((Stage.body.flatMap (segs s)).map Prod.snd) (tailSpan s)))
    (ledger_eq : ∀ s, SupportedShape support s → (P.ledger s).schedule =
      (Stage.body.flatMap (segs s)).flatMap Prod.fst ++ tail s) :
    P.FullSpanPathErrorLe mirrors support w := by
  rintro s supported _ _ ⟨⟨⟩, path⟩
  rw [spanNodeError, sum_withMessageError]
  exact sum_spanLedgerError_le (fullWire_spanPricedBy_of_eq _ s _ _ (segs s) (wire s supported)
    (exact s supported) (tail s) (tailSpan s) (close s supported) (span_eq s supported)
    (ledger_eq s supported)) path

/-- **Exact pricing of each stage's segments gives the path bound at the unit span**, as the case
of unit spans of `fullSpanPathErrorLe_of_segments`. The premises are those of
`fullPathErrorLe_of_segments`. With `fullSpanPathErrorLe_unitSpan_iff` it gives
`FullPathErrorLe` for parts whose span map is the unit span. -/
theorem fullPathErrorLe_of_unitSegments
    (segs : Shape → Stage → List (List Ledger.Full.Event × OracleProtocolSpec))
    (tail : Shape → List Ledger.Full.Event)
    (wire : ∀ s, SupportedShape support s → ∀ st ∈ Stage.body,
      (guardedStep s.derivedFacts s (P.batches s) (P.extensions s) st).toRawStep.WireIs
        ((segs s st).map Prod.snd))
    (exact : ∀ s, SupportedShape support s → ∀ st ∈ Stage.body, ∀ x ∈ segs s st,
      ExactlyPricedBy x.1 x.2)
    (close : ∀ s, SupportedShape support s → PricedBy (tail s) (P.batches s).closeWire)
    (ledger_eq : ∀ s, SupportedShape support s → (P.ledger s).schedule =
      (Stage.body.flatMap (segs s)).flatMap Prod.fst ++ tail s) :
    P.FullSpanPathErrorLe mirrors support (fun s => unitSpan oracleRoles (P.wire s)) := by
  let unit : List Ledger.Full.Event × OracleProtocolSpec →
      List Ledger.Full.Event × Σ p : OracleProtocolSpec, SpanMap p :=
    fun x => (x.1, ⟨x.2, unitSpan oracleRoles x.2⟩)
  have wire' : ∀ s, SupportedShape support s → ∀ st ∈ Stage.body,
      (guardedStep s.derivedFacts s (P.batches s) (P.extensions s) st).toRawStep.WireIs
        (((segs s st).map unit).map (·.2.1)) := fun s supported st mem => by
    rw [List.map_map]
    exact wire s supported st mem
  refine fullSpanPathErrorLe_of_segments
    (fun s st => (segs s st).map unit) tail (fun s => unitSpan oracleRoles _) wire'
    (fun s supported st mem x x_mem => ?_)
    (fun s supported => spanPricedBy_unitSpan_iff.2 (close s supported))
    (fun s supported => ?_) (fun s supported => ?_)
  · obtain ⟨y, y_mem, rfl⟩ := List.mem_map.1 x_mem
    exact spanExactlyPricedBy_unitSpan_iff.2 (exact s supported st mem y y_mem)
  · have units : ∀ x ∈ (Stage.body.flatMap fun st => (segs s st).map unit).map Prod.snd,
        x.2 = unitSpan oracleRoles x.1 := fun x mem => by
      obtain ⟨y, y_mem, rfl⟩ := List.mem_map.1 mem
      obtain ⟨st, -, y_mem⟩ := List.mem_flatMap.1 y_mem
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 y_mem
      rfl
    rw [appendAllSpan_unitSpan _ _ units]
    exact heq_unitSpan (fullWire_eq_appendAll_spans _ s _ _ _ (wire' s supported))
  · rw [ledger_eq s supported, ← List.map_flatMap]
    simp only [List.flatMap, List.map_map]
    rfl

end FullProtocolParts

end BinaryJoltQed.Piop.Composition.Full
