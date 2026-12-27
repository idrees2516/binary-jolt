import BinaryJoltQed.Piop.Composition.Full.Interface.WireChain

/-!
# The scheduled wire is priced by its segments' rows

The full wire is the segments of the body stages, in stage order, then the closing wire
(`fullWire_eq_appendAll`). Suppose each segment is exactly priced by its own rows, and the
closing wire is priced by the rows after them. Then the concatenation of all those rows prices
the whole wire (`fullWire_pricedBy`). A ledger equal to that concatenation prices the
full wire (`fullWire_pricedBy_of_eq`).

Exact pricing matters at every segment but the last. A segment that leaves a row unused would
shift each later draw onto a row of another site.

## Main results

* `fullWire_pricedBy`: the rows of the segments, then the closing rows, price the full wire.
* `fullWire_pricedBy_hostSegments`: the same, with the rows in the decomposition's order.
* `fullWire_pricedBy_of_eq`: a ledger equal to those rows prices the full wire.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction
open Spec.Full.Epoch1 (Shape)
open Schedule

variable {I : Type} {B : OracleBundle} {σ : Type}

/-- **The rows of the segments, then the closing rows, price the full wire.**

* `segs st` lists the segments of the body stage `st`, each with its rows. Its protocol specs
  are the stage's wire (`wire`).
* Each segment uses exactly its own rows on every path (`exact`).
* The rows `tail` price the closing script (`close`).

The rows are concatenated in stage order, and within a stage in segment order. -/
theorem fullWire_pricedBy (facts : DerivedFacts) (s : Shape) (host : HostBatches I B σ)
    (ext : Extensions I B σ) (segs : Stage → List (List Ledger.Full.Event × OracleProtocolSpec))
    (wire : ∀ st ∈ Stage.body,
      (guardedStep facts s host ext st).toRawStep.WireIs ((segs st).map Prod.snd))
    (exact : ∀ st ∈ Stage.body, ∀ x ∈ segs st, ExactlyPricedBy x.1 x.2)
    (tail : List Ledger.Full.Event) (close : PricedBy tail host.closeWire) :
    PricedBy ((Stage.body.flatMap segs).flatMap Prod.fst ++ tail) (fullWire facts s host ext) := by
  rw [fullWire_eq_appendAll facts s host ext (fun st => (segs st).map Prod.snd) wire]
  have whole := pricedBy_appendAll host.closeWire tail close (Stage.body.flatMap segs)
    fun x mem => by
      obtain ⟨st, st_mem, x_mem⟩ := List.mem_flatMap.1 mem
      exact exact st st_mem x x_mem
  rwa [List.map_flatMap] at whole

/-- **The same pricing, with the rows in the decomposition's order.** The stages are those of
`hostSegments` before `finish`, whose closing script takes the rows `tail`. -/
theorem fullWire_pricedBy_hostSegments (facts : DerivedFacts) (s : Shape)
    (host : HostBatches I B σ) (ext : Extensions I B σ)
    (segs : Stage → List (List Ledger.Full.Event × OracleProtocolSpec))
    (wire : ∀ st ∈ Stage.body,
      (guardedStep facts s host ext st).toRawStep.WireIs ((segs st).map Prod.snd))
    (exact : ∀ st ∈ Stage.body, ∀ x ∈ segs st, ExactlyPricedBy x.1 x.2)
    (tail : List Ledger.Full.Event) (close : PricedBy tail host.closeWire) :
    PricedBy ((hostSegments.dropLast.flatMap fun e => segs e.stage).flatMap Prod.fst ++ tail)
      (fullWire facts s host ext) := by
  have priced := fullWire_pricedBy facts s host ext segs wire exact tail close
  rwa [body_eq_hostSegments, List.flatMap_map] at priced

/-- **A ledger equal to the segments' rows prices the full wire.** This is the form of the
pricing that the path bound asks at the unit span. -/
theorem fullWire_pricedBy_of_eq (facts : DerivedFacts) (s : Shape) (host : HostBatches I B σ)
    (ext : Extensions I B σ) (segs : Stage → List (List Ledger.Full.Event × OracleProtocolSpec))
    (wire : ∀ st ∈ Stage.body,
      (guardedStep facts s host ext st).toRawStep.WireIs ((segs st).map Prod.snd))
    (exact : ∀ st ∈ Stage.body, ∀ x ∈ segs st, ExactlyPricedBy x.1 x.2)
    (tail : List Ledger.Full.Event) (close : PricedBy tail host.closeWire)
    {ledger : List Ledger.Full.Event}
    (ledger_eq : ledger = (Stage.body.flatMap segs).flatMap Prod.fst ++ tail) :
    PricedBy ledger (fullWire facts s host ext) :=
  ledger_eq ▸ fullWire_pricedBy facts s host ext segs wire exact tail close

end BinaryJoltQed.Piop.Composition.Full
