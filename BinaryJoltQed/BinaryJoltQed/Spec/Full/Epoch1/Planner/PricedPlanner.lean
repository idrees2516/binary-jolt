import BinaryJoltQed.Spec.Full.Epoch1.Planner.SamplerCharge
import BinaryJoltQed.Spec.Full.Epoch1.Planner.PrimeChoice
import BinaryJoltQed.Spec.Full.Epoch1.Planner.TailCounts
import BinaryJoltQed.Spec.Full.Epoch1.Planner.RequestCosts

/-!
# The planner's prices from the header

This module puts the price inputs together. The chain counts come from `tailCosts`. The prime
choice, its grind and its sampler charge come from the request's defect bound, records, bits and
guards. The request's fixed counts come from `requestCostsOf`.

`FrontendFacts` collects two inputs: the `F_q` multiplications of the integer verifier (Rust's
`frontend::multiplications` and `frontend::shared_multiplications`), and the dimensions of the
late batch of sparse checks (Rust's `Placement::of`). This module takes them as parameters.
Later modules compute them: `requestLate` (`Planner/LateBatch.lean`) the late batch,
`frontendFactsOf` (`Planner/SharedProducts.lean`) the shared count, and `frontendFactsWith`
(`Planner/PerClassProducts.lean`) the per-class count of a header without Xbigint classes.
Only the per-class count of a header with an Xbigint class stays a parameter.

## Main definitions

* `FrontendFacts`: the two inputs, taken as parameters here.
* `requestPrime`, `requestSampler`, `requestGrind`: the prime part, the sampler charge and the
  grind of a request.
* `FrontendFacts.priceInputs`: a concrete `PriceInputs`.
* `FrontendFacts.tabledParts`: the planner parts with the concrete prime and price.

## Main results

* `selectSchedule_frontendParts`: the planner's search at these parts picks what the search over
  Rust's scores picks.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open Bytecode

/-- **The two frontend inputs of the price.** `frontendFactsWith` computes both, except the
per-class count of a header with an Xbigint class.

Read a value `facts`.

* `fqMultiplications xbigint req` counts the `F_q` multiplications of the integer verifier.
* `late xbigint req` gives the late batch of sparse checks, or `none`.

`crates/binary-jolt-verifier/src/bitz/plan/frontend.rs::multiplications`,
`crates/binary-jolt-verifier/src/bitz/plan/late.rs::Placement::of` -/
structure FrontendFacts where
  /-- The `F_q` multiplications of the integer verifier. -/
  fqMultiplications : Bool → ScheduleRequest → ℕ
  /-- The late batch of sparse checks. -/
  late : Bool → ScheduleRequest → Option LatePlacement

/-- **The prime part of a request.** It is `primeChoice` at the request's defect bound, record
exponent, bit exponent and guards.

`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::ScheduleRequest::select` -/
def requestPrime (req : ScheduleRequest) (rMax : ℕ) :
    Option (Option _root_.BinaryJoltQed.Full.PrimeSource) :=
  primeChoice (requestDefectBits req.entries) req.logRecords req.logN (requestGuards req.entries)
    rMax

/-- **The source that `PrimeSource::choose` picks for a request, with its grind.** -/
def requestSource (req : ScheduleRequest) (rMax : ℕ) :
    Option (_root_.BinaryJoltQed.Full.PrimeSource × ℚ≥0) :=
  chooseSource (requestDefectBits req.entries) rMax
    (req.logRecords + if requestGuards req.entries then 1 else 0) req.logRecords req.logN

/-- **The sampler charge of a request at a row cap.** It is the charge of the chosen source.
The search prices a candidate only after a choice that succeeds. Every chosen source lies in
the published table (`samplerChargeAt_isSome`), so the default zero is never read.

`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::ScheduleRequest::select` -/
def requestSampler (req : ScheduleRequest) (rMax : ℕ) : ℕ :=
  ((requestSource req rMax).bind fun choice => expectedCharge choice.1).getD 0

/-- **The expected grind of a request at a row cap.** -/
def requestGrind (req : ScheduleRequest) (rMax : ℕ) : ℚ≥0 :=
  expectedGrind (requestDefectBits req.entries) req.logRecords req.logN
    (requestGuards req.entries) rMax

/-- **The price inputs, all concrete but the frontend facts.** -/
def FrontendFacts.priceInputs (facts : FrontendFacts) : PriceInputs where
  tail := fun _ n rows => tailCosts n rows
  request := fun xbigint req =>
    requestCostsOf req.logRecords req.logN (requestFqRows req.entries)
      (facts.fqMultiplications xbigint req) (facts.late xbigint req)
  sampler := fun _ req rMax => requestSampler req rMax
  grind := fun _ req rMax => requestGrind req rMax

/-- **The planner parts with the concrete prime and price.** The price is the rank of Rust's
score, as in `PriceInputs.pricedParts`. Only `extras` stays abstract. -/
def FrontendFacts.tabledParts (facts : FrontendFacts)
    (extras : Configuration → ℕ → Full.Epoch1.RecordEntries → Option ℕ → PlanExtras) :
    TabledParts :=
  facts.priceInputs.pricedParts
    { prime := fun _ req rMax => requestPrime req rMax
      price := fun _ _ _ _ => none
      extras := extras }

/-- **The planner's search at these parts picks what the search over Rust's scores picks.**
So the planner is one function of the header's request and the frontend facts.

Read `selectSchedule_frontendParts facts extras xbigint req`. -/
theorem selectSchedule_frontendParts (facts : FrontendFacts)
    (extras : Configuration → ℕ → Full.Epoch1.RecordEntries → Option ℕ → PlanExtras)
    (xbigint : Bool) (req : ScheduleRequest) :
    selectSchedule (facts.tabledParts extras).toParts xbigint req =
      selectScheduleBy
        ({ prime := fun _ req rMax => requestPrime req rMax
           price := fun _ _ _ _ => none
           extras := extras } : TabledParts).toParts
        facts.priceInputs.price xbigint req :=
  selectSchedule_pricedParts facts.priceInputs _ xbigint req

end BinaryJoltQed.Spec.Full.Epoch1
