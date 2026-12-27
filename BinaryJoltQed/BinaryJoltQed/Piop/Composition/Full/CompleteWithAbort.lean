import BinaryJoltQed.Piop.Composition.Full.Headline
import BinaryJoltQed.Piop.Integer.Proofs.Proth
import BinaryJoltQed.Spec.Full.Defs.Placement.SamplerWork

/-!
# The prime sampler's abort error of the full configuration

Rust's verifier draws the prime of the integer argument with a sampler that tests random
candidates under a work meter and can abort. The honest prover's single attempt therefore fails
with the sampler's abort probability, and on a shape that samples its prime the full protocol
can be complete at best up to that probability. `FullComplete` states perfect completeness,
which is right only for shapes that sample no prime. This file states the target up to the
abort error; it proves no completeness of the full configuration.

## What the abort error reads

The prime source of a shape is the joint plan's source (`JointPlan.primeSourceWith`). It reads:
* the plan, with its prime source and recorded projection grind, which the shape holds;
* the BitZ version, which the configuration fixes (`bitzVersionOf`);
* the total work `work s` that the meter reserves from, a parameter here;
* the transcript's lane cursor when the prime phase starts, a parameter of the statement.

No input of the source depends on the instance, so the abort error needs no supremum over
instances.

`work` is a free function. No theorem here ties it to the planner's figure
`JointPlan.plannedWork` that Rust records as `Schedule::work`
(`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::finish_schedule`), and none ties the
source that the protocol's integer front runs to `fullPrimeSource`. So `fullAbortError` is the
abort probability for whatever work figure is supplied: a figure whose fixed part exceeds the
version's budget, which Rust rejects with `PrimeError::WorkReservation`
(`crates/binary-jolt-verifier/src/bitz/prime/meter.rs::Meter::new`), here only leaves the
sampler no allowance (`PlanWork.samplerWorkAt`).

## Main definitions

* `bitzVersionOf`, `fullPrimeSource`, `fullAbortError`: the version, the prime source and the
  completeness error of a shape at a lane cursor.
* `FullCompleteUpTo`: completeness of the full protocol up to an error per shape and cursor.
* `FullCompleteAtFrontSource`: the unproved composition premise.
* `PlanMeterAbortLe`: the unproved single-attempt bound at the plan's meter.

## Main results

No full-configuration completeness up to the sampler's abort is proved here.

* `fullCompleteUpTo_zero_of_fullComplete`: `FullComplete` gives the case of error zero.
* `fullCompleteUpTo_of_frontSource`: completeness up to `fullAbortError`, under the unproved
  premise `FullCompleteAtFrontSource`, which already states completeness up to the same error.
  The theorem only unfolds the premise.
* `fullAbortError_le`: a bound on a number at one shape and cursor, not a completeness theorem.
  The error is at most 2555/10000 under four inputs: a proof of the published prime-count bound
  (`hCount`), the unproved premise `PlanMeterAbortLe`, both cursor coordinates within the lane
  rate, and the allowance `hAllowance`, that the meter at the supplied work leaves
  `34612 * meterScale` after the projection grind. No result supplies `hAllowance` for every
  plan, and it fails for some work figures that the meter admits. For a sampled plan, with
  `work s` equal to the plan's `plannedSamplerWork` plus the version's budget and the cursor at
  `(0, 0)`, the reservation is the whole budget, the sampler starts with allowance zero, every
  attempt aborts before a candidate passes the sieve, and `fullAbortError` is one.

So neither theorem gives a completeness error of 0.2555 for the full configuration: the first
assumes completeness at the source, and the second bounds the number only where `hAllowance`
is shown.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open scoped ENNReal
open Interactive Interaction
open Spec.Full.Epoch1 (Shape slotSpanLogBits)
open _root_.BinaryJoltQed.Full (PlanWork)
open Integer (BitzVersion LaneCursor PublishedPrimeCountBound meterScale primeAbortProbability
  publishedInterval laneRate)

/-! ### The abort error of a shape -/

/-- **The BitZ version that Rust runs for a shape**: the Xbigint version exactly when the
configuration enables Xbigint. A full shape always carries its registration row, so the
registration test of Rust holds.
`crates/binary-jolt-verifier/src/statement/registration.rs::FamilyDescriptor::bitz_version` -/
def bitzVersionOf (s : Shape) : BitzVersion :=
  BitzVersion.select true s.configuration.xbigint

/-- **The prime source of a shape** at the lane cursor `cursor` when the prime phase starts,
`none` when the shape has no joint plan and runs no prime phase. `work` stands for the total
work that Rust's planner records for a shape's header (`JointPlan.plannedWork` computes it from
the plan, the request and the frontend facts), but it is a free parameter: no theorem ties it
to that figure. The source is the plan's, at the version of the configuration and at the work
figures `plan.planWork (work s)`.
`crates/binary-jolt-verifier/src/bitz/prime/mod.rs::verify_branch`,
`crates/binary-jolt-verifier/src/bitz/prime/meter.rs::Meter::new` -/
def fullPrimeSource (hCount : PublishedPrimeCountBound) (work : Shape → ℕ) (s : Shape)
    (cursor : LaneCursor) : Option Integer.PrimeSource :=
  s.plan.map fun plan =>
    plan.primeSourceWith (bitzVersionOf s) Integer.publishedFixedPrime_prime hCount
      (plan.planWork (work s)) cursor

/-- **The completeness error of the full configuration** at a shape and at the lane cursor
`cursor` when the prime phase starts: the probability that one run of Rust's prime sampler
aborts on uniformly random raw draws, at the meter of the supplied work figure `work s`. It is
zero when no prime is sampled: without a joint plan (no M or Xbigint capacity) and for a fixed
prime. The shape, `work s` and `cursor` fix the meter, so no supremum over instances is needed.
Because `work` is a free parameter, this is the error for whatever work is supplied; it is
Rust's abort probability only at the planner's figure, which no theorem here supplies. The
value is a single attempt's abort probability. The prover's retries of an aborted attempt are
outside the interactive model.
`crates/binary-jolt-verifier/src/bitz/prime/sampler.rs::sample`,
`crates/binary-jolt-verifier/src/bitz/prime/mod.rs::verify_branch` -/
def fullAbortError (hCount : PublishedPrimeCountBound) (work : Shape → ℕ) (s : Shape)
    (cursor : LaneCursor) : ℝ≥0∞ :=
  ((fullPrimeSource hCount work s cursor).map primeAbortProbability).getD 0

/-- Without a joint plan the abort error is zero. -/
theorem fullAbortError_of_plan_none {hCount : PublishedPrimeCountBound} {work : Shape → ℕ}
    {s : Shape} (h : s.plan = none) (cursor : LaneCursor) :
    fullAbortError hCount work s cursor = 0 := by
  simp only [fullAbortError, fullPrimeSource, h, Option.map_none, Option.getD_none]

/-- With a fixed prime the abort error is zero. -/
theorem fullAbortError_of_fixed {hCount : PublishedPrimeCountBound} {work : Shape → ℕ}
    {s : Shape} {plan : _root_.BinaryJoltQed.Full.JointPlan} (h : s.plan = some plan)
    {r q w : ℕ} (hFixed : plan.prime = .fixed r q w) (cursor : LaneCursor) :
    fullAbortError hCount work s cursor = 0 := by
  simp only [fullAbortError, fullPrimeSource, h, Option.map_some, Option.getD_some,
    _root_.BinaryJoltQed.Full.JointPlan.primeSourceWith]
  split
  · rfl
  · simp_all

/-! ### Completeness up to an error -/

/-- **Completeness of the full protocol up to an error.** For every supported shape that passes
header admission, the plan checks and release admission, and every lane cursor `cursor` at
which the prime phase starts, the honest prover of the parts `P cursor` convinces the verifier on
every honest input under uniformly random challenges, except with probability at most
`abort s cursor`.

Read the statement as `FullComplete` with the uniform challenge oracle and the error
`abort s cursor` in place of zero. The parts depend on the cursor because the prime phase's
meter does. The statement quantifies over the evidence that every challenge type is sampled
uniformly; at a shape whose challenge types have no uniform sampler it holds vacuously, and
Rust's challenges are finite field elements and bit strings. The shapes are those of
`FullComplete`: Rust's production verifier admits the registration only where the soundness
certificate covers it (`Shape.ReleaseAdmitted`), and runs only on plans that pass its checks
(`Shape.PlanLayoutAdmitted`); neither contains the other.
`crates/binary-jolt-prover/src/prover.rs::prove`,
`crates/binary-jolt-verifier/src/admission/descriptor/policy.rs::DescriptorPolicy::admit`,
`crates/binary-jolt-verifier/src/admission/descriptor/soundness.rs::Certificate::covers`,
`crates/binary-jolt-verifier/src/bitz/prime/mod.rs::verify_branch` -/
def FullCompleteUpTo (P : LaneCursor → FullProtocolParts)
    (mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors) (support : SupportFlags)
    (abort : Shape → LaneCursor → ℝ≥0∞) : Prop :=
  ∀ s : Shape, SupportedShape support s → s.PlanLayoutAdmitted mirrors slotSpanLogBits →
    s.ReleaseAdmitted mirrors →
    ∀ (cursor : LaneCursor) (uniform : Choreo.HasUniformChallenges ((P cursor).spec s)),
      ((P cursor).reduction s).completeness
        (.ofStateless ⟨@Choreo.uniformDraw _ uniform⟩)
        {input | HonestRun (Program.committedSupplement fullTyping)
          (semanticInstance input.1.1 input.1.2) input.2} Set.univ (abort s cursor)

/-- **Perfect completeness is completeness up to error zero.** `FullComplete` holds for every
challenge oracle, so it holds for the uniform one with error zero, at parts that do not depend
on the cursor. -/
theorem fullCompleteUpTo_zero_of_fullComplete {P : FullProtocolParts}
    {mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors} {support : SupportFlags}
    (full : FullComplete P mirrors support) :
    FullCompleteUpTo (fun _ => P) mirrors support 0 :=
  fun s supported admitted released _ _ => full s supported admitted released _

/-- **The prime phase is the only completeness loss of the full protocol.** For every supported
admitted shape and lane cursor, the honest run of the parts `P cursor` under uniformly random
challenges is accepted except with probability at most the abort probability of the prime
source `source s cursor` that their integer front runs, and with probability one when the
front runs none.

Unproved here. It composes the integer front's completeness up to
`primeAbortProbability source` (`planFront_complete_of_traced`, at any source) with the perfect
completeness of every other stage of the full protocol, which no module of this configuration
proves yet. For today's shapes the corresponding statement is proved at the epoch-1 sampler's
abort error `Epoch1.binaryJoltAbortError` (`Epoch1.Completeness.policyComplete`), and the plain
parts carry it to the full statement (`projectedPartsCompleteUpTo`,
`Instances/Plain/CompleteUpTo.lean`).
`crates/binary-jolt-verifier/src/bitz/prime/mod.rs::verify_branch`,
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic_stream` -/
def FullCompleteAtFrontSource (P : LaneCursor → FullProtocolParts)
    (mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors) (support : SupportFlags)
    (source : Shape → LaneCursor → Option Integer.PrimeSource) : Prop :=
  FullCompleteUpTo P mirrors support fun s cursor =>
    ((source s cursor).map primeAbortProbability).getD 0

/-- **Completeness up to `fullAbortError`, from the unproved premise
`FullCompleteAtFrontSource`.** The premise at the source `fullPrimeSource hCount work` is the
conclusion with the error unfolded, so the theorem is that unfolding. It proves no completeness
by itself, and it holds for every `work`, whether or not it is the planner's figure. -/
theorem fullCompleteUpTo_of_frontSource {P : LaneCursor → FullProtocolParts}
    {mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors} {support : SupportFlags}
    {hCount : PublishedPrimeCountBound} {work : Shape → ℕ}
    (h : FullCompleteAtFrontSource P mirrors support (fullPrimeSource hCount work)) :
    FullCompleteUpTo P mirrors support (fullAbortError hCount work) :=
  h

/-! ### The numeric bound -/

/-- **One attempt at the plan's meter aborts with probability at most 0.2555** when the meter
leaves 34,612 weight units for sampling and the lane cursor lies within the rate.

Unproved here. The integer argument proves the same bound for the meter of a candidate schedule
of the default version (`Integer.primeSchedule_abort_le`). That meter is `PlanWork.samplerWorkAt`
at the schedule's reservation, projection grind and entry cursor
(`primeSourceWith_eq_source`), and its proof reads only the meter's allowance and per-draw
charges. The statement here covers every version, reservation and recorded grind.
`crates/binary-jolt-verifier/src/bitz/prime/sampler.rs::sample`,
`crates/binary-jolt-verifier/src/bitz/prime/meter.rs::Meter::new` -/
def PlanMeterAbortLe : Prop :=
  ∀ (hCount : PublishedPrimeCountBound) (rank : Fin 12) (choice : Fin 5) (figures : PlanWork)
    (version : BitzVersion) (grind : ℕ) (cursor : LaneCursor),
    cursor.absorbed ≤ laneRate → cursor.squeezed ≤ laneRate →
    34612 * meterScale ≤ (figures.samplerWorkAt version grind cursor).allowance →
      primeAbortProbability (.sampled (publishedInterval hCount rank choice)
        (figures.samplerWorkAt version grind cursor)) ≤ 2555 / 10000

/-- **The abort error number is at most 0.2555**, under the unproved premise `PlanMeterAbortLe`,
when the meter at the supplied work `work s` leaves the allowance one attempt needs: 34,612
weight units after the projection grind (`hAllowance`, for the shape's plan if it has one). The
cursor must lie within the rate, as Rust's lane cursor does (`hAbsorbed`, `hSqueezed`), and the
implicit `hCount` is a proof of the published prime-count bound. This bounds the number
`fullAbortError` at one shape and cursor; it is not a completeness theorem.

No result supplies `hAllowance` for every plan, and it is false for some admitted work figures.
For a sampled plan, with `work s = plan.plannedSamplerWork + (bitzVersionOf s).workBudget` and
the cursor at `(0, 0)`, the reservation equals the budget, so the meter starts at zero
(`PlanWork.samplerWorkAt`), every attempt aborts before a candidate pays its positive sieve
charge, and `fullAbortError` is one.
`crates/binary-jolt-verifier/src/bitz/prime/meter.rs::Meter::new` -/
theorem fullAbortError_le (hBound : PlanMeterAbortLe) {hCount : PublishedPrimeCountBound}
    {work : Shape → ℕ} {s : Shape} {cursor : LaneCursor}
    (hAbsorbed : cursor.absorbed ≤ laneRate) (hSqueezed : cursor.squeezed ≤ laneRate)
    (hAllowance : ∀ plan, s.plan = some plan →
      34612 * meterScale ≤ ((plan.planWork (work s)).samplerWorkAt (bitzVersionOf s)
        plan.prime.projectionGrind cursor).allowance) :
    fullAbortError hCount work s cursor ≤ 2555 / 10000 := by
  rcases hPlan : s.plan with _ | plan
  · rw [fullAbortError_of_plan_none hPlan]
    exact zero_le
  · simp only [fullAbortError, fullPrimeSource, hPlan, Option.map_some, Option.getD_some,
      _root_.BinaryJoltQed.Full.JointPlan.primeSourceWith]
    split
    · exact zero_le
    · exact hBound hCount _ _ _ _ _ _ hAbsorbed hSqueezed (hAllowance plan hPlan)

end BinaryJoltQed.Piop.Composition.Full
