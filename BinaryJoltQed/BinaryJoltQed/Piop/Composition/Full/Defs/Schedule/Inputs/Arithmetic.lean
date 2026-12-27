import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Inputs.AdviceOpening
import BinaryJoltQed.Verifier.Commitment.Whir.Defs.AuxiliaryTables
import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Derived

/-!
# The BitZ front under Xbigint, from the joint plan

The full ledger reads the BitZ front under Xbigint as a `FrontShape`: a plan in the M version's
form, the M capacities, the prime sampler's run and the auxiliary WHIR opening. Rust keeps one
plan type for both versions. Lean keeps two: `Spec.BitzPlan` for the M version and
`Full.JointPlan` for the joint planner. This file maps the joint plan to the M form and adds the
auxiliary opening from the WHIR schedule.

## What the map keeps

* The layout kind, the record and bit exponents, the levels and the auxiliary rate.
* The prime table's row from the largest row exponent, and the sampled interval's column.
* The work reservation is zero. The joint plan does not keep it, and the ledger reads no
  value from it: the front's reservation check is one event with no draw.

## The sampler run

The sampler reads its draws from the transcript until it accepts a prime. Its run is no
function of the shape. The front takes the zero run as an index, as `ReplayShape.ofShape`
does for the M front.

## The auxiliary opening

Rust opens the auxiliary root with the public schedule of its parameter set at its row
exponent. Rates 1 to 4 use the trace sets 1 to 4, and rates 5 to 8 the auxiliary sets 7 to 10.
Rust rejects every other rate. `publicSchedule` reads both tables. Rust has no record for the
largest row exponents of sets 7 to 10, and rejects them. On an admitted plan of several levels
neither case arises: the schedule is present (`Full.JointPlan.auxiliarySchedule_isSome`).

## Main definitions

* `Full.JointPlan.toBitzPlan`: the joint plan in the M version's form.
* `auxiliaryParameterSet`, `Spec.BitzPlan.auxiliarySchedule`: the auxiliary WHIR schedule.
* `Full.JointPlan.toFrontShape`, `Shape.arithmeticInput`: the front the ledger reads.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open Piop.Ledger.Epoch1 (FrontShape SamplerRun WhirDraw)
open Verifier.Whir (Schedule publicSchedule)

/-- **The row of the prime tables for a largest row exponent `rMax`**: `rMax - 1`. The tables
have twelve rows, for `rMax` from 1 to 12. Admission keeps `rMax` in that range, so the bound
never binds on an admitted plan (`JointPlan.mFormRecovers_of_levelsAdmitted`).

`crates/binary-jolt-verifier/src/bitz/plan/prime.rs::PrimeSource` -/
def primeRank (rMax : ℕ) : Fin 12 :=
  ⟨min (rMax - 1) 11, by omega⟩

/-- **The column of the prime table for a sampled interval** of `eighths` eighths: the low end
is `eighths / 8` of the high end, and `eighths` runs from 2 to 6. Column `k` holds `k + 2`
eighths (`Integer.intervalEighths`). Admission keeps `eighths` in range, so the bound never
binds on an admitted plan.

`crates/binary-jolt-verifier/src/bitz/plan/prime.rs::PrimeSource::Sampled` -/
def intervalChoice (eighths : ℕ) : Fin 5 :=
  ⟨min (eighths - 2) 4, by omega⟩

/-- **The prime source of a joint plan in the M version's form**: fixed stays fixed, and a
sampled interval becomes its column of the prime table.

`crates/binary-jolt-verifier/src/bitz/plan/prime.rs::PrimeSource` -/
def _root_.BinaryJoltQed.Full.PrimeSource.toBitzPrime :
    _root_.BinaryJoltQed.Full.PrimeSource → Spec.BitzPrime
  | .fixed .. => .fixed
  | .sampled _ eighths .. => .sampled (intervalChoice eighths)

/-- **The joint plan in the M version's form.**

* The layout is the per-class layout, or the shared layout at the shared row width.
* The slot exponent is the record exponent. The bit exponent is the bit cube's exponent.
* Each level keeps its bit and row exponents.
* The prime table's row comes from the largest row exponent.
* The work reservation is zero, since the joint plan does not keep it. The ledger reads no
  value from it.

Read `plan.toBitzPlan`. Rust has one plan type, so there is no Rust map. The fields follow
`IntegerLayout::from_bigint_plan`, whose slot exponent is the bit width of the total capacity
minus one, the planner's `log_records`.

`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::BitzPlan`,
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_present_with` (`log_records`),
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs::IntegerLayout::from_bigint_plan` -/
def _root_.BinaryJoltQed.Full.JointPlan.toBitzPlan (plan : _root_.BinaryJoltQed.Full.JointPlan) :
    Spec.BitzPlan where
  layout := (plan.sharedWidth.map Spec.BitzLayout.shared).getD .primary
  logSlots := plan.logRecords
  logBits := plan.logN
  levels := plan.levels.map fun level => ⟨level.n, level.r⟩
  rank := primeRank plan.rMax
  prime := plan.prime.toBitzPrime
  reservation := 0
  auxiliaryRate := plan.auxiliaryRate

/-- **The number of sheet columns' variables of the auxiliary table**: 8. The rest of its
variables index rows. `crates/binary-jolt-verifier/src/bitz/auxiliary/mod.rs:99` -/
def auxiliarySheetColumnLog : ℕ := 8

/-- **The WHIR parameter set of the auxiliary root at rate `2^-rate`**: the set of shrink one at
that rate. Rates 1 to 4 are sets 1 to 4. Rates 5 to 8 are the auxiliary sets 7 to 10. No set has
shrink one at another rate, and Rust rejects it, so the result is `none` there.

`crates/binary-jolt-verifier/src/bitz/auxiliary/mod.rs::parameter_set`,
`crates/binary-jolt-verifier/src/whir/params.rs::PARAMETER_SETS` -/
def auxiliaryParameterSet (rate : ℕ) : Option UInt8 :=
  if 1 ≤ rate ∧ rate ≤ 4 then some (UInt8.ofNat rate)
  else if 5 ≤ rate ∧ rate ≤ 8 then some (UInt8.ofNat (rate + 2))
  else none

/-- **The WHIR schedule of the auxiliary opening**, present for a plan with an auxiliary root.
It is the public schedule of the rate's parameter set, at the row exponent of the auxiliary
table. The row exponent is the table's variables less its eight column variables, and at
least one.

Read `plan.auxiliarySchedule`. It is `none` for one level. It is also `none` where Rust has no
set for the rate or no record for the set and row exponent, which Rust rejects. On an admitted
joint plan of several levels it is present (`Full.JointPlan.auxiliarySchedule_isSome`).

`crates/binary-jolt-verifier/src/bitz/auxiliary/mod.rs::AuxSource::new` (the geometry),
`crates/binary-jolt-verifier/src/bitz/auxiliary/mod.rs::AuxSource::schedule` -/
def _root_.BinaryJoltQed.Spec.BitzPlan.auxiliarySchedule (plan : Spec.BitzPlan) :
    Option Schedule := do
  let width ← Piop.Ledger.auxiliaryVariables plan
  let rate ← plan.auxiliaryRate
  let set ← auxiliaryParameterSet rate
  publicSchedule set ⟨max (width - auxiliarySheetColumnLog) 1⟩

/-- **The BitZ front of a joint plan** at the M capacities `capacities`.

* The plan is the joint plan in the M version's form.
* The sampler run is zero. Rust reads it from the transcript, so the shape does not fix it.
* The commit samples and the opening draws come from the auxiliary schedule, none without one.

`crates/binary-jolt-verifier/src/bitz/piop/layout.rs::IntegerLayout::from_bigint_plan`,
`crates/binary-jolt-verifier/src/bitz/prime/sampler.rs::sample`,
`crates/binary-jolt-verifier/src/bitz/auxiliary/mod.rs::AuxSource::schedule` -/
def _root_.BinaryJoltQed.Full.JointPlan.toFrontShape (plan : _root_.BinaryJoltQed.Full.JointPlan)
    (capacities : Fin Verifier.mClassCount → ℕ) : FrontShape where
  plan := plan.toBitzPlan
  capacities := capacities
  sampler := ⟨0, 0⟩
  commitSamples := (plan.toBitzPlan.auxiliarySchedule.map Schedule.commitSamples).getD 0
  opening := (plan.toBitzPlan.auxiliarySchedule.map Schedule.ledgerDraws).getD []

/-- **A front with no plan**: no level, no auxiliary root and no draws. The ledger reads the
Xbigint front only with a joint plan, so this value is never read. -/
def emptyFront (capacities : Fin Verifier.mClassCount → ℕ) : FrontShape :=
  ⟨⟨.primary, 0, 0, [], 0, .fixed, 0, none⟩, capacities, ⟨0, 0⟩, 0, []⟩

/-- **The BitZ front under Xbigint, from the shape**: the front of the shape's joint plan at the
declared M capacities, or `emptyFront` without a joint plan.

Read `s.arithmeticInput`. Pass it as the `arithmetic` field of `LedgerInputs`.

`crates/binary-jolt-verifier/src/statement/bigint.rs::FamilyDescriptor::with_bigint_counts`,
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs::IntegerLayout::from_bigint_plan` -/
def Shape.arithmeticInput (s : Shape) : FrontShape :=
  (s.plan.map (·.toFrontShape s.core.integerCapacity)).getD (emptyFront s.core.integerCapacity)

end BinaryJoltQed.Spec.Full.Epoch1
