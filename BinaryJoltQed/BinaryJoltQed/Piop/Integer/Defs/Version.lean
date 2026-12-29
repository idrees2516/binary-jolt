/-!
# The two versions of the integer argument

Rust runs the integer argument in one of two versions. The default version serves M alone.
The Xbigint version replaces it whenever Xbigint is configured and registered. It then also
carries the M records. Both versions run the same protocol: the same prime sources, exponent
levels, checks and challenge draws. They differ only in planner limits, the class catalogue
and one transcript label.

## What differs between the two versions

Each row names a quantity, its value in each version, the Rust code that fixes it, and the
Lean definition that fixes it today. The configured layout and the M planner fix the default
version. The class catalogue, the class layout and the front dimensions take the version.

| Quantity | Default | Xbigint | Rust | Lean today |
|---|---|---|---|---|
| Which version runs | otherwise | Xbigint configured and registered | `crates/binary-jolt-verifier/src/statement/registration.rs:63` (`bitz_version`), `crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:125-152` | `ConfiguredLayout.supported` requires `xbigint = false` (`Piop/Integer/Defs/Configured.lean`) |
| Work budget `W_BITZ` | 262,144 | 131,072 | `crates/binary-jolt-verifier/src/bitz/plan/version.rs:86-97,185-187` | `workBudget` (`Piop/Integer/Defs/PrimePlan.lean`), read by `PrimeSchedule.reservation_le`, `PrimeSchedule.initialWork` and `Planner.Feasible`; the meter model `newMeter` (`Piop/Integer/Proofs/SamplerCursor.lean`) writes 262,144 |
| Largest row exponent | tiers 9, 10, 11, 12 by `log N` | 12 | `crates/binary-jolt-verifier/src/bitz/plan/version.rs:213-225` (`r_log_cap_for`) | `Planner.rowLogCap` (`Piop/Integer/Defs/Planner.lean`) |
| First score entry (P5 cost) | bytes plus work, level and symbol terms | bytes alone | `crates/binary-jolt-verifier/src/bitz/plan/schedule.rs:336-348` (`cost`) | `Planner.score` (`Piop/Integer/Defs/Planner.lean`) |
| Retry with shared rows | allowed after `NoSchedule` | never | `crates/binary-jolt-verifier/src/bitz/plan/mod.rs:287-304` (`plan_selected`) | `Planner.SelectedLayout` (`Piop/Integer/Defs/Planner.lean`) |
| Class catalogue | the thirteen M classes | the M classes, then the ten Xbigint classes | `crates/binary-jolt-verifier/src/bitz/plan/mod.rs:165-179` (`plan_m`), `crates/binary-jolt-verifier/src/bitz/plan/mod.rs:247-268` (`plan_bigint_with_frontier`), `crates/binary-jolt-verifier/src/bitz/plan/catalog.rs:103` (`IntegerClass::ALL`) | `BitzVersion.catalogue` (`Piop/Integer/Defs/Catalogue.lean`); the M planner reads `MOpcode.all` (`Piop/Integer/Records/Defs/Record.lean`) |
| Layouts with Xbigint classes | rejected | admitted | `crates/binary-jolt-verifier/src/bitz/front.rs:327-329,377-379`, `crates/binary-jolt-verifier/src/bitz/prepared.rs:415-425,465-476` | `ClassLayout.Admits` (`Piop/Integer/Defs/Bigint/Front.lean`); `planLayout` (`Piop/Integer/Defs/Bigint/Layout.lean`) builds a layout with Xbigint classes, and `planLayout_residualBounded` (`Piop/Integer/Proofs/Bigint/Layout/Complete.lean`) bounds its residuals; `MLayout` has only M blocks |
| Constant forms of Xbigint classes in the product count | not counted | counted | `crates/binary-jolt-verifier/src/bitz/plan/frontend.rs:39-60` (`multiplications`) | `Planner.constantForms` reads M classes only |
| Pointer of Xbigint records | none | the 64-bit record layout | `crates/binary-jolt-verifier/src/bitz/plan/mod.rs:587-616` (`pointers_from_m`), `crates/binary-jolt-verifier/src/bitz/plan/version.rs:176-183` | none |
| Front dimensions: $E$, $D$, $\eta$, $3E$ coefficients $\lambda$, joint-draw degree, projection grind | M blocks only | M blocks and the Xbigint classes of positive capacity. With one such class, $E \ge 2$ and $D \ge 512$; a class with zero live records counts. With none, the M blocks alone fix them, as a lone `MULW` row gives $E = 1$, $D = 64$ | `crates/binary-jolt-verifier/src/bitz/plan/catalog.rs:205-215` (`IntegerClass::descriptor`, the bounds 513 and 512), `crates/binary-jolt-verifier/src/bitz/plan/catalog.rs:197` (the `Mulw` row of `IntegerClass::descriptor`), `crates/binary-jolt-verifier/src/bitz/plan/mod.rs:228-236` (`present_classes`), `crates/binary-jolt-verifier/src/bitz/plan/tests_bigint.rs:434`, `crates/binary-jolt-verifier/src/bitz/piop/layout.rs::IntegerLayout::from_bigint_plan`, `crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_present_with`, `crates/binary-jolt-verifier/src/bitz/piop/verify.rs::run` | `BitzVersion.frontEquations`, `BitzVersion.frontDefectBits`, `BitzVersion.drawsEta`, `BitzVersion.jointDrawDegree` (this file), and `ClassLayout.equationCount`, `ClassLayout.logBound` (`Piop/Integer/Defs/Bigint/Front.lean`); `Planner.projectionBits` and the ledger's `Epoch1.FrontShape` read M blocks only |
| Placement protocol label without an M pointer | `default/v1` | `bigint-fixture/v1` | `crates/binary-jolt-verifier/src/bitz/plan/version.rs:150-158`, `crates/binary-jolt-verifier/src/bitz/placement.rs:41-47`, `crates/binary-jolt-verifier/src/statement/integer.rs:23-28` | `BitzVersion.protocolLabel` |
| Frontier table and cached prices | default bucket | Xbigint bucket | `crates/binary-jolt-verifier/src/bitz/plan/schedule/generate.rs:435-441`, `crates/binary-jolt-verifier/src/bitz/plan/schedule.rs:382-396` | none: `PrimeSchedule.MatchesPlanner` minimizes over every chain |

This file fixes the budget and the row cap of both versions. The names `workBudget` and
`Planner.rowLogCap` keep their types and read the default version's values. `PrimeSchedule`,
`Planner.Feasible`, `Planner.score`, `Planner.AllowsFallback`, `Planner.SelectedLayout` and
`PrimeSchedule.MatchesPlanner` take the version, with the default version as default argument.
`Piop/Integer/Proofs/Version.lean` proves the reductions at the default version.

The placement label is `unified-m/v1` in both versions whenever the integer placement has an M
pointer. Rust keeps that pointer exactly when M has reserved ranks, even if every reserved rank
is dead (`crates/binary-jolt-arith/src/integer/placement.rs:368-370`). The frontier
tables only prune the planner's search. They follow from the budget and the score, so Lean needs
no counterpart.

## What the two versions share

Rust builds the Xbigint version from the default one and changes only `xbigint` and
`work_budget` (`crates/binary-jolt-verifier/src/bitz/plan/version.rs:90-94`). So both share the
work weights (`meterScale`, `sieveCharge`, `productCharge`, `permutationCharge`), the sampler's
Miller–Rabin parameters, the published primes and intervals, the auxiliary-commitment caps, the
record width of the pointer layout, the cap of 12 on row exponents for shared rows and the GKR
constants. The prime phase, the exponent levels and the checks of the front read no other
version field. `crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic_stream` passes
the version only to the prime phase and to the layout check.

## Main definitions

* `BitzVersion`: the two versions.
* `BitzVersion.select`: the version that Rust runs for a configuration.
* `BitzVersion.workBudget`, `BitzVersion.rowLogCap`, `BitzVersion.scoreCountsWork`,
  `BitzVersion.allowsSharedFallback`, `BitzVersion.admitsXbigintClasses`,
  `BitzVersion.protocolLabel`: the quantities that differ.
* `FrontClasses`, `BitzVersion.frontEquations`, `BitzVersion.frontDefectBits`,
  `BitzVersion.drawsEta`, `BitzVersion.jointDrawCount`, `BitzVersion.jointDrawDegree`,
  `BitzVersion.lambdaCount`: the dimensions of the front's arithmetic check. The Xbigint version
  covers the Xbigint classes too. `projectionGrindBitsAt` in `Piop/Integer/Defs/PrimePlan.lean`
  gives the projection grind at a defect bound.
-/

namespace BinaryJoltQed.Piop.Integer

/-- **The two versions of the integer argument.** The default version serves M alone. The
Xbigint version serves M together with Xbigint.
`crates/binary-jolt-verifier/src/bitz/plan/version.rs::BitzConfiguration` -/
inductive BitzVersion
  /-- The version without Xbigint classes. -/
  | default
  /-- The version with the Xbigint classes after the M classes. -/
  | xbigint
  deriving DecidableEq, Repr

namespace BitzVersion

/-- **The version that Rust runs.** It is the Xbigint version exactly when the execution has
an Xbigint registration and the configuration enables Xbigint.
`crates/binary-jolt-verifier/src/statement/registration.rs::bitz_version` -/
def select (registered xbigint : Bool) : BitzVersion :=
  if registered && xbigint then .xbigint else .default

/-- Whether the version carries the Xbigint classes.
`crates/binary-jolt-verifier/src/bitz/plan/version.rs::BitzVersion::includes_xbigint` -/
def includesXbigint : BitzVersion → Bool
  | .default => false
  | .xbigint => true

/-- **The work budget `W_BITZ`**, in weight units: 262,144 for the default version, and half
of that for the Xbigint version. The prime phase's meter starts from this budget.
`crates/binary-jolt-verifier/src/bitz/plan/version.rs::BitzConfiguration::parameters` -/
def workBudget : BitzVersion → Nat
  | .default => 262144
  | .xbigint => 131072

/-- **The largest row exponent** for a bit vector of $2^n$ bits, and never more than $n$. The
default version tiers it: 9 up to $n = 22$, 10 up to 26, 11 up to 28 and 12 above. The
Xbigint version allows 12 at every $n$.
`crates/binary-jolt-verifier/src/bitz/plan/version.rs::BitzVersion::r_log_cap_for`,
`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::ScheduleRequest::fixed_costs` -/
def rowLogCap : BitzVersion → Nat → Nat
  | .default, logBits => min logBits (if logBits ≤ 22 then 9 else if logBits ≤ 26 then 10
      else if logBits ≤ 28 then 11 else 12)
  | .xbigint, logBits => min logBits 12

/-- **Whether the planner's first score entry adds the work terms.** The default version adds
one byte per 64 work units, 512 bytes per level and one byte per 65,536 symbol bytes. The
Xbigint version scores the expected bytes alone.
`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::cost` -/
def scoreCountsWork : BitzVersion → Bool
  | .default => true
  | .xbigint => false

/-- **Whether the planner retries with shared rows** when no schedule fits the per-class
layout. Only the default version retries.
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_selected` -/
def allowsSharedFallback : BitzVersion → Bool
  | .default => true
  | .xbigint => false

/-- **Whether the front admits a layout with Xbigint classes.** The default version rejects
such a layout before the prime phase.
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic_stream`,
`crates/binary-jolt-verifier/src/bitz/plan/frontend.rs::multiplications` -/
def admitsXbigintClasses (version : BitzVersion) : Bool :=
  version.includesXbigint

/-- **The protocol label absorbed at placement.** An M pointer in the integer placement selects
the unified label in both versions. Otherwise each version has its own label.

The flag `hasMPointer` says whether the placement has an M pointer. Rust keeps that pointer
exactly when M has reserved ranks. So the flag can be true when no M record is live: a positive
live count is not the test.
`crates/binary-jolt-verifier/src/bitz/plan/version.rs::BitzVersion::protocol`,
`crates/binary-jolt-verifier/src/bitz/placement.rs::commit_preamble`,
`crates/binary-jolt-verifier/src/statement/integer.rs::FamilyDescriptor::has_integer_records`,
`crates/binary-jolt-arith/src/integer/placement.rs::RecordPlacement::pointer` -/
def protocolLabel (version : BitzVersion) (hasMPointer : Bool) : String :=
  if hasMPointer then "binary-jolt/bitz-integer/unified-m/v1"
  else match version with
    | .default => "binary-jolt/bitz-integer/default/v1"
    | .xbigint => "binary-jolt/bitz-integer/bigint-fixture/v1"

end BitzVersion

/-! ### The front's dimensions in each version -/

/-- **The defect bound $D_c$ of an Xbigint class**, in bits: 513 for `MULMOD` and 512 for
`INVMOD`.
`crates/binary-jolt-verifier/src/bitz/plan/catalog.rs::IntegerClass::descriptor` (`defect_bits`) -/
def bigintDefectBits (invmod : Bool) : Nat :=
  if invmod then 512 else 513

/-- **The equations of an Xbigint class**: two, the main equation and its guard.
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::equations` -/
def bigintEquationCount : Nat := 2

/-- **The classes that the front's arithmetic check covers**, summarized. Read it as: the most
equations and the largest defect bound of the M blocks (zero without M), and whether some
`MULMOD` or `INVMOD` class is occupied. -/
structure FrontClasses where
  /-- The most equations of an M block, or zero without M blocks. -/
  mEquations : Nat
  /-- The largest defect bound of an M block, or zero without M blocks. -/
  mDefectBits : Nat
  /-- Some Xbigint `MULMOD` class is occupied. -/
  mulmod : Bool
  /-- Some Xbigint `INVMOD` class is occupied. -/
  invmod : Bool

namespace BitzVersion

variable (version : BitzVersion) (classes : FrontClasses)

/-- Whether the version's front covers an occupied Xbigint class. -/
def coversBigint : Bool :=
  version.includesXbigint && (classes.mulmod || classes.invmod)

/-- **The number $E$ of equation slots**: the most equations of a covered class, at least one.
The default version covers the M blocks only.
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs::IntegerLayout::from_bigint_plan`,
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs::ClassKind::equations` -/
def frontEquations : Nat :=
  max 1 (max classes.mEquations (if version.coversBigint classes then bigintEquationCount else 0))

/-- **The defect bound $D$** that prices the sampled prime: the largest bound of a covered class.
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_present_with` (`defect_bits`) -/
def frontDefectBits : Nat :=
  max classes.mDefectBits
    (max (if version.includesXbigint && classes.mulmod then bigintDefectBits false else 0)
      (if version.includesXbigint && classes.invmod then bigintDefectBits true else 0))

/-- **Whether the joint draw includes the guard coefficients $\eta$**: exactly when $E > 1$.
`crates/binary-jolt-verifier/src/bitz/piop/verify.rs::OuterChallenges::new` -/
def drawsEta : Bool :=
  decide (1 < version.frontEquations classes)

/-- **The number of coordinates of the joint draw $\tau \| \eta$**: $m$ for $\tau$ and $E - 1$
for $\eta$, where $m$ is the slot exponent.
`crates/binary-jolt-verifier/src/bitz/piop/verify.rs::run` -/
def jointDrawCount (logSlots : Nat) : Nat :=
  logSlots + (version.frontEquations classes - 1)

/-- **The degree of the joint draw**: $m$, plus one when it draws $\eta$.
`crates/binary-jolt-verifier/src/bitz/plan/prime.rs::FqSites::new`,
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs::IntegerLayout::outer_draw_loss` -/
def jointDrawDegree (logSlots : Nat) : Nat :=
  logSlots + if version.drawsEta classes then 1 else 0

/-- **The number of coefficients $\lambda$**: one per terminal claim, $3E$.
`crates/binary-jolt-verifier/src/bitz/piop/verify.rs::run` (`claim_count`) -/
def lambdaCount : Nat :=
  3 * version.frontEquations classes

end BitzVersion

end BinaryJoltQed.Piop.Integer
