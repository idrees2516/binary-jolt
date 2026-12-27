import BinaryJoltQed.Spec.Full.Epoch1.SlotSpans

/-!
# A concrete model of Rust's BitZ planner

`Full.Epoch1.Mirrors.plan` is abstract. This module defines the planner that Rust runs, as far as
the layout law and the levels law read its plan. Those laws read the bit exponent, the record
exponent, the shared width, the levels and the auxiliary rate.

The model computes these values as Rust does. A per-class plan takes its bit exponent from the
slot spans and its record exponent from the reserved records. A shared plan adds the shared
width to the record exponent. The schedule search runs over the row exponents `1` to the row
cap. For each it reads the candidate row chains of the frontier table. Rust builds the levels of
the best candidate with its level check, and picks the auxiliary rate with `choose_rate`.

Seven parts of the planner stay abstract, in `PlannerParts`. They are the checks before
planning, the frontier table, the prime choice, the pricing of a candidate, the auxiliary
closing cost, the table-width gate of a shared plan, and the plan fields that the two laws do
not read. `TabledParts.toParts` (`Planner/TabledBucket.lean`) fixes four of them as Rust computes
them: the checks, the frontier table, the closing cost and the gate. Three callbacks remain: the
prime choice, the pricing and the plan fields.

The pieces of the slot spans enter only through their total area, in `slotSpanLogBits`. Rust
sorts the pieces before it places them, but the bit exponent reads only the sum. No theorem
downstream reads the order or the offsets: the plan's rectangles are an abstract field here.

## Main definitions

* `chainOf`, `checkedLevels`: Rust's level chain and its check.
* `chooseRate`: the auxiliary rate of `choose_rate`.
* `PlannerParts`: the abstract parts of the planner.
* `selectSchedule`: Rust's least-score schedule search.
* `plannerPlan`: the planner, a per-class plan with the shared fallback.
* `withPlanner`: mirrors whose planner is `plannerPlan`.
* `FrontierRowsBounded`: the frontier table's bucket for a row cap holds only rows within it.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open Bytecode

/-! ### The level chain -/

/-- **The levels of a row chain.** The first level has `2^n` bits. Each later level starts at the
partial table of the one before, of `2^(n - r + 7)` bits. Only the last level is terminal.

Read `chainOf n rows`. `rows` lists the row exponents, first level first.

`crates/binary-jolt-verifier/src/bitz/plan/geometry.rs::checked_levels`,
`crates/binary-jolt-verifier/src/bitz/plan/geometry.rs::Level::partial_log` -/
def chainOf : ℕ → List ℕ → List _root_.BinaryJoltQed.Full.JointLevel
  | _, [] => []
  | n, r :: rest => ⟨n, r, rest.isEmpty⟩ :: chainOf (n - r + 7) rest

/-- **Rust's check of a level chain.** The chain exists when the bit exponent is at most 36, there
are at most `maxLevels n` rows, and every level is admitted under the row cap 12.

Read `checkedLevels n rows`. It is `none` where Rust's `Levels::chain` returns an error. Past a
failed level Rust stops, so the later bit exponents do not matter.

`crates/binary-jolt-verifier/src/bitz/plan/geometry.rs::Levels::chain`,
`crates/binary-jolt-verifier/src/bitz/plan/geometry.rs::checked_levels` -/
def checkedLevels (n : ℕ) (rows : List ℕ) : Option (List _root_.BinaryJoltQed.Full.JointLevel) :=
  if n ≤ _root_.BinaryJoltQed.Full.bitzLogNMax ∧
      rows.length ≤ _root_.BinaryJoltQed.Full.maxLevels n ∧
      (chainOf n rows).all (·.admitted _root_.BinaryJoltQed.Full.bitzRLogCap) = true then
    some (chainOf n rows)
  else none

/-- **The column exponent of the terminal level of a row chain.** It is `none` for an empty chain,
for a nonterminal level without a continuation, and for a last row above the bits. Rust aborts the
plan in those cases.

`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::Tail::terminal_column_log` -/
def terminalColumnLog : ℕ → List ℕ → Option ℕ
  | _, [] => none
  | n, [r] => if r ≤ n then some (n - r) else none
  | n, r :: s :: rest => if 8 ≤ r ∧ r < n then terminalColumnLog (n - r + 7) (s :: rest) else none

/-! ### The auxiliary rate -/

/-- **The capacity exponent of the auxiliary tables.** A chain of several levels commits the
partial table of its first level, of `2^(n - r + 7)` bits. A chain of three or more levels adds
one to the exponent.

`crates/binary-jolt-verifier/src/bitz/plan/geometry.rs::aux_log_capacity`,
`crates/binary-jolt-verifier/src/bitz/plan/schedule/generate.rs::Suffix::prepend` -/
def auxCapacityOf (n r : ℕ) (more : List ℕ) : ℕ :=
  if more.isEmpty then n - r + 7 else n - r + 7 + 1

/-- **The largest rate exponent that `choose_rate` tries.** It fills the symbol target of `2^24`
bytes, clamped to the floor 4 and the maximum 8.

`crates/binary-jolt-verifier/src/bitz/plan/aux.rs::choose_rate`,
`crates/binary-jolt-verifier/src/bitz/plan/version.rs::BitzVersion::DEFAULT` -/
def auxRateTop (logCapacity : ℕ) : ℕ :=
  min (max (if logCapacity ≤ 27 then 27 - logCapacity else 0) 4) 8

/-- **The first least element of a list under a key.** A later element replaces the current one
only when its key is strictly smaller, as in Rust's searches. -/
def firstLeast {α : Type} (key : α → ℕ) (l : List α) : Option α :=
  l.foldl (fun best a => match best with
    | none => some a
    | some b => if key a < key b then some a else some b) none

/-- **The auxiliary rate exponent that `choose_rate` picks.** It tries the rate exponents from 1
to `auxRateTop`. It keeps those whose symbols fit `2^30` bytes, and picks the least closing cost.

Read `chooseRate closing logCapacity`. `closing` is the order key of Rust's closing cost. It is
`none` when no rate fits.

`crates/binary-jolt-verifier/src/bitz/plan/aux.rs::choose_rate` -/
def chooseRate (closing : ℕ → ℕ → ℕ) (logCapacity : ℕ) : Option ℕ :=
  firstLeast (closing logCapacity)
    (((List.range (auxRateTop logCapacity)).map (· + 1)).filter fun rate =>
      2 ^ (logCapacity + rate) / 8 ≤ 2 ^ 30)

/-- **The auxiliary rate of a row chain.** A chain of one level has none. A longer chain has the
rate of `chooseRate` for its auxiliary capacity.

`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::ScheduleRequest::select` -/
def candidateRate (closing : ℕ → ℕ → ℕ) (n : ℕ) : List ℕ → Option ℕ
  | r :: _ :: more => chooseRate closing (auxCapacityOf n r more)
  | _ => none

/-- **The chain has a rate, or needs none.** Rust skips a chain of several levels without a rate.

`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::ScheduleRequest::select` -/
def rateAvailable (closing : ℕ → ℕ → ℕ) (n : ℕ) : List ℕ → Bool
  | r :: _ :: more => (chooseRate closing (auxCapacityOf n r more)).isSome
  | _ => true

/-- **The auxiliary capacity exceeds the bit cube.** Rust aborts the plan in that case.

`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::ScheduleRequest::select` -/
def auxAborts (n : ℕ) : List ℕ → Bool
  | r :: _ :: more => decide (n < auxCapacityOf n r more)
  | _ => false

/-! ### The abstract parts and the schedule search -/

/-- **The inputs of one schedule search.** They fix Rust's `ScheduleRequest`.

`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::ScheduleRequest` -/
structure ScheduleRequest where
  /-- The bit exponent of the first level. -/
  logN : ℕ
  /-- The record exponent of the layout. -/
  logRecords : ℕ
  /-- The capacity header. -/
  entries : Full.Epoch1.RecordEntries
  /-- The shared width of a shared-record plan. -/
  sharedWidth : Option ℕ

/-- **The fields of a plan that the layout and levels laws do not read.**

`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::BitzPlan` -/
structure PlanExtras where
  /-- The rectangles of the per-class layout. -/
  rectangles : List _root_.BinaryJoltQed.Full.JointRectangle
  /-- The largest defect over the classes. -/
  defectBits : ℕ
  /-- The rows over `F_q`. -/
  fqRows : ℕ
  /-- The joint draw carries guards. -/
  guards : Bool
  /-- The largest pointer chunk count. -/
  pointerChunks : Option ℕ
  /-- The committed advice and pointer bits. -/
  committedBits : ℕ

/-- **The parts of Rust's planner that stay abstract.** The layout law reads none of them. The
levels law reads only the frontier table, through `FrontierRowsBounded`.

Read a value `parts`.

* `admits` holds Rust's checks before planning: the trace length, the execution model and the
  class counts.
* `bucket xbigint n rMax` lists the row chains of the frontier table for `2^n` bits and row cap
  `rMax`.
* `prime` is Rust's prime choice for a row cap. `none` aborts, and `some none` skips the cap.
* `price` passes the terminal bound and the work budget and gives the score. `none` skips.
* `closing` is the order key of the auxiliary closing cost.
* `sharedTablesFit` is the table-width gate of a shared plan, given the low rows.
* `extras` gives the plan fields that the laws do not read.

`crates/binary-jolt-verifier/src/bitz/plan/schedule/generate.rs::tabled_bucket`,
`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::ScheduleRequest::select`,
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_shared` -/
structure PlannerParts where
  /-- Rust's checks before planning. -/
  admits : Configuration → ℕ → Full.Epoch1.RecordEntries → Bool
  /-- The row chains of the frontier table. -/
  bucket : Bool → ℕ → ℕ → List (List ℕ)
  /-- The prime choice for a row cap. -/
  prime : Bool → ScheduleRequest → ℕ →
    Option (Option _root_.BinaryJoltQed.Full.PrimeSource)
  /-- The bound checks and the score of a candidate. -/
  price : Bool → ScheduleRequest → ℕ → List ℕ → Option ℕ
  /-- The order key of the auxiliary closing cost. -/
  closing : ℕ → ℕ → ℕ
  /-- The table-width gate of a shared plan. -/
  sharedTablesFit : Full.Epoch1.RecordEntries → ℕ → Bool
  /-- The plan fields that the laws do not read. -/
  extras : Configuration → ℕ → Full.Epoch1.RecordEntries → Option ℕ → PlanExtras

/-- **The frontier table respects its row caps.** Every row of a chain in the bucket of row cap
`rMax` is at most `rMax`. Rust's select loop relies on it and does not check it. Neither the
loops over row caps and candidates nor the update of the best choice in `select` compares a row
with `rMax`.

Read `FrontierRowsBounded parts`. It is a fact about the generated table, not about the code.

`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::ScheduleRequest::select`,
`crates/binary-jolt-verifier/src/bitz/plan/schedule/generate.rs::tabled_bucket`,
`crates/binary-jolt-verifier/src/bitz/plan/schedule/frontier.rs::ROWS` -/
def FrontierRowsBounded (parts : PlannerParts) : Prop :=
  ∀ xbigint n rMax rows, rows ∈ parts.bucket xbigint n rMax → ∀ r ∈ rows, r ≤ rMax

/-- **The schedule that the search selects.** It records the row cap, the row chain and the prime.

`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::Choice` -/
structure ScheduleChoice where
  /-- The row cap of the bucket. -/
  rMax : ℕ
  /-- The row exponents, first level first. -/
  rows : List ℕ
  /-- The prime source. -/
  prime : _root_.BinaryJoltQed.Full.PrimeSource

/-- **The row cap of the search.** It is the version's cap for the bit cube, at most the bits.

`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::ScheduleRequest::fixed_costs` -/
def rowCap (xbigint : Bool) (n : ℕ) : ℕ :=
  min (_root_.BinaryJoltQed.Full.rLogCapFor xbigint n) n

/-- **The row exponents from 1 to `top`.** -/
def rowExponents (top : ℕ) : List ℕ :=
  (List.range top).map (· + 1)

/-- **One candidate of the select loop.** `none` aborts the plan. `some none` skips the candidate.
`some (some score)` gives its score.

`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::ScheduleRequest::select` -/
def candidateScore (parts : PlannerParts) (xbigint : Bool) (req : ScheduleRequest) (rMax : ℕ)
    (rows : List ℕ) : Option (Option ℕ) :=
  if (terminalColumnLog req.logN rows).isNone || auxAborts req.logN rows then none
  else if rateAvailable parts.closing req.logN rows then some (parts.price xbigint req rMax rows)
  else some none

/-- **Keep the better of the current best and a candidate.** A candidate replaces the best only
with a strictly smaller score. -/
def keepBetter (rMax : ℕ) (prime : _root_.BinaryJoltQed.Full.PrimeSource) (rows : List ℕ)
    (score : ℕ) : Option (ℕ × ScheduleChoice) → Option (ℕ × ScheduleChoice)
  | some (least, choice) =>
    if score < least then some (score, ⟨rMax, rows, prime⟩) else some (least, choice)
  | none => some (score, ⟨rMax, rows, prime⟩)

/-- **One step over the chains of a bucket.** -/
def scheduleStep (parts : PlannerParts) (xbigint : Bool) (req : ScheduleRequest) (rMax : ℕ)
    (prime : _root_.BinaryJoltQed.Full.PrimeSource) (best : Option (ℕ × ScheduleChoice))
    (rows : List ℕ) : Option (Option (ℕ × ScheduleChoice)) :=
  match candidateScore parts xbigint req rMax rows with
  | none => none
  | some none => some best
  | some (some score) => some (keepBetter rMax prime rows score best)

/-- **One step over the row caps.** -/
def bucketStep (parts : PlannerParts) (xbigint : Bool) (req : ScheduleRequest)
    (best : Option (ℕ × ScheduleChoice)) (rMax : ℕ) : Option (Option (ℕ × ScheduleChoice)) :=
  match parts.prime xbigint req rMax with
  | none => none
  | some none => some best
  | some (some prime) =>
    (parts.bucket xbigint req.logN rMax).foldlM (scheduleStep parts xbigint req rMax prime) best

/-- **Rust's schedule search.** It runs over the row caps from 1 to `rowCap`, and over the chains
of each bucket. It keeps the first candidate of least score.

Read `selectSchedule parts xbigint req`. The outer `none` aborts the plan. `some none` means that
no schedule meets the caps.

`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::ScheduleRequest::select`,
`crates/binary-jolt-verifier/src/bitz/plan/schedule/cut.rs::BigintFrontier::schedule_for` -/
def selectSchedule (parts : PlannerParts) (xbigint : Bool) (req : ScheduleRequest) :
    Option (Option ScheduleChoice) :=
  ((rowExponents (rowCap xbigint req.logN)).foldlM (bucketStep parts xbigint req) none).map
    fun best => best.map (·.2)

/-! ### The planner -/

/-- **The plan built from a selected schedule.** The levels pass Rust's check, and the rate comes
from `choose_rate`.

`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::finish_schedule` -/
def finishPlan (parts : PlannerParts) (cfg : Configuration) (logT : ℕ)
    (entries : Full.Epoch1.RecordEntries) (logN logRecords : ℕ) (sharedWidth : Option ℕ)
    (choice : ScheduleChoice) : Option _root_.BinaryJoltQed.Full.JointPlan :=
  (checkedLevels logN choice.rows).map fun levels =>
    let extras := parts.extras cfg logT entries sharedWidth
    { logN := logN
      rectangles := extras.rectangles
      logRecords := logRecords
      defectBits := extras.defectBits
      fqRows := extras.fqRows
      guards := extras.guards
      prime := choice.prime
      levels := levels
      auxiliaryRate := candidateRate parts.closing logN choice.rows
      pointerChunks := extras.pointerChunks
      committedBits := extras.committedBits
      sharedWidth := sharedWidth }

/-- **The search inputs of a per-class plan.** The bit exponent is that of the slot spans. The
record exponent covers the reserved M and Xbigint records.

`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_present_with` -/
def perClassRequest (entries : Full.Epoch1.RecordEntries) : ScheduleRequest :=
  { logN := slotSpanLogBits entries
    logRecords :=
      Full.clog2 (Full.Epoch1.integerReserved entries + Full.Epoch1.bigintReserved entries)
    entries := entries
    sharedWidth := none }

/-- **How the per-class planner ends.** It plans, finds no schedule, or fails otherwise. Only the
second case falls back to the shared plan. -/
inductive PlannerOutcome
  /-- A plan, `none` when no class is present. -/
  | planned (plan : Option _root_.BinaryJoltQed.Full.JointPlan)
  /-- No schedule meets the caps. -/
  | noSchedule
  /-- Another error. -/
  | failed

/-- **Rust's per-class planner.** No present class gives no plan. A bit exponent above 36 fails.
Otherwise the schedule search runs on the slot spans.

`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_present_with` -/
def perClassOutcome (parts : PlannerParts) (cfg : Configuration) (logT : ℕ)
    (entries : Full.Epoch1.RecordEntries) : PlannerOutcome :=
  if Full.Epoch1.integerReserved entries + Full.Epoch1.bigintReserved entries = 0 then
    .planned none
  else if _root_.BinaryJoltQed.Full.bitzLogNMax < slotSpanLogBits entries then .failed
  else
    match selectSchedule parts cfg.xbigint (perClassRequest entries) with
    | none => .failed
    | some none => .noSchedule
    | some (some choice) =>
      match finishPlan parts cfg logT entries (perClassRequest entries).logN
          (perClassRequest entries).logRecords none choice with
      | none => .noSchedule
      | some plan => .planned (some plan)

/-- **The shared width.** It is the ceiling logarithm of the widest present M class.

`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_shared` -/
def sharedWidthOf (entries : Full.Epoch1.RecordEntries) : ℕ :=
  Full.clog2 ((((List.finRange 13).filter fun opcode =>
    0 < entries.capacityOf (.m opcode)).map fun opcode =>
      (Full.mDescriptor opcode).logicalBits).foldl max 0)

/-- **The search inputs of a shared plan.** The bit exponent adds the shared width to the record
exponent of the M reservation.

`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_shared` -/
def sharedRequest (entries : Full.Epoch1.RecordEntries) : ScheduleRequest :=
  { logN := Full.clog2 (Full.Epoch1.integerReserved entries) + sharedWidthOf entries
    logRecords := Full.clog2 (Full.Epoch1.integerReserved entries)
    entries := entries
    sharedWidth := some (sharedWidthOf entries) }

/-- **Rust's shared-record plan.** It needs only M classes, a reservation within the trace, a
record exponent at most 28, at most 5 low rows, and tables that fit.

`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_shared` -/
def sharedRecordPlan (parts : PlannerParts) (cfg : Configuration) (logT : ℕ)
    (entries : Full.Epoch1.RecordEntries) : Option _root_.BinaryJoltQed.Full.JointPlan :=
  if Full.Epoch1.bigintReserved entries ≠ 0 ∨ Full.Epoch1.integerReserved entries = 0 ∨
      2 ^ logT < Full.Epoch1.integerReserved entries ∨ 28 < (sharedRequest entries).logRecords ∨
      _root_.BinaryJoltQed.Full.bitzLogNMax < (sharedRequest entries).logN ∨
      5 < min _root_.BinaryJoltQed.Full.bitzRLogCap (sharedRequest entries).logN -
        sharedWidthOf entries ∨
      parts.sharedTablesFit entries (min _root_.BinaryJoltQed.Full.bitzRLogCap
        (sharedRequest entries).logN - sharedWidthOf entries) = false then none
  else
    match selectSchedule parts false (sharedRequest entries) with
    | some (some choice) =>
      finishPlan parts cfg logT entries (sharedRequest entries).logN
        (sharedRequest entries).logRecords (some (sharedWidthOf entries)) choice
    | _ => none

/-- **Rust's planner.** It runs the per-class planner. Without Xbigint, a missing schedule falls
back to the shared plan.

Read `plannerPlan parts cfg logT entries`. The outer `none` is a planner error. The inner `none`
means that no class is present.

`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_selected`,
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_bigint_with_frontier` -/
def plannerPlan (parts : PlannerParts) (cfg : Configuration) (logT : ℕ)
    (entries : Full.Epoch1.RecordEntries) : Option (Option _root_.BinaryJoltQed.Full.JointPlan) :=
  match parts.admits cfg logT entries with
  | false => none
  | true =>
    match perClassOutcome parts cfg logT entries with
    | .planned plan => some plan
    | .noSchedule =>
      match cfg.xbigint with
      | true => none
      | false => (sharedRecordPlan parts cfg logT entries).map some
    | .failed => none

/-- **Mirrors whose planner is Rust's.** The other mirrors are those of `mirrors`.

`descriptor/joint.rs::RegistrationDescriptor::joint_shape` -/
def withPlanner (mirrors : Full.Epoch1.Mirrors) (parts : PlannerParts) : Full.Epoch1.Mirrors :=
  { mirrors with plan := plannerPlan parts }

end BinaryJoltQed.Spec.Full.Epoch1
