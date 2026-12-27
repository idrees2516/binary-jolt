import BinaryJoltQed.Spec.Full.Epoch1.PlannerLaws
import BinaryJoltQed.Spec.Full.Epoch1.Planner.XbigintFrontier
import BinaryJoltQed.Spec.Full.Epoch1.Planner.PlanningChecks
import BinaryJoltQed.Spec.Full.Epoch1.Planner.ClosingCost

/-!
# The planner's frontier buckets, read from the frontier tables

`PlannerParts.bucket` is abstract in `PlannerModel.lean`. This module defines it as Rust's
`tabled_bucket` computes it. The bucket for bit exponent `n` and row cap `rMax` holds the chains of
the configuration's table for `n` whose largest row exponent is `rMax`, in table order.

Rust indexes the bucket through `START` and `INDICES`. Each Rust bucket holds exactly the chains of
largest row exponent `rMax`, and the Lean tables list the buckets for `n` one after another, from
`rMax = 1` to 12. So filtering the table on the largest row gives Rust's bucket, in Rust's order.
A script checked this for every bucket of both tables against `schedule/frontier.rs::START`,
`schedule/frontier.rs::INDICES` and `schedule/frontier.rs::ROWS`.

Rust fails with `ScheduleGeometry` for a bucket outside `1 ≤ n ≤ 36` and `1 ≤ rMax ≤ 12`. The model
gives an empty bucket there. The search never asks for one: the planner fails first when
`36 < n`, and the row cap is at most 12.

## The cut frontier selects as `select` does

The paths are under `crates/binary-jolt-verifier/src/bitz/plan/` unless they name another
directory. Rust's `mod.rs::plan` runs `schedule.rs::ScheduleRequest::select` on
these buckets (`schedule.rs::ScheduleRequest::plan`). A continuation cut
(`admission/descriptor/joint.rs::JointCut`) runs `schedule/cut.rs::BigintFrontier::schedule_for`
instead (`mod.rs:408`). It reads the same Xbigint buckets (`cut.rs:104`). The two pick the same
schedule, so `PlannerParts` needs no separate Xbigint selection.

* Both run the row caps from 1 to `r_top`. Both skip a cap whose prime is not admissible
  (`schedule.rs:527`, `cut.rs:167`).
* Both skip a chain without a rate, then a chain past the terminal bound (`schedule.rs:545`,
  `schedule.rs:556`, `cut.rs:116`, `cut.rs:127`).
* Both keep the first candidate of least score (`schedule.rs:595`, `cut.rs:250`).
* The first key of the score is `cost` in `schedule.rs::select` and the bytes in
  `cut.rs::schedule_for`. For Xbigint, `cost` returns the bytes (`schedule.rs::cost`).
* `select` skips when the scaled work exceeds the scaled budget (`schedule.rs:580`).
  `schedule_for` skips when the work, rounded up, exceeds the budget (`cut.rs:238`). These agree,
  since `⌈s / d⌉ > B` exactly when `s > d * B` (`version.rs::units`).
* `schedule_for` charges the two permutation counts apart (`cut.rs:132`, `cut.rs:234`), and
  `select` together (`schedule.rs:571`). `weigh` is a product (`schedule.rs::weigh`), so the sums
  agree.

They differ only on an error. `schedule_for` rounds the work before its budget test
(`cut.rs:237`). If the rounded work overflows a `u64`, it fails where `select` skips the chain.

## Main definitions

* `frontierTable`: the row chains of the configuration's table.
* `tabledBucket`: Rust's bucket, the chains of a given largest row.
* `sharedTablesFitOf`: Rust's table-width gate of a shared plan.
* `TabledParts`, `TabledParts.toParts`: the planner parts with the table and gate fixed.

## Main results

* `frontierRowsBounded_of_tabled`: parts that read `tabledBucket` respect their row caps.
* `sharedTablesFitOf_of_le_five`: the gate always holds after Rust's low-row check.
* `plannerLevelsLaw_withTabledPlanner`: the levels law, with no frontier premise.
* `planLayoutAdmitted_of_tabledPlanner`: header admission and the layout comparison, with no
  frontier premise.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open Bytecode

/-- **The row chains of the frontier table of a configuration.** The Default table is the one
that `Spec/Defs/Plan.lean` holds. The Xbigint table is `xbigintFrontierChains`.

Read `frontierTable xbigint n`. `xbigint` selects the Xbigint table.

`crates/binary-jolt-verifier/src/bitz/plan/schedule/generate.rs::bucket_indices` -/
def frontierTable (xbigint : Bool) (logBits : ℕ) : List (List ℕ) :=
  if xbigint then xbigintFrontierChains logBits else frontierChains logBits

/-- **The largest row exponent of a chain.** It is 0 for the empty chain. -/
def chainMaxRow (rows : List ℕ) : ℕ :=
  rows.foldl max 0

/-- **Rust's frontier bucket.** It holds the chains of the configuration's table for `2^n` bits
whose largest row exponent is `rMax`, in table order.

Read `tabledBucket xbigint n rMax`. It is the value of `PlannerParts.bucket` that Rust uses.

`crates/binary-jolt-verifier/src/bitz/plan/schedule/generate.rs::tabled_bucket`,
`crates/binary-jolt-verifier/src/bitz/plan/schedule/frontier.rs::START`,
`crates/binary-jolt-verifier/src/bitz/plan/schedule/frontier.rs::INDICES` -/
def tabledBucket (xbigint : Bool) (logBits rMax : ℕ) : List (List ℕ) :=
  (frontierTable xbigint logBits).filter fun rows => chainMaxRow rows == rMax

/-! ### The buckets respect their row caps -/

/-- The running maximum never drops below its start. -/
private theorem le_foldl_max_init : ∀ (rows : List ℕ) (start : ℕ), start ≤ rows.foldl max start
  | [], _ => le_rfl
  | a :: rest, start => le_trans (le_max_left start a) (le_foldl_max_init rest (max start a))

/-- **Every row of a chain is at most its largest row.**

Read `le_foldl_max_of_mem rows start r mem`. The running maximum from `start` bounds each `r` in
`rows`. -/
theorem le_foldl_max_of_mem : ∀ (rows : List ℕ) (start r : ℕ), r ∈ rows → r ≤ rows.foldl max start
  | [], _, _, mem => by simp at mem
  | a :: rest, start, r, mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact le_trans (le_max_right start r) (le_foldl_max_init rest (max start r))
    · exact le_foldl_max_of_mem rest (max start a) r mem

/-- **Every row of a chain in a bucket is at most the bucket's row cap.** The bucket keeps only
chains whose largest row is the cap.

Read `rows_le_of_mem_tabledBucket chain row`. `chain` puts `rows` in the bucket for row cap
`rMax`. `row` picks one row `r` of it. -/
theorem rows_le_of_mem_tabledBucket {xbigint : Bool} {logBits rMax : ℕ} {rows : List ℕ} {r : ℕ}
    (chain : rows ∈ tabledBucket xbigint logBits rMax) (row : r ∈ rows) : r ≤ rMax := by
  simp only [tabledBucket, List.mem_filter, beq_iff_eq] at chain
  rw [← chain.2]
  exact le_foldl_max_of_mem rows 0 r row

/-- **The frontier table respects its row caps, for parts that read Rust's buckets.** This is
`FrontierRowsBounded` with no table computation: the bucket filters on the largest row.

Read `frontierRowsBounded_of_tabled tabled`. `tabled` says that the parts use `tabledBucket`.

`crates/binary-jolt-verifier/src/bitz/plan/schedule/generate.rs::tabled_bucket` -/
theorem frontierRowsBounded_of_tabled {parts : PlannerParts}
    (tabled : parts.bucket = tabledBucket) : FrontierRowsBounded parts := by
  intro xbigint logBits rMax rows chain r row
  rw [tabled] at chain
  exact rows_le_of_mem_tabledBucket chain row

/-! ### The concrete parts -/

/-- **Rust's table-width gate of a shared plan.** Each present M class gets one table of 64-bit
words. Its low rows are the fewer of `lowRows` and the floor logarithm of the class capacity. The
gate holds when each table has at most 2048 fields.

Read `sharedTablesFitOf entries lowRows`. A class is present when its capacity is positive, as in
`sharedWidthOf`. The width 64 is `TableBits::Word.width()`, with `WORD_BITS = 6`.

`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_shared`,
`crates/binary-jolt-verifier/src/bitz/bridge/weights.rs::TableBits::width` -/
def sharedTablesFitOf (entries : Full.Epoch1.RecordEntries) (lowRows : ℕ) : Bool :=
  (List.finRange 13).all fun opcode =>
    entries.capacityOf (.m opcode) == 0 ||
      decide (64 * 2 ^ min lowRows (Nat.log 2 (entries.capacityOf (.m opcode))) ≤ 2048)

/-- **The table-width gate always holds after the low-row check.** Rust checks first that the
low rows are at most 5. Then each table has at most `64 * 2^5 = 2048` fields.

Read `sharedTablesFitOf_of_le_five entries low`. `low` is the low-row check that `plan_shared`
makes first.

`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_shared` -/
theorem sharedTablesFitOf_of_le_five (entries : Full.Epoch1.RecordEntries) {lowRows : ℕ}
    (low : lowRows ≤ 5) : sharedTablesFitOf entries lowRows = true := by
  simp only [sharedTablesFitOf, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  intro opcode _
  right
  calc 64 * 2 ^ min lowRows _ ≤ 64 * 2 ^ 5 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (le_trans (min_le_left _ _) low))
    _ = 2048 := by decide

/-- **The parts of Rust's planner that stay abstract once the table is fixed.** The bucket is
`tabledBucket`, the table-width gate is `sharedTablesFitOf`, the checks before planning are
`plannerAdmits`, and the closing cost is `closingKey`.

Read a value `parts`. The fields mean what they mean in `PlannerParts`.

* `prime` is Rust's prime choice for a row cap.
* `price` passes the terminal bound and the work budget and gives the score.
* `extras` gives the plan fields that the laws do not read.

`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::ScheduleRequest::select` -/
structure TabledParts where
  /-- The prime choice for a row cap. -/
  prime : Bool → ScheduleRequest → ℕ →
    Option (Option _root_.BinaryJoltQed.Full.PrimeSource)
  /-- The bound checks and the score of a candidate. -/
  price : Bool → ScheduleRequest → ℕ → List ℕ → Option ℕ
  /-- The plan fields that the laws do not read. -/
  extras : Configuration → ℕ → Full.Epoch1.RecordEntries → Option ℕ → PlanExtras

/-- **The planner parts with Rust's buckets, table-width gate, checks before planning and
closing cost.**

`crates/binary-jolt-verifier/src/bitz/plan/schedule/generate.rs::tabled_bucket`,
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_shared`,
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan`,
`crates/binary-jolt-verifier/src/bitz/plan/aux.rs::closing` -/
def TabledParts.toParts (parts : TabledParts) : PlannerParts where
  admits := plannerAdmits
  bucket := tabledBucket
  prime := parts.prime
  price := parts.price
  closing := closingKey
  sharedTablesFit := sharedTablesFitOf
  extras := parts.extras

/-- **The concrete parts respect their row caps.** -/
theorem frontierRowsBounded_toParts (parts : TabledParts) : FrontierRowsBounded parts.toParts :=
  frontierRowsBounded_of_tabled rfl

/-! ### The planner laws with no frontier premise -/

/-- **Rust's planner satisfies the levels law, with the concrete table.** This is
`plannerLevelsLaw_withPlanner` without the table fact, which the concrete buckets prove.

Read `plannerLevelsLaw_withTabledPlanner mirrors parts`. It holds for every choice of the parts
that stay abstract.

`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::finish_schedule` -/
theorem plannerLevelsLaw_withTabledPlanner (mirrors : Full.Epoch1.Mirrors) (parts : TabledParts) :
    PlannerLevelsLaw (withPlanner mirrors parts.toParts) :=
  plannerLevelsLaw_withPlanner mirrors parts.toParts (frontierRowsBounded_toParts parts)

/-- **Today's instance passes header admission and the layout comparison under Rust's planner
with the concrete table.** This is `planLayoutAdmitted_of_planner` without the table fact.

Read `planLayoutAdmitted_of_tabledPlanner retained integer presence i`. The three premises are
the placement and presence laws of the mirrors. -/
theorem planLayoutAdmitted_of_tabledPlanner {mirrors : Full.Epoch1.Mirrors} {parts : TabledParts}
    {core : Spec.Epoch1.Shape} (retained : RetainedPlacementLaw (withPlanner mirrors parts.toParts))
    (integer : IntegerPlacementLaw (withPlanner mirrors parts.toParts))
    (presence : PlannerPresenceLaw (withPlanner mirrors parts.toParts))
    (i : Spec.Epoch1.Instance core) :
    (shapeOf core (fullPlacement core)
      (fullPlan (withPlanner mirrors parts.toParts) core)).PlanLayoutAdmitted
      (withPlanner mirrors parts.toParts) slotSpanLogBits :=
  planLayoutAdmitted_of_planner (frontierRowsBounded_toParts parts) retained integer presence i

end BinaryJoltQed.Spec.Full.Epoch1
