import BinaryJoltQed.Spec.Full.Epoch1.PlannerModel
import BinaryJoltQed.Spec.Full.Epoch1.PlacementAdmitted

/-!
# The planner's checks before planning

`PlannerParts.admits` is abstract in `PlannerModel.lean`. This module defines it as the checks
that Rust makes before it plans, and proves that today's instance passes them.

Rust reaches the planner on two paths, both under `crates/binary-jolt-verifier/src/bitz/`.

* Without Xbigint, `prepared.rs::select_records` calls `plan/mod.rs::plan_m` on
  the M counts. `plan_m` rejects bigint counts, but its input has none. Then `plan/mod.rs::plan`
  runs `plan/mod.rs::plan_selected`. That checks the trace length, the execution model, and builds
  the present classes with `plan/mod.rs::present_for`.
* With Xbigint, `plan/mod.rs::plan_bigint_with_frontier` checks the trace length and the
  execution model. It builds the present M classes, then each present Xbigint class, whose count
  must be at most `2^logT`.

The execution model check (`plan/version.rs::BitzVersion::check_execution_model`) first validates
the version with `plan/version.rs::check`. That asks, among other constant checks, that the weights,
the GKR constants and the row cap lie in supported ranges. Then it compares the version with the
default of its kind. The model leaves both out. It assumes that the planner runs a frozen version,
`BitzVersion::DEFAULT` or `BitzVersion::XBIGINT`, that passes the validation. No lemma here proves
that.

The M check reads the counts of a valid capacity header. The M-only path does not ask whether
each class is enabled. It relies on its caller to pass only enabled classes.

These are the checks before planning, a prefix of Rust's failures. The layout, the prime
choice, the pricing and the pointer geometry can still fail later. `plannerAdmits` says nothing
about those.

A present M class passes `plan/layout.rs::Present::new` when its capacity has a next power
of two in `u64`, that is, when it is at most `2^63`. An Xbigint class passes
`plan/layout.rs::Present::bigint` always, since Rust draws it from `IntegerClass::BIGINT`.

## Main definitions

* `mCapacitiesFit`: each M capacity is at most `2^63`.
* `bigintWithinTrace`: each Xbigint capacity is at most `2^logT`.
* `plannerAdmits`: Rust's checks before planning.

## Main results

* `plannerAdmits_of_instance`: today's instance passes the checks.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open Bytecode

/-- **Each M capacity has a next power of two in a 64-bit word.** Rust computes that power for
each present M class. It fails with `Overflow` above `2^63`.

Read `mCapacitiesFit entries`. An absent class has capacity 0 and passes.

`crates/binary-jolt-verifier/src/bitz/plan/layout.rs::Present::new` -/
def mCapacitiesFit (entries : Full.Epoch1.RecordEntries) : Bool :=
  (List.finRange 13).all fun opcode => decide (entries.capacityOf (.m opcode) ≤ 2 ^ 63)

/-- **Each Xbigint capacity is at most the trace length.** Rust rejects a larger count with
`BigintRecordShape`.

Read `bigintWithinTrace logT entries`. The trace has `2^logT` cycles.

`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_bigint_with_frontier` -/
def bigintWithinTrace (logT : ℕ) (entries : Full.Epoch1.RecordEntries) : Bool :=
  (List.finRange 10).all fun flavour => decide (entries.capacityOf (.bigint flavour) ≤ 2 ^ logT)

/-- **Rust's checks before planning.** The trace exponent lies between 1 and `logTMax`. Each M
capacity fits the power-of-two computation. With Xbigint, each Xbigint capacity is at most the
trace length.

Read `plannerAdmits cfg logT entries`. It is the value of `PlannerParts.admits` that Rust uses.
The Xbigint check applies only when `cfg.xbigint` holds, since only that path reads Xbigint
counts.

`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::check_trace_length`,
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::present_for`,
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_bigint_with_frontier` -/
def plannerAdmits (cfg : Configuration) (logT : ℕ) (entries : Full.Epoch1.RecordEntries) : Bool :=
  decide (1 ≤ logT) && decide (logT ≤ Full.logTMax) && mCapacitiesFit entries &&
    (!cfg.xbigint || bigintWithinTrace logT entries)

/-! ### Today's instance passes the checks -/

/-- A record type's capacity is a capacity of some entry, or zero. -/
private theorem capacityOf_lt_of_forall {entries : Full.Epoch1.RecordEntries} {bound : ℕ}
    (pos : 0 < bound) (each : ∀ entry ∈ entries, entry.capacity < bound)
    (type : Full.Epoch1.RecordType) : entries.capacityOf type < bound := by
  unfold Full.Epoch1.RecordEntries.capacityOf Full.Epoch1.RecordEntries.get
  cases found : entries.find? (·.type == type) with
  | none => exact pos
  | some entry => exact each entry (List.mem_of_find?_eq_some found)

/-- **A valid header's reserved capacities are below `2^32`.** Raising the counts to the
capacities keeps every capacity.

Read `capacityOf_reserved_lt valid type`. `valid` is the header's record check. -/
theorem capacityOf_reserved_lt {entries : Full.Epoch1.RecordEntries}
    (valid : entries.valid = true) (type : Full.Epoch1.RecordType) :
    entries.reserved.capacityOf type < 2 ^ 32 := by
  refine capacityOf_lt_of_forall (by decide) ?_ type
  intro entry mem
  simp only [Full.Epoch1.RecordEntries.reserved, List.mem_map] at mem
  obtain ⟨source, member, rfl⟩ := mem
  have ok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).1 source member
  simp only [Full.Epoch1.RecordEntry.valid, Bool.and_eq_true, decide_eq_true_eq] at ok
  split <;> exact ok.1.2

/-- **Today's instance passes Rust's checks before planning.** Its trace exponent is admitted,
its capacities are below `2^32`, and it has no Xbigint. It covers only configurations in scope
(`Configuration.InScope`), which have no Xbigint. It says nothing of the later failures.

Read `plannerAdmits_of_instance i`. The planner reads the reserved header, as in
`PlannerPresenceLaw`.

`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan` -/
theorem plannerAdmits_of_instance {core : Spec.Epoch1.Shape} (i : Spec.Epoch1.Instance core) :
    plannerAdmits core.configuration core.logT core.records.reserved = true := by
  have trace := trace_of_instance i
  have scope := i.scope
  simp only [Configuration.InScope, Bool.and_eq_true, Bool.not_eq_true'] at scope
  have caps : mCapacitiesFit core.records.reserved = true := by
    simp only [mCapacitiesFit, List.all_eq_true, decide_eq_true_eq]
    intro opcode _
    have below := capacityOf_reserved_lt i.records (.m opcode)
    have wide : (2 : ℕ) ^ 32 ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by decide)
    omega
  simp only [plannerAdmits, caps, scope.2, Bool.not_false, Bool.true_or, Bool.and_true,
    Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨trace.1, trace.2⟩

end BinaryJoltQed.Spec.Full.Epoch1
