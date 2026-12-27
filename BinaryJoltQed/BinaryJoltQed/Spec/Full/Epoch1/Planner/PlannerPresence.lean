import BinaryJoltQed.Spec.Full.Epoch1.Planner.TabledBucket

/-!
# When the tabled planner returns a plan

`PlannerPresenceLaw` says that on today's instance with an M record, the planner returns a plan.
For `withPlanner mirrors parts.toParts` it does not hold for every choice of the abstract parts:
when the prime choice aborts at every row cap, the planner returns no plan on any header with a
reserved record (`not_plannerPresenceLaw_of_primeAborts`). Rust agrees with that reading: its
verifier runs the planner on the reserved header and rejects the header when the planner fails
(`crates/binary-jolt-verifier/src/admission/descriptor/joint.rs::joint_shape`). No check
before the planner makes it succeed.

The planner fails at three places on the per-class path, before its shared fallback.

* Rust's checks before planning. Today's instance passes them (`plannerAdmits_of_instance`).
* The layout bound `log_N ≤ 36`
  (`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::LayoutTooLarge`). Today's instance passes it
  (`slotSpanLogBits_le_of_instance`): its M classes reserve at most `2^27` records, of at most 320
  logical bits each.
* The schedule search and the level check (`mod.rs::NoSchedule`), with the shared fallback
  (`mod.rs:284`). These read the prime choice and the price, which `TabledParts` leaves abstract.

So the law follows from the search alone. `ScheduleSearchPlans` states that the search ends in a
plan on today's instance, and it is not proved here.

## Main definitions

* `SearchPlans`: the schedule search of one header ends in a plan.
* `ScheduleSearchPlans`: the search ends in a plan on today's instance with an M record.

## Main results

* `not_plannerPresenceLaw_of_primeAborts`: the law fails for parts whose prime choice aborts.
* `slotSpanLogBits_le_of_instance`: today's instance passes the layout bound.
* `plannerPresenceLaw_withTabledPlanner`: the law holds when the search ends in a plan.
* `planLayoutAdmitted_of_searchPlans`: header admission and the layout comparison, with the
  search premise in place of the presence law.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open Bytecode

/-! ### The law fails for some parts -/

/-- When the prime choice aborts at every row cap, the search over a list of row caps aborts,
unless the list is empty. -/
private theorem foldlM_bucketStep_of_primeAborts {parts : PlannerParts}
    (abort : ∀ xbigint req rMax, parts.prime xbigint req rMax = none) (xbigint : Bool)
    (req : ScheduleRequest) :
    ∀ (caps : List ℕ) (best : Option (ℕ × ScheduleChoice)),
      caps.foldlM (bucketStep parts xbigint req) best = if caps = [] then some best else none
  | [], _ => rfl
  | _ :: _, _ => by simp [bucketStep, abort]

/-- **A search whose prime choice always aborts selects no schedule.**

Read `selectSchedule_ne_of_primeAborts abort xbigint req choice`. `abort` says that the prime
choice aborts at every row cap. -/
theorem selectSchedule_ne_of_primeAborts {parts : PlannerParts}
    (abort : ∀ xbigint req rMax, parts.prime xbigint req rMax = none) (xbigint : Bool)
    (req : ScheduleRequest) (choice : ScheduleChoice) :
    selectSchedule parts xbigint req ≠ some (some choice) := by
  unfold selectSchedule
  rw [foldlM_bucketStep_of_primeAborts abort]
  split <;> simp

/-- **A planner whose prime choice always aborts returns no plan on a header with a reserved
record.** The per-class search selects nothing, and so does the shared search.

Read `plannerPlan_ne_of_primeAborts abort reserved plan`.

`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_selected` -/
theorem plannerPlan_ne_of_primeAborts {parts : PlannerParts}
    (abort : ∀ xbigint req rMax, parts.prime xbigint req rMax = none) {cfg : Configuration}
    {logT : ℕ} {entries : Full.Epoch1.RecordEntries}
    (reserved : Full.Epoch1.integerReserved entries + Full.Epoch1.bigintReserved entries ≠ 0)
    (plan : _root_.BinaryJoltQed.Full.JointPlan) :
    plannerPlan parts cfg logT entries ≠ some (some plan) := by
  have never := selectSchedule_ne_of_primeAborts abort
  have shared : sharedRecordPlan parts cfg logT entries = none := by
    unfold sharedRecordPlan
    split
    · rfl
    · split
      · rename_i choice found
        exact absurd found (never _ _ choice)
      · rfl
  have perClass : ∀ found, perClassOutcome parts cfg logT entries ≠ .planned (some found) := by
    intro found
    unfold perClassOutcome
    rw [ite_eq_right reserved]
    split
    · simp
    · split
      · simp
      · simp
      · rename_i choice selected
        exact absurd selected (never _ _ choice)
  unfold plannerPlan
  split
  · simp
  · split
    · rename_i found outcome
      cases found with
      | none => simp
      | some found => exact absurd outcome (perClass found)
    · split
      · simp
      · simp [shared]
    · simp

/-- **The presence law fails for parts whose prime choice always aborts.** It needs one instance
of today's verifier with an M record, which any program with an M instruction gives.

Read `not_plannerPresenceLaw_of_primeAborts mirrors abort i reserved`. So the law is a premise
about the prime choice and the price, not a fact about every `TabledParts`. -/
theorem not_plannerPresenceLaw_of_primeAborts (mirrors : Full.Epoch1.Mirrors)
    {parts : TabledParts} (abort : ∀ xbigint req rMax, parts.prime xbigint req rMax = none)
    {core : Spec.Epoch1.Shape} (i : Spec.Epoch1.Instance core)
    (reserved : Full.Epoch1.integerReserved core.records.reserved +
      Full.Epoch1.bigintReserved core.records.reserved ≠ 0) :
    ¬ PlannerPresenceLaw (withPlanner mirrors parts.toParts) := by
  intro law
  obtain ⟨plan, chosen⟩ := law core i reserved
  exact plannerPlan_ne_of_primeAborts (parts := parts.toParts) abort reserved plan chosen

/-! ### The layout bound on today's instance -/

/-- Each M class has at most 320 logical bits. -/
private theorem mLogicalBits_le :
    ∀ opcode : Fin 13, (Full.mDescriptor opcode).logicalBits ≤ 320 := by
  decide

/-- An entry outside Xbigint adds at most 320 bits per M record and nothing otherwise. -/
private theorem entryBits_le (entry : Full.Epoch1.RecordEntry)
    (notBigint : entry.type.family ≠ .bigint) :
    ((classLogicalBits entry.type).map (· * entry.capacity)).getD 0 ≤
      320 * (if (entry.type.family == .integerM) = true then entry.capacity else 0) := by
  cases type : entry.type with
  | m opcode =>
    have bits := Nat.mul_le_mul_right entry.capacity (mLogicalBits_le opcode)
    simpa [classLogicalBits, Full.Epoch1.RecordType.family] using bits
  | bigint flavour => exact absurd (by rw [type]; rfl) notBigint
  | _ => simp [classLogicalBits]

/-- **Without Xbigint entries, the logical bits are at most 320 per reserved M slot.** -/
private theorem logicalBitsOf_le : ∀ entries : Full.Epoch1.RecordEntries,
    (∀ entry ∈ entries, entry.type.family ≠ .bigint) →
      logicalBitsOf entries ≤ 320 * Full.Epoch1.familyCapacity entries .integerM
  | [], _ => by simp [logicalBitsOf, Full.Epoch1.familyCapacity]
  | entry :: rest, notBigint => by
    have tail := logicalBitsOf_le rest fun e mem => notBigint e (List.mem_cons_of_mem _ mem)
    have head := entryBits_le entry (notBigint entry (by simp))
    unfold logicalBitsOf Full.Epoch1.familyCapacity at tail ⊢
    rw [List.map_cons, List.sum_cons, List.filter_cons]
    by_cases m : (entry.type.family == .integerM) = true
    · simp only [List.map_cons, List.sum_cons, m, ↓reduceIte] at head ⊢
      omega
    · simp only [m, Bool.false_eq_true, ↓reduceIte] at head ⊢
      omega

/-- Raising the counts to the capacities keeps each entry's type and capacity. -/
private theorem map_reserved {α : Type} (f : Full.Epoch1.RecordEntry → α)
    (keeps : ∀ entry count, f { entry with count := count } = f entry)
    (entries : Full.Epoch1.RecordEntries) : entries.reserved.map f = entries.map f := by
  unfold Full.Epoch1.RecordEntries.reserved
  rw [List.map_map]
  refine List.map_congr_left fun entry _ => ?_
  simp only [Function.comp_apply]
  split
  · exact keeps entry _
  · rfl

/-- Today's instance has no Xbigint entry. -/
private theorem family_ne_bigint_of_instance {core : Spec.Epoch1.Shape}
    (i : Spec.Epoch1.Instance core) :
    ∀ entry ∈ core.records, entry.type.family ≠ .bigint := by
  have scope := i.scope
  simp only [Configuration.InScope, Bool.and_eq_true, Bool.not_eq_true'] at scope
  intro entry mem same
  have enabled := List.all_eq_true.mp (enabled_of_instance i) entry mem
  rw [same] at enabled
  simp [Full.FamilyKind.enabled, scope] at enabled

/-- **Today's instance passes the planner's layout bound.** The slot spans of its reserved
header have at most `2^36` bits. The M classes reserve at most `2^27` records together, each of at
most 320 logical bits, and there is no Xbigint record.

Read `slotSpanLogBits_le_of_instance i`.

`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_present_with` (`LayoutTooLarge`),
`crates/binary-jolt-verifier/src/admission/descriptor/versions.rs::MAX_M_RECORDS` -/
theorem slotSpanLogBits_le_of_instance {core : Spec.Epoch1.Shape}
    (i : Spec.Epoch1.Instance core) :
    slotSpanLogBits core.records.reserved ≤ _root_.BinaryJoltQed.Full.bitzLogNMax := by
  have nodup : (core.records.reserved.map (·.type.id)).Nodup := by
    rw [map_reserved (·.type.id) (fun _ _ => rfl)]
    exact idsNodup_of_valid i.records
  have bitsReserved : logicalBitsOf core.records.reserved = logicalBitsOf core.records := by
    unfold logicalBitsOf
    rw [map_reserved (fun entry => ((classLogicalBits entry.type).map (· * entry.capacity)).getD 0)
      (fun _ _ => rfl)]
  have capacities := i.domain.capacities
  simp only [Full.Epoch1.Registration.capacitiesAdmitted, Bool.and_eq_true,
    decide_eq_true_eq] at capacities
  have mBound : Full.Epoch1.familyCapacity core.records .integerM ≤ 2 ^ 27 := capacities.2.2.1
  have bits := logicalBitsOf_le core.records (family_ne_bigint_of_instance i)
  rw [slotSpanLogBits_eq_clog2 nodup, bitsReserved, Full.clog2_eq_clog]
  refine Nat.clog_le_of_le_pow ?_
  calc logicalBitsOf core.records ≤ 320 * 2 ^ 27 := le_trans bits (Nat.mul_le_mul_left _ mBound)
    _ ≤ 2 ^ _root_.BinaryJoltQed.Full.bitzLogNMax := by decide

/-! ### The law from the search -/

/-- **The schedule search of one header ends in a plan.** The per-class search on the slot spans
selects a schedule whose levels pass Rust's check. Otherwise, without Xbigint, the shared search
gives a plan.

Read `SearchPlans parts cfg logT entries`. It is the part of `plannerPlan` after Rust's checks
before planning and after the layout bound.

`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_selected`,
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_present_with`,
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_shared` -/
def SearchPlans (parts : PlannerParts) (cfg : Configuration) (logT : ℕ)
    (entries : Full.Epoch1.RecordEntries) : Prop :=
  match selectSchedule parts cfg.xbigint (perClassRequest entries) with
  | none => False
  | some none => cfg.xbigint = false ∧ (sharedRecordPlan parts cfg logT entries).isSome
  | some (some choice) =>
    match finishPlan parts cfg logT entries (perClassRequest entries).logN
        (perClassRequest entries).logRecords none choice with
    | none => cfg.xbigint = false ∧ (sharedRecordPlan parts cfg logT entries).isSome
    | some _ => True

/-- **The schedule search ends in a plan on today's instance with an M record.** This is not
proved. It reads the prime choice and the price of `parts`, which `TabledParts` leaves abstract,
and the version's work budget.

Read `ScheduleSearchPlans parts`. No Rust check enforces it: Rust runs the search on each header
and rejects the header with `NoSchedule` when it fails. The registration bounds the M records by
`MAX_M_RECORDS`, which fits the layout and does not bound the search.

`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::ScheduleRequest::select`,
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_present_with` (`NoSchedule`),
`descriptor/joint.rs::RegistrationDescriptor::joint_shape` -/
def ScheduleSearchPlans (parts : TabledParts) : Prop :=
  ∀ core : Spec.Epoch1.Shape, Spec.Epoch1.Instance core →
    Full.Epoch1.integerReserved core.records.reserved +
        Full.Epoch1.bigintReserved core.records.reserved ≠ 0 →
      SearchPlans parts.toParts core.configuration core.logT core.records.reserved

/-- **The planner returns a plan when its checks, the layout bound and the search pass.**

Read `plannerPlan_of_searchPlans admits reserved layout plans`. -/
theorem plannerPlan_of_searchPlans {parts : PlannerParts} {cfg : Configuration} {logT : ℕ}
    {entries : Full.Epoch1.RecordEntries} (admits : parts.admits cfg logT entries = true)
    (reserved : Full.Epoch1.integerReserved entries + Full.Epoch1.bigintReserved entries ≠ 0)
    (layout : slotSpanLogBits entries ≤ _root_.BinaryJoltQed.Full.bitzLogNMax)
    (plans : SearchPlans parts cfg logT entries) :
    ∃ plan, plannerPlan parts cfg logT entries = some (some plan) := by
  have small := Nat.not_lt.mpr layout
  have fallback : perClassOutcome parts cfg logT entries = .noSchedule →
      cfg.xbigint = false ∧ (sharedRecordPlan parts cfg logT entries).isSome →
        ∃ plan, plannerPlan parts cfg logT entries = some (some plan) := by
    rintro outcome ⟨plain, shared⟩
    obtain ⟨plan, chosen⟩ := Option.isSome_iff_exists.mp shared
    refine ⟨plan, ?_⟩
    unfold plannerPlan
    rw [admits, outcome, plain, chosen]
    rfl
  cases selected : selectSchedule parts cfg.xbigint (perClassRequest entries) with
  | none => simp only [SearchPlans, selected] at plans
  | some found =>
    cases found with
    | none =>
      simp only [SearchPlans, selected] at plans
      refine fallback ?_ plans
      unfold perClassOutcome
      rw [ite_eq_right reserved, ite_eq_right small, selected]
    | some choice =>
      cases finished : finishPlan parts cfg logT entries (perClassRequest entries).logN
          (perClassRequest entries).logRecords none choice with
      | none =>
        simp only [SearchPlans, selected, finished] at plans
        refine fallback ?_ plans
        unfold perClassOutcome
        rw [ite_eq_right reserved, ite_eq_right small, selected]
        dsimp only
        rw [finished]
      | some plan =>
        refine ⟨plan, ?_⟩
        have outcome : perClassOutcome parts cfg logT entries = .planned (some plan) := by
          unfold perClassOutcome
          rw [ite_eq_right reserved, ite_eq_right small, selected]
          dsimp only
          rw [finished]
        unfold plannerPlan
        rw [admits, outcome]

/-- **Rust's tabled planner returns a plan on today's instance with an M record, when the
schedule search does.** Rust's checks before planning and the layout bound hold on today's
instance. The one premise is the search.

Read `plannerPresenceLaw_withTabledPlanner mirrors search`.

`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan` -/
theorem plannerPresenceLaw_withTabledPlanner (mirrors : Full.Epoch1.Mirrors) {parts : TabledParts}
    (search : ScheduleSearchPlans parts) :
    PlannerPresenceLaw (withPlanner mirrors parts.toParts) := fun core i reserved =>
  plannerPlan_of_searchPlans (plannerAdmits_of_instance i) reserved
    (slotSpanLogBits_le_of_instance i) (search core i reserved)

/-- **Today's instance passes header admission and the layout comparison under Rust's tabled
planner, when the schedule search ends in a plan.** This is `planLayoutAdmitted_of_tabledPlanner`
with the search premise in place of the presence law.

Read `planLayoutAdmitted_of_searchPlans retained integer search i`. -/
theorem planLayoutAdmitted_of_searchPlans {mirrors : Full.Epoch1.Mirrors} {parts : TabledParts}
    {core : Spec.Epoch1.Shape} (retained : RetainedPlacementLaw (withPlanner mirrors parts.toParts))
    (integer : IntegerPlacementLaw (withPlanner mirrors parts.toParts))
    (search : ScheduleSearchPlans parts) (i : Spec.Epoch1.Instance core) :
    (shapeOf core (fullPlacement core)
      (fullPlan (withPlanner mirrors parts.toParts) core)).PlanLayoutAdmitted
      (withPlanner mirrors parts.toParts) slotSpanLogBits :=
  planLayoutAdmitted_of_tabledPlanner retained integer
    (plannerPresenceLaw_withTabledPlanner mirrors search) i

end BinaryJoltQed.Spec.Full.Epoch1
