import BinaryJoltQed.Piop.Integer.Proofs.Affordable
import BinaryJoltQed.Spec.Proofs.FrontierReservation
import BinaryJoltQed.Spec.Proofs.SharedPlan
import Batteries.Tactic.OpenPrivate

/-!
# The room a selected plan leaves for the prime sampler

The planner's work check bounds the reservation of a selected plan with a sampled prime by the
budget minus that interval's expected sampler charge, and every such charge is at least 20,160
units. So the reservation is at most 241,984 units. One sampler attempt needs it at most
227,470.

That is not enough in general. For the capacities `wideCounts` the P1 layout prices 28,253
prime-field products, and the planner selects the five-level chain with row exponents
$(12, 12, 12, 12, 12)$ over $2^{36}$ bits. The reservation of that plan is 227,716 units, so
`SelectedPlanAllowanceCovers` fails. Lean's compiled evaluation of `Spec.selectedPlan`
returns that plan; the kernel cannot check the evaluation, which runs through well-founded
definitions such as `String.splitOn`, `List.mergeSort` and `Nat.clog`. These capacities sum to
more than $2^{27}$, so no admitted header declares them.

For admitted capacities the selected plan prices a published chain within the row cap, and the
census of the capacities bounds every term of its reservation except the prime-field products of
the P1 layout. Every published chain leaves room for `Spec.frontierProductLimit` products, which
covers the shared layout's at most 4,000. `PrimaryProductsWithin` states that the P1 layout's
products stay within that limit; `primaryProductsWithin` (`Proofs/PrimaryProducts.lean`) proves
it.

## Main definitions

* `wideCounts`, `WideCountsSelected`: the capacities and the plan the planner selects for them
  (evaluated, unproved).
* `AdmittedSelectedPlanAllowanceCovers`: the condition for every capacity vector that admission
  accepts.
* `PrimaryProductsWithin`: the bound on the products of the P1 layout of admitted capacities.

## Main results

* `selected_reservation_le`: a selected plan with a sampled prime has a reservation of at most
  241,984 units.
* `not_selectedPlanAllowanceCovers`: the selected plan of `wideCounts` refutes
  `SelectedPlanAllowanceCovers`.
* `admittedSelectedPlanAllowanceCovers`: `PrimaryProductsWithin` gives
  `AdmittedSelectedPlanAllowanceCovers`.
-/

namespace BinaryJoltQed.Piop.Integer

open Spec (BitzPlan BitzLayout BitzPrime BitzLevel selectedPlan rowLogCap reservationBound
  frontierProductLimit productAllowance frontierReservation sumLimit liveTotal primaryTotal)
open BinaryJoltQed.Piop.Integer.Records (MLayout MOpcode Block liveBlocks p1Layout
  optimalWidenMask slotSpansWith)
open Spec.BitzPlanner (Candidate Candidate.plan priceSchedule bestSchedule samplerCharge
  levelChains scaledWork scheduleCost ScheduleCost.reservation frontProducts sparseCost
  layoutClasses)
open private maxLimit opcodeBounds sparseBounds productLimit
  from BinaryJoltQed.Spec.Proofs.SharedPlan

/-- The plan the search returns comes from a priced chain, which fits the work budget together
with the expected sampler charge. -/
private theorem best_work {kind : BitzLayout} {layout : MLayout} {plan : BitzPlan}
    (best : bestSchedule kind layout = some plan) :
    plan.reservation + samplerCharge plan.rank plan.prime ≤ workBudget := by
  obtain ⟨candidate, head, rfl⟩ := Option.map_eq_some_iff.mp best
  obtain ⟨_, _, price⟩ :=
    List.mem_filterMap.mp (List.mem_mergeSort.mp (List.mem_of_head? head))
  unfold priceSchedule at price
  obtain ⟨_, _, inTable⟩ := Option.bind_eq_some_iff.mp price
  split at inTable
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
      at inTable
    obtain ⟨_, _, _, _, _, fits, rfl⟩ := inTable
    revert fits
    unfold guard
    split
    · intro _
      assumption
    · intro fits
      cases fits
  · contradiction

/-- Every published interval charges at least 20,160 units for the sampler.
`crates/binary-jolt-verifier/src/bitz/plan/sampler.rs::expected_charge` -/
private theorem charge_ge (rank : Fin 12) (choice : Fin 5) :
    20160 ≤ samplerCharge rank (.sampled choice) := by
  revert rank choice
  decide

/-- **A selected plan with a sampled prime reserves at most 241,984 units**: the planner admits
the plan only when its reservation plus the interval's expected sampler charge fits the budget
of 262,144 units, and every charge is at least 20,160 units. One sampler attempt needs a
reservation of at most 227,470 units (`AllowanceCovers`).
`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::ScheduleRequest::select` -/
theorem selected_reservation_le {counts : Fin Verifier.mClassCount → ℕ} {plan : BitzPlan}
    {choice : Fin 5} (selected : selectedPlan counts = some plan)
    (sampled : plan.prime = .sampled choice) : plan.reservation + 20160 ≤ workBudget := by
  have best : ∃ kind layout, bestSchedule kind layout = some plan := by
    unfold selectedPlan at selected
    obtain ⟨_, _, bounded⟩ := Option.bind_eq_some_iff.mp selected
    obtain ⟨_, _, routed⟩ := Option.bind_eq_some_iff.mp bounded
    dsimp only at routed
    split at routed
    · rename_i hPrimary
      cases Option.some.inj routed
      exact ⟨_, _, hPrimary⟩
    · obtain ⟨_, _, shared⟩ := Option.bind_eq_some_iff.mp routed
      exact ⟨_, _, shared⟩
  obtain ⟨_, _, best⟩ := best
  have work := best_work best
  rw [sampled] at work
  have charge := charge_ge plan.rank choice
  omega

/-- Capacities of the thirteen M classes, in catalogue order, for which the selected plan
leaves too little room for a sampler attempt. Every capacity is $2^k - 1$, so each class has
$k$ rank spans, and no class widens. They sum to more than $2^{27}$, which admission rejects
(`Full.Epoch1.mCapacity_le_of_admitted`). -/
def wideCounts : Fin Verifier.mClassCount → ℕ :=
  ![2 ^ 24 - 1, 2 ^ 25 - 1, 2 ^ 23 - 1, 2 ^ 24 - 1, 2 ^ 23 - 1, 2 ^ 25 - 1, 2 ^ 24 - 1,
    2 ^ 24 - 1, 2 ^ 25 - 1, 2 ^ 25 - 1, 2 ^ 26 - 1, 2 ^ 24 - 1, 2 ^ 26 - 1]

/-- The plan the planner selects for `wideCounts`: the P1 layout with $2^{29}$ slots and
$2^{36}$ bits, five levels of $2^{12}$ rows, the first interval of the rank-12 prime table and a
reservation of 227,716 units. **Unproved**: Lean's compiled evaluation of `selectedPlan` returns
this plan, but the kernel cannot reduce the well-founded definitions it runs through. A proof
needs structurally recursive replacements of `String.splitOn`, `List.mergeSort`, `Nat.clog` and
`Nat.log` in the planner, or rewriting lemmas that compute them on these inputs.
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_selected` -/
def WideCountsSelected : Prop :=
  selectedPlan wideCounts = some ⟨.primary, 29, 36,
    [⟨36, 12⟩, ⟨31, 12⟩, ⟨26, 12⟩, ⟨21, 12⟩, ⟨16, 12⟩], 11, .sampled 0, 227716, some 1⟩

/-- **The planner can select a plan that leaves too little room for an attempt**: if the
planner selects the plan `WideCountsSelected` describes, `SelectedPlanAllowanceCovers` fails,
since 227,716 + 34,674 exceeds the budget of 262,144 units. -/
theorem not_selectedPlanAllowanceCovers (selected : WideCountsSelected) :
    ¬ SelectedPlanAllowanceCovers := fun covers =>
  absurd (covers wideCounts _ 0 selected rfl) (by unfold AllowanceCovers workBudget; decide)

/-- **Every plan selected for admitted capacities leaves room for one sampler attempt**: for
capacities that sum to at most $2^{27}$, the bound admission enforces
(`Full.Epoch1.mCapacity_le_of_admitted`), a selected plan with a sampled prime satisfies
`AllowanceCovers`. `admittedSelectedPlanAllowanceCovers` proves it from the bound
`PrimaryProductsWithin` on the products of the P1 layout. The shared layout needs no premise:
under the census limits of `Spec.PriceBounds`, every published chain within the row cap leaves
room for one attempt.
`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::ScheduleRequest::select` -/
def AdmittedSelectedPlanAllowanceCovers : Prop :=
  ∀ (counts : Fin Verifier.mClassCount → ℕ) (plan : BitzPlan) (choice : Fin 5),
    ∑ i, counts i ≤ 2 ^ 27 → selectedPlan counts = some plan → plan.prime = .sampled choice →
      AllowanceCovers plan

/-- A guard of the option monad that passes holds. -/
private theorem guard_holds {p : Prop} [Decidable p] {u : Unit}
    (passed : (guard p : Option Unit) = some u) : p := by
  unfold guard at passed
  split at passed
  · assumption
  · cases passed

/-- The plan the search returns prices a frontier chain within the row cap, and its reservation
is that chain's priced reservation.
`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::ScheduleRequest::select` -/
private theorem best_chain {kind : BitzLayout} {layout : MLayout} {plan : BitzPlan}
    (best : bestSchedule kind layout = some plan) :
    ∃ chain ∈ levelChains layout.logBits, chain.maxRowLog ≤ rowLogCap layout.logBits ∧
      plan.reservation = ScheduleCost.reservation (scheduleCost layout chain) := by
  obtain ⟨candidate, head, rfl⟩ := Option.map_eq_some_iff.mp best
  obtain ⟨chain, member, price⟩ :=
    List.mem_filterMap.mp (List.mem_mergeSort.mp (List.mem_of_head? head))
  unfold priceSchedule at price
  obtain ⟨_, capped, inTable⟩ := Option.bind_eq_some_iff.mp price
  split at inTable
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
      at inTable
    obtain ⟨_, _, _, _, _, _, rfl⟩ := inTable
    exact ⟨chain, member, (guard_holds capped).2, rfl⟩
  · contradiction

/-- **The priced reservation is within the chain's reservation bound plus the product
allowance**: with the census limits of `Spec.PriceBounds` other than the products, a layout that
prices at most `products` prime-field products reserves at most the units `reservationBound`
gives for 4,000 products plus 41/25 units for each further product.
`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::ScheduleRequest::select` -/
private theorem cost_within {layout : MLayout} (slots : layout.logSlots ≤ 27)
    (equations : ((layoutClasses layout).map fun op => op.integerClass.equations.length).sum ≤ 52)
    (late : (sparseCost layout).1 ≤ 300 ∧ (sparseCost layout).2 ≤ 50) {products : ℕ}
    (front : frontProducts layout ≤ products) (chain : ExponentSchedule layout.logBits) :
    ScheduleCost.reservation (scheduleCost layout chain) ≤
      reservationBound chain + (41 * (products - 4000) + 24) / 25 := by
  have derived := List.length_filter_le (fun i : ℕ => i != 0)
    ((List.range chain.layerCount).map chain.parentVars)
  rw [List.length_map, List.length_range] at derived
  simp only [scheduleCost, reservationBound, scaledWork]
  split_ifs <;> omega

/-- Capacities summing to at most $2^{27}$ bound the equation rows and the late sparse checks of
any layout over them. -/
private theorem census_within {counts : Fin Verifier.mClassCount → ℕ}
    (total : ∑ i, counts i ≤ 2 ^ 27) {layout : MLayout}
    (byOpcode : layout.counts = fun op => counts op.index) :
    ((layoutClasses layout).map fun op => op.integerClass.equations.length).sum ≤ 52 ∧
      (sparseCost layout).1 ≤ 300 ∧ (sparseCost layout).2 ≤ 50 := by
  have small (op : MOpcode) : layout.counts op ≤ 2 ^ 27 := by
    rw [byOpcode]
    exact (Finset.single_le_sum (f := counts) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ _)).trans total
  refine ⟨?_, sparseBounds layout small⟩
  refine (sumLimit _ _ (k := 4) fun op _ => (opcodeBounds op).2.2.2.1).trans ?_
  have length : (layoutClasses layout).length ≤ 13 := by
    unfold layoutClasses
    exact (List.length_filter_le ..).trans (by decide)
  omega

/-- **The P1 layout of admitted capacities prices few enough prime-field products.**
For capacities summing to at most $2^{27}$ whose P1 layout has at most $2^{36}$ bits, the layout
prices at most `Spec.frontierProductLimit` products at its bit count: 14,500 from $2^{14}$ to
$2^{20}$ bits, 41,000 from $2^{29}$ to $2^{32}$, then 28,100, 27,900, 27,600 and 27,300 at
$2^{33}$ to $2^{36}$, and 60,000 elsewhere. One choice of
three classes at $2^{24} - 1$, with the other ten at $2^{23} - 1$, gives 22,475 products at
$2^{35}$ bits, and capacities of $2^8 - 1$ in every class give 3,200 at $2^{20}$ bits (compiled
evaluation).
`wideCounts`, which admission rejects, prices 28,253 products at $2^{36}$ bits.
`primaryProductsWithin` (`Proofs/PrimaryProducts.lean`) proves the bound for every widen mask.
`crates/binary-jolt-verifier/src/bitz/plan/frontend.rs::multiplications` -/
def PrimaryProductsWithin : Prop :=
  ∀ counts : Fin Verifier.mClassCount → ℕ, ∑ i, counts i ≤ 2 ^ 27 →
    let byOpcode := fun op : MOpcode => counts op.index
    let layout := p1Layout byOpcode byOpcode (optimalWidenMask byOpcode)
    layout.logBits ≤ 36 → frontProducts layout ≤ frontierProductLimit layout.logBits

/-- A plan the search returns for a layout of at most $2^{36}$ bits and 27 slot bits, with the
census limits and at most `frontierProductLimit` products, leaves room for one sampler attempt. -/
private theorem best_covers {kind : BitzLayout} {layout : MLayout} {plan : BitzPlan}
    (best : bestSchedule kind layout = some plan) (bits : layout.logBits ≤ 36)
    (slots : layout.logSlots ≤ 27)
    (census : ((layoutClasses layout).map fun op => op.integerClass.equations.length).sum ≤ 52 ∧
      (sparseCost layout).1 ≤ 300 ∧ (sparseCost layout).2 ≤ 50)
    (front : frontProducts layout ≤ frontierProductLimit layout.logBits) :
    AllowanceCovers plan := by
  obtain ⟨chain, member, cap, reserved⟩ := best_chain best
  have cost := cost_within slots census.1 census.2 front chain
  have room := frontierReservation bits member cap
  unfold productAllowance at room
  rw [AllowanceCovers, show workBudget = 262144 from rfl]
  omega

/-- **Every plan selected for admitted capacities leaves room for one sampler attempt**, given
the bound `PrimaryProductsWithin` on the products of the P1 layout. The shared layout needs no
premise: its census limits hold for every capacity vector within $2^{27}$
(`Spec.PriceBounds`), and every published chain then leaves room for one attempt.
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_selected` -/
theorem admittedSelectedPlanAllowanceCovers (primaryProducts : PrimaryProductsWithin) :
    AdmittedSelectedPlanAllowanceCovers := by
  intro counts plan _ total selected _
  have small (op : MOpcode) : counts op.index ≤ 2 ^ 27 :=
    (Finset.single_le_sum (f := counts) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ _)).trans total
  unfold selectedPlan at selected
  obtain ⟨_, _, bounded⟩ := Option.bind_eq_some_iff.mp selected
  obtain ⟨_, bits, routed⟩ := Option.bind_eq_some_iff.mp bounded
  dsimp only at routed
  split at routed
  · rename_i hPrimary
    cases Option.some.inj routed
    have bits := guard_holds bits
    refine best_covers hPrimary bits ?_ (census_within total rfl)
      (primaryProducts counts total bits)
    change Nat.clog 2 (slotSpansWith (fun op => counts op.index) _).equations ≤ 27
    rw [primaryTotal]
    exact Nat.clog_le_of_le_pow total
  · obtain ⟨_, guards, shared⟩ := Option.bind_eq_some_iff.mp routed
    have guards := guard_holds guards
    have slots : Nat.clog 2 ((liveBlocks fun op => counts op.index).map Block.records).sum ≤ 27 :=
      Nat.clog_le_of_le_pow (by rw [liveTotal]; exact total)
    have width : Nat.clog 2 (((liveBlocks fun op => counts op.index).map fun b =>
        b.opcode.integerClass.logicalBits).foldr max 0) ≤ 9 :=
      Nat.clog_le_of_le_pow (maxLimit _ _ fun b _ => (opcodeBounds b.opcode).2.1)
    have length : (liveBlocks fun op => counts op.index).length ≤ 13 := by
      rw [liveBlocks, List.length_map]
      exact (List.length_filter_le ..).trans (by decide)
    refine best_covers shared guards.2.2.1 slots (census_within total rfl) ?_
    exact (productLimit counts _ _ _ slots width length
      fun op => (small op).trans_lt (by decide)).trans (by
        unfold frontierProductLimit
        split_ifs <;> decide)

end BinaryJoltQed.Piop.Integer
