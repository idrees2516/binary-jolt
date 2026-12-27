import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Inputs.Arithmetic
import BinaryJoltQed.Spec.Full.Epoch1.Planner.SelectedWork

/-!
# The prime source's row and column in the two readings of a joint plan

Two readings of a joint plan locate its prime source in the published prime tables. The prime
phase's meter reads the source itself: `PrimeSource.row` from the source's `r_max` and
`PrimeSource.column` from a sampled source's interval (`Placement/SamplerWork.lean`). The
ledger's M form of the plan reads `primeRank` of the largest row exponent of the levels and
`intervalChoice` of the interval (`Schedule/Inputs/Arithmetic.lean`).

The formulas agree on every source. The two `r_max` values are another matter: the source
records the row cap of the bucket that the search chose it for, and the M form reads the
largest row of the plan's chain. Rust's buckets hold exactly the chains whose largest row is
the cap, so the two agree on every plan of the planner, and so do the two rows.

## Main results

* `PrimeSource.row_eq_primeRank`, `PrimeSource.column_eq_intervalChoice`: the formulas agree.
* `PrimeSource.toBitzPrime_sampled`: a sampled source's M-form prime is its column.
* `plannerPlan_rMax`: a plan's largest row exponent is its prime's row cap.
* `plannerPlan_toBitzPlan_rank`: the M form's row is the prime source's row.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open Bytecode
open _root_.BinaryJoltQed.Full (JointPlan PrimeSource)

/-- **The source's row is `primeRank` of its `r_max`.** -/
theorem _root_.BinaryJoltQed.Full.PrimeSource.row_eq_primeRank (source : PrimeSource) :
    source.row = primeRank source.rMax :=
  rfl

/-- **A sampled source's column is `intervalChoice` of its eighths.** -/
theorem _root_.BinaryJoltQed.Full.PrimeSource.column_eq_intervalChoice
    (r eighths low high grind : ℕ) :
    (PrimeSource.sampled r eighths low high grind).column = intervalChoice eighths :=
  rfl

/-- **A sampled source's M-form prime is its column.** -/
theorem _root_.BinaryJoltQed.Full.PrimeSource.toBitzPrime_sampled (r eighths low high grind : ℕ) :
    (PrimeSource.sampled r eighths low high grind).toBitzPrime =
      .sampled (PrimeSource.sampled r eighths low high grind).column :=
  rfl

/-- **A plan's largest row exponent is its prime's row cap.** The search draws the chain from the
bucket of the prime's row cap, and Rust's bucket of a cap holds the chains whose largest row is
that cap.
`crates/binary-jolt-verifier/src/bitz/plan/schedule/generate.rs::tabled_bucket` -/
theorem plannerPlan_rMax {facts : FrontendFacts}
    {extras : Configuration → ℕ → Full.Epoch1.RecordEntries → Option ℕ → PlanExtras}
    {cfg : Configuration} {logT : ℕ} {entries : Full.Epoch1.RecordEntries}
    {plan : JointPlan}
    (h : plannerPlan (facts.tabledParts extras).toParts cfg logT entries = some (some plan)) :
    plan.rMax = plan.prime.rMax := by
  obtain ⟨_, hb⟩ := plannerPlan_selected h
  have hBucket : plan.levels.map (·.r) ∈
      tabledBucket cfg.xbigint (plan.plannedRequest entries).logN plan.prime.rMax :=
    (selectBestBy_priced hb).inBucket
  rw [tabledBucket, List.mem_filter, beq_iff_eq] at hBucket
  exact hBucket.2

/-- **The M form's row is the prime source's row** on every plan of the planner. -/
theorem plannerPlan_toBitzPlan_rank {facts : FrontendFacts}
    {extras : Configuration → ℕ → Full.Epoch1.RecordEntries → Option ℕ → PlanExtras}
    {cfg : Configuration} {logT : ℕ} {entries : Full.Epoch1.RecordEntries}
    {plan : JointPlan}
    (h : plannerPlan (facts.tabledParts extras).toParts cfg logT entries = some (some plan)) :
    plan.toBitzPlan.rank = plan.prime.row := by
  rw [PrimeSource.row_eq_primeRank, ← plannerPlan_rMax h]
  rfl

end BinaryJoltQed.Spec.Full.Epoch1
