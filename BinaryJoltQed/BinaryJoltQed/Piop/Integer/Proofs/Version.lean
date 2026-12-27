import BinaryJoltQed.Piop.Integer.Defs.Planner

/-!
# The two versions of the integer argument at work

The default version is today's integer argument: its budget and row cap are the existing
`workBudget` and `Planner.rowLogCap`. The Xbigint version changes only the planner's limits and
the meter's start. This file proves both facts.

## Main statements

* `workBudget_default`, `rowLogCap_default`: the default version's limits are today's.
* `workBudget_xbigint`: the Xbigint version halves the budget.
* `rowLogCap_default_le`: the Xbigint row cap admits every row exponent the default one does.
* `not_allowsFallback_xbigint`, `selectedLayout_xbigint`: the Xbigint version never retries
  with shared rows.
* `front_mulmod_alone`, `Records.MLayout.frontClasses_default`: the front's dimensions in each version.
-/

namespace BinaryJoltQed.Piop.Integer

open Records

namespace BitzVersion

/-- The default version's budget is today's `workBudget`. -/
theorem workBudget_default : BitzVersion.default.workBudget = Integer.workBudget := rfl

/-- The default version's row cap is today's `Planner.rowLogCap`. -/
theorem rowLogCap_default (logBits : Nat) :
    BitzVersion.default.rowLogCap logBits = Planner.rowLogCap logBits := rfl

/-- **The Xbigint version halves the work budget.**
`crates/binary-jolt-verifier/src/bitz/plan/version.rs::BitzConfiguration::Xbigint` -/
theorem workBudget_xbigint : 2 * BitzVersion.xbigint.workBudget = Integer.workBudget := rfl

/-- The Xbigint budget is below the default one. -/
theorem workBudget_xbigint_le : BitzVersion.xbigint.workBudget ≤ Integer.workBudget := by
  decide

/-- **The Xbigint row cap is at least the default one** at every vector size. -/
theorem rowLogCap_default_le (logBits : Nat) :
    BitzVersion.default.rowLogCap logBits ≤ BitzVersion.xbigint.rowLogCap logBits := by
  simp only [rowLogCap]
  split_ifs <;> omega

/-- Both versions cap the row exponent at 12. -/
theorem rowLogCap_le_twelve (version : BitzVersion) (logBits : Nat) :
    version.rowLogCap logBits ≤ 12 := by
  cases version <;> simp only [rowLogCap] <;> (try split_ifs) <;> omega

/-- **Rust runs the default version without an Xbigint registration.**
`crates/binary-jolt-verifier/src/statement/registration.rs::bitz_version` -/
theorem select_unregistered (xbigint : Bool) : select false xbigint = .default := rfl

/-- Rust runs the Xbigint version when Xbigint is registered and configured. -/
theorem select_xbigint : select true true = .xbigint := rfl

/-- **An M pointer fixes the placement label** in both versions. The pointer is present when M
has reserved ranks, even if none of them is live.
`crates/binary-jolt-verifier/src/bitz/plan/version.rs::BitzVersion::protocol`,
`crates/binary-jolt-verifier/src/statement/integer.rs::FamilyDescriptor::has_integer_records` -/
theorem protocolLabel_hasMPointer (version : BitzVersion) :
    version.protocolLabel true = "binary-jolt/bitz-integer/unified-m/v1" := rfl

/-- **One occupied `MULMOD` class and no M blocks**, as Rust prices it: two equation slots, the
defect bound 513, the guard coefficients $\eta$ and six coefficients $\lambda$. -/
theorem front_mulmod_alone :
    BitzVersion.xbigint.frontEquations ⟨0, 0, true, false⟩ = 2 ∧
      BitzVersion.xbigint.frontDefectBits ⟨0, 0, true, false⟩ = 513 ∧
      BitzVersion.xbigint.drawsEta ⟨0, 0, true, false⟩ = true ∧
      BitzVersion.xbigint.lambdaCount ⟨0, 0, true, false⟩ = 6 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **The default version ignores the Xbigint classes**: its front reads the M blocks alone. -/
theorem frontEquations_default (classes : FrontClasses) :
    BitzVersion.default.frontEquations classes = max 1 classes.mEquations := by
  simp [frontEquations, coversBigint, includesXbigint]

/-- The default version's defect bound is the M blocks' bound. -/
theorem frontDefectBits_default (classes : FrontClasses) :
    BitzVersion.default.frontDefectBits classes = classes.mDefectBits := by
  simp [frontDefectBits, includesXbigint]

end BitzVersion

/-- **The M layout's front dimensions in the default version** are those of today's layout:
its equation count and its defect bound. -/
theorem Records.MLayout.frontClasses_default (layout : MLayout) :
    BitzVersion.default.frontEquations ⟨(layout.blocks.map fun block =>
        block.opcode.integerClass.equations.length).foldr max 0, layout.logBound, false, false⟩ =
      layout.equationCount ∧
    BitzVersion.default.frontDefectBits ⟨(layout.blocks.map fun block =>
        block.opcode.integerClass.equations.length).foldr max 0, layout.logBound, false, false⟩ =
      layout.logBound :=
  ⟨BitzVersion.frontEquations_default _, BitzVersion.frontDefectBits_default _⟩

/-- Today's projection grind is the grind at the layout's defect bound. -/
theorem Planner.projectionBits_eq (layout : MLayout) (rank : Fin 12) (choice : Fin 5) :
    Planner.projectionBits layout rank choice = projectionGrindBitsAt layout.logBound rank choice :=
  rfl

namespace Planner

/-- The Xbigint version never permits the shared-row retry. -/
theorem not_allowsFallback_xbigint (primary : MLayout) : ¬ AllowsFallback primary .xbigint :=
  fun allows => Bool.false_ne_true allows.1

/-- **The Xbigint version selects the per-class layout of the capacities.** The other
conditions are those of the default version.
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_selected` -/
theorem selectedLayout_xbigint {layout : MLayout} {logT : ℕ}
    (selected : SelectedLayout layout logT .xbigint) :
    layout = p1Layout layout.capacities layout.counts (optimalWidenMask layout.capacities) := by
  obtain ⟨-, -, -, -, -, chosen⟩ := selected
  exact chosen.resolve_right fun shared => not_allowsFallback_xbigint _ shared.1

/-- **The Xbigint limits are within the default budget's.** A chain feasible for the Xbigint
version passes every default limit but the row cap, which the Xbigint version relaxes. -/
theorem Feasible.work_le_default {logBits : ℕ} {levels : ExponentSchedule logBits}
    {layout : MLayout} {products : ℕ} {rank : Fin 12} {choice : Fin 5}
    (feasible : Feasible levels layout products rank choice .xbigint) :
    totalWork levels layout products rank choice ≤ workBudget :=
  feasible.2.2.2.2.2.trans BitzVersion.workBudget_xbigint_le

end Planner

end BinaryJoltQed.Piop.Integer
