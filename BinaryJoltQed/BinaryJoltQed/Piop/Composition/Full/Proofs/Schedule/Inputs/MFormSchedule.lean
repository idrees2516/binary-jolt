import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.Inputs.Arithmetic
import BinaryJoltQed.Spec.Full.Epoch1.PlanLevels

/-!
# An admitted joint plan has an M-form exponent schedule

Admission checks the chain rule on the joint plan (`JointPlan.levelsAdmitted`). The M version
checks the same rule again when it recovers the exponent schedule (`toExponentSchedule`). This
file proves that the first check implies the second. So `MFormRecovers` holds for every admitted
joint plan, and the front premise holds at the ledger's front under header admission.

The proof also shows that the largest row exponent of an admitted plan lies in 1 to 12. So the
clamp in `primeRank` never binds on an admitted plan, and the M-form plan stores the true
largest row exponent.

## Main results

* `levelChain_getElem`: what the chain rule says about each level.
* `Full.JointPlan.mFormRecovers_of_levelsAdmitted`: admission gives `MFormRecovers`.
* `Shape.frontMatches_arithmeticInput_of_planShaped`: the front premise under the plan's checks.
* `Full.JointPlan.auxiliarySchedule_isSome`: an admitted plan of several levels has an auxiliary
  WHIR schedule.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open Piop.Integer (ExponentSchedule chainLogBits)
open Verifier.Whir (publicSchedule publicTrace)

/-- The bit exponent after level zero is the chain's start for the shifted row list. -/
theorem chainLogBits_succ (n : ℕ) (rows : ℕ → ℕ) :
    ∀ i, chainLogBits n rows (i + 1) = chainLogBits (n - rows 0 + 7) (fun k => rows (k + 1)) i
  | 0 => rfl
  | i + 1 => by
    show chainLogBits n rows (i + 1) - rows (i + 1) + 7 = _
    rw [chainLogBits_succ n rows i]
    rfl

/-- **What the chain rule says about each level.** Level `i` of a chain from `2^n` bits has the
chain's bit exponent at `i`, is admitted under the cap, and is nonterminal unless it is last.

Read `levelChain_getElem chain i h`. The chain's bit exponents are computed from the levels' row
exponents, read as a function that is zero past the last level.

`crates/binary-jolt-verifier/src/bitz/plan/geometry.rs::Level` -/
theorem levelChain_getElem {cap : ℕ} :
    ∀ {n : ℕ} {levels : List _root_.BinaryJoltQed.Full.JointLevel},
      _root_.BinaryJoltQed.Full.levelChain cap n levels = true →
      ∀ i (h : i < levels.length),
        levels[i].n = chainLogBits n (fun k => (levels.map (·.r))[k]?.getD 0) i ∧
        levels[i].admitted cap = true ∧ (i + 1 < levels.length → levels[i].terminal = false)
  | _, [], _, _, h => absurd h (by simp)
  | n, [level], chain, 0, _ => by
    simp only [_root_.BinaryJoltQed.Full.levelChain, Bool.and_eq_true, beq_iff_eq] at chain
    exact ⟨chain.1.1, chain.2, by simp⟩
  | _, [_], _, _ + 1, h => absurd h (by simp)
  | n, level :: next :: rest, chain, i, h => by
    simp only [_root_.BinaryJoltQed.Full.levelChain, Bool.and_eq_true, beq_iff_eq,
      Bool.not_eq_true'] at chain
    obtain ⟨⟨⟨first, nonterminal⟩, admitted⟩, tail⟩ := chain
    cases i with
    | zero => exact ⟨first, admitted, fun _ => nonterminal⟩
    | succ j =>
      obtain ⟨bits, tailAdmitted, tailTerminal⟩ :=
        levelChain_getElem tail j (by simpa using h)
      refine ⟨?_, tailAdmitted, fun more => tailTerminal (by simpa using more)⟩
      rw [chainLogBits_succ]
      simpa using bits

/-- The running maximum is at least its start. -/
private theorem le_foldl_max_start :
    ∀ (rows : List ℕ) (start : ℕ), start ≤ rows.foldl max start
  | [], _ => le_rfl
  | row :: rows, start => (le_max_left start row).trans (le_foldl_max_start rows _)

/-- The running maximum is at least each entry. -/
private theorem le_foldl_max :
    ∀ (rows : List ℕ) (start x : ℕ), x ∈ rows → x ≤ rows.foldl max start
  | [], _, _, h => absurd h List.not_mem_nil
  | row :: rows, start, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact (le_max_right start x).trans (le_foldl_max_start rows _)
    · exact le_foldl_max rows _ x h

/-- The running maximum is at most a common bound of its start and its entries. -/
private theorem foldl_max_le {bound : ℕ} :
    ∀ (rows : List ℕ) (start : ℕ), start ≤ bound →
    (∀ x ∈ rows, x ≤ bound) → rows.foldl max start ≤ bound
  | [], _, h, _ => h
  | row :: rows, start, h, all =>
    foldl_max_le rows _ (max_le h (all row (by simp))) fun x hx => all x (by simp [hx])

/-- **The largest row exponent of an admitted chain is the supremum of its rows**, and it lies
in 1 to 12. -/
private theorem rMax_facts {plan : _root_.BinaryJoltQed.Full.JointPlan}
    (nonempty : 0 < plan.levels.length)
    (rows : ∀ i (h : i < plan.levels.length),
      1 ≤ plan.levels[i].r ∧ plan.levels[i].r ≤ 12) :
    (Finset.range plan.levels.length).sup (fun k => (plan.levels.map (·.r))[k]?.getD 0) =
        plan.rMax ∧ 1 ≤ plan.rMax ∧ plan.rMax ≤ 12 := by
  have mem : ∀ k (h : k < plan.levels.length), plan.levels[k].r ∈ plan.levels.map (·.r) :=
    fun k h => List.mem_map.mpr ⟨_, List.getElem_mem h, rfl⟩
  have entry : ∀ x ∈ plan.levels.map (·.r), 1 ≤ x ∧ x ≤ 12 := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    simpa using rows k (by simpa using hk)
  refine ⟨le_antisymm ?_ ?_, ?_, ?_⟩
  · refine Finset.sup_le fun k hk => ?_
    have hk : k < plan.levels.length := Finset.mem_range.mp hk
    simpa [hk, Full.JointPlan.rMax] using le_foldl_max _ 0 _ (mem k hk)
  · refine foldl_max_le _ 0 (Nat.zero_le _) fun x hx => ?_
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    have hk' : k < plan.levels.length := by simpa using hk
    have := Finset.le_sup (f := fun k => (plan.levels.map (·.r))[k]?.getD 0)
      (Finset.mem_range.mpr hk')
    simpa [hk'] using this
  · exact (rows 0 nonempty).1.trans (le_foldl_max _ 0 _ (mem 0 nonempty))
  · exact foldl_max_le _ 0 (Nat.zero_le _) fun x hx => (entry x hx).2

/-- **The facts the M version's level check needs, from admission.** Each level has the chain's
bit exponent and a row exponent in 1 to 12 and at most its bits. A level before the last has at
least eight row bits and fewer row bits than bits. -/
private theorem level_facts {plan : _root_.BinaryJoltQed.Full.JointPlan}
    (chain : _root_.BinaryJoltQed.Full.levelChain _root_.BinaryJoltQed.Full.bitzRLogCap
      plan.logN plan.levels = true) (i : ℕ) (h : i < plan.levels.length) :
    plan.levels[i].n = chainLogBits plan.logN (fun k => (plan.levels.map (·.r))[k]?.getD 0) i ∧
      1 ≤ plan.levels[i].r ∧ plan.levels[i].r ≤ 12 ∧
      plan.levels[i].r ≤ plan.levels[i].n ∧
      (i + 1 < plan.levels.length →
        8 ≤ plan.levels[i].r ∧ plan.levels[i].r < plan.levels[i].n) := by
  obtain ⟨bits, admitted, terminal⟩ := levelChain_getElem chain i h
  simp only [_root_.BinaryJoltQed.Full.JointLevel.admitted, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at admitted
  obtain ⟨⟨⟨low, high⟩, bounded⟩, continues⟩ := admitted
  refine ⟨bits, by simpa using low, high, by simpa using bounded, fun more => ?_⟩
  rcases continues with last | step
  · simp [terminal more] at last
  · simpa using step

/-- **An admitted joint plan has an M-form exponent schedule.** The M version's level check
accepts its levels, and its largest row exponent lies in 1 to 12.

Read `plan.mFormRecovers_of_levelsAdmitted admitted`. Admission at either version suffices:
the M check reads only the chain rule and the global cap of twelve row bits.

`crates/binary-jolt-verifier/src/bitz/plan/geometry.rs::Level` -/
theorem _root_.BinaryJoltQed.Full.JointPlan.mFormRecovers_of_levelsAdmitted
    {plan : _root_.BinaryJoltQed.Full.JointPlan} {xbigint : Bool}
    (admitted : plan.levelsAdmitted xbigint = true) : plan.MFormRecovers := by
  unfold _root_.BinaryJoltQed.Full.JointPlan.levelsAdmitted at admitted
  simp only [Bool.and_eq_true] at admitted
  obtain ⟨⟨⟨⟨⟨_, nonempty⟩, _⟩, chain⟩, _⟩, _⟩ := admitted
  have positive : 0 < plan.levels.length := by
    cases hl : plan.levels with
    | nil => simp [hl] at nonempty
    | cons => simp
  have facts := level_facts chain
  obtain ⟨sup, low, high⟩ :=
    rMax_facts positive fun i h => ⟨(facts i h).2.1, (facts i h).2.2.1⟩
  refine ⟨?_, low, high⟩
  have rows : plan.toBitzPlan.levels.map Spec.BitzLevel.rows = plan.levels.map (·.r) := by
    simp [Full.JointPlan.toBitzPlan]
  have length : plan.toBitzPlan.levels.length = plan.levels.length := by
    simp [Full.JointPlan.toBitzPlan]
  have logBits : plan.toBitzPlan.logBits = plan.logN := rfl
  refine plan.toBitzPlan.toExponentSchedule_isSome ?_ ?_ ?_ ?_ ?_
  · simpa [Full.JointPlan.toBitzPlan, ← List.length_pos_iff] using positive
  all_goals simp only [rows, length, logBits]
  · intro i hi
    obtain ⟨bits, low, -, bounded, -⟩ := facts i hi
    rw [bits] at bounded
    simpa [hi] using And.intro low bounded
  · intro i hi
    obtain ⟨bits, -, -, -, step⟩ := facts i (by omega)
    have := step hi
    rw [bits] at this
    simpa [Nat.lt_of_succ_lt hi, Piop.Integer.nonterminalRowLogMin] using this
  · intro i hi
    simpa [Full.JointPlan.toBitzPlan] using (facts i (by simpa using hi)).1
  · simp only [sup, Spec.BitzPlan.maxRows, Full.JointPlan.toBitzPlan, primeRank]
    omega

/-- **The front premise holds at the front from the joint plan** under the plan's own checks.
The parameters of the inputs are free.

Read `s.frontMatches_arithmeticInput_of_planShaped parts shaped`. `Shape.PlanShaped` is part of
`Shape.PlanHeaderAdmitted`, so header admission with the plan's checks discharges the premise. -/
theorem Shape.frontMatches_arithmeticInput_of_planShaped (s : Shape) (parts : LedgerInputParts)
    (shaped : s.PlanShaped) :
    FrontMatches s (s.ledgerInputs parts) :=
  s.frontMatches_arithmeticInput parts fun plan mem =>
    plan.mFormRecovers_of_levelsAdmitted (shaped.levels plan mem)

/-- Sets 7 to 10 have a record at every row exponent from 1 to 28. -/
private theorem auxiliaryRows_isSome :
    ∀ set, set < 4 → ∀ rows, rows < 28 →
      (publicSchedule (UInt8.ofNat (set + 7)) ⟨rows + 1⟩).isSome = true := by
  decide +kernel

/-- **A rate from 1 to 8 has a parameter set with a record at every row exponent from 1 to
28.** -/
private theorem publicSchedule_isSome_of_rate {rate rows : ℕ} (low : 1 ≤ rate) (high : rate ≤ 8)
    (rowsLow : 1 ≤ rows) (rowsHigh : rows ≤ 28) :
    ∃ set, auxiliaryParameterSet rate = some set ∧ (publicSchedule set ⟨rows⟩).isSome = true := by
  by_cases trace : rate ≤ 4
  · refine ⟨UInt8.ofNat rate, ite_eq_left ⟨low, trace⟩, ?_⟩
    have toNat : (UInt8.ofNat rate).toNat = rate :=
      UInt8.toNat_ofNat_of_lt' (by simp only [UInt8.size]; omega)
    rw [publicSchedule, ite_eq_left (by omega), publicTrace,
      dite_eq_left (by simp only [toNat]; omega)]
    rfl
  · refine ⟨UInt8.ofNat (rate - 5 + 7), ?_, ?_⟩
    · rw [auxiliaryParameterSet, ite_eq_right (by omega), ite_eq_left (by omega)]
      congr 2
      omega
    · obtain ⟨k, rfl⟩ : ∃ k, rows = k + 1 := ⟨rows - 1, by omega⟩
      exact auxiliaryRows_isSome (rate - 5) (by omega) k (by omega)

/-- **An admitted joint plan of several levels has an auxiliary WHIR schedule.** Its rate lies in
1 to 8, so it has a parameter set. The second level has at most 35 variables, since the first
has at most 36 and keeps at least eight row bits. So the auxiliary table has at most 28 row
variables, and every set has a record there.

Read `plan.auxiliarySchedule_isSome admitted multilevel`. So the front's commit samples and
opening draws come from a schedule on every admitted plan with an auxiliary root.

`crates/binary-jolt-verifier/src/bitz/auxiliary/mod.rs::AuxSource::schedule`,
`crates/binary-jolt-verifier/src/bitz/auxiliary/mod.rs::parameter_set` -/
theorem _root_.BinaryJoltQed.Full.JointPlan.auxiliarySchedule_isSome
    {plan : _root_.BinaryJoltQed.Full.JointPlan} {xbigint : Bool}
    (admitted : plan.levelsAdmitted xbigint = true) (multilevel : plan.multilevel = true) :
    plan.toBitzPlan.auxiliarySchedule.isSome = true := by
  have several : 1 < plan.levels.length := of_decide_eq_true multilevel
  unfold _root_.BinaryJoltQed.Full.JointPlan.levelsAdmitted at admitted
  simp only [Bool.and_eq_true] at admitted
  obtain ⟨⟨⟨⟨⟨⟨_, logN⟩, _⟩, _⟩, chain⟩, _⟩, rateFacts⟩ := admitted
  have logN : plan.logN ≤ 36 := of_decide_eq_true logN
  obtain ⟨rate, hRate, low, high⟩ :
      ∃ rate, plan.auxiliaryRate = some rate ∧ 1 ≤ rate ∧ rate ≤ 8 := by
    revert rateFacts
    cases plan.auxiliaryRate with
    | none => simp [multilevel]
    | some rate =>
      intro h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨-, low⟩, high⟩ := h
      exact ⟨rate, rfl, low, high⟩
  have first := level_facts chain 0 (by omega)
  have second := (level_facts chain 1 several).1
  obtain ⟨l0, l1, rest, hl⟩ : ∃ l0 l1 rest, plan.levels = l0 :: l1 :: rest := by
    rcases hp : plan.levels with _ | ⟨l0, _ | ⟨l1, rest⟩⟩
    · simp [hp] at several
    · simp [hp] at several
    · exact ⟨l0, l1, rest, rfl⟩
  simp only [hl, List.getElem_cons_zero, List.getElem_cons_succ, List.length_cons] at first second
  have bits0 : l0.n = plan.logN := first.1
  have step := first.2.2.2.2 (by omega)
  have bits1 : l1.n = plan.logN - l0.r + 7 := by
    rw [second]
    simp [chainLogBits, Piop.Integer.partialRowLog]
  obtain ⟨set, hSet, present⟩ := publicSchedule_isSome_of_rate low high
    (rows := max (max 9 (l1.n + if rest.isEmpty then 0 else 1) - auxiliarySheetColumnLog) 1)
    (by omega) (by simp only [auxiliarySheetColumnLog]; split <;> omega)
  simp only [Spec.BitzPlan.auxiliarySchedule, Piop.Ledger.auxiliaryVariables,
    Full.JointPlan.toBitzPlan, hl, List.map_cons, List.isEmpty_map, hRate, hSet,
    Option.bind_eq_bind, Option.bind_some]
  exact present

end BinaryJoltQed.Spec.Full.Epoch1
