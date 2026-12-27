import BinaryJoltQed.Spec.Full.Epoch1.PlannerModel

/-!
# The planner laws hold for Rust's planner

`PlannerLayoutLaw` and `PlannerLevelsLaw` are premises on the abstract planner mirror. This module
proves them for `plannerPlan`, the model of Rust's planner in `PlannerModel.lean`.

The layout law holds for every choice of the abstract parts. The bit and record exponents are
computed as the law states them.

The levels law needs one fact about the frontier table, `FrontierRowsBounded`. Rust's levels pass
its level check, and the auxiliary rate lies in `[1, 8]` by the form of `choose_rate`. The row cap
of the search bounds the largest row only if the table's buckets respect their caps.

## Main results

* `plannerLayoutLaw_withPlanner`: the layout law for Rust's planner.
* `plannerLevelsLaw_withPlanner`: the levels law for Rust's planner, given the table fact.
* `logN_of_planner`: a per-class plan has the ceiling logarithm of the logical bits.
* `planLayoutAdmitted_of_planner`: today's instance passes header admission and the layout
  comparison, without the two planner laws.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open Bytecode

/-! ### Lists -/

private theorem foldlM_option_invariant {α β : Type} (P : β → Prop) (f : β → α → Option β) :
    ∀ (l : List α), (∀ b a b', P b → a ∈ l → f b a = some b' → P b') →
      ∀ b r, P b → l.foldlM f b = some r → P r
  | [], _, b, r, hb, h => by
    cases h
    exact hb
  | x :: l, step, b, r, hb, h => by
    simp only [List.foldlM_cons] at h
    cases hfx : f b x with
    | none => simp [hfx] at h
    | some b' =>
      rw [hfx] at h
      exact foldlM_option_invariant P f l
        (fun c a c' hc ha hf => step c a c' hc (List.mem_cons_of_mem _ ha) hf) b' r
        (step b x b' hb (by simp) hfx) h

private theorem firstLeast_mem_aux {α : Type} (key : α → ℕ) :
    ∀ (l : List α) (init : Option α) (a : α),
      l.foldl (fun best a => match best with
        | none => some a
        | some b => if key a < key b then some a else some b) init = some a →
      init = some a ∨ a ∈ l
  | [], _, _, h => Or.inl h
  | x :: l, init, a, h => by
    rw [List.foldl_cons] at h
    rcases firstLeast_mem_aux key l _ a h with h' | h'
    · cases init with
      | none =>
        simp only [Option.some.injEq] at h'
        subst h'
        exact Or.inr (by simp)
      | some b =>
        simp only at h'
        split at h'
        · simp only [Option.some.injEq] at h'
          subst h'
          exact Or.inr (by simp)
        · exact Or.inl h'
    · exact Or.inr (List.mem_cons_of_mem _ h')

/-- **The first least element belongs to the list.** -/
theorem firstLeast_mem {α : Type} {key : α → ℕ} {l : List α} {a : α}
    (h : firstLeast key l = some a) : a ∈ l := by
  rcases firstLeast_mem_aux key l none a h with h' | h'
  · cases h'
  · exact h'

private theorem foldl_max_le {b : ℕ} :
    ∀ (l : List ℕ) (a : ℕ), a ≤ b → (∀ x ∈ l, x ≤ b) → l.foldl max a ≤ b
  | [], _, ha, _ => ha
  | x :: l, a, ha, hl =>
    foldl_max_le l (max a x) (max_le ha (hl x (by simp))) (fun y hy => hl y (by simp [hy]))

/-! ### The level chain -/

/-- **A chain has one level per row.** -/
theorem chainOf_length : ∀ (n : ℕ) (rows : List ℕ), (chainOf n rows).length = rows.length
  | _, [] => rfl
  | n, _ :: rest => by simp [chainOf, chainOf_length _ rest]

/-- **The row exponents of a chain are its rows.** -/
theorem chainOf_map_r : ∀ (n : ℕ) (rows : List ℕ), (chainOf n rows).map (·.r) = rows
  | _, [] => rfl
  | n, r :: rest => by simp [chainOf, chainOf_map_r _ rest]

/-- **A chain whose levels are admitted passes the chain check of the plan.** -/
theorem levelChain_chainOf (cap : ℕ) :
    ∀ (rows : List ℕ) (n : ℕ), (chainOf n rows).all (·.admitted cap) = true →
      _root_.BinaryJoltQed.Full.levelChain cap n (chainOf n rows) = true
  | [], _, _ => rfl
  | [r], n, h => by
    simpa [chainOf, _root_.BinaryJoltQed.Full.levelChain] using h
  | r :: s :: rest, n, h => by
    have tail := levelChain_chainOf cap (s :: rest) (n - r + 7)
      (by simp only [chainOf, List.all_cons, Bool.and_eq_true] at h ⊢; exact h.2)
    have head : _root_.BinaryJoltQed.Full.JointLevel.admitted cap
        ⟨n, r, false⟩ = true := by
      simp only [chainOf, List.all_cons, Bool.and_eq_true] at h
      exact h.1
    have outer : chainOf n (r :: s :: rest) =
        ⟨n, r, false⟩ :: chainOf (n - r + 7) (s :: rest) := rfl
    have step : _root_.BinaryJoltQed.Full.levelChain cap n
        (⟨n, r, false⟩ :: chainOf (n - r + 7) (s :: rest)) =
        (n == n && !false && _root_.BinaryJoltQed.Full.JointLevel.admitted cap ⟨n, r, false⟩ &&
          _root_.BinaryJoltQed.Full.levelChain cap (n - r + 7) (chainOf (n - r + 7) (s :: rest))) :=
      rfl
    rw [outer, step, tail, head]
    simp

/-- **Rust's level check returns the chain and its three conditions.** -/
theorem checkedLevels_spec {n : ℕ} {rows : List ℕ}
    {levels : List _root_.BinaryJoltQed.Full.JointLevel} (h : checkedLevels n rows = some levels) :
    levels = chainOf n rows ∧ n ≤ _root_.BinaryJoltQed.Full.bitzLogNMax ∧
      rows.length ≤ _root_.BinaryJoltQed.Full.maxLevels n ∧
      (chainOf n rows).all (·.admitted _root_.BinaryJoltQed.Full.bitzRLogCap) = true := by
  unfold checkedLevels at h
  by_cases c : n ≤ _root_.BinaryJoltQed.Full.bitzLogNMax ∧
      rows.length ≤ _root_.BinaryJoltQed.Full.maxLevels n ∧
      (chainOf n rows).all (·.admitted _root_.BinaryJoltQed.Full.bitzRLogCap) = true
  · rw [ite_eq_left c] at h
    cases h
    exact ⟨rfl, c⟩
  · rw [ite_eq_right c] at h
    cases h

/-! ### The auxiliary rate -/

/-- **The rate of `choose_rate` lies between 1 and 8.** -/
theorem chooseRate_bounds {closing : ℕ → ℕ → ℕ} {logCapacity rate : ℕ}
    (h : chooseRate closing logCapacity = some rate) : 1 ≤ rate ∧ rate ≤ 8 := by
  have mem := List.mem_of_mem_filter (firstLeast_mem h)
  simp only [List.mem_map, List.mem_range] at mem
  obtain ⟨i, lt, rfl⟩ := mem
  have top : auxRateTop logCapacity ≤ 8 := by
    unfold auxRateTop
    exact min_le_right _ _
  exact ⟨by omega, by omega⟩

/-- **The rate fits the number of levels.** A rate exists exactly for several levels, and it lies
in `[1, 8]`.

Read `RateFits count rate`. `count` is the number of levels. -/
def RateFits (count : ℕ) : Option ℕ → Prop
  | some rate => 1 < count ∧ 1 ≤ rate ∧ rate ≤ 8
  | none => count ≤ 1

/-- **A chain with an available rate has a fitting rate.** -/
theorem rateFits_candidateRate {closing : ℕ → ℕ → ℕ} {n : ℕ} :
    ∀ {rows : List ℕ}, rateAvailable closing n rows = true →
      RateFits rows.length (candidateRate closing n rows)
  | [], _ => by simp [RateFits, candidateRate]
  | [_], _ => by simp [RateFits, candidateRate]
  | r :: s :: more, h => by
    simp only [rateAvailable] at h
    simp only [candidateRate]
    cases hc : chooseRate closing (auxCapacityOf n r more) with
    | none => simp [hc] at h
    | some rate =>
      have bounds := chooseRate_bounds hc
      show 1 < (r :: s :: more).length ∧ 1 ≤ rate ∧ rate ≤ 8
      exact ⟨by simp, bounds.1, bounds.2⟩

/-! ### The schedule search -/

/-- **What the search keeps of a selected schedule.** The row cap is in the search range, the
chain comes from its bucket, the chain is not empty, and it has a rate when it needs one. -/
structure ScheduleChoice.Fits (parts : PlannerParts) (xbigint : Bool) (req : ScheduleRequest)
    (choice : ScheduleChoice) : Prop where
  /-- The row cap is in the search range. -/
  rMax : choice.rMax ∈ rowExponents (rowCap xbigint req.logN)
  /-- The chain comes from the bucket of its row cap. -/
  bucket : choice.rows ∈ parts.bucket xbigint req.logN choice.rMax
  /-- The chain is not empty. -/
  nonempty : choice.rows ≠ []
  /-- The chain has a rate when it needs one. -/
  rate : rateAvailable parts.closing req.logN choice.rows = true

private def BestFits (parts : PlannerParts) (xbigint : Bool) (req : ScheduleRequest)
    (best : Option (ℕ × ScheduleChoice)) : Prop :=
  ∀ s c, best = some (s, c) → c.Fits parts xbigint req

private theorem candidateScore_some {parts : PlannerParts} {xbigint : Bool}
    {req : ScheduleRequest} {rMax : ℕ} {rows : List ℕ} {score : ℕ}
    (h : candidateScore parts xbigint req rMax rows = some (some score)) :
    rows ≠ [] ∧ rateAvailable parts.closing req.logN rows = true := by
  unfold candidateScore at h
  by_cases abort : ((terminalColumnLog req.logN rows).isNone || auxAborts req.logN rows) = true
  · rw [ite_eq_left abort] at h
    cases h
  · rw [ite_eq_right abort] at h
    by_cases avail : rateAvailable parts.closing req.logN rows = true
    · refine ⟨?_, avail⟩
      rintro rfl
      exact abort (by simp [terminalColumnLog])
    · rw [ite_eq_right avail] at h
      cases h

private theorem scheduleStep_fits {parts : PlannerParts} {xbigint : Bool}
    {req : ScheduleRequest} {rMax : ℕ} {prime : _root_.BinaryJoltQed.Full.PrimeSource}
    {best best' : Option (ℕ × ScheduleChoice)} {rows : List ℕ}
    (hb : BestFits parts xbigint req best)
    (hr : rMax ∈ rowExponents (rowCap xbigint req.logN))
    (hrow : rows ∈ parts.bucket xbigint req.logN rMax)
    (h : scheduleStep parts xbigint req rMax prime best rows = some best') :
    BestFits parts xbigint req best' := by
  unfold scheduleStep at h
  cases hs : candidateScore parts xbigint req rMax rows with
  | none => simp [hs] at h
  | some o =>
    cases o with
    | none =>
      simp only [hs, Option.some.injEq] at h
      subst h
      exact hb
    | some score =>
      simp only [hs, Option.some.injEq] at h
      subst h
      obtain ⟨ne, avail⟩ := candidateScore_some hs
      intro s c hc
      cases best with
      | none =>
        simp only [keepBetter, Option.some.injEq, Prod.mk.injEq] at hc
        obtain ⟨-, rfl⟩ := hc
        exact ⟨hr, hrow, ne, avail⟩
      | some p =>
        obtain ⟨least, choice⟩ := p
        by_cases lt : score < least
        · simp only [keepBetter, lt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
          obtain ⟨-, rfl⟩ := hc
          exact ⟨hr, hrow, ne, avail⟩
        · simp only [keepBetter, lt, ↓reduceIte] at hc
          exact hb s c hc

private theorem bucketStep_fits {parts : PlannerParts} {xbigint : Bool}
    {req : ScheduleRequest} {best best' : Option (ℕ × ScheduleChoice)} {rMax : ℕ}
    (hb : BestFits parts xbigint req best)
    (hr : rMax ∈ rowExponents (rowCap xbigint req.logN))
    (h : bucketStep parts xbigint req best rMax = some best') :
    BestFits parts xbigint req best' := by
  unfold bucketStep at h
  cases hp : parts.prime xbigint req rMax with
  | none => simp [hp] at h
  | some o =>
    cases o with
    | none =>
      simp only [hp, Option.some.injEq] at h
      subst h
      exact hb
    | some prime =>
      simp only [hp] at h
      exact foldlM_option_invariant (BestFits parts xbigint req) _ _
        (fun c rows c' hc hrow hs => scheduleStep_fits hc hr hrow hs) best best' hb h

/-- **A schedule that the search selects fits the search.** -/
theorem selectSchedule_fits {parts : PlannerParts} {xbigint : Bool} {req : ScheduleRequest}
    {choice : ScheduleChoice} (h : selectSchedule parts xbigint req = some (some choice)) :
    choice.Fits parts xbigint req := by
  unfold selectSchedule at h
  cases hf : (rowExponents (rowCap xbigint req.logN)).foldlM (bucketStep parts xbigint req)
      none with
  | none => simp [hf] at h
  | some best =>
    have fits := foldlM_option_invariant (BestFits parts xbigint req) _ _
      (fun b r b' hb hr hs => bucketStep_fits hb hr hs) none best
      (fun _ _ hn => by cases hn) hf
    cases best with
    | none => simp [hf] at h
    | some p =>
      simp [hf] at h
      subst h
      exact fits p.1 p.2 rfl

/-! ### The plan -/

/-- **The fields of a finished plan.** -/
theorem finishPlan_fields {parts : PlannerParts} {cfg : Configuration} {logT : ℕ}
    {entries : Full.Epoch1.RecordEntries} {logN logRecords : ℕ} {sharedWidth : Option ℕ}
    {choice : ScheduleChoice} {plan : _root_.BinaryJoltQed.Full.JointPlan}
    (h : finishPlan parts cfg logT entries logN logRecords sharedWidth choice = some plan) :
    plan.logN = logN ∧ plan.logRecords = logRecords ∧ plan.sharedWidth = sharedWidth ∧
      checkedLevels logN choice.rows = some plan.levels ∧
      plan.auxiliaryRate = candidateRate parts.closing logN choice.rows := by
  unfold finishPlan at h
  cases hc : checkedLevels logN choice.rows with
  | none => simp [hc] at h
  | some levels =>
    rw [hc] at h
    cases h
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem levelsAdmitted_of_parts {plan : _root_.BinaryJoltQed.Full.JointPlan}
    {xbigint : Bool} (pos : 0 < plan.logN)
    (le : plan.logN ≤ _root_.BinaryJoltQed.Full.bitzLogNMax)
    (ne : plan.levels.isEmpty = false)
    (len : plan.levels.length ≤ _root_.BinaryJoltQed.Full.maxLevels plan.logN)
    (chain : _root_.BinaryJoltQed.Full.levelChain _root_.BinaryJoltQed.Full.bitzRLogCap plan.logN
      plan.levels = true)
    (rmax : plan.rMax ≤ _root_.BinaryJoltQed.Full.rLogCapFor xbigint plan.logN)
    (aux : RateFits plan.levels.length plan.auxiliaryRate) :
    plan.levelsAdmitted xbigint = true := by
  unfold _root_.BinaryJoltQed.Full.JointPlan.levelsAdmitted
    _root_.BinaryJoltQed.Full.JointPlan.multilevel
  rw [ne, chain]
  cases h : plan.auxiliaryRate with
  | none =>
    rw [h] at aux
    simp only [RateFits] at aux
    simp [pos, le, len, rmax, Nat.not_lt.mpr aux]
  | some rate =>
    rw [h] at aux
    simp only [RateFits] at aux
    simp [pos, le, len, rmax, aux.1, aux.2.1, aux.2.2]

/-- **A finished plan of a fitting schedule has admitted levels, given the table fact.** -/
theorem levelsAdmitted_of_finishPlan {parts : PlannerParts} (bounded : FrontierRowsBounded parts)
    {xbigint : Bool} {req : ScheduleRequest} {choice : ScheduleChoice}
    (fits : choice.Fits parts xbigint req) {cfg : Configuration} {logT : ℕ}
    {entries : Full.Epoch1.RecordEntries} {logRecords : ℕ} {sharedWidth : Option ℕ}
    {plan : _root_.BinaryJoltQed.Full.JointPlan}
    (h : finishPlan parts cfg logT entries req.logN logRecords sharedWidth choice = some plan) :
    plan.levelsAdmitted xbigint = true := by
  obtain ⟨hn, -, -, hc, ha⟩ := finishPlan_fields h
  obtain ⟨hl, le, len, all⟩ := checkedLevels_spec hc
  have range := fits.rMax
  simp only [rowExponents, List.mem_map, List.mem_range] at range
  obtain ⟨i, lt, hi⟩ := range
  have capN : rowCap xbigint req.logN ≤ req.logN := by
    unfold rowCap
    exact min_le_right _ _
  have capR : rowCap xbigint req.logN ≤ _root_.BinaryJoltQed.Full.rLogCapFor xbigint req.logN := by
    unfold rowCap
    exact min_le_left _ _
  have rows_le : ∀ r ∈ choice.rows, r ≤ choice.rMax := bounded _ _ _ _ fits.bucket
  apply levelsAdmitted_of_parts
  · rw [hn]
    omega
  · rw [hn]
    exact le
  · rw [hl]
    cases hrows : choice.rows with
    | nil => exact absurd hrows fits.nonempty
    | cons _ _ => rfl
  · rw [hl, hn, chainOf_length]
    exact len
  · rw [hl, hn]
    exact levelChain_chainOf _ _ _ all
  · unfold _root_.BinaryJoltQed.Full.JointPlan.rMax
    rw [hl, chainOf_map_r, hn]
    exact foldl_max_le _ _ (Nat.zero_le _) fun r mem => by
      have := rows_le r mem
      omega
  · rw [ha, hl, chainOf_length]
    exact rateFits_candidateRate fits.rate

private theorem perClassOutcome_planned {parts : PlannerParts} {cfg : Configuration} {logT : ℕ}
    {entries : Full.Epoch1.RecordEntries} {plan : _root_.BinaryJoltQed.Full.JointPlan}
    (h : perClassOutcome parts cfg logT entries = .planned (some plan)) :
    ∃ choice, selectSchedule parts cfg.xbigint (perClassRequest entries) = some (some choice) ∧
      finishPlan parts cfg logT entries (perClassRequest entries).logN
        (perClassRequest entries).logRecords none choice = some plan := by
  unfold perClassOutcome at h
  by_cases zero : Full.Epoch1.integerReserved entries + Full.Epoch1.bigintReserved entries = 0
  · rw [ite_eq_left zero] at h
    simp at h
  · rw [ite_eq_right zero] at h
    by_cases big : _root_.BinaryJoltQed.Full.bitzLogNMax < slotSpanLogBits entries
    · rw [ite_eq_left big] at h
      simp at h
    · rw [ite_eq_right big] at h
      cases hs : selectSchedule parts cfg.xbigint (perClassRequest entries) with
      | none => simp [hs] at h
      | some o =>
        cases o with
        | none => simp [hs] at h
        | some choice =>
          simp only [hs] at h
          cases hf : finishPlan parts cfg logT entries (perClassRequest entries).logN
              (perClassRequest entries).logRecords none choice with
          | none => simp [hf] at h
          | some p =>
            simp only [hf, PlannerOutcome.planned.injEq, Option.some.injEq] at h
            subst h
            exact ⟨choice, rfl, hf⟩

private theorem sharedRecordPlan_source {parts : PlannerParts} {cfg : Configuration} {logT : ℕ}
    {entries : Full.Epoch1.RecordEntries} {plan : _root_.BinaryJoltQed.Full.JointPlan}
    (h : sharedRecordPlan parts cfg logT entries = some plan) :
    ∃ choice, selectSchedule parts false (sharedRequest entries) = some (some choice) ∧
      finishPlan parts cfg logT entries (sharedRequest entries).logN
        (sharedRequest entries).logRecords (some (sharedWidthOf entries)) choice = some plan := by
  unfold sharedRecordPlan at h
  split at h
  · simp at h
  · cases hs : selectSchedule parts false (sharedRequest entries) with
    | none => simp [hs] at h
    | some o =>
      cases o with
      | none => simp [hs] at h
      | some choice =>
        simp only [hs] at h
        exact ⟨choice, rfl, h⟩

/-- **Every plan of Rust's planner is a finished per-class plan or a finished shared plan.** The
shared plan arises only without Xbigint. -/
theorem plannerPlan_source {parts : PlannerParts} {cfg : Configuration} {logT : ℕ}
    {entries : Full.Epoch1.RecordEntries} {plan : _root_.BinaryJoltQed.Full.JointPlan}
    (h : plannerPlan parts cfg logT entries = some (some plan)) :
    (∃ choice, selectSchedule parts cfg.xbigint (perClassRequest entries) = some (some choice) ∧
      finishPlan parts cfg logT entries (perClassRequest entries).logN
        (perClassRequest entries).logRecords none choice = some plan) ∨
    (cfg.xbigint = false ∧
      ∃ choice, selectSchedule parts false (sharedRequest entries) = some (some choice) ∧
        finishPlan parts cfg logT entries (sharedRequest entries).logN
          (sharedRequest entries).logRecords (some (sharedWidthOf entries)) choice = some plan) := by
  unfold plannerPlan at h
  cases ad : parts.admits cfg logT entries with
  | false => simp [ad] at h
  | true =>
    simp only [ad] at h
    cases ho : perClassOutcome parts cfg logT entries with
    | planned p =>
      simp only [ho, Option.some.injEq] at h
      subst h
      exact Or.inl (perClassOutcome_planned ho)
    | noSchedule =>
      simp only [ho] at h
      cases hx : cfg.xbigint with
      | true => simp [hx] at h
      | false =>
        simp only [hx] at h
        cases hs : sharedRecordPlan parts cfg logT entries with
        | none => simp [hs] at h
        | some p =>
          simp [hs] at h
          subst h
          exact Or.inr ⟨rfl, sharedRecordPlan_source hs⟩
    | failed => simp [ho] at h

/-! ### The two laws -/

/-- **Rust's planner satisfies the layout law.** A shared plan's bit exponent adds the shared
width to the record exponent. A per-class plan's bit exponent is that of the slot spans, and its
record exponent covers the reserved M and Xbigint records.

Read `plannerLayoutLaw_withPlanner mirrors parts`. It holds for every choice of the abstract
parts.

`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_present_with`,
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_shared` -/
theorem plannerLayoutLaw_withPlanner (mirrors : Full.Epoch1.Mirrors) (parts : PlannerParts) :
    PlannerLayoutLaw (withPlanner mirrors parts) slotSpanLogBits := by
  intro cfg logT entries plan h
  change plannerPlan parts cfg logT entries = some (some plan) at h
  rcases plannerPlan_source h with ⟨_, _, hf⟩ | ⟨_, _, _, hf⟩
  · obtain ⟨hn, hr, hw, -⟩ := finishPlan_fields hf
    simp only [hw]
    rw [hn, hr]
    exact ⟨by simp only [perClassRequest], by simp only [perClassRequest]⟩
  · obtain ⟨hn, hr, hw, -⟩ := finishPlan_fields hf
    simp only [hw]
    rw [hn, hr]
    simp only [sharedRequest]

/-- **Rust's planner satisfies the levels law, given the table fact.** The levels pass Rust's
check. The rate comes from `choose_rate`. The table fact bounds the largest row by the search's
row cap.

Read `plannerLevelsLaw_withPlanner mirrors parts bounded`. `bounded` says that the frontier
table's buckets respect their row caps.

`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::finish_schedule` -/
theorem plannerLevelsLaw_withPlanner (mirrors : Full.Epoch1.Mirrors) (parts : PlannerParts)
    (bounded : FrontierRowsBounded parts) : PlannerLevelsLaw (withPlanner mirrors parts) := by
  intro cfg logT entries plan h
  change plannerPlan parts cfg logT entries = some (some plan) at h
  rcases plannerPlan_source h with ⟨_, hs, hf⟩ | ⟨hx, _, hs, hf⟩
  · exact levelsAdmitted_of_finishPlan bounded (selectSchedule_fits hs) hf
  · rw [hx]
    exact levelsAdmitted_of_finishPlan bounded (selectSchedule_fits hs) hf

/-! ### Results without the planner premises -/

/-- **A per-class plan of Rust's planner has the ceiling logarithm of the logical bits as its bit
exponent.** This is `logN_of_plannerLayoutLaw` without the layout premise.

Read `logN_of_planner valid planned perClass`. `valid` is Rust's entry check. `planned` says the
planner selects `plan`. `perClass` says the plan has no shared width.

`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_present_with` -/
theorem logN_of_planner {mirrors : Full.Epoch1.Mirrors} {parts : PlannerParts}
    {cfg : Configuration} {logT : ℕ} {entries : Full.Epoch1.RecordEntries}
    {plan : _root_.BinaryJoltQed.Full.JointPlan} (valid : entries.valid = true)
    (planned : (withPlanner mirrors parts).plan cfg logT entries = some (some plan))
    (perClass : plan.sharedWidth = none) :
    plan.logN = Full.clog2 (logicalBitsOf entries) :=
  logN_of_plannerLayoutLaw (plannerLayoutLaw_withPlanner mirrors parts) valid planned perClass

/-- **Today's instance passes header admission and the layout comparison under Rust's planner.**
This is `planLayoutAdmitted_of_laws` without the two planner premises. The table fact replaces
them.

Read `planLayoutAdmitted_of_planner bounded retained integer presence i`. `bounded` is the table
fact. The next three premises are the placement and presence laws of the mirrors. -/
theorem planLayoutAdmitted_of_planner {mirrors : Full.Epoch1.Mirrors} {parts : PlannerParts}
    {core : Spec.Epoch1.Shape} (bounded : FrontierRowsBounded parts)
    (retained : RetainedPlacementLaw (withPlanner mirrors parts))
    (integer : IntegerPlacementLaw (withPlanner mirrors parts))
    (presence : PlannerPresenceLaw (withPlanner mirrors parts)) (i : Spec.Epoch1.Instance core) :
    (shapeOf core (fullPlacement core) (fullPlan (withPlanner mirrors parts) core)).PlanLayoutAdmitted
      (withPlanner mirrors parts) slotSpanLogBits :=
  planLayoutAdmitted_of_laws (plannerLevelsLaw_withPlanner mirrors parts bounded)
    (plannerLayoutLaw_withPlanner mirrors parts) retained integer presence i

end BinaryJoltQed.Spec.Full.Epoch1
