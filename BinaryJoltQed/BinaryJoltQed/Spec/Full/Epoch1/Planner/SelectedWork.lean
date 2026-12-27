import BinaryJoltQed.Spec.Full.Defs.Placement.PlannedWork
import BinaryJoltQed.Spec.Full.Epoch1.Planner.ChosenSource
import BinaryJoltQed.Spec.Full.Epoch1.PlannerLaws

/-!
# The work figures of the schedule that the planner selects

Rust's select loop keeps the best candidate with its score and its choice. `finish_schedule`
then records the score's `work` and the choice's `sampler` as the schedule's `work` and
`sampler_work`, and the prime phase's meter reads those two figures. The planner model
`selectScheduleBy` keeps the score too, but returns only the choice. This module keeps the score
(`selectBestBy`) and proves that, for every plan of the planner, the figures that Rust records
are the plan's: `JointPlan.planWork` at `JointPlan.plannedWork`.

The statements hold for any frontend facts. The planner model computes them from the header
(`frontendFactsWith`), except the per-class `F_q` multiplication count of a header with an
Xbigint class, so with that count they read the header alone.

The same search fixes the prime source and its projection grind. The verifier does not read a
plan from the proof: admission runs the planner on the capacity header
(`crates/binary-jolt-verifier/src/statement/bigint/shapes.rs::ShapePlans::integer`;
`admission/descriptor/joint.rs::RegistrationDescriptor::joint_shape`, `:207`,
`plan_bigint_with_frontier`). So the recorded grind that the replay reads is the one that the
defect bound gives (`plannerPlan_grind`), and the grind premise of `primeSourceWith_eq_source`
holds for every plan of the planner (`plannerPlan_primeSourceWith`).

## Main definitions

* `selectBestBy`: the schedule search, keeping the score of the best candidate.
* `ScheduleChoice.Priced`: what the search knows of a kept candidate.
* `requestParts`: the planner parts of the frontend planner before pricing.
* `FrontendFacts.selectedFigures`: the `work` and `sampler_work` of the selected schedule.
* `JointPlan.plannedRequest`, `JointPlan.selectedChoice`: the request and the choice of a plan.

## Main results

* `selectBestBy_priced`: a kept candidate has its score as price and its prime as choice.
* `plannerPlan_selected`: every plan of the planner is the search's best for its request.
* `plannerPlan_selectedFigures`: the selected schedule's figures are the plan's.
* `plannerPlan_grind`: the plan's source passes admission's shape check, and records the
  projection grind of its row and column at the request's defect bound.
* `plannerPlan_primeSourceWith`: the plan's prime source at its figures is the integer
  argument's source, with no premise on the grind.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open Bytecode
open _root_.BinaryJoltQed.Full (JointPlan PlanWork price_work_eq_plannedWork
  primeSourceWith_eq_source requestSampler_eq_plannedSamplerWork)
open Piop.Integer (BitzVersion LaneCursor PrimeSchedule ProthPrimesPrime PublishedPrimeCountBound
  projectionGrindBitsAt)

/-! ### The scored search -/

section Scored

variable {K : Type} [LinearOrder K]

/-- **The best candidate of the schedule search, with its score.** It is the search of
`selectScheduleBy` before it drops the score. The outer `none` aborts the plan, and `some none`
means that no candidate passed.
`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::ScheduleRequest::select` (`best`) -/
def selectBestBy (parts : PlannerParts)
    (price : Bool → ScheduleRequest → ℕ → List ℕ → Option K) (xbigint : Bool)
    (req : ScheduleRequest) : Option (Option (K × ScheduleChoice)) :=
  (rowExponents (rowCap xbigint req.logN)).foldlM (bucketStepBy parts price xbigint req) none

/-- The search of `selectScheduleBy` is the scored best without its score. -/
theorem selectScheduleBy_eq_map (parts : PlannerParts)
    (price : Bool → ScheduleRequest → ℕ → List ℕ → Option K) (xbigint : Bool)
    (req : ScheduleRequest) :
    selectScheduleBy parts price xbigint req =
      (selectBestBy parts price xbigint req).map fun best => best.map (·.2) :=
  rfl

/-- **What the search knows of a kept candidate.** Its score is the price of its chain at its
row cap, its prime is the prime choice of that cap, and its chain is in the cap's bucket. -/
structure ScheduleChoice.Priced (parts : PlannerParts)
    (price : Bool → ScheduleRequest → ℕ → List ℕ → Option K) (xbigint : Bool)
    (req : ScheduleRequest) (score : K) (choice : ScheduleChoice) : Prop where
  /-- The score is the price of the chain at the row cap. -/
  priced : price xbigint req choice.rMax choice.rows = some score
  /-- The prime is the prime choice of the row cap. -/
  chosen : parts.prime xbigint req choice.rMax = some (some choice.prime)
  /-- The chain is in the bucket of the row cap. -/
  inBucket : choice.rows ∈ parts.bucket xbigint req.logN choice.rMax

private def BestPriced (parts : PlannerParts)
    (price : Bool → ScheduleRequest → ℕ → List ℕ → Option K) (xbigint : Bool)
    (req : ScheduleRequest) (best : Option (K × ScheduleChoice)) : Prop :=
  ∀ score choice, best = some (score, choice) → choice.Priced parts price xbigint req score

private theorem foldlM_mem_invariant {α β : Type} (P : β → Prop)
    (f : β → α → Option β) :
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
      exact foldlM_mem_invariant P f l
        (fun c a c' hc ha hf => step c a c' hc (List.mem_cons_of_mem _ ha) hf) b' r
        (step b x b' hb (by simp) hfx) h

omit [LinearOrder K] in
private theorem candidateScoreBy_price {parts : PlannerParts}
    {price : Bool → ScheduleRequest → ℕ → List ℕ → Option K} {xbigint : Bool}
    {req : ScheduleRequest} {rMax : ℕ} {rows : List ℕ} {score : K}
    (h : candidateScoreBy parts price xbigint req rMax rows = some (some score)) :
    price xbigint req rMax rows = some score := by
  unfold candidateScoreBy at h
  split at h
  · cases h
  · split at h
    · exact Option.some.inj h
    · cases h

private theorem scheduleStepBy_priced {parts : PlannerParts}
    {price : Bool → ScheduleRequest → ℕ → List ℕ → Option K} {xbigint : Bool}
    {req : ScheduleRequest} {rMax : ℕ} {prime : _root_.BinaryJoltQed.Full.PrimeSource}
    {best best' : Option (K × ScheduleChoice)} {rows : List ℕ}
    (hp : parts.prime xbigint req rMax = some (some prime))
    (hrow : rows ∈ parts.bucket xbigint req.logN rMax)
    (hb : BestPriced parts price xbigint req best)
    (h : scheduleStepBy parts price xbigint req rMax prime best rows = some best') :
    BestPriced parts price xbigint req best' := by
  unfold scheduleStepBy at h
  rcases hs : candidateScoreBy parts price xbigint req rMax rows with _ | _ | score
  · simp [hs] at h
  · simp only [hs, Option.some.injEq] at h
    subst h
    exact hb
  · simp only [hs, Option.some.injEq] at h
    subst h
    have hPrice := candidateScoreBy_price hs
    intro s c hc
    rcases best with _ | ⟨least, kept⟩
    · simp only [keepBetterBy, Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      exact ⟨hPrice, hp, hrow⟩
    · by_cases lt : score < least
      · simp only [keepBetterBy, lt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
        obtain ⟨rfl, rfl⟩ := hc
        exact ⟨hPrice, hp, hrow⟩
      · simp only [keepBetterBy, lt, ↓reduceIte] at hc
        exact hb s c hc

private theorem bucketStepBy_priced {parts : PlannerParts}
    {price : Bool → ScheduleRequest → ℕ → List ℕ → Option K} {xbigint : Bool}
    {req : ScheduleRequest} {best best' : Option (K × ScheduleChoice)} {rMax : ℕ}
    (hb : BestPriced parts price xbigint req best)
    (h : bucketStepBy parts price xbigint req best rMax = some best') :
    BestPriced parts price xbigint req best' := by
  unfold bucketStepBy at h
  rcases hp : parts.prime xbigint req rMax with _ | _ | prime
  · simp [hp] at h
  · simp only [hp, Option.some.injEq] at h
    subst h
    exact hb
  · simp only [hp] at h
    exact foldlM_mem_invariant (BestPriced parts price xbigint req) _ _
      (fun c rows c' hc hrow hs => scheduleStepBy_priced hp hrow hc hs) best best' hb h

/-- **A kept candidate has its score as price and its prime as choice.** -/
theorem selectBestBy_priced {parts : PlannerParts}
    {price : Bool → ScheduleRequest → ℕ → List ℕ → Option K} {xbigint : Bool}
    {req : ScheduleRequest} {score : K} {choice : ScheduleChoice}
    (h : selectBestBy parts price xbigint req = some (some (score, choice))) :
    choice.Priced parts price xbigint req score :=
  foldlM_mem_invariant (BestPriced parts price xbigint req) _ _
    (fun _ _ _ hb _ hs => bucketStepBy_priced hb hs) none _ (fun _ _ hn => by cases hn) h
    score choice rfl

/-- **A selected schedule is the choice of the scored best.** -/
theorem selectScheduleBy_some {parts : PlannerParts}
    {price : Bool → ScheduleRequest → ℕ → List ℕ → Option K} {xbigint : Bool}
    {req : ScheduleRequest} {choice : ScheduleChoice}
    (h : selectScheduleBy parts price xbigint req = some (some choice)) :
    ∃ score, selectBestBy parts price xbigint req = some (some (score, choice)) := by
  rw [selectScheduleBy_eq_map] at h
  rcases hb : selectBestBy parts price xbigint req with _ | _ | ⟨score, kept⟩
  · simp [hb] at h
  · simp [hb] at h
  · simp only [hb, Option.map_some, Option.some.injEq] at h
    subst h
    exact ⟨score, rfl⟩

end Scored

/-! ### The figures of the selected schedule -/

/-- **The planner parts of the frontend planner before pricing**: Rust's prime choice, and no
price. `FrontendFacts.tabledParts` prices them with Rust's score. -/
def requestParts
    (extras : Configuration → ℕ → Full.Epoch1.RecordEntries → Option ℕ → PlanExtras) :
    TabledParts :=
  { prime := fun _ req rMax => requestPrime req rMax
    price := fun _ _ _ _ => none
    extras := extras }

/-- **The work figures that Rust records with the selected schedule**: the best score's `work`
and the sampler charge that the search priced for the best choice's row cap. `none` when the
search aborts or selects nothing.
`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::ScheduleRequest::select`, `:530`
(`sampler`),
`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::finish_schedule` (`sampler_work`, `work`) -/
def FrontendFacts.selectedFigures (facts : FrontendFacts)
    (extras : Configuration → ℕ → Full.Epoch1.RecordEntries → Option ℕ → PlanExtras)
    (xbigint : Bool) (req : ScheduleRequest) : Option PlanWork :=
  match selectBestBy (requestParts extras).toParts facts.priceInputs.price xbigint req with
  | some (some (score, choice)) => some ⟨score.work, requestSampler req choice.rMax⟩
  | _ => none

/-- **The schedule request of a plan**: the per-class request without a shared width, and the
shared request with one.
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_present_with`,
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_shared` -/
def _root_.BinaryJoltQed.Full.JointPlan.plannedRequest (plan : JointPlan)
    (entries : Full.Epoch1.RecordEntries) : ScheduleRequest :=
  match plan.sharedWidth with
  | none => perClassRequest entries
  | some _ => sharedRequest entries

/-- **The search choice of a plan**: its prime's row cap, its chain of row exponents and its
prime source. -/
def _root_.BinaryJoltQed.Full.JointPlan.selectedChoice (plan : JointPlan) : ScheduleChoice :=
  ⟨plan.prime.rMax, plan.levels.map (·.r), plan.prime⟩

/-- A prime choice that succeeds is the source of `PrimeSource::choose`. -/
theorem requestPrime_source {req : ScheduleRequest} {rMax : ℕ}
    {source : _root_.BinaryJoltQed.Full.PrimeSource}
    (h : requestPrime req rMax = some (some source)) :
    ∃ work, requestSource req rMax = some (source, work) := by
  unfold requestPrime primeChoice at h
  unfold requestSource
  rcases hc : chooseSource (requestDefectBits req.entries) rMax
      (req.logRecords + if requestGuards req.entries then 1 else 0) req.logRecords req.logN with
    _ | ⟨chosen, work⟩
  · simp [hc] at h
  · simp only [hc, Option.map_some, Option.some.injEq] at h
    split at h
    · cases h
      exact ⟨work, rfl⟩
    · cases h

private theorem finishPlan_prime {parts : PlannerParts} {cfg : Configuration} {logT : ℕ}
    {entries : Full.Epoch1.RecordEntries} {logN logRecords : ℕ} {sharedWidth : Option ℕ}
    {choice : ScheduleChoice} {plan : JointPlan}
    (h : finishPlan parts cfg logT entries logN logRecords sharedWidth choice = some plan) :
    plan.prime = choice.prime := by
  unfold finishPlan at h
  cases hc : checkedLevels logN choice.rows with
  | none => simp [hc] at h
  | some levels =>
    rw [hc] at h
    cases h
    rfl

private theorem selectBest_of_finish {facts : FrontendFacts}
    {extras : Configuration → ℕ → Full.Epoch1.RecordEntries → Option ℕ → PlanExtras}
    {cfg : Configuration} {logT : ℕ} {entries : Full.Epoch1.RecordEntries} {xbigint : Bool}
    {req : ScheduleRequest} {logRecords : ℕ} {sharedWidth : Option ℕ} {choice : ScheduleChoice}
    {plan : JointPlan}
    (hs : selectSchedule (facts.tabledParts extras).toParts xbigint req = some (some choice))
    (hf : finishPlan (facts.tabledParts extras).toParts cfg logT entries req.logN logRecords
      sharedWidth choice = some plan) :
    ∃ score, selectBestBy (requestParts extras).toParts facts.priceInputs.price xbigint req =
      some (some (score, plan.selectedChoice)) := by
  have hs' : selectScheduleBy (requestParts extras).toParts facts.priceInputs.price xbigint req =
      some (some choice) := (selectSchedule_frontendParts facts extras xbigint req).symm.trans hs
  obtain ⟨score, hb⟩ := selectScheduleBy_some hs'
  have hChosen : requestPrime req choice.rMax = some (some choice.prime) :=
    (selectBestBy_priced hb).chosen
  obtain ⟨work, hSource⟩ := requestPrime_source hChosen
  have hR : choice.prime.rMax = choice.rMax := chooseSource_rMax hSource
  obtain ⟨-, -, -, hLevels, -⟩ := finishPlan_fields hf
  have hRows : plan.levels.map (·.r) = choice.rows := by
    rw [(checkedLevels_spec hLevels).1, chainOf_map_r]
  have hChoice : plan.selectedChoice = choice := by
    rw [JointPlan.selectedChoice, hRows, finishPlan_prime hf, hR]
  exact ⟨score, by rw [hb, hChoice]⟩

/-- **Every plan of the planner is the search's best for its request.** The plan's chain, prime
and prime's row cap form the best choice of the scored search at the plan's request and the
configuration's version.
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_selected`,
`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::finish_schedule` -/
theorem plannerPlan_selected {facts : FrontendFacts}
    {extras : Configuration → ℕ → Full.Epoch1.RecordEntries → Option ℕ → PlanExtras}
    {cfg : Configuration} {logT : ℕ} {entries : Full.Epoch1.RecordEntries} {plan : JointPlan}
    (h : plannerPlan (facts.tabledParts extras).toParts cfg logT entries = some (some plan)) :
    ∃ score, selectBestBy (requestParts extras).toParts facts.priceInputs.price cfg.xbigint
      (plan.plannedRequest entries) = some (some (score, plan.selectedChoice)) := by
  rcases plannerPlan_source h with ⟨choice, hs, hf⟩ | ⟨hx, choice, hs, hf⟩
  · have hReq : plan.plannedRequest entries = perClassRequest entries := by
      unfold JointPlan.plannedRequest
      rw [(finishPlan_fields hf).2.2.1]
    rw [hReq]
    exact selectBest_of_finish hs hf
  · have hReq : plan.plannedRequest entries = sharedRequest entries := by
      unfold JointPlan.plannedRequest
      rw [(finishPlan_fields hf).2.2.1]
    rw [hReq, hx]
    exact selectBest_of_finish hs hf

/-- **The selected schedule's work figures are the plan's.** For every plan of the planner, the
`work` and `sampler_work` that Rust records with the selected schedule are the plan's total
work `JointPlan.plannedWork` and its sampler charge `JointPlan.plannedSamplerWork`. So the
prime phase's meter reads `JointPlan.planWork` at the plan's total work.
`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::finish_schedule`,
`crates/binary-jolt-verifier/src/bitz/prime/meter.rs::Meter::new` -/
theorem plannerPlan_selectedFigures {facts : FrontendFacts}
    {extras : Configuration → ℕ → Full.Epoch1.RecordEntries → Option ℕ → PlanExtras}
    {cfg : Configuration} {logT : ℕ} {entries : Full.Epoch1.RecordEntries} {plan : JointPlan}
    (h : plannerPlan (facts.tabledParts extras).toParts cfg logT entries = some (some plan)) :
    facts.selectedFigures extras cfg.xbigint (plan.plannedRequest entries) =
      some (plan.planWork (plan.plannedWork facts cfg.xbigint (plan.plannedRequest entries))) := by
  obtain ⟨score, hb⟩ := plannerPlan_selected h
  have hPriced := selectBestBy_priced hb
  have hChosen : requestPrime (plan.plannedRequest entries) plan.prime.rMax =
      some (some plan.prime) := hPriced.chosen
  have hPrice : facts.priceInputs.price cfg.xbigint (plan.plannedRequest entries)
      plan.prime.rMax (plan.levels.map (·.r)) = some score := hPriced.priced
  unfold FrontendFacts.selectedFigures
  rw [hb]
  show some (PlanWork.mk score.work
    (requestSampler (plan.plannedRequest entries) plan.prime.rMax)) = _
  rw [price_work_eq_plannedWork hChosen hPrice, requestSampler_eq_plannedSamplerWork hChosen]
  rfl

/-! ### The recorded projection grind -/

/-- **The plan's source is the one the defect bound gives.** For every plan of the planner, the
prime source passes admission's shape check at the header's defect bound and its own row cap,
and a sampled source records the projection grind of its row and column at that bound. The
verifier recomputes the plan from the header, so the replay reads this grind.
`crates/binary-jolt-verifier/src/bitz/plan/prime.rs::PrimeSource::choose` (`projection_grind`),
`crates/binary-jolt-verifier/src/bitz/prime/mod.rs::replay` -/
theorem plannerPlan_grind {facts : FrontendFacts}
    {extras : Configuration → ℕ → Full.Epoch1.RecordEntries → Option ℕ → PlanExtras}
    {cfg : Configuration} {logT : ℕ} {entries : Full.Epoch1.RecordEntries} {plan : JointPlan}
    (h : plannerPlan (facts.tabledParts extras).toParts cfg logT entries = some (some plan)) :
    plan.prime.admitted (requestDefectBits entries) plan.prime.rMax = true ∧
      ∀ r eighths low high grind, plan.prime = .sampled r eighths low high grind →
        grind = projectionGrindBitsAt (requestDefectBits entries) plan.prime.row
          plan.prime.column := by
  obtain ⟨score, hb⟩ := plannerPlan_selected h
  have hChosen : requestPrime (plan.plannedRequest entries) plan.prime.rMax =
      some (some plan.prime) := (selectBestBy_priced hb).chosen
  obtain ⟨work, hSource⟩ := requestPrime_source hChosen
  have hEntries : (plan.plannedRequest entries).entries = entries := by
    unfold JointPlan.plannedRequest
    split <;> rfl
  have hShape := chooseSource_admitted hSource
  rw [hEntries] at hShape
  exact hShape

/-- **The plan's prime source at its figures is the integer argument's source**, with no
premise on the projection grind. Take a plan of the planner and a candidate schedule of the
integer argument whose defect bound is the header's, whose row and interval are the plan
source's, whose reservation is that of the plan's figures and whose entry cursor is `cursor`.
Then the source of `JointPlan.primeSourceWith` at the figures `JointPlan.planWork` of the
selected schedule is `PrimeSchedule.source`.
`crates/binary-jolt-verifier/src/bitz/prime/mod.rs::verify_branch` -/
theorem plannerPlan_primeSourceWith {facts : FrontendFacts}
    {extras : Configuration → ℕ → Full.Epoch1.RecordEntries → Option ℕ → PlanExtras}
    {cfg : Configuration} {logT : ℕ} {entries : Full.Epoch1.RecordEntries} {plan : JointPlan}
    {version : BitzVersion} (schedule : PrimeSchedule version) (hProth : ProthPrimesPrime)
    (hCount : PublishedPrimeCountBound) (cursor : LaneCursor)
    (h : plannerPlan (facts.tabledParts extras).toParts cfg logT entries = some (some plan))
    (hBound : schedule.system.logBound = requestDefectBits entries)
    (hRow : schedule.rank = plan.prime.row) (hColumn : schedule.choice = plan.prime.column)
    (hReservation : schedule.reservation = (plan.planWork
      (plan.plannedWork facts cfg.xbigint (plan.plannedRequest entries))).reservation)
    (hCursor : schedule.entryCursor = cursor) :
    plan.primeSourceWith version hProth hCount
        (plan.planWork (plan.plannedWork facts cfg.xbigint (plan.plannedRequest entries))) cursor =
      schedule.source hProth hCount := by
  obtain ⟨hAdmitted, hGrind⟩ := plannerPlan_grind h
  refine primeSourceWith_eq_source schedule plan hProth hCount _ cursor
    (by rw [hBound]; exact hAdmitted) hRow hColumn ?_ hReservation hCursor
  intro r eighths low high grind hs
  rw [hGrind r eighths low high grind hs]
  unfold PrimeSchedule.projectionGrindBits PrimeSchedule.badPrimeCount
  rw [hBound, hRow, hColumn]
  rfl

end BinaryJoltQed.Spec.Full.Epoch1
