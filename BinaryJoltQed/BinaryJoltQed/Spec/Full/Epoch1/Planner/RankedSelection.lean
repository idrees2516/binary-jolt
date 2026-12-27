import BinaryJoltQed.Spec.Full.Epoch1.PlannerModel
import Mathlib.Data.Finset.Card

/-!
# The schedule search over any ordered score

`selectSchedule` in `PlannerModel.lean` compares scores that are natural numbers. Rust's score is
a tuple compared lexicographically (`Score.lean`). This module runs the same search over a score
of any linearly ordered type, and proves that it picks what `selectSchedule` picks.

The search reads scores only through the strict comparison `score < least`. So the score can be
replaced by its rank among all scores the request can produce: the number of distinct candidate
scores below it. The rank is a natural number, and it orders the candidates as the scores do.
`rankedParts` replaces the price by that rank. `selectSchedule_rankedParts` proves that
`selectSchedule` then picks what the search over the scores picks. So every law proved for
`selectSchedule` holds for the search over Rust's score.

## Main definitions

* `selectScheduleBy`: Rust's schedule search, with a score of any linearly ordered type.
* `scoreRank`: the number of distinct scores of a list below a score.
* `rankedParts`: the planner parts whose price is the rank of the score.

## Main results

* `selectScheduleBy_price`: with natural-number scores, the search is `selectSchedule`.
* `scoreRank_lt_iff`: the rank orders the scores of the list as the scores do.
* `selectSchedule_rankedParts`: `selectSchedule` with the ranks picks what the search picks.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

variable {K : Type} [LinearOrder K]

/-- **One candidate of the select loop, with a score of any ordered type.** This is
`candidateScore`, with the price given apart from the parts.

`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::ScheduleRequest::select` -/
def candidateScoreBy (parts : PlannerParts) (price : Bool → ScheduleRequest → ℕ → List ℕ → Option K)
    (xbigint : Bool) (req : ScheduleRequest) (rMax : ℕ) (rows : List ℕ) : Option (Option K) :=
  if (terminalColumnLog req.logN rows).isNone || auxAborts req.logN rows then none
  else if rateAvailable parts.closing req.logN rows then some (price xbigint req rMax rows)
  else some none

/-- **Keep the better of the current best and a candidate.** A candidate replaces the best only
with a strictly smaller score.

`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::ScheduleRequest::select` -/
def keepBetterBy (rMax : ℕ) (prime : _root_.BinaryJoltQed.Full.PrimeSource) (rows : List ℕ)
    (score : K) : Option (K × ScheduleChoice) → Option (K × ScheduleChoice)
  | some (least, choice) =>
    if score < least then some (score, ⟨rMax, rows, prime⟩) else some (least, choice)
  | none => some (score, ⟨rMax, rows, prime⟩)

/-- **One step over the chains of a bucket, with a score of any ordered type.** -/
def scheduleStepBy (parts : PlannerParts) (price : Bool → ScheduleRequest → ℕ → List ℕ → Option K)
    (xbigint : Bool) (req : ScheduleRequest) (rMax : ℕ)
    (prime : _root_.BinaryJoltQed.Full.PrimeSource) (best : Option (K × ScheduleChoice))
    (rows : List ℕ) : Option (Option (K × ScheduleChoice)) :=
  match candidateScoreBy parts price xbigint req rMax rows with
  | none => none
  | some none => some best
  | some (some score) => some (keepBetterBy rMax prime rows score best)

/-- **One step over the row caps, with a score of any ordered type.** -/
def bucketStepBy (parts : PlannerParts) (price : Bool → ScheduleRequest → ℕ → List ℕ → Option K)
    (xbigint : Bool) (req : ScheduleRequest) (best : Option (K × ScheduleChoice)) (rMax : ℕ) :
    Option (Option (K × ScheduleChoice)) :=
  match parts.prime xbigint req rMax with
  | none => none
  | some none => some best
  | some (some prime) =>
    (parts.bucket xbigint req.logN rMax).foldlM
      (scheduleStepBy parts price xbigint req rMax prime) best

/-- **Rust's schedule search, with a score of any linearly ordered type.** It reads the parts
except their price, and scores each candidate by `price`. It keeps the first candidate of least
score.

Read `selectScheduleBy parts price xbigint req`. The outer `none` aborts the plan. `some none`
means that no schedule meets the caps.

`crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::ScheduleRequest::select` -/
def selectScheduleBy (parts : PlannerParts)
    (price : Bool → ScheduleRequest → ℕ → List ℕ → Option K) (xbigint : Bool)
    (req : ScheduleRequest) : Option (Option ScheduleChoice) :=
  ((rowExponents (rowCap xbigint req.logN)).foldlM (bucketStepBy parts price xbigint req)
    none).map fun best => best.map (·.2)

/-- **With natural-number scores, the search is `selectSchedule`.** -/
theorem selectScheduleBy_price (parts : PlannerParts) (xbigint : Bool) (req : ScheduleRequest) :
    selectScheduleBy parts parts.price xbigint req = selectSchedule parts xbigint req := by
  have hk : ∀ rMax prime rows (score : ℕ) best,
      keepBetterBy rMax prime rows score best = keepBetter rMax prime rows score best := by
    intro rMax prime rows score best
    rcases best with _ | ⟨least, choice⟩
    · rfl
    · by_cases h : score < least <;> simp [keepBetterBy, keepBetter, h]
  have hc : candidateScoreBy parts parts.price = candidateScore parts := rfl
  have hs : ∀ rMax prime, scheduleStepBy parts parts.price xbigint req rMax prime =
      scheduleStep parts xbigint req rMax prime := by
    intro rMax prime
    funext best rows
    unfold scheduleStepBy scheduleStep
    rw [hc]
    rcases candidateScore parts xbigint req rMax rows with _ | _ | score
    · rfl
    · rfl
    · exact congrArg some (hk rMax prime rows score best)
  have hb : bucketStepBy parts parts.price xbigint req = bucketStep parts xbigint req := by
    funext best rMax
    unfold bucketStepBy bucketStep
    rcases parts.prime xbigint req rMax with _ | _ | prime
    · rfl
    · rfl
    · exact congrArg (fun f => (parts.bucket xbigint req.logN rMax).foldlM f best) (hs rMax prime)
  unfold selectScheduleBy selectSchedule
  rw [hb]

/-! ### Ranks -/

/-- **The rank of a score in a list.** It counts the distinct scores of the list strictly below
it.

Read `scoreRank scores s`. Only the order of `s` against the list matters. -/
def scoreRank (scores : List K) (s : K) : ℕ :=
  (scores.toFinset.filter (· < s)).card

/-- **The rank orders the scores as the scores do.** The premise asks that the smaller score be
in the list. Then it counts strictly fewer scores below it. -/
theorem scoreRank_lt_iff {scores : List K} {s t : K} (hs : s ∈ scores) :
    scoreRank scores s < scoreRank scores t ↔ s < t := by
  unfold scoreRank
  constructor
  · intro h
    by_contra hst
    have hsub : scores.toFinset.filter (· < t) ⊆ scores.toFinset.filter (· < s) := by
      intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, lt_of_lt_of_le hx.2 (not_lt.1 hst)⟩
    exact absurd (Finset.card_le_card hsub) (not_le.2 h)
  · intro hst
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨s, ?_, ?_⟩
      · simp only [Finset.mem_filter, List.mem_toFinset]
        exact ⟨hs, hst⟩
      · simp
    · intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, lt_trans hx.2 hst⟩

/-- **Every score the search can meet for a request.** It lists the defined scores of every chain
of every bucket the search reads. -/
def candidateScores (parts : PlannerParts)
    (price : Bool → ScheduleRequest → ℕ → List ℕ → Option K) (xbigint : Bool)
    (req : ScheduleRequest) : List K :=
  (rowExponents (rowCap xbigint req.logN)).flatMap fun rMax =>
    (parts.bucket xbigint req.logN rMax).filterMap (price xbigint req rMax)

/-- **The price as a rank.** It is the rank of the score among the request's candidate scores. -/
def rankedPrice (parts : PlannerParts)
    (price : Bool → ScheduleRequest → ℕ → List ℕ → Option K) :
    Bool → ScheduleRequest → ℕ → List ℕ → Option ℕ :=
  fun xbigint req rMax rows =>
    (price xbigint req rMax rows).map (scoreRank (candidateScores parts price xbigint req))

/-- **The planner parts whose price is the rank of a score.** Every other part is unchanged. -/
def rankedParts (parts : PlannerParts)
    (price : Bool → ScheduleRequest → ℕ → List ℕ → Option K) : PlannerParts :=
  { parts with price := rankedPrice parts price }

/-! ### The ranked search picks what the scored search picks -/

/-- **A fold in `Option` commutes with a map of its state.** The step functions must agree after
the map at every element of the list. -/
theorem foldlM_option_map {α β γ : Type} (f : β → α → Option β) (g : γ → α → Option γ)
    (φ : β → γ) (l : List α) (h : ∀ s, ∀ x ∈ l, g (φ s) x = (f s x).map φ) :
    ∀ s, l.foldlM g (φ s) = (l.foldlM f s).map φ := by
  induction l with
  | nil => intro s; rfl
  | cons x l ih =>
    intro s
    rw [List.foldlM_cons, List.foldlM_cons, h s x List.mem_cons_self]
    cases f s x with
    | none => rfl
    | some s' => exact ih (fun t y hy => h t y (List.mem_cons_of_mem _ hy)) s'

/-- The map of a search state to its ranked state. -/
private def rankState (scores : List K) :
    Option (K × ScheduleChoice) → Option (ℕ × ScheduleChoice) :=
  Option.map fun p => (scoreRank scores p.1, p.2)

private theorem keepBetter_rank {scores : List K} {score : K} (hs : score ∈ scores) (rMax : ℕ)
    (prime : _root_.BinaryJoltQed.Full.PrimeSource) (rows : List ℕ)
    (best : Option (K × ScheduleChoice)) :
    keepBetter rMax prime rows (scoreRank scores score) (rankState scores best) =
      rankState scores (keepBetterBy rMax prime rows score best) := by
  rcases best with _ | ⟨least, choice⟩
  · rfl
  · simp only [rankState, Option.map_some, keepBetter, keepBetterBy, scoreRank_lt_iff hs]
    split_ifs <;> rfl

private theorem scheduleStep_rank (parts : PlannerParts)
    (price : Bool → ScheduleRequest → ℕ → List ℕ → Option K) (xbigint : Bool)
    (req : ScheduleRequest) {rMax : ℕ} (hr : rMax ∈ rowExponents (rowCap xbigint req.logN))
    (prime : _root_.BinaryJoltQed.Full.PrimeSource) (best : Option (K × ScheduleChoice))
    {rows : List ℕ} (hrows : rows ∈ parts.bucket xbigint req.logN rMax) :
    scheduleStep (rankedParts parts price) xbigint req rMax prime
        (rankState (candidateScores parts price xbigint req) best) rows =
      (scheduleStepBy parts price xbigint req rMax prime best rows).map
        (rankState (candidateScores parts price xbigint req)) := by
  have hcand : candidateScore (rankedParts parts price) xbigint req rMax rows =
      (candidateScoreBy parts price xbigint req rMax rows).map
        (Option.map (scoreRank (candidateScores parts price xbigint req))) := by
    unfold candidateScore candidateScoreBy
    have hclosing : (rankedParts parts price).closing = parts.closing := rfl
    rw [hclosing]
    split_ifs <;> rfl
  unfold scheduleStep scheduleStepBy
  rw [hcand]
  rcases hcs : candidateScoreBy parts price xbigint req rMax rows with _ | _ | score
  · rfl
  · rfl
  · have hp : price xbigint req rMax rows = some score := by
      unfold candidateScoreBy at hcs
      split_ifs at hcs <;> simp_all
    have hs : score ∈ candidateScores parts price xbigint req :=
      List.mem_flatMap.2 ⟨rMax, hr, List.mem_filterMap.2 ⟨rows, hrows, hp⟩⟩
    exact congrArg some (keepBetter_rank hs rMax prime rows best)

private theorem bucketStep_rank (parts : PlannerParts)
    (price : Bool → ScheduleRequest → ℕ → List ℕ → Option K) (xbigint : Bool)
    (req : ScheduleRequest) (best : Option (K × ScheduleChoice)) {rMax : ℕ}
    (hr : rMax ∈ rowExponents (rowCap xbigint req.logN)) :
    bucketStep (rankedParts parts price) xbigint req
        (rankState (candidateScores parts price xbigint req) best) rMax =
      (bucketStepBy parts price xbigint req best rMax).map
        (rankState (candidateScores parts price xbigint req)) := by
  unfold bucketStep bucketStepBy
  change (match parts.prime xbigint req rMax with
    | none => none
    | some none => some _
    | some (some prime) => (parts.bucket xbigint req.logN rMax).foldlM _ _) = _
  rcases parts.prime xbigint req rMax with _ | _ | prime
  · rfl
  · rfl
  · exact foldlM_option_map _ _ _ _
      (fun s _ hrows => scheduleStep_rank parts price xbigint req hr prime s hrows) best

/-- **The search with ranked prices picks what the search over the scores picks.** So the laws
proved for `selectSchedule` hold for Rust's search over its tuple score.

Read `selectSchedule_rankedParts parts price xbigint req`. The left side is the natural-number
search of `PlannerModel.lean`, with the price replaced by the rank of `price`. -/
theorem selectSchedule_rankedParts (parts : PlannerParts)
    (price : Bool → ScheduleRequest → ℕ → List ℕ → Option K) (xbigint : Bool)
    (req : ScheduleRequest) :
    selectSchedule (rankedParts parts price) xbigint req =
      selectScheduleBy parts price xbigint req := by
  have hfold := foldlM_option_map (bucketStepBy parts price xbigint req)
    (bucketStep (rankedParts parts price) xbigint req)
    (rankState (candidateScores parts price xbigint req)) _
    (fun s _ hr => bucketStep_rank parts price xbigint req s hr) none
  unfold selectSchedule selectScheduleBy
  rw [show (none : Option (ℕ × ScheduleChoice)) =
    rankState (candidateScores parts price xbigint req) none from rfl, hfold, Option.map_map]
  congr 1
  funext best
  rcases best with _ | ⟨_, _⟩ <;> rfl

end BinaryJoltQed.Spec.Full.Epoch1
