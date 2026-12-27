import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Inputs.OpeningDraws

/-!
# The ledger charges the grind bits the WHIR verifier checks

The ledger lists an opening's draws as `Schedule.ledgerDraws`, and the verifier lists its nonce
checks as `Schedule.grindSites`. This file proves that their positive grind bits agree, in
order, for every valid schedule.

## How the two lists line up

Write `G` for a level's fold bits followed by its position bits.

* `grindSites` starts each level with its batching bits, read from the level before.
  So its levels give `0, G₀, b₀, G₁, b₁, …, G_last`, where `bᵢ` is level `i`'s next batching bits.
* `ledgerDraws` ends each level but the last with the next level's batching draw.
  So its levels give `G₀, b₀, G₁, b₁, …, G_last`, with zero-bit samples between.

The leading 0 and the samples carry no grind bits. The ledger lists a level's position bits only
when the level draws positions. A valid Johnson level draws at least one query, so it does.

## Main results

* `Verifier.Whir.Schedule.grindBitsAgree_of_positionsDrawn`: the agreement, when every level
  with position bits draws positions.
* `Verifier.Whir.Schedule.grindBitsAgree_of_valid`: the agreement for every valid schedule.
-/

namespace BinaryJoltQed.Verifier.Whir

open Piop.Ledger.Epoch1 (WhirDraw)

/-- **A level's fold bits, then its position bits.** Both lists show these bits for each level,
between the batching bits around it. -/
def Level.roundBits (level : Level) : List ℕ := level.foldBits.toList ++ [level.positionBits]

/-- **The verifier's bits of a run of levels**, after the batching bits `b` of the first. Each
level gives its batching bits, then `Level.roundBits`. The next level's batching bits are this
level's `nextBatchBits`. -/
def verifierLevelBits (b : ℕ) : List Level → List ℕ
  | [] => []
  | level :: rest => b :: (level.roundBits ++ verifierLevelBits level.nextBatchBits rest)

/-- **The ledger's bits of a run of levels.** Each level gives `Level.roundBits`, then, except
for the last, its `nextBatchBits`. -/
def ledgerLevelBits : List Level → List ℕ
  | [] => []
  | [level] => level.roundBits
  | level :: next :: rest => level.roundBits ++ level.nextBatchBits :: ledgerLevelBits (next :: rest)

/-- **A level draws positions whenever it has position bits.** Then the ledger charges the
position bits at the level's queries draw. -/
def Level.PositionsDrawn (level : Level) : Prop := 0 < level.wordDraws ∨ level.positionBits = 0

/-- The verifier's bits of a nonempty run start with the first batching bits, then follow the
ledger's bits. -/
theorem verifierLevelBits_eq_cons (b : ℕ) {levels : List Level} (h : levels ≠ []) :
    verifierLevelBits b levels = b :: ledgerLevelBits levels := by
  induction levels generalizing b with
  | nil => exact absurd rfl h
  | cons level rest ih =>
    cases rest with
    | nil => simp [verifierLevelBits, ledgerLevelBits]
    | cons next rest =>
      show b :: (level.roundBits ++ verifierLevelBits level.nextBatchBits (next :: rest)) = _
      rw [ih _ (List.cons_ne_nil _ _)]
      rfl

/-- Read without zeros, the verifier's bits after a zero batching bits are the ledger's bits. -/
theorem filter_verifierLevelBits_zero (levels : List Level) :
    (verifierLevelBits 0 levels).filter (· ≠ 0) = (ledgerLevelBits levels).filter (· ≠ 0) := by
  cases levels with
  | nil => rfl
  | cons level rest => simp [verifierLevelBits_eq_cons 0 (List.cons_ne_nil level rest)]

/-- The bits of a list of rounds, each paired with its index and mapped to an item that keeps
the bits, are the rounds' bits. -/
theorem map_zipIdx_eq_self {α : Type} (item : ℕ × ℕ → α) (bitsOf : α → ℕ)
    (h : ∀ b round, bitsOf (item (b, round)) = b) (bits : List ℕ) (k : ℕ) :
    ((bits.zipIdx k).map item).map bitsOf = bits := by
  rw [List.map_map]
  conv_rhs => rw [← List.zipIdx_map_fst k bits]
  exact List.map_congr_left fun ⟨b, round⟩ _ => h b round

/-- Keeping the sites of positive difficulty, then reading the difficulties, is reading the
difficulties, then keeping the positive ones. -/
theorem map_snd_filter_sites (sites : List (Site × ℕ)) :
    (sites.filter fun site => site.2 ≠ 0).map Prod.snd = (sites.map Prod.snd).filter (· ≠ 0) := by
  induction sites with
  | nil => rfl
  | cons site rest ih =>
    by_cases h : site.2 = 0 <;> simp_all

/-- The level at index `n` of a schedule is the head of its levels from `n` on. -/
theorem Schedule.levels_getElem?_of_drop {schedule : Schedule} {n : ℕ} {level : Level}
    {rest : List Level} (h : schedule.levels.toList.drop n = level :: rest) :
    schedule.levels[n]? = some level := by
  rw [← Array.getElem?_toList, ← Nat.add_zero n, ← List.getElem?_drop, h]
  rfl

/-- The levels of a schedule from `n + 1` on are the tail of its levels from `n` on. -/
theorem Schedule.levels_drop_succ {schedule : Schedule} {n : ℕ} {level : Level}
    {rest : List Level} (h : schedule.levels.toList.drop n = level :: rest) :
    schedule.levels.toList.drop (n + 1) = rest := by
  rw [← List.tail_drop, h]
  rfl

/-- **The index shift on the verifier's side.** From level `n` on, the verifier's level bits,
each level led by `Schedule.batchBits`, are `verifierLevelBits` after the batching bits of
level `n`. The batching bits of level `i + 1` are the `nextBatchBits` of level `i`.

Read `bitsAt (level, i)` as the bits of level `i`. -/
theorem Schedule.verifierLevels_from (schedule : Schedule) (bitsAt : Level × ℕ → List ℕ)
    (hBits : ∀ level i, bitsAt (level, i) = schedule.batchBits i :: level.roundBits) :
    ∀ (levels : List Level) (n : ℕ), schedule.levels.toList.drop n = levels →
      (levels.zipIdx n).flatMap bitsAt = verifierLevelBits (schedule.batchBits n) levels
  | [], _, _ => rfl
  | level :: rest, n, h => by
    have hb : schedule.batchBits (n + 1) = level.nextBatchBits := by
      simp [Schedule.batchBits, Schedule.levels_getElem?_of_drop h]
    rw [List.zipIdx_cons, List.flatMap_cons, hBits,
      schedule.verifierLevels_from bitsAt hBits rest (n + 1) (Schedule.levels_drop_succ h), hb]
    rfl

/-- **The verifier's grind bits, read as lists of numbers.** They are the bridge bits, the bits
of each level led by its batching bits, and the closing bits, with zeros left out. -/
theorem Schedule.grindSites_bits (schedule : Schedule) :
    schedule.grindSites.map Prod.snd =
      (schedule.bridgeBits :: verifierLevelBits 0 schedule.levels.toList ++
        schedule.closingBits.toList).filter (· ≠ 0) := by
  unfold Schedule.grindSites
  rw [map_snd_filter_sites]
  simp only [List.map_cons, List.map_append, List.map_flatMap]
  rw [schedule.verifierLevels_from _ ?levels _ 0 List.drop_zero,
    map_zipIdx_eq_self _ _ ?closing]
  case closing => intro _ _; rfl
  case levels =>
    intro level i
    simp only [Level.roundBits]
    rw [map_zipIdx_eq_self _ _ fun _ _ => rfl]
    simp
  rfl

/-- **The bits of the samples draw and the queries draw of a level** are, with zeros left out,
the level's position bits. The samples carry none. The queries draw is present when the level
draws positions, and otherwise its bits are zero. -/
theorem Schedule.filter_middleBits (schedule : Schedule) {level : Level} (i : ℕ)
    (hDrawn : level.PositionsDrawn) (rest : List ℕ) :
    ((whirDraw (.samples i) (schedule.samplesBefore (i + 1)) 0).map WhirDraw.bits).filter
        (· ≠ 0) ++
      (((whirDraw (.queries i) level.wordDraws level.positionBits).map WhirDraw.bits).filter
        (· ≠ 0) ++ rest) = [level.positionBits].filter (· ≠ 0) ++ rest := by
  unfold whirDraw
  rcases hDrawn with hDrawn | hDrawn <;> split_ifs <;> simp_all

/-- **The index shift on the ledger's side.** From level `n` on, the ledger's draws of each
level give, with zeros left out, `ledgerLevelBits`. The batching draw after level `i` exists
exactly when level `i + 1` does.

Read `drawsAt (level, i)` as the draws of level `i`. -/
theorem Schedule.ledgerLevels_from (schedule : Schedule) (drawsAt : Level × ℕ → List WhirDraw)
    (hDraws : ∀ level i, drawsAt (level, i) = schedule.levelDraws level i) :
    ∀ (levels : List Level) (n : ℕ), schedule.levels.toList.drop n = levels →
      (∀ level ∈ levels, level.PositionsDrawn) →
      (((levels.zipIdx n).flatMap drawsAt).map WhirDraw.bits).filter (· ≠ 0) =
        (ledgerLevelBits levels).filter (· ≠ 0)
  | [], _, _, _ => rfl
  | level :: rest, n, h, hDrawn => by
    have hRest := schedule.ledgerLevels_from drawsAt hDraws rest (n + 1)
      (Schedule.levels_drop_succ h) fun l hl => hDrawn l (List.mem_cons_of_mem _ hl)
    have hNext : schedule.levels[n + 1]? = rest.head? := by
      cases rest with
      | nil => rw [← Array.getElem?_toList, ← List.getElem?_drop, h]; rfl
      | cons next rest' => exact Schedule.levels_getElem?_of_drop (Schedule.levels_drop_succ h)
    rw [List.zipIdx_cons, List.flatMap_cons, List.map_append, List.filter_append, hRest,
      hDraws]
    unfold Schedule.levelDraws
    rw [hNext]
    simp only [List.map_append, List.filter_append, List.append_assoc,
      schedule.filter_middleBits n (hDrawn level List.mem_cons_self)]
    rw [map_zipIdx_eq_self _ _ fun _ _ => rfl]
    cases rest with
    | nil => simp [ledgerLevelBits, Level.roundBits]
    | cons next rest' =>
      simp only [ledgerLevelBits, Level.roundBits, List.filter_append, List.head?_cons,
        List.map_cons, List.map_nil, List.append_assoc, List.singleton_append]
      rw [show level.positionBits :: level.nextBatchBits :: ledgerLevelBits (next :: rest') =
          [level.positionBits] ++ ([level.nextBatchBits] ++ ledgerLevelBits (next :: rest')) from
          rfl, List.filter_append, List.filter_append]

/-- **The ledger's positive grind bits, read level by level.** They are the bridge bits, the
ledger's level bits and the closing bits, with zeros left out. -/
theorem Schedule.ledgerGrindBits_eq (schedule : Schedule)
    (hDrawn : ∀ level ∈ schedule.levels.toList, level.PositionsDrawn) :
    schedule.ledgerGrindBits =
      (schedule.bridgeBits :: ledgerLevelBits schedule.levels.toList ++
        schedule.closingBits.toList).filter (· ≠ 0) := by
  unfold Schedule.ledgerGrindBits Schedule.ledgerDraws
  simp only [List.map_cons, List.map_append, List.filter_cons, List.filter_append]
  rw [schedule.ledgerLevels_from _ ?levels _ 0 List.drop_zero hDrawn,
    map_zipIdx_eq_self _ _ ?closing]
  case levels => intro _ _; rfl
  case closing => intro _ _; rfl

/-- **The ledger charges the nonces that the verifier checks, when each level with position bits
draws positions.** The positive grind bits of `Schedule.ledgerDraws` are, in order, the
difficulties of `Schedule.grindSites`.

The premise is there because the ledger adds a queries draw only when the level draws positions.

`crates/binary-jolt-verifier/src/whir/params.rs::Schedule::grind_sites` -/
theorem Schedule.grindBitsAgree_of_positionsDrawn (schedule : Schedule)
    (hDrawn : ∀ level ∈ schedule.levels.toList, level.PositionsDrawn) :
    schedule.GrindBitsAgree := by
  rw [Schedule.GrindBitsAgree, schedule.grindSites_bits, schedule.ledgerGrindBits_eq hDrawn]
  simp only [List.filter_cons, List.filter_append, filter_verifierLevelBits_zero]

/-- A level that passes its checks draws positions: a Johnson level has at least one query. -/
theorem Level.positionsDrawn_of_validAt {level : Level} {remaining : ℕ} {previous : Option Level}
    {isLast : Bool} (h : level.validAt remaining previous isLast = true) : level.PositionsDrawn := by
  unfold Level.PositionsDrawn Level.wordDraws Level.positionBits
  unfold Level.validAt at h
  cases hKind : level.kind with
  | exact => exact Or.inr rfl
  | johnson queries positionBits =>
    rw [hKind] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    left
    show 0 < (queries + 3) / 4
    omega

/-- Every level of a list that passes `validLevels` draws positions. -/
theorem positionsDrawn_of_validLevels :
    ∀ {levels : List Level} {remaining : ℕ} {previous : Option Level} {closingRounds : ℕ},
      validLevels levels remaining previous closingRounds = true →
        ∀ level ∈ levels, level.PositionsDrawn
  | [], _, _, _, _ => by simp
  | _ :: _, _, _, _, h => by
    simp only [validLevels, Bool.and_eq_true] at h
    intro level hMem
    rcases List.mem_cons.1 hMem with rfl | hMem
    · exact Level.positionsDrawn_of_validAt h.1
    · exact positionsDrawn_of_validLevels h.2 level hMem

/-- **The ledger charges the nonces that the verifier checks, for every valid schedule.** The
positive grind bits of `Schedule.ledgerDraws` are, in order, the difficulties of
`Schedule.grindSites`.

The premise gives at least one query at every Johnson level. So every level with position bits
draws positions.

`crates/binary-jolt-verifier/src/whir/params.rs::Schedule::grind_sites`,
`crates/binary-jolt-verifier/src/whir/verify.rs::check_site` -/
theorem Schedule.grindBitsAgree_of_valid (schedule : Schedule) (h : schedule.valid = true) :
    schedule.GrindBitsAgree := by
  simp only [Schedule.valid, Bool.and_eq_true] at h
  exact schedule.grindBitsAgree_of_positionsDrawn (positionsDrawn_of_validLevels h.2)

end BinaryJoltQed.Verifier.Whir
