import BinaryJoltQed.Spec.Full.Defs.Placement
import BinaryJoltQed.Verifier.Admit

/-!
# The default native layout has the widths of `check_layout`

Rust selects one native layout in `Layout::new_with_configuration`: among the chunk counts whose
balanced digits are at most five bits wide and whose indicator columns fit one sheet beside the
fixed columns, it takes the least key `(d_b + d_r, max(d_b, d_r), columns, d_r)`. Lean states
this selection twice. `Verifier.layoutOf` gives the widths that admission checks
(`check_layout`), and `NativeLayout.default` gives the chunk counts that the placement starts
from (`Mirrors.placeEmpty`). This file proves that the two agree: whenever the placement's
default layout exists, `layoutOf` returns its widths.
`crates/binary-jolt-arith/src/layout.rs::chunk_count_candidates`,
`crates/binary-jolt-arith/src/layout.rs::chunk_counts`

## Main results

* `widthColumns_balancedWidths`: the indicator columns of balanced digits, in closed form.
* `NativeLayout.layoutOf_of_default`: the default native layout has the widths of `layoutOf`.
-/

namespace BinaryJoltQed.Full

open Protocol.Layout (balancedWidths indicators)

/-- The indicator columns of the first `n` digits of a balanced split with quotient `q` and
remainder `r`: `n` digits of `2^q - 1` columns, and one more column block of `2^q` for each of
the first `min r n` digits, which are one bit wider. -/
private theorem digitColumns (q r : ℕ) : ∀ n,
    (((List.range n).map fun c => q + if c < r then 1 else 0).map indicators).sum =
      n * (2 ^ q - 1) + min r n * 2 ^ q
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, digitColumns q r n]
    have pos : 0 < 2 ^ q := Nat.two_pow_pos q
    by_cases wide : n < r
    · have least : min r (n + 1) = min r n + 1 := by omega
      simp only [wide, ↓reduceIte, List.map_singleton, List.sum_singleton, indicators, least,
        Nat.pow_succ]
      rw [Nat.succ_mul, Nat.succ_mul]
      omega
    · have least : min r (n + 1) = min r n := by omega
      simp only [wide, ↓reduceIte, Nat.add_zero, List.map_singleton, List.sum_singleton,
        indicators, least]
      rw [Nat.succ_mul]
      omega

/-- **The indicator columns of balanced digits, in closed form.** Splitting `bits` bits into
`count` balanced digits gives `count` digits of `q = ⌊bits / count⌋` bits, `bits mod count` of
them one bit wider. Their stored indicators number `count (2^q - 1) + (bits mod count) 2^q`.
`crates/binary-jolt-arith/src/layout.rs::chunk_count_candidates` -/
theorem widthColumns_balancedWidths (bits count : ℕ) (pos : 0 < count) :
    Verifier.widthColumns (balancedWidths bits count) =
      count * (2 ^ (bits / count) - 1) + bits % count * 2 ^ (bits / count) := by
  have rem := Nat.mod_lt bits pos
  unfold Verifier.widthColumns balancedWidths
  rw [digitColumns, Nat.min_eq_left rem.le]

/-- The placement's column count of a digit split is the admission's: both are present exactly
when the digits are at most five bits wide, and then they count the same indicators. -/
private theorem defaultColumns_eq {bits count : ℕ} (pos : 0 < count) (le : count ≤ bits)
    (few : count ≤ maxChunks) :
    defaultColumns bits count = if Verifier.chunksFit bits count then
      some (Verifier.widthColumns (balancedWidths bits count)) else none := by
  have fit : Verifier.chunksFit bits count = !decide (count * maxChunkBits < bits) := by
    unfold Verifier.chunksFit maxChunkBits
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt,
      Nat.div_le_iff_le_mul_add_pred pos]
    omega
  unfold defaultColumns
  rw [fit, widthColumns_balancedWidths bits count pos]
  by_cases wide : count * maxChunkBits < bits
  · simp [wide]
  · have kept : ¬(count = 0 ∨ bits < count ∨ maxChunks < count) := by
      simp only [maxChunks] at few ⊢
      omega
    simp only [wide, decide_false, Bool.not_false, or_false, kept, ↓reduceIte]

/-- The placement's key order on four-entry keys is the admission's. -/
private theorem keyLess_four (a b c d a' b' c' d' : ℕ) :
    keyLess [a, b, c, d] [a', b', c', d'] = Verifier.keyLt (a, b, c, d) (a', b', c', d') := by
  simp only [keyLess, Verifier.keyLt, Bool.and_false, Bool.or_false]

/-- An admission candidate as a placement candidate: the key as a list and the chunk counts. -/
private def asNative (c : (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) : List ℕ × NativeLayout :=
  ([c.1.1, c.1.2.1, c.1.2.2.1, c.1.2.2.2], { bytecodeChunks := c.2.1, ramChunks := c.2.2 })

private theorem flatMap_congr_mem {α β : Type} {f g : α → List β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | x :: xs, same => by
    rw [List.flatMap_cons, List.flatMap_cons, same x List.mem_cons_self,
      flatMap_congr_mem fun y mem => same y (List.mem_cons_of_mem x mem)]

private theorem filterMap_congr_mem {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | x :: xs, same => by
    rw [List.filterMap_cons, List.filterMap_cons, same x List.mem_cons_self,
      filterMap_congr_mem fun y mem => same y (List.mem_cons_of_mem x mem)]

private theorem flatMap_filter {α β : Type} (p : α → Bool) (g : α → List β) :
    ∀ l : List α, (l.filter p).flatMap g = l.flatMap fun x => if p x then g x else []
  | [] => rfl
  | x :: xs => by
    rw [List.filter_cons, List.flatMap_cons, ← flatMap_filter p g xs]
    cases p x <;> simp

/-- The placement's default layout is the admission's choice read as a placement candidate,
once the exponents pass the domain checks. -/
private theorem default_eq {b a : ℕ} (admitted : layoutExponentsAdmitted b a = true) :
    NativeLayout.default b a =
      (leastBy Prod.fst ((Verifier.chunkCandidates b a).map asNative)).map Prod.snd := by
  unfold NativeLayout.default
  simp only [admitted, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  congr 2
  unfold Verifier.chunkCandidates
  rw [List.map_flatMap, flatMap_filter, List.range'_eq_map_range (n := min 12 b),
    List.flatMap_map]
  refine flatMap_congr_mem fun i mem_i => ?_
  have i_lt := List.mem_range.1 mem_i
  have columns_b := defaultColumns_eq (bits := b) (count := 1 + i) (by omega)
    (by simp only [maxChunks] at i_lt; omega) (by simp only [maxChunks] at i_lt ⊢; omega)
  rw [Nat.add_comm i 1, columns_b]
  by_cases fit_b : Verifier.chunksFit b (1 + i)
  · simp only [fit_b, ↓reduceIte]
    rw [List.map_filterMap, List.filterMap_filter, List.range'_eq_map_range (n := min 12 a),
      List.filterMap_map]
    refine filterMap_congr_mem fun j mem_j => ?_
    have j_lt := List.mem_range.1 mem_j
    have columns_a := defaultColumns_eq (bits := a) (count := 1 + j) (by omega)
      (by simp only [maxChunks] at j_lt; omega) (by simp only [maxChunks] at j_lt ⊢; omega)
    rw [Nat.add_comm j 1, columns_a]
    by_cases fit_a : Verifier.chunksFit a (1 + j)
    · simp only [fit_a, ↓reduceIte, Function.comp_apply, Protocol.Layout.fixedColumns,
        Protocol.Layout.width]
      generalize Verifier.widthColumns (balancedWidths b (1 + i)) = x
      generalize Verifier.widthColumns (balancedWidths a (1 + j)) = y
      by_cases fits : 81 + x + y ≤ 256
      · have under : ¬256 < 81 + (x + y) := by omega
        simp only [fits, under, ↓reduceIte, Option.map_some, asNative, Option.some.injEq,
          Prod.mk.injEq, List.cons.injEq, and_true]
        omega
      · have over : 256 < 81 + (x + y) := by omega
        simp only [fits, over, ↓reduceIte, Option.map_none]
    · simp [fit_a]
  · simp only [fit_b, Bool.false_eq_true, ↓reduceIte]
    exact List.filterMap_eq_nil_iff.2 fun _ _ => rfl

/-- Reading the candidates as placement candidates commutes with a fold whose steps commute
with the reading. -/
private theorem foldl_asNative {F : Option (List ℕ × NativeLayout) → List ℕ × NativeLayout →
      Option (List ℕ × NativeLayout)}
    {G : Option ((ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) → (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ →
      Option ((ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ)}
    (step : ∀ best c, F (best.map asNative) (asNative c) = (G best c).map asNative) :
    ∀ (items : List ((ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ)) (start : Option ((ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ)),
      (items.map asNative).foldl F (start.map asNative) = (items.foldl G start).map asNative
  | [], _ => rfl
  | c :: items, start => by
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, step, foldl_asNative step items]

/-- The chunk counts of a placement choice that commutes with the admission's choice. -/
private theorem snd_of_foldl {F : Option (List ℕ × NativeLayout) → List ℕ × NativeLayout →
      Option (List ℕ × NativeLayout)}
    {G : Option ((ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) → (ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ →
      Option ((ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ)}
    (step : ∀ best c, F (best.map asNative) (asNative c) = (G best c).map asNative)
    {items : List ((ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ)} {native : NativeLayout}
    (chosen : ((items.map asNative).foldl F none).map Prod.snd = some native) :
    (items.foldl G none).map Prod.snd = some (native.bytecodeChunks, native.ramChunks) := by
  rw [show (none : Option (List ℕ × NativeLayout)) = (none : Option _).map asNative from rfl,
    foldl_asNative step, Option.map_map] at chosen
  obtain ⟨c, found, rfl⟩ := Option.map_eq_some_iff.1 chosen
  rw [found]
  rfl

/-- **The default native layout has the widths of `layoutOf`.** When the placement's default
layout `native` exists for the exponents `b` and `a`, admission's `layoutOf` returns the balanced
widths of its chunk counts. Both state Rust's one chunk-count selection: the same candidates in
the same order, the same column count and the same key.
`crates/binary-jolt-arith/src/layout.rs::chunk_counts`,
`crates/binary-jolt-verifier/src/statement.rs::check_layout` -/
theorem NativeLayout.layoutOf_of_default {b a : ℕ} {native : NativeLayout}
    (chosen : NativeLayout.default b a = some native) :
    Verifier.layoutOf b a = some (native.widths b a) := by
  have admitted : layoutExponentsAdmitted b a = true := by
    by_contra rejected
    simp [NativeLayout.default, rejected] at chosen
  rw [default_eq admitted] at chosen
  unfold leastBy at chosen
  unfold Verifier.layoutOf Verifier.chunkCounts
  rw [snd_of_foldl ?step chosen]
  · rfl
  · intro best c
    cases best with
    | none => rfl
    | some x =>
      simp only [Option.map_some, asNative, keyLess_four]
      split <;> rfl

/-- A fold that keeps its current item or takes the next one ends at its start or at an item. -/
private theorem foldl_keeps_mem {α : Type} {f : Option α → α → Option α}
    (step : ∀ best item y, f best item = some y → best = some y ∨ y = item) :
    ∀ (items : List α) (start : Option α) {y : α}, items.foldl f start = some y →
      start = some y ∨ y ∈ items
  | [], _, _, found => Or.inl found
  | item :: items, start, y, found => by
    rw [List.foldl_cons] at found
    rcases foldl_keeps_mem step items _ found with first | mem
    · rcases step start item y first with kept | rfl
      · exact Or.inl kept
      · exact Or.inr List.mem_cons_self
    · exact Or.inr (List.mem_cons_of_mem item mem)

/-- **The item of least key is one of the items.** -/
theorem leastBy_mem {α : Type} (key : α → List ℕ) {items : List α} {y : α}
    (least : leastBy key items = some y) : y ∈ items := by
  unfold leastBy at least
  refine (foldl_keeps_mem ?_ items none least).resolve_left (by simp)
  intro best item z eq
  cases best with
  | none => exact Or.inr (Option.some.inj eq).symm
  | some current =>
    dsimp only at eq
    split at eq
    · exact Or.inr (Option.some.inj eq).symm
    · exact Or.inl eq

/-- **The default native layout is one of the admission's candidates**: its chunk counts are a
pair of `chunk_count_candidates`, whose indicator columns fit one sheet beside the fixed columns.
`crates/binary-jolt-arith/src/layout.rs::chunk_count_candidates` -/
theorem NativeLayout.mem_candidates_of_default {b a : ℕ} {native : NativeLayout}
    (chosen : NativeLayout.default b a = some native) :
    ∃ key, (key, native.bytecodeChunks, native.ramChunks) ∈ Verifier.chunkCandidates b a := by
  have admitted : layoutExponentsAdmitted b a = true := by
    by_contra rejected
    simp [NativeLayout.default, rejected] at chosen
  rw [default_eq admitted] at chosen
  obtain ⟨y, least, rfl⟩ := Option.map_eq_some_iff.1 chosen
  obtain ⟨c, mem, rfl⟩ := List.mem_map.1 (leastBy_mem _ least)
  exact ⟨c.1, mem⟩

/-- Without overflow the native layout inserts no sheet padding. -/
private theorem startAt_of_fits (digits : List ℕ) (start : ℕ)
    (fits : start + Verifier.widthColumns digits ≤ Protocol.Layout.width) :
    Protocol.Layout.startAt start digits digits.length = start + Verifier.widthColumns digits := by
  induction digits generalizing start with
  | nil => simp [Protocol.Layout.startAt, Verifier.widthColumns]
  | cons d ds ih =>
    have eq : Verifier.widthColumns (d :: ds) =
        Protocol.Layout.indicators d + Verifier.widthColumns ds := rfl
    rw [eq] at fits
    have pad : Protocol.Layout.padStart start d = start := by
      unfold Protocol.Layout.padStart
      exact ite_eq_right (by have := Nat.mod_le start Protocol.Layout.width; omega)
    rw [List.length_cons, Protocol.Layout.startAt, pad, ih (start + indicators d) (by omega),
      eq, Nat.add_assoc]

/-- **A candidate of `chunk_count_candidates` occupies one sheet.** Its indicator columns fit
beside the fixed columns, so no chunk is padded to a second sheet and the used columns are the
fixed columns and the indicators.
`crates/binary-jolt-arith/src/layout.rs::chunk_count_candidates` (the one-sheet filter of
`chunk_count_candidates`) -/
theorem admissible_of_candidate {b a bc ram : ℕ} {key : ℕ × ℕ × ℕ × ℕ}
    (mem : (key, bc, ram) ∈ Verifier.chunkCandidates b a) :
    Protocol.Layout.Admissible ⟨balancedWidths a ram, balancedWidths b bc⟩ := by
  have sum (xs ys : List ℕ) : Verifier.widthColumns (xs ++ ys) =
      Verifier.widthColumns xs + Verifier.widthColumns ys := by
    simp only [Verifier.widthColumns, List.map_append, List.sum_append]
  obtain ⟨_, _, row⟩ := List.mem_flatMap.1 mem
  obtain ⟨_, _, eq⟩ := List.mem_filterMap.1 row
  dsimp only at eq
  split at eq
  · cases eq
  rename_i fits
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prod.mk.inj (Option.some.inj eq)).2
  unfold Protocol.Layout.Admissible Protocol.Layout.usedColumns Protocol.Layout.placementWidths
  dsimp only
  rw [startAt_of_fits _ _ (by rw [sum]; omega), sum]
  omega

end BinaryJoltQed.Full
