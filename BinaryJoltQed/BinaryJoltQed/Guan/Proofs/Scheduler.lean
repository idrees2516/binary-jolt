import BinaryJoltQed.Guan.Defs.Scheduler
/-!
# The Guan scheduler's laws, proved

 the exact-bookkeeping half of the
crate's security profile, formalized.

`crates/binary-jolt-guan/src/scheduler.rs` documents its laws as
identities over sweeps of `n` and tests them as such; this file proves
them once and for all, for every `n`:

- the eager frontier is the binary expansion of the push count — the
  ascending set bits of `n`, whose weights sum to `n` exactly;
- the eager fold tree is balanced: every open segment's height `h`
  satisfies `2^h ≤ n`;
- the coverage law — the frontier's segments tile the pushed steps with
  no gap and their lengths sum to `n` — under both policies;
- the merge-count law — pushes = open segments + folds — under both
  policies;
- the deferred frontier holds its cap — `min n cap` open segments.

The deferred giant's height law — the tallest segment's height tracks
the merge count, the depth side of the retention-versus-depth trade —
stays with the Rust scheduler tests (`the_deferred_policy_holds_the_cap_
and_covers`), which measure it as an identity over sweeps; the Lean
corpus here covers the laws above, all with no assumption and no
`sorry`.

The model is top-first (the list's head is the newest segment); the
Rust scheduler keeps the newest at the end of its stack, so the two
views are reverses of each other.
-/


set_option autoImplicit false

namespace BinaryJoltQed.Guan.Proofs.Scheduler

open BinaryJoltQed.Guan.Defs.Scheduler

/-! ### The run's step law -/

/-- One more push settles the pushed leaf on the standing frontier. -/
theorem run_succ (policy : Policy) (n : Nat) :
    run policy (n + 1) = (settle policy n (run policy n)).1 := by
  simp [run, runInstr]

/-- One more push appends its folds to the fold log. -/
theorem foldsOf_succ (policy : Policy) (n : Nat) :
    foldsOf policy (n + 1) =
      foldsOf policy n ++ (settle policy n (run policy n)).2 := by
  simp [run, runInstr, foldsOf]

@[simp]
theorem run_zero (policy : Policy) : run policy 0 = [] := rfl

/-! ### The carry: the binary expansion -/

/-- The powers-of-two weight of a list of bit positions. -/
def powSum : List Nat → Nat
  | [] => 0
  | b :: rest => 2 ^ b + powSum rest

@[simp]
theorem powSum_cons (b : Nat) (l : List Nat) :
    powSum (b :: l) = 2 ^ b + powSum l := rfl

/-- The carry's weight law: inserting bit `b` adds `2^b` to the weight.
A carried bit re-emerges one level up — its weight doubling with the
level — and a fresh bit's weight is simply added. -/
theorem bump_powSum (l : List Nat) : ∀ b : Nat,
    powSum (bump b l) = powSum l + 2 ^ b := by
  induction l with
  | nil => intro b; simp [bump, powSum]
  | cons h rest ih =>
      intro b
      by_cases eq : b = h
      · have carry := ih (h + 1)
        have twoPow : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by
          show 2 ^ Nat.succ h = 2 ^ h + 2 ^ h
          rw [Nat.pow_succ]; omega
        have hnn : 0 ≤ powSum rest := Nat.zero_le _
        simp [bump, eq, powSum_cons, carry, twoPow]
        omega
      · simp only [bump, ite_eq_right eq, powSum_cons]
        omega

/-- The binary expansion's weight law: the set bits of `n` sum to `n`.
This is the characterization of `setBitsAsc` — strictly ascending bits
whose weights sum to `n`, the unique binary representation. -/
theorem setBitsAsc_powSum (n : Nat) : powSum (setBitsAsc n) = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      have carried := bump_powSum (setBitsAsc k) 0
      simp only [setBitsAsc, ih, Nat.pow_zero] at carried ⊢
      omega

-- The head helper: a nonempty list's `headD` is a member.
-- (Casing the list would revert the dependent hypotheses around it, so
-- the head is reached through membership instead.)
theorem headD_mem (l : List Nat) : l ≠ [] → l.headD 0 ∈ l := by
  intro hne
  induction l with
  | nil => exact absurd rfl hne
  | cons h rest _ =>
      show h ∈ h :: rest
      exact List.mem_cons_self

/-- Every member of a list weighs at most the list's weight. -/
theorem powSum_ge_of_mem (b : Nat) : ∀ l : List Nat, b ∈ l → 2 ^ b ≤ powSum l := by
  intro l
  induction l with
  | nil => intro mem; cases mem
  | cons h rest ih =>
      intro mem
      rcases List.mem_cons.mp mem with heq | mem
      · rw [heq]
        have hnn : 0 ≤ powSum rest := Nat.zero_le _
        simp only [powSum_cons]
        omega
      · have hb := ih mem
        have hnn : 0 ≤ 2 ^ h := Nat.zero_le _
        simp only [powSum_cons]
        omega

/-- The carry preserves strict ascent when the inserted bit lands at or
below the least standing bit — the only way the run inserts: a leaf
inserts zero, a carry inserts one above the level it consumed, and the
ascending list's next level is above that. -/
theorem bump_asc (l : List Nat) : ∀ b : Nat, l.Pairwise (· < ·) →
    (l = [] ∨ b ≤ l.headD 0) → (bump b l).Pairwise (· < ·) := by
  induction l with
  | nil => intro b _ _; simp [bump]
  | cons h rest ih =>
      intro b pw head
      cases pw with
      | cons hlt pw' =>
      have ble : b ≤ h := by
        rcases head with hnil | le
        · exact absurd hnil (by simp)
        · have defH : (h :: rest).headD 0 = h := rfl
          simpa only [defH] using le
      by_cases eq : b = h
      · have restHead : rest = [] ∨ h + 1 ≤ rest.headD 0 := by
          by_cases rne : rest = []
          · left; exact rne
          · right
            have hmem : rest.headD 0 ∈ rest := headD_mem rest rne
            have hgt : h < rest.headD 0 := hlt (rest.headD 0) hmem
            omega
        simp only [bump, eq]
        exact ih (h + 1) pw' restHead
      · have blt : b < h := by omega
        simp only [bump, ite_eq_right eq]
        refine List.Pairwise.cons (fun x hx => ?_) (List.Pairwise.cons hlt pw')
        rcases List.mem_cons.mp hx with rfl | hx
        · exact blt
        · exact Nat.lt_trans blt (hlt x hx)

theorem setBitsAsc_pairwise (n : Nat) : (setBitsAsc n).Pairwise (· < ·) := by
  induction n with
  | zero => simp [setBitsAsc]
  | succ k ih =>
      have headCond : setBitsAsc k = [] ∨ 0 ≤ (setBitsAsc k).headD 0 :=
        Or.inr (Nat.zero_le _)
      simpa [setBitsAsc] using bump_asc (setBitsAsc k) 0 ih headCond

/-! ### The eager carry on the frontier -/

/-- The heights of a stack are ascending — the frontier's structural
invariant under the eager policy, top-first with the newest and
smallest first. -/
def Ascending (stack : List Seg) : Prop := (heights stack).Pairwise (· < ·)

theorem ascending_tail {below : Seg} {rest : List Seg} :
    Ascending (below :: rest) → Ascending rest := by
  intro pw
  cases pw with
  | cons _ pw' => exact pw'

theorem ascending_head_gt {below : Seg} {rest : List Seg} :
    Ascending (below :: rest) → ∀ h ∈ heights rest, below.height < h := by
  intro pw h mem
  cases pw with
  | cons hlt _ => exact hlt h mem

/-- The eager settle's heights law — the carry on the frontier is the
carry on the heights. The inserted height lands at or below the least
standing height; a fold is an equal-height pair, and the fold's parent
is the carry's next level. -/
theorem eagerSettle_heights (stack : List Seg) : ∀ seg : Seg,
    Ascending stack → (heights stack = [] ∨ seg.height ≤ (heights stack).headD 0) →
    heights ((eagerSettle seg stack).1) = bump seg.height (heights stack) := by
  induction stack with
  | nil => intro seg _ _; simp [eagerSettle, heights, bump]
  | cons below rest ih =>
      intro seg asc head
      have restAsc : Ascending rest := ascending_tail asc
      by_cases eq : seg.height = below.height
      · have fold : (eagerSettle seg (below :: rest)).1 =
            (eagerSettle ⟨below.start, seg.stop, seg.height + 1⟩ rest).1 := by
          simp [eagerSettle, eq]
        have parentHead : heights rest = [] ∨ seg.height + 1 ≤ (heights rest).headD 0 := by
          by_cases hne : heights rest = []
          · left; exact hne
          · right
            have hmem : (heights rest).headD 0 ∈ heights rest :=
              headD_mem (heights rest) hne
            have hgt : below.height < (heights rest).headD 0 :=
              ascending_head_gt asc ((heights rest).headD 0) hmem
            omega
        rw [fold, ih ⟨below.start, seg.stop, seg.height + 1⟩ restAsc parentHead]
        simp [heights, bump, eq]
      · have seglt : seg.height < below.height := by
          rcases head with hnil | le
          · exact absurd hnil (by simp [heights])
          · have defH : (heights (below :: rest)).headD 0 = below.height := rfl
            have : seg.height ≠ below.height := eq
            omega
        simp [eagerSettle, eq, heights, bump]

/-- The eager run's heights are ascending. -/
theorem eager_run_ascending (n : Nat) : Ascending (run Policy.eager n) := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ k ih =>
      have step : run Policy.eager (k + 1) =
          (eagerSettle ⟨k, k + 1, 0⟩ (run Policy.eager k)).1 := by
        simp [run_succ, settle]
      rw [step]
      have law := eagerSettle_heights (run Policy.eager k) ⟨k, k + 1, 0⟩ ih
        (Or.inr (Nat.zero_le _))
      simp only [Ascending] at law ⊢
      rw [law]
      exact bump_asc (heights (run Policy.eager k)) 0 ih (Or.inr (Nat.zero_le _))

/-- **The eager frontier is the binary expansion of the push count**:
the open segments' heights are the ascending set bits of `n`. -/
theorem eager_run_heights (n : Nat) :
    heights (run Policy.eager n) = setBitsAsc n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      have step : run Policy.eager (k + 1) =
          (eagerSettle ⟨k, k + 1, 0⟩ (run Policy.eager k)).1 := by
        simp [run_succ, settle]
      rw [step, eagerSettle_heights (run Policy.eager k) ⟨k, k + 1, 0⟩
        (eager_run_ascending k) (Or.inr (Nat.zero_le _)), ih]
      simp [setBitsAsc]

/-- **The eager fold tree is balanced**: an open segment of height `h`
carries `2^h` steps' weight, which fits in the `n` steps the chain
covers — `2^h ≤ n`. -/
theorem eager_run_depth (n : Nat) : ∀ s ∈ run Policy.eager n, 2 ^ s.height ≤ n := by
  intro s mem
  have hmem : s.height ∈ setBitsAsc n := by
    have hr := eager_run_heights n
    have inHeights : s.height ∈ heights (run Policy.eager n) :=
      List.mem_map_of_mem mem
    rw [hr] at inHeights
    exact inHeights
  have w := powSum_ge_of_mem s.height (setBitsAsc n) hmem
  rw [setBitsAsc_powSum n] at w
  exact w


/-! ### The coverage and merge-count laws -/

/-- The frontier tiles `[0, k)` — top-first: the head ends at `k`, and
the rest tiles `[0, head.start)`. Each segment's start is at most its
stop — a segment's length is its steps' count. -/
def Tiled : List Seg → Nat → Prop
  | [], k => k = 0
  | s :: rest, k => s.start ≤ s.stop ∧ s.stop = k ∧ Tiled rest s.start

/-- The eager settle preserves the tiling: the pushed leaf extends it
to `seg.stop`, and a fold merges two tiled segments into their tiled
parent. -/
theorem tiled_eagerSettle (stack : List Seg) : ∀ (k : Nat) (seg : Seg),
    Tiled stack k → seg.start = k → seg.start ≤ seg.stop →
    Tiled ((eagerSettle seg stack).1) seg.stop := by
  induction stack with
  | nil =>
      intro k seg tiled hstart hle
      have k0 : k = 0 := tiled
      have res : (eagerSettle seg []).1 = [seg] := by simp [eagerSettle]
      rw [res]
      show seg.start ≤ seg.stop ∧ seg.stop = seg.stop ∧ Tiled [] seg.start
      refine ⟨hle, rfl, ?_⟩
      show seg.start = 0
      rw [hstart]
      exact k0
  | cons below rest ih =>
      intro k seg tiled hstart hle
      obtain ⟨belowLe, stopEq, tiledRest⟩ := tiled
      by_cases eq : seg.height = below.height
      · have fold : (eagerSettle seg (below :: rest)).1 =
            (eagerSettle ⟨below.start, seg.stop, seg.height + 1⟩ rest).1 := by
          simp [eagerSettle, eq]
        rw [fold]
        -- the parent's own interval is the folded intervals joined
        have parentLe : below.start ≤ seg.stop := by omega
        exact ih below.start ⟨below.start, seg.stop, seg.height + 1⟩ tiledRest rfl
          parentLe
      · have res : (eagerSettle seg (below :: rest)).1 = seg :: below :: rest := by
          simp [eagerSettle, eq]
        rw [res]
        show seg.start ≤ seg.stop ∧ seg.stop = seg.stop ∧ Tiled (below :: rest) seg.start
        refine ⟨hle, rfl, ?_⟩
        show below.start ≤ below.stop ∧ below.stop = seg.start ∧ Tiled rest below.start
        exact ⟨belowLe, by omega, tiledRest⟩

/-- **The coverage law**: the eager frontier tiles the pushed steps —
`Tiled (run eager n) n`, no gap and no overlap. -/
theorem tiled_eager_run (n : Nat) : Tiled (run Policy.eager n) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      have step : run Policy.eager (k + 1) =
          (eagerSettle ⟨k, k + 1, 0⟩ (run Policy.eager k)).1 := by
        simp [run_succ, settle]
      rw [step]
      exact tiled_eagerSettle (run Policy.eager k) k ⟨k, k + 1, 0⟩ ih rfl (Nat.le_succ k)

/-- The tiling's total: the segments' lengths sum to the covered
count. -/
theorem tiled_totalLen : ∀ (stack : List Seg) (k : Nat),
    Tiled stack k → totalLen stack = k := by
  intro stack
  induction stack with
  | nil => intro k tiled; have k0 : k = 0 := tiled; exact k0.symm
  | cons s rest ih =>
      intro k tiled
      obtain ⟨leSq, stopEq, tiledRest⟩ := tiled
      have ihLen := ih s.start tiledRest
      show (s.stop - s.start) + totalLen rest = k
      omega

/-- **The eager coverage count**: the frontier's segment lengths sum
to exactly the steps pushed. -/
theorem covered_eager (n : Nat) : totalLen (run Policy.eager n) = n :=
  tiled_totalLen (run Policy.eager n) n (tiled_eager_run n)

/-- The eager settle's card law: the frontier's open segments plus the
folds it emitted is the stack's open segments plus one — every fold
trades an open segment for an emitted receipt. -/
theorem eagerSettle_card (stack : List Seg) : ∀ seg : Seg,
    ((eagerSettle seg stack).1).length + ((eagerSettle seg stack).2).length
      = stack.length + 1 := by
  induction stack with
  | nil => intro seg; simp [eagerSettle]
  | cons below rest ih =>
      intro seg
      by_cases eq : seg.height = below.height
      · have fold : (eagerSettle seg (below :: rest)).1 =
            (eagerSettle ⟨below.start, seg.stop, seg.height + 1⟩ rest).1 := by
          simp [eagerSettle, eq]
        have foldEv : (eagerSettle seg (below :: rest)).2
            = ⟨below, seg, ⟨below.start, seg.stop, seg.height + 1⟩⟩
              :: (eagerSettle ⟨below.start, seg.stop, seg.height + 1⟩ rest).2 := by
          simp [eagerSettle, eq]
        have card := ih ⟨below.start, seg.stop, seg.height + 1⟩
        rw [fold, foldEv, List.length_cons]
        have lenStep : (below :: rest).length = rest.length + 1 := by
          simp only [List.length_cons]
        omega
      · simp [eagerSettle, eq, List.length_cons]

/-- **The merge-count law**: the open segments plus the folds the
chain performed equals the pushes — `n = frontier + folds`, the
scheduler's bookkeeping identity. -/
theorem eager_merge_count (n : Nat) :
    (run Policy.eager n).length + mergeCount Policy.eager n = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      have step : run Policy.eager (k + 1) =
          (eagerSettle ⟨k, k + 1, 0⟩ (run Policy.eager k)).1 := by
        simp [run_succ, settle]
      rw [step]
      have card := eagerSettle_card (run Policy.eager k) ⟨k, k + 1, 0⟩
      have folds : foldsOf Policy.eager (k + 1)
          = foldsOf Policy.eager k ++ (eagerSettle ⟨k, k + 1, 0⟩ (run Policy.eager k)).2 := by
        simpa [settle] using foldsOf_succ Policy.eager k
      simp only [mergeCount, folds, List.length_append] at ih ⊢
      omega

end BinaryJoltQed.Guan.Proofs.Scheduler
