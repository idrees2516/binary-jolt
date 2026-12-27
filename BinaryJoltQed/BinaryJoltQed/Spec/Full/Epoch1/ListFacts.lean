/-!
# Generic list facts

Generic facts about `List.mapM` over `Option` and about folds of `max` over natural numbers. They
need only Lean's core library, so any module can import them.

## Main results

* `mapM_eq_some_map`, `mapM_map_congr`: `mapM` over a mapped list.
* `le_foldr_max`, `one_le_foldr_max`, `foldl_max_eq`: folds of `max`.
-/

namespace BinaryJoltQed.ListFacts

/-- **A mapped list is mapped through `mapM` when each step succeeds.** -/
theorem mapM_eq_some_map {α β : Type} (f : α → Option β) (g : α → β) :
    ∀ l : List α, (∀ a ∈ l, f a = some (g a)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, h a List.mem_cons_self,
      mapM_eq_some_map f g l fun b hb => h b (List.mem_cons_of_mem a hb)]
    rfl

/-- **`mapM` over a mapped list is `mapM` of the composite.** -/
theorem mapM_map_congr {α β γ : Type} (f : α → Option γ) (g : β → Option γ) (h : α → β) :
    ∀ l : List α, (∀ a ∈ l, f a = g (h a)) → l.mapM f = (l.map h).mapM g
  | [], _ => rfl
  | a :: l, hfg => by
    rw [List.map_cons, List.mapM_cons, List.mapM_cons, hfg a List.mem_cons_self,
      mapM_map_congr f g h l fun b hb => hfg b (List.mem_cons_of_mem a hb)]

/-- **An entry is at most the right fold of `max`.** -/
theorem le_foldr_max {x : Nat} : ∀ {l : List Nat}, x ∈ l → x ≤ l.foldr max 0
  | a :: l, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_foldr_max h) (Nat.le_max_right _ _)

/-- **The right fold of `max` is at least one when some entry is.** -/
theorem one_le_foldr_max {l : List Nat} {x : Nat} (hx : x ∈ l) (h1 : 1 ≤ x) : 1 ≤ l.foldr max 0 :=
  Nat.le_trans h1 (le_foldr_max hx)

/-- **A left fold of `max` is the start or the right fold, whichever is larger.** -/
theorem foldl_max_eq (a : Nat) (l : List Nat) : l.foldl max a = max a (l.foldr max 0) := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => simp [ih, Nat.max_assoc]

end BinaryJoltQed.ListFacts
