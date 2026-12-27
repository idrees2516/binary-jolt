import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.LayoutGeometry

/-!
# A reader of the endpoint plan reads its key's value

The first member sends the linear part of each group's first key. A reader adds its key's
public constant to its group's field. This file proves that the reader then gives the key's
linear part plus its constant, for every key the plan lists. A key in a group shares the first
key's linear part by the alias law. A key in no group is a constant digit read, whose linear
part is zero by the same law.

## Main definitions

* `EndpointGroup.holds`: whether a group holds a key.

## Main statements

* `groupCandidates_holds`: every listed key, except a constant digit read, is in a group.
* `readerValue_of_listed`: a reader gives its key's linear part plus its constant.
* `PortedEnd.tail_ofFn`: the endpoint's tail is the tail of the host point.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript

/-- **Whether a group holds a key**: as its first key or as one of its aliases. -/
def EndpointGroup.holds (group : EndpointGroup) (key : EndpointKey) : Bool :=
  group.first == key || group.aliases.contains key

/-- A group that gains an alias still holds every key it held. -/
theorem EndpointGroup.holds_alias {group : EndpointGroup} {key : EndpointKey} (k : EndpointKey)
    (held : group.holds key = true) :
    ({ group with aliases := group.aliases ++ [k] } : EndpointGroup).holds key = true := by
  simp only [holds, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem, List.mem_append] at *
  tauto

/-- **Adding a candidate keeps every held key held.** -/
theorem addCandidate_keeps (constantRead : EndpointKey → Bool)
    (aliasClass : EndpointKey → Option ℕ) (groups : List EndpointGroup)
    (c : EndpointKey × Option (PointerOf × ℕ)) {key : EndpointKey}
    (held : ∃ g ∈ groups, g.holds key = true) :
    ∃ g ∈ addCandidate constantRead aliasClass groups c, g.holds key = true := by
  obtain ⟨g, mem, hg⟩ := held
  obtain ⟨k, d⟩ := c
  cases d with
  | none => exact ⟨g, by simp [addCandidate, mem], hg⟩
  | some d =>
    simp only [addCandidate]
    split
    · exact ⟨g, mem, hg⟩
    · split
      · split
        · rename_i i _
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
          refine ⟨_, List.getElem_mem (l := groups.modify i _) (by simpa using hj), ?_⟩
          rw [List.getElem_modify]
          split
          · exact EndpointGroup.holds_alias k hg
          · exact hg
        · exact ⟨g, List.mem_append_left _ mem, hg⟩
      · exact ⟨g, List.mem_append_left _ mem, hg⟩

/-- **Adding a candidate puts it in a group**, unless it is a constant digit read. -/
theorem addCandidate_adds (constantRead : EndpointKey → Bool)
    (aliasClass : EndpointKey → Option ℕ) (groups : List EndpointGroup)
    (c : EndpointKey × Option (PointerOf × ℕ)) (kept : c.2 = none ∨ constantRead c.1 = false) :
    ∃ g ∈ addCandidate constantRead aliasClass groups c, g.holds c.1 = true := by
  obtain ⟨k, d⟩ := c
  have opened : ∀ (d : Option (PointerOf × ℕ)) (c : Option ℕ),
      ∃ g ∈ groups ++ [⟨k, d, c, []⟩], g.holds k = true :=
    fun _ _ => ⟨_, List.mem_append_right _ (List.mem_singleton_self _),
      by simp [EndpointGroup.holds]⟩
  cases d with
  | none => exact opened _ _
  | some d =>
    have hk : constantRead k = false := by simpa using kept
    simp only [addCandidate, hk, Bool.false_eq_true, ite_false]
    split
    · split
      · rename_i i hi
        obtain ⟨hlen, -, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
        refine ⟨_, List.getElem_mem (l := groups.modify i _) (n := i) (by simpa using hlen), ?_⟩
        rw [List.getElem_modify]
        simp [EndpointGroup.holds]
      · exact opened _ _
    · exact opened _ _

/-- **Every listed key is in a group**, unless it is a digit read with a constant linear part.

`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::add_linear` -/
theorem groupCandidates_holds (constantRead : EndpointKey → Bool)
    (aliasClass : EndpointKey → Option ℕ) (candidates : List (EndpointKey × Option (PointerOf × ℕ)))
    (c : EndpointKey × Option (PointerOf × ℕ)) (mem : c ∈ candidates)
    (kept : c.2 = none ∨ constantRead c.1 = false) :
    ∃ g ∈ groupCandidates constantRead aliasClass candidates, g.holds c.1 = true := by
  unfold groupCandidates
  suffices ∀ (init : List EndpointGroup) (cs : List (EndpointKey × Option (PointerOf × ℕ))),
      (c ∈ cs ∨ ∃ g ∈ init, g.holds c.1 = true) →
        ∃ g ∈ cs.foldl (addCandidate constantRead aliasClass) init, g.holds c.1 = true from
    this [] candidates (Or.inl mem)
  intro init cs
  induction cs generalizing init with
  | nil =>
    rintro (h | h)
    · simp at h
    · simpa using h
  | cons x xs ih =>
    intro h
    rw [List.foldl_cons]
    apply ih
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (addCandidate_adds constantRead aliasClass init _ kept)
      · exact Or.inl h
    · exact Or.inr (addCandidate_keeps constantRead aliasClass init x h)

/-- **A reader gives its key's linear part plus its constant**, when each group's field is its
first key's linear part and every alias shares that linear part.

Why each premise is there: `shares` is the alias half of `AliasesShareLinearParts`. `absent`
says a key in no group has a zero linear part, so reading only its constant loses nothing. -/
theorem readerValue_eq {α : Type} (groups : List EndpointGroup) (constant : EndpointKey → F128)
    (eval : α → F128) (linear : EndpointKey → α)
    (shares : ∀ g ∈ groups, ∀ key ∈ g.aliases, linear key = linear g.first) (key : EndpointKey)
    (absent : fieldIndex groups key = none → eval (linear key) = 0) :
    readerValue groups constant (groups.map fun g => eval (linear g.first)) key =
      eval (linear key) + constant key := by
  unfold readerValue
  cases h : fieldIndex groups key with
  | none => simp [absent h]
  | some i =>
    obtain ⟨hi, holds, -⟩ := List.findIdx?_eq_some_iff_getElem.mp (by unfold fieldIndex at h; exact h)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
      Option.map_some, Option.getD_some]
    congr 1
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at holds
    rcases holds with e | m
    · rw [e]
    · rw [shares _ (List.getElem_mem hi) key m]

/-- **A reader of a listed key gives its linear part plus its constant**, under the alias law.

How to read it. The sent fields are the values `eval (linear g.first)` of the groups' first
keys. `eval` sends the zero linear part to zero, as an evaluation does. -/
theorem readerValue_of_listed {α : Type} [Zero α] (constantRead : EndpointKey → Bool)
    (aliasClass : EndpointKey → Option ℕ) (candidates : List (EndpointKey × Option (PointerOf × ℕ)))
    (constant : EndpointKey → F128) (eval : α → F128) (eval_zero : eval 0 = 0)
    (linear : EndpointKey → α) (law : AliasesShareLinearParts constantRead aliasClass candidates linear)
    (c : EndpointKey × Option (PointerOf × ℕ)) (mem : c ∈ candidates) :
    readerValue (groupCandidates constantRead aliasClass candidates) constant
        ((groupCandidates constantRead aliasClass candidates).map fun g => eval (linear g.first))
        c.1 =
      eval (linear c.1) + constant c.1 := by
  refine readerValue_eq _ constant eval linear law.2 c.1 fun missing => ?_
  by_cases skipped : c.2.isSome = true ∧ constantRead c.1 = true
  · rw [law.1 c mem skipped.1 skipped.2, eval_zero]
  · exfalso
    have kept : c.2 = none ∨ constantRead c.1 = false := by
      cases hc : c.2 <;> simp_all
    obtain ⟨g, gm, gh⟩ := groupCandidates_holds constantRead aliasClass candidates c mem kept
    have := (List.findIdx?_eq_none_iff.mp (by unfold fieldIndex at missing; exact missing)) g gm
    simp [EndpointGroup.holds] at this gh
    simp_all

/-- **The endpoint's tail is the tail of the host point**, when the point is long enough. -/
theorem PortedEnd.tail_ofFn (fields : List F128) {n : ℕ} (point : Fin n → F128) (m : ℕ)
    (fits : m ≤ n) :
    (⟨fields, List.ofFn point⟩ : PortedEnd).tail m = Hosted.tailPoint m point := by
  funext i
  simp only [PortedEnd.tail, Hosted.tailPoint, List.length_ofFn, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn]
  have inside : n - m + i < n := by omega
  simp [inside]

end BinaryJoltQed.Piop.Reduce.Ports.Ported
