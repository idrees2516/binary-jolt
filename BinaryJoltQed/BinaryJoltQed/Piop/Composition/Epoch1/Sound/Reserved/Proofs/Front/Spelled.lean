import BinaryJoltQed.Piop.Composition.Configured.Proofs.Integer.PrimePrice.Nodes
import BinaryJoltQed.Piop.Composition.Proofs.Position.Path
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.PathBudget

/-!
# Ledger rows bound the challenge errors

A script spells a list of phases when its charged challenges carry their identifiers in order.
Suppose each challenge costs at most the ledger price of its phase, and the identifiers are
distinct. Then the challenge at position `j` costs at most the ledger price of phase `j`. A node
list whose `j`-th price is at least that price then bounds every challenge error.

## Main results

* `priced_widen`: a priced script stays priced in a larger list of phases.
* `le_atNode`: spelled prices are at most the matching node prices.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.FrontPrice

open scoped ENNReal
open Interactive Interaction Ledger
open Configured.PrimePrice (PricedAt)
open PathBudget (atNode lookup onDraw)

variable {p : OracleProtocolSpec}

/-- A priced script stays priced in any list that contains its phases. -/
theorem priced_widen {ps qs : List Phase} {a : PhaseMap p}
    {e : ChallengeNode oracleRoles p → ℝ≥0∞} (prices : PricedAt ps a e)
    (sub : ∀ phase ∈ ps, phase ∈ qs) : PricedAt qs a e := by
  intro n
  obtain ⟨phase, mem, label, price⟩ := prices n
  exact ⟨phase, sub phase mem, label, price⟩

/-- **Spelled prices are at most the matching node prices.** The script spells the identifiers
of `ps`, which are distinct. Each challenge costs at most the ledger price `Price.error` of its
phase. Then the challenge at position `j` costs at most the `j`-th node price. -/
theorem le_atNode (u : Choreo.UniformChallenges p) {names : PhaseMap p} {ps : List Phase}
    {e : ChallengeNode oracleRoles p → ℝ≥0∞} (spells : Spells names (ps.map Phase.id))
    (prices : PricedAt ps names e) (nodup : (ps.map Phase.id).Nodup)
    (ns : List Ledger.Epoch1.Node)
    (cover : ∀ j (h : j < ps.length), ps[j].price.error ≤ lookup ns j)
    (c : ChallengeNode oracleRoles p) : e c ≤ atNode u ns c := by
  obtain ⟨phase, mem, label, price⟩ := prices c
  obtain ⟨omitted, found⟩ := spells.lookup c
  have charged : ¬Subsingleton ((challengeSpec oracleRoles p).Range c) := fun single =>
    Option.some_ne_none _ (label.symm.trans (omitted.mpr single))
  have atPosition := (found charged).symm.trans label
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
  rw [List.getElem?_map] at atPosition
  obtain ⟨q, hq, same⟩ := Option.map_eq_some_iff.mp atPosition
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hq
  have index : before c = i := by
    refine (nodup.getElem_inj_iff (hi := by simpa using hj) (hj := by simpa using hi)).mp ?_
    simpa using same
  subst index
  refine price.trans ?_
  unfold atNode onDraw
  rw [ite_eq_right charged, ← before_eq u c]
  exact cover _ hj

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.FrontPrice
