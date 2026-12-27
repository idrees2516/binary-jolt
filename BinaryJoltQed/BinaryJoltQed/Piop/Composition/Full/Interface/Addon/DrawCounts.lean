import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.NodeCounts

/-!
# More node counts: vectors, oracle messages and uneven repetitions

`PricedByNodeCount k p` says that every row list with `k` ledger nodes prices `p` exactly. The
file `NodeCounts` gives that count for challenges with many values, prover messages, protocols
run one after another and repetitions of equal copies. This file adds the counts the Xbigint
front needs: a challenge of any width, a vector challenge, an oracle message, and repetitions
whose copies take different numbers of nodes, in either order.

## Main results

* `PricedByNodeCount.challengeWidth`, `PricedByNodeCount.vector`, `PricedByNodeCount.single`,
  `PricedByNodeCount.oracle`: one move in front.
* `PricedByNodeCount.repeatSum`, `PricedByNodeCount.repeatDown`: copies with their own counts.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor Interaction.TwoParty.Lens

/-- An oracle message is sent by the prover, so it takes no row. -/
theorem drawWidth_oracle (X : Type) (interface : OracleInterface X) :
    drawWidth oracleRoles (OraclePos.oracle X interface) = 0 := by
  unfold drawWidth
  rw [ite_eq_right]
  rintro ⟨sender, -⟩
  cases sender

namespace PricedByNodeCount

/-- A count may be restated by an equal number. -/
theorem congr {p : OracleProtocolSpec} {n m : ℕ} (h : PricedByNodeCount n p) (same : n = m) :
    PricedByNodeCount m p :=
  same ▸ h

/-- A prover message that ends the protocol takes no node. -/
theorem messageDone (X : Type) :
    PricedByNodeCount 0 (OracleProtocolSpec.message X fun _ => OracleProtocolSpec.done) :=
  PricedByNodeCount.message fun _ => PricedByNodeCount.done

/-- **A challenge in front adds its width**: one node if it has more than one value, none
otherwise. Unlike `PricedByNodeCount.challenge`, this covers the one-valued case too. -/
theorem challengeWidth {C : Type} {rest : OracleProtocolSpec} {n : ℕ}
    (h : PricedByNodeCount n rest) :
    PricedByNodeCount (drawWidth oracleRoles (OraclePos.challenge C) + n)
      (OracleProtocolSpec.challenge C rest) := fun e count =>
  (ExactlyPricedBy.challenge (length_ledgerNodes_unitRows _)
      (h _ (length_ledgerNodes_unitRows n))).of_length_eq
    (by rw [ledgerNodes_append, List.length_append, length_ledgerNodes_unitRows,
      length_ledgerNodes_unitRows, count])

/-- **A vector challenge in front adds one node, or none when it is empty.** The entries come
from a set with two points, such as a field. -/
theorem vector (X : Type) [Nontrivial X] (k : ℕ) {rest : OracleProtocolSpec} {n : ℕ}
    (h : PricedByNodeCount n rest) :
    PricedByNodeCount ((if k = 0 then 0 else 1) + n)
      (OracleProtocolSpec.challenge (Fin k → X) rest) := by
  refine (challengeWidth h).congr ?_
  rw [drawWidth_challenge]
  by_cases zero : k = 0
  · rw [ite_eq_left zero, ite_eq_left ((subsingleton_vector_iff X k).2 zero)]
  · rw [ite_eq_right zero,
      ite_eq_right fun single => zero ((subsingleton_vector_iff X k).1 single)]

/-- **A challenge from a set with two points in front adds one node.** -/
theorem single (X : Type) [Nontrivial X] {rest : OracleProtocolSpec} {n : ℕ}
    (h : PricedByNodeCount n rest) :
    PricedByNodeCount (1 + n) (OracleProtocolSpec.challenge X rest) := by
  refine (challengeWidth h).congr ?_
  rw [drawWidth_challenge, ite_eq_right fun single => not_subsingleton X single]

/-- **An oracle message in front adds nothing.** The prover moves, so the verifier draws
nothing. -/
theorem oracle {X : Type} {interface : OracleInterface X} {rest : OracleProtocolSpec}
    {n : ℕ} (h : PricedByNodeCount n rest) :
    PricedByNodeCount n (OracleProtocolSpec.oracle X interface rest) :=
  fun e count => {
    priced := by
      rintro ⟨m, own⟩ draw
      rcases m with root | ⟨u, m⟩
      · cases own
      · change drawWidth oracleRoles (OraclePos.oracle X interface) +
          challengeIndex oracleRoles rest m < _
        rw [drawWidth_oracle, Nat.zero_add]
        exact (h e count).priced ⟨m, own⟩ draw
    exact := by
      rintro ⟨u, path⟩
      change drawWidth oracleRoles (OraclePos.oracle X interface) +
        drawsOn oracleRoles rest path = _
      rw [drawWidth_oracle, Nat.zero_add, (h e count).exact path] }

/-- **Repeated parts add their counts.** Copy `i` takes `k i` nodes, and what follows takes `m`.
Read `Choreo.repeatProtocolSpec p n q` as `p 0`, then `p 1`, up to `p (n - 1)`, then `q`. -/
theorem repeatSum (p : ℕ → OracleProtocolSpec) (k : ℕ → ℕ)
    (parts : ∀ i, PricedByNodeCount (k i) (p i)) :
    ∀ (n : ℕ) {q : OracleProtocolSpec} {m : ℕ}, PricedByNodeCount m q →
      PricedByNodeCount (((List.range n).map k).sum + m) (Choreo.repeatProtocolSpec p n q)
  | 0, _, _, rest => rest.congr (Nat.zero_add _).symm
  | n + 1, _, _, rest =>
    (repeatSum p k parts n ((parts n).append fun _ => rest)).congr (by
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega)

/-- **Repeated parts, last index first, add their counts.** Read
`Choreo.repeatDownProtocolSpec p n q` as `p (n - 1)`, then down to `p 0`, then `q`. -/
theorem repeatDown (p : ℕ → OracleProtocolSpec) (k : ℕ → ℕ)
    (parts : ∀ i, PricedByNodeCount (k i) (p i)) :
    ∀ (n : ℕ) {q : OracleProtocolSpec} {m : ℕ}, PricedByNodeCount m q →
      PricedByNodeCount (((List.range n).map k).sum + m) (Choreo.repeatDownProtocolSpec p n q)
  | 0, _, _, rest => rest.congr (Nat.zero_add _).symm
  | n + 1, _, _, rest =>
    ((parts n).append fun _ => repeatDown p k parts n rest).congr (by
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega)

end PricedByNodeCount

end BinaryJoltQed.Piop.Composition.Full
