import BinaryJoltQed.Piop.Composition.Full.Interface.Span.Defs

/-!
# A protocol priced at a span map meets the ledger total on every path

Along one path, the challenges take consecutive runs of ledger nodes: the first challenge takes
the nodes `0, ..., w₁ - 1`, the next the following `w₂` nodes, and so on. The runs do not
overlap, so with every run inside the ledger the path's errors are a sum over disjoint runs of
ledger nodes, which is at most the ledger total. This generalizes `sum_ledgerError_le`, the case
of the unit span.

The bound reads only that each priced challenge's run lies inside the ledger (`fits`); a span
map that also gives nodes to prover messages only leaves rows unused.

## Main results

* `sum_spanPrice_le`: the bound for any list of nodes.
* `sum_spanLedgerError_le`: on every path the span errors sum to at most the ledger total.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor FreeM Interaction.TwoParty.Lens
open scoped ENNReal

/-- A run of nodes that starts after `a` nodes is the run of the list without them. -/
private theorem spanCost_drop {ns : List Ledger.Full.Node} {a o k : ℕ}
    (fits : a + o + k ≤ ns.length) : spanCost ns (a + o) k = spanCost (ns.drop a) o k := by
  unfold spanCost
  rw [ite_eq_left (by omega), ite_eq_left (by rw [List.length_drop]; omega), List.drop_drop]

/-- Below a move, a challenge's price is read from the nodes after the move's span. -/
theorem spanPrice_child {ns : List Ledger.Full.Node} {a : OraclePoly.A}
    {next : OraclePoly.B a → OracleProtocolSpec} {w : SpanMap (.liftBind a next)}
    (b : OraclePoly.B a) (c : ChallengeNode oracleRoles (next b))
    (fits : ¬ Subsingleton ((challengeSpec oracleRoles (next b)).Range c) →
      w (.inl ⟨⟩) + spanOffset (next b) (fun k => w (.inr ⟨b, k⟩)) c.1 + w (.inr ⟨b, c.1⟩) ≤
        ns.length) :
    spanPrice ns (.liftBind a next) w ⟨.inr ⟨b, c.1⟩, c.2⟩ =
      spanPrice (ns.drop (w (.inl ⟨⟩))) (next b) (fun k => w (.inr ⟨b, k⟩)) c := by
  unfold spanPrice
  split_ifs with lifted single single
  · rfl
  · exact absurd lifted single
  · exact absurd single lifted
  · exact spanCost_drop (fits single)

/-- The node errors of a list are those of its first `r` nodes and of the rest. -/
private theorem sum_take_drop (ns : List Ledger.Full.Node) (r : ℕ) :
    (ns.map (·.charge.error)).sum =
      ((ns.take r).map (·.charge.error)).sum + ((ns.drop r).map (·.charge.error)).sum := by
  rw [← List.sum_append, ← List.map_append, List.take_append_drop]

/-- **On every path the span prices sum to at most the total of the nodes**, when every priced
challenge's run of nodes lies inside the list. -/
theorem sum_spanPrice_le : ∀ (p : OracleProtocolSpec) (w : SpanMap p) (path : Path p)
    (ns : List Ledger.Full.Node),
    (∀ n : ChallengeNode oracleRoles p, ¬ Subsingleton ((challengeSpec oracleRoles p).Range n) →
      spanOffset p w n.1 + w n.1 ≤ ns.length) →
    ∑ n ∈ challengeNodesOn oracleRoles p path, spanPrice ns p w n ≤
      (ns.map (·.charge.error)).sum
  | .pure _, _, _, _, _ => by
    rw [challengeNodesOn_pure, Finset.sum_empty]
    exact zero_le
  | .liftBind a next, w, ⟨b, path⟩, ns, fits => by
    have children : ∑ c ∈ challengeNodesOn oracleRoles (next b) path,
        spanPrice ns (.liftBind a next) w ⟨.inr ⟨b, c.1⟩, c.2⟩ ≤
          ((ns.drop (w (.inl ⟨⟩))).map (·.charge.error)).sum := by
      rw [Finset.sum_congr rfl fun c _ => spanPrice_child b c (fits ⟨.inr ⟨b, c.1⟩, c.2⟩)]
      refine sum_spanPrice_le (next b) _ path _ fun c priced => ?_
      have := fits ⟨.inr ⟨b, c.1⟩, c.2⟩ priced
      change w (.inl ⟨⟩) + spanOffset (next b) (fun k => w (.inr ⟨b, k⟩)) c.1 +
        w (.inr ⟨b, c.1⟩) ≤ ns.length at this
      rw [List.length_drop]
      omega
    rw [sum_take_drop ns (w (.inl ⟨⟩))]
    cases owner_eq : owner oracleRoles a with
    | sender =>
      rw [sum_challengeNodesOn_sender owner_eq]
      exact children.trans le_add_self
    | receiver =>
      rw [sum_challengeNodesOn_receiver owner_eq]
      refine add_le_add ?_ children
      unfold spanPrice
      split_ifs with single
      · exact zero_le
      · have root := fits ⟨.inl ⟨⟩, owner_eq⟩ single
        change 0 + w (.inl ⟨⟩) ≤ ns.length at root
        change spanCost ns 0 (w (.inl ⟨⟩)) ≤ _
        rw [spanCost, ite_eq_left root, List.drop_zero]

/-- **On every path of a protocol priced at a span map, the errors sum to at most the ledger
total.** Each challenge takes the errors of its run of ledger nodes, as in `spanLedgerError`.
At the unit span this is `sum_ledgerError_le`.
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
theorem sum_spanLedgerError_le {events : List Ledger.Full.Event} {p : OracleProtocolSpec}
    {w : SpanMap p} (priced : SpanPricedBy events p w) (path : Path p) :
    ∑ n ∈ challengeNodesOn oracleRoles p path, spanLedgerError events p w n ≤
      ((ledgerNodes events).map (·.charge.error)).sum :=
  sum_spanPrice_le p w path _ priced.fits

end BinaryJoltQed.Piop.Composition.Full
