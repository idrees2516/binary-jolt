import BinaryJoltQed.Piop.Composition.Full.Interface.Span.Append
import BinaryJoltQed.Piop.Composition.Full.Interface.Span.PathBound

/-!
# The span error of two protocols in sequence

A certificate of a protocol followed by a rest takes, at each challenge, the error of the part
it belongs to (`combineDraw`, as `Checked.bind` writes it). When the first protocol uses exactly
its rows at its span map, the second protocol's runs start right after those rows, so that
combined error is the span error of the concatenated rows at the composed span map
(`spanLedgerError_append`). At unit spans this is `ledgerError_append`.

## Main results

* `spanCost_drop_of_le`, `spanCost_append_left`: a run read after a prefix, and inside a prefix.
* `spanLedgerError_append`: the combined error is the span error of the concatenated rows.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor Interaction.TwoParty.Lens
open Router.Slots (Errors)
open scoped ENNReal

/-- **A run read after the first `a` nodes is the run of the list without them.** Both sides are
`⊤` when the run passes the end of the list. -/
theorem spanCost_drop_of_le {ns : List Ledger.Full.Node} {a : ℕ} (o k : ℕ)
    (le : a ≤ ns.length) : spanCost ns (a + o) k = spanCost (ns.drop a) o k := by
  unfold spanCost
  rw [List.drop_drop, List.length_drop]
  by_cases fits : a + o + k ≤ ns.length
  · rw [ite_eq_left fits, ite_eq_left (by omega)]
  · rw [ite_eq_right fits, ite_eq_right (by omega)]

/-- **A run inside the first list is read from it alone.** -/
theorem spanCost_append_left {ns₁ : List Ledger.Full.Node} (ns₂ : List Ledger.Full.Node)
    {o k : ℕ} (fits : o + k ≤ ns₁.length) : spanCost (ns₁ ++ ns₂) o k = spanCost ns₁ o k := by
  unfold spanCost
  rw [ite_eq_left (by rw [List.length_append]; omega), ite_eq_left fits,
    List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by
      rw [List.length_drop]; omega)]

/-- Below a move, a challenge's span price is read from the nodes after the move's span. Unlike
`spanPrice_child`, it needs only that the move's span lies inside the list. -/
theorem spanPrice_child_of_le {ns : List Ledger.Full.Node} {a : OraclePoly.A}
    {next : OraclePoly.B a → OracleProtocolSpec} {w : SpanMap (.liftBind a next)}
    (le : w (.inl ⟨⟩) ≤ ns.length) (b : OraclePoly.B a) (c : ChallengeNode oracleRoles (next b)) :
    spanPrice ns (.liftBind a next) w ⟨.inr ⟨b, c.1⟩, c.2⟩ =
      spanPrice (ns.drop (w (.inl ⟨⟩))) (next b) (fun k => w (.inr ⟨b, k⟩)) c := by
  unfold spanPrice
  split_ifs with lifted single single
  · rfl
  · exact absurd lifted single
  · exact absurd single lifted
  · exact spanCost_drop_of_le _ _ le

/-- **The combined span price at a node list.** This is `spanLedgerError_append` with the rows
replaced by their nodes, proved by recursion on the first protocol. -/
private theorem spanPrice_append :
    (p : OracleProtocolSpec) → (q : FreeM.Path p → OracleProtocolSpec) →
    (ns₁ ns₂ : List Ledger.Full.Node) → (w₁ : SpanMap p) →
    (w₂ : (path : FreeM.Path p) → SpanMap (q path)) → ValidSpan oracleRoles p w₁ →
    (∀ n : ChallengeNode oracleRoles p, ¬ Subsingleton ((challengeSpec oracleRoles p).Range n) →
      spanOffset p w₁ n.1 + w₁ n.1 ≤ ns₁.length) →
    (∀ path : FreeM.Path p, spansOn p w₁ path = ns₁.length) →
    ∀ c, combineDraw (m := fun _ => ℝ≥0∞) oracleRoles p q (spanPrice ns₁ p w₁)
      (fun path => spanPrice ns₂ (q path) (w₂ path)) c =
        spanPrice (ns₁ ++ ns₂) (p.append q) (appendSpan p q w₁ w₂) c
  | .pure _, q, ns₁, ns₂, _, _, _, _, exact, c => by
    have empty : ns₁ = [] := List.eq_nil_of_length_eq_zero (exact ⟨⟩).symm
    subst empty
    rfl
  | .liftBind a next, q, ns₁, ns₂, w₁, w₂, _, fits, _, ⟨.inl x, h⟩ => by
    show spanPrice ns₁ (.liftBind a next) w₁ ⟨Sum.inl x, h⟩ =
      spanPrice (ns₁ ++ ns₂) ((FreeM.liftBind a next).append q) (appendSpan _ q w₁ w₂)
        ⟨Sum.inl x, h⟩
    unfold spanPrice
    split_ifs with s₁ s₂ s₂
    · rfl
    · exact (s₂ s₁).elim
    · exact (s₁ s₂).elim
    · exact (spanCost_append_left ns₂ (fits ⟨Sum.inl x, h⟩ s₁)).symm
  | .liftBind a next, q, ns₁, ns₂, w₁, w₂, valid, fits, exact, ⟨.inr ⟨b, c⟩, h⟩ => by
    have root : w₁ (.inl ⟨⟩) ≤ ns₁.length := by
      by_cases zero : w₁ (.inl ⟨⟩) = 0
      · omega
      · have width := mt (valid (.inl ⟨⟩)).2 zero
        change drawWidth oracleRoles a ≠ 0 at width
        unfold drawWidth at width
        split_ifs at width with own
        · have bound := fits ⟨Sum.inl ⟨⟩, own.1⟩ own.2
          change 0 + w₁ (.inl ⟨⟩) ≤ _ at bound
          omega
        · exact absurd rfl width
    have child : (fun n : ChallengeNode oracleRoles (next b) =>
        spanPrice ns₁ (.liftBind a next) w₁ ⟨Sum.inr ⟨b, n.1⟩, n.2⟩) =
          spanPrice (ns₁.drop (w₁ (.inl ⟨⟩))) (next b) (fun k => w₁ (.inr ⟨b, k⟩)) :=
      funext (spanPrice_child_of_le root b)
    have rest := spanPrice_append (next b) (fun path => q ⟨b, path⟩)
      (ns₁.drop (w₁ (.inl ⟨⟩))) ns₂ (fun k => w₁ (.inr ⟨b, k⟩)) (fun path => w₂ ⟨b, path⟩)
      (fun k => valid (.inr ⟨b, k⟩)) (fun n single => by
        have bound := fits ⟨Sum.inr ⟨b, n.1⟩, n.2⟩ single
        change w₁ (.inl ⟨⟩) + spanOffset (next b) _ n.1 + w₁ (.inr ⟨b, n.1⟩) ≤ _ at bound
        rw [List.length_drop]
        omega)
      (fun path => by
        have total := exact ⟨b, path⟩
        change w₁ (.inl ⟨⟩) + spansOn (next b) _ path = _ at total
        rw [List.length_drop]
        omega) ⟨c, h⟩
    have target := spanPrice_child_of_le (ns := ns₁ ++ ns₂)
      (next := fun b => (next b).append fun path => q ⟨b, path⟩)
      (w := appendSpan (.liftBind a next) q w₁ w₂)
      (by rw [List.length_append]; exact Nat.le_add_right_of_le root) b ⟨c, h⟩
    have rootSpan : appendSpan (.liftBind a next) q w₁ w₂ (.inl ⟨⟩) = w₁ (.inl ⟨⟩) := rfl
    rw [appendSpan_child, rootSpan, List.drop_append_of_le_length root] at target
    rw [← child] at rest
    exact rest.trans target.symm

/-- **The span error of two protocols in sequence.** Let the rows `e₁` price `p` exactly at the
span map `w₁`, and let `e₂` be any rows with span maps `w₂` of the protocols that may follow. On
`p` followed by `q`, the error that combines `p`'s span errors from `e₁` with each suffix's span
errors from `e₂` is the span error of `e₁ ++ e₂` at the composed span map.

How to read it: `combineDraw` is the error of a composed certificate (`Checked.bind`), and the
right side is how the full verifier reads its errors from the ledger at a span map. Exactness is
needed: an unused row of `e₁` would shift every run of `q` onto it. At unit spans this is
`ledgerError_append`.
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
theorem spanLedgerError_append {e₁ e₂ : List Ledger.Full.Event} {p : OracleProtocolSpec}
    (q : FreeM.Path p → OracleProtocolSpec) {w₁ : SpanMap p}
    (w₂ : (path : FreeM.Path p) → SpanMap (q path)) (exact : SpanExactlyPricedBy e₁ p w₁) :
    combineDraw (m := fun _ => ℝ≥0∞) oracleRoles p q (spanLedgerError e₁ p w₁)
        (fun path => spanLedgerError e₂ (q path) (w₂ path)) =
      spanLedgerError (e₁ ++ e₂) (p.append q) (appendSpan p q w₁ w₂) := by
  funext c
  unfold spanLedgerError
  rw [ledgerNodes_append]
  exact spanPrice_append p q _ _ w₁ w₂ exact.priced.valid exact.priced.fits exact.exact c

end BinaryJoltQed.Piop.Composition.Full
