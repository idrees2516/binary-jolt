import BinaryJoltQed.Piop.Composition.Full.Interface.Offsets
import ArkLib.Interactive.Composition

/-!
# The ledger error of two protocols in sequence

A protocol priced by the rows `e₁`, followed by a protocol priced by the rows `e₂`, is priced by
`e₁ ++ e₂`. This holds when the first protocol uses all of its rows on every path
(`ExactlyPricedBy`). Then the first priced draw of the second protocol lands on the first node
of `e₂`.

The schedule uses this to add up the errors of its stages. Each stage's certificate reads its
errors from its own rows, and the whole verifier reads them from the full ledger.

## Exact pricing

`PricedBy` only asks that each priced draw has a node. A stage that takes fewer priced draws
than its rows have nodes would shift every later stage onto the wrong nodes. So composition
needs exact pricing: every complete path takes exactly as many priced draws (`drawsOn`) as the
rows have nodes. A single-valued challenge is not a priced draw and uses no row.

## Main results

* `ledgerError_append`: the combined error of two protocols in sequence, the first exactly
  priced, is the ledger error of the concatenated rows.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor Interaction.TwoParty.Lens
open Router.Slots (Errors)
open scoped ENNReal

open Classical in
/-- The error family of a list of nodes on a protocol. It is `ledgerError` with the events
replaced by their nodes. -/
private def errorsAt (ns : List Ledger.Full.Node) (p : OracleProtocolSpec) : Errors p :=
  fun n => if Subsingleton ((challengeSpec oracleRoles p).Range n) then 0 else
    ((ns[challengeIndex oracleRoles p n.1]?).map (·.charge.error)).getD ⊤

/-- Below a move, the errors read from a node list are those of the list without the move's
own row. -/
private theorem errorsAt_child (ns : List Ledger.Full.Node) {a : OraclePoly.A}
    {next : OraclePoly.B a → OracleProtocolSpec} (b : OraclePoly.B a)
    (c : Interactive.Node (next b)) (h : owner oracleRoles (c.position (next b)) = .receiver) :
    errorsAt ns (.liftBind a next) ⟨Sum.inr ⟨b, c⟩, h⟩ =
      errorsAt (ns.drop (drawWidth oracleRoles a)) (next b) ⟨c, h⟩ := by
  unfold errorsAt
  rw [List.getElem?_drop]
  rfl

/-- **The combined error at a node list.** This is `ledgerError_append` with the rows replaced
by their nodes, proved by recursion on the first protocol. -/
private theorem errorsAt_append :
    (p : OracleProtocolSpec) → (q : FreeM.Path p → OracleProtocolSpec) →
    (ns₁ ns₂ : List Ledger.Full.Node) →
    (∀ n : ChallengeNode oracleRoles p, ¬ Subsingleton ((challengeSpec oracleRoles p).Range n) →
      challengeIndex oracleRoles p n.1 < ns₁.length) →
    (∀ path : FreeM.Path p, drawsOn oracleRoles p path = ns₁.length) →
    ∀ c, combineDraw (m := fun _ => ℝ≥0∞) oracleRoles p q (errorsAt ns₁ p)
      (fun path => errorsAt ns₂ (q path)) c = errorsAt (ns₁ ++ ns₂) (p.append q) c
  | .pure _, q, ns₁, ns₂, _, exact, c => by
    have empty : ns₁ = [] := List.eq_nil_of_length_eq_zero (exact ⟨⟩).symm
    subst empty
    rfl
  | .liftBind a next, q, ns₁, ns₂, priced, _, ⟨.inl x, h⟩ => by
    show errorsAt ns₁ (.liftBind a next) ⟨Sum.inl x, h⟩ =
      errorsAt (ns₁ ++ ns₂) ((FreeM.liftBind a next).append q) ⟨Sum.inl x, h⟩
    unfold errorsAt
    split_ifs with s₁ s₂ s₂
    · rfl
    · exact (s₂ s₁).elim
    · exact (s₁ s₂).elim
    · exact congrArg (fun o => (Option.map (·.charge.error) o).getD ⊤)
        (List.getElem?_append_left (priced ⟨Sum.inl x, h⟩ s₁)).symm
  | .liftBind a next, q, ns₁, ns₂, priced, exact, ⟨.inr ⟨b, c⟩, h⟩ => by
    have width : drawWidth oracleRoles a ≤ ns₁.length := by
      unfold drawWidth
      split_ifs with w
      · exact priced ⟨Sum.inl ⟨⟩, w.1⟩ w.2
      · exact Nat.zero_le _
    have child : (fun n : ChallengeNode oracleRoles (next b) =>
        errorsAt ns₁ (.liftBind a next) ⟨Sum.inr ⟨b, n.1⟩, n.2⟩) =
          errorsAt (ns₁.drop (drawWidth oracleRoles a)) (next b) :=
      funext fun n => errorsAt_child ns₁ b n.1 n.2
    have rest := errorsAt_append (next b) (fun path => q ⟨b, path⟩)
      (ns₁.drop (drawWidth oracleRoles a)) ns₂ (fun n single => by
        have bound := priced ⟨Sum.inr ⟨b, n.1⟩, n.2⟩ single
        change drawWidth oracleRoles a + challengeIndex oracleRoles (next b) n.1 < _ at bound
        rw [List.length_drop]
        omega)
      (fun path => by
        have total := exact ⟨b, path⟩
        change drawWidth oracleRoles a + drawsOn oracleRoles (next b) path = _ at total
        rw [List.length_drop]
        omega) ⟨c, h⟩
    have target := errorsAt_child (ns₁ ++ ns₂)
      (next := fun b => (next b).append fun path => q ⟨b, path⟩) b c h
    rw [List.drop_append_of_le_length width] at target
    rw [← child] at rest
    exact rest.trans target.symm

/-- **The ledger error of two protocols in sequence.** Let the rows `e₁` price `p` exactly,
and let `e₂` be any rows. On the protocol `p` followed by `q`, the error that combines `p`'s
errors from `e₁` with each suffix's errors from `e₂` is the error read from `e₁ ++ e₂`.

How to read it: `combineDraw` is the error of a composed certificate (`Checked.bind`). The
right side is how the full verifier reads its errors from the full ledger (`Host.error`).
Exact pricing is needed: an unused row of `e₁` would shift every draw of `q` onto it.
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
theorem ledgerError_append {e₁ e₂ : List Ledger.Full.Event} {p : OracleProtocolSpec}
    (q : FreeM.Path p → OracleProtocolSpec) (exact : ExactlyPricedBy e₁ p) :
    combineDraw (m := fun _ => ℝ≥0∞) oracleRoles p q (ledgerError e₁ p)
        (fun path => ledgerError e₂ (q path)) =
      ledgerError (e₁ ++ e₂) (p.append q) := by
  funext c
  change _ = errorsAt (ledgerNodes (e₁ ++ e₂)) (p.append q) c
  rw [ledgerNodes_append]
  exact errorsAt_append p q _ _ exact.priced exact.exact c

end BinaryJoltQed.Piop.Composition.Full
