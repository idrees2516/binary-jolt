import ArkLib.Interactive.Choreo.Repeat
import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.ProductExchanges

/-!
# Exact pricing by the number of ledger nodes

Exact pricing (`ExactlyPricedBy`) reads only how many ledger nodes the rows have
(`ExactlyPricedBy.of_length_eq`). So a protocol built from challenges, prover messages, runs
one after another and repetitions is exactly priced by any rows with the right number of nodes.
This file gives that number for each way of building a protocol.

## Main definitions

* `PricedByNodeCount`: every row list with `k` ledger nodes prices the protocol exactly.
* `unitRows`: a row list with `n` nodes, one per plain draw.

## Main results

* `drawsOn_append`: the draws on a path of a composed protocol are the draws of its two parts.
* `ExactlyPricedBy.append`: exactly priced parts price the protocols run one after another.
* `exactlyPricedBy_repeat`: exactly priced copies price a repetition, rows in order.
* `PricedByNodeCount.challenge`, `PricedByNodeCount.message`, `PricedByNodeCount.append`,
  `PricedByNodeCount.repeat`: the node count of each construction.
-/

noncomputable section

universe uA u

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor Interaction.TwoParty.Lens

/-! ### Protocols run one after another -/

/-- **The draws on a path of a composed protocol are the draws of its parts.** A path of
`p.append q` splits into a path of `p` and a path of the `q` that follows it. Its priced draws
are those of the two parts, added. -/
theorem drawsOn_append {P : PFunctor.{uA, u}} (roles : PFunctor.Lens P rolePoly.{u}) :
    (p : FreeM P PUnit.{u + 1}) → (q : FreeM.Path p → FreeM P PUnit.{u + 1}) →
    (path : FreeM.Path (p.append q)) →
    drawsOn roles (p.append q) path =
      drawsOn roles p (FreeM.Path.split p q path).1 +
        drawsOn roles (q (FreeM.Path.split p q path).1) (FreeM.Path.split p q path).2
  | .pure _, _, _ => (Nat.zero_add _).symm
  | .liftBind a next, q, ⟨b, path⟩ => by
    have rest := drawsOn_append roles (next b) (fun path => q ⟨b, path⟩) path
    change drawWidth roles a + drawsOn roles ((next b).append fun path => q ⟨b, path⟩) path =
      drawWidth roles a +
        drawsOn roles (next b) (FreeM.Path.split (next b) (fun path => q ⟨b, path⟩) path).1 +
        drawsOn roles (q ⟨b, (FreeM.Path.split (next b) (fun path => q ⟨b, path⟩) path).1⟩)
          (FreeM.Path.split (next b) (fun path => q ⟨b, path⟩) path).2
    rw [rest, Nat.add_assoc]

/-- **Exactly priced parts price the protocols run one after another.** The rows `e₁` price `p`
exactly. The rows `e₂` price every protocol `q path` that may follow it. Then `e₁ ++ e₂` price
`p` followed by `q` exactly.

The second premise covers every path of `p`, since the protocol that follows may depend on it. -/
theorem ExactlyPricedBy.append {e₁ e₂ : List Ledger.Full.Event} {p : OracleProtocolSpec}
    {q : FreeM.Path p → OracleProtocolSpec} (first : ExactlyPricedBy e₁ p)
    (rest : ∀ path, ExactlyPricedBy e₂ (q path)) : ExactlyPricedBy (e₁ ++ e₂) (p.append q) where
  priced := pricedBy_append first fun path => (rest path).priced
  exact path := by
    rw [drawsOn_append, first.exact, (rest _).exact, ledgerNodes_append, List.length_append]

/-- **Exactly priced copies price a repetition.** Copy `i < n` of the protocol, `p i`, is exactly
priced by `rows i`. The protocol `q` that follows is exactly priced by `e`. Then the rows of the
copies in order, followed by `e`, price the repetition of `n` copies exactly.

Read `Choreo.repeatProtocolSpec p n q` as `p 0`, then `p 1`, up to `p (n - 1)`, then `q`. -/
theorem exactlyPricedBy_repeat (p : ℕ → OracleProtocolSpec)
    (rows : ℕ → List Ledger.Full.Event) :
    ∀ (n : ℕ), (∀ i < n, ExactlyPricedBy (rows i) (p i)) →
      ∀ {e : List Ledger.Full.Event} {q : OracleProtocolSpec}, ExactlyPricedBy e q →
        ExactlyPricedBy ((List.range n).flatMap rows ++ e) (Choreo.repeatProtocolSpec p n q)
  | 0, _, _, _, h => by simpa using h
  | n + 1, each, _, _, h => by
    have step := exactlyPricedBy_repeat p rows n (fun i lt => each i (by omega))
      (ExactlyPricedBy.append (each n (by omega)) fun _ => h)
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc]
    exact step

/-! ### Pricing by the number of nodes -/

/-- **Any rows with `k` ledger nodes price the protocol exactly.** Every path of `p` takes `k`
priced draws, and every row list with `k` nodes prices each of them. -/
def PricedByNodeCount (k : ℕ) (p : OracleProtocolSpec) : Prop :=
  ∀ e : List Ledger.Full.Event, (ledgerNodes e).length = k → ExactlyPricedBy e p

/-- **A row list with `n` nodes**: `n` plain draws of one coefficient each. It stands in for
any rows with `n` nodes. -/
def unitRows (n : ℕ) : List Ledger.Full.Event :=
  (List.replicate n 1).flatMap (Ledger.Full.plainLinear .bigintGathers)

/-- `unitRows n` has `n` nodes. -/
theorem length_ledgerNodes_unitRows (n : ℕ) : (ledgerNodes (unitRows n)).length = n := by
  rw [unitRows, length_ledgerNodes_plainRun _ _ fun m mem => by
    rw [List.eq_of_mem_replicate mem]; exact one_ne_zero, List.length_replicate]

namespace PricedByNodeCount

/-- **Exactly priced rows give the node count.** If `e` prices `p` exactly, then any rows with
as many nodes as `e` do. -/
theorem of_exactlyPricedBy {e : List Ledger.Full.Event} {p : OracleProtocolSpec}
    (h : ExactlyPricedBy e p) : PricedByNodeCount (ledgerNodes e).length p :=
  fun _ same => h.of_length_eq same.symm

/-- **The empty protocol takes no node.** -/
theorem done : PricedByNodeCount 0 OracleProtocolSpec.done :=
  fun _ zero => exactlyPricedBy_done.of_length_eq (by rw [zero]; rfl)

/-- **A prover message takes no node.** Each continuation takes `k` nodes, so the message
followed by it takes `k`. -/
theorem message {X : Type} {rest : X → OracleProtocolSpec} {k : ℕ}
    (h : ∀ x, PricedByNodeCount k (rest x)) :
    PricedByNodeCount k (OracleProtocolSpec.message X rest) :=
  fun e count => ExactlyPricedBy.message fun x => h x e count

/-- **A challenge with more than one value takes one node.** The challenge followed by a protocol
of `k` nodes takes `k + 1`.

The premise `many` is needed: a challenge with one value draws nothing and takes no node. -/
theorem challenge {C : Type} {rest : OracleProtocolSpec} {k : ℕ} (many : ¬ Subsingleton C)
    (h : PricedByNodeCount k rest) :
    PricedByNodeCount (k + 1) (OracleProtocolSpec.challenge C rest) := by
  intro e count
  have width : (ledgerNodes (unitRows 1)).length =
      drawWidth oracleRoles (OraclePos.challenge C) := by
    rw [length_ledgerNodes_unitRows, drawWidth_challenge, ite_eq_right many]
  refine (ExactlyPricedBy.challenge width
    (h (unitRows k) (length_ledgerNodes_unitRows k))).of_length_eq ?_
  rw [ledgerNodes_append, List.length_append, length_ledgerNodes_unitRows,
    length_ledgerNodes_unitRows, count, Nat.add_comm]

/-- **Node counts add when protocols run one after another.** `p` takes `k₁` nodes and every
protocol that may follow it takes `k₂`. Then `p` followed by `q` takes `k₁ + k₂`. -/
theorem append {p : OracleProtocolSpec} {q : FreeM.Path p → OracleProtocolSpec} {k₁ k₂ : ℕ}
    (first : PricedByNodeCount k₁ p) (rest : ∀ path, PricedByNodeCount k₂ (q path)) :
    PricedByNodeCount (k₁ + k₂) (p.append q) := by
  intro e count
  refine (ExactlyPricedBy.append (first (unitRows k₁) (length_ledgerNodes_unitRows k₁))
    fun path => rest path (unitRows k₂) (length_ledgerNodes_unitRows k₂)).of_length_eq ?_
  rw [ledgerNodes_append, List.length_append, length_ledgerNodes_unitRows,
    length_ledgerNodes_unitRows, count]

/-- **A repetition takes the nodes of its copies and of what follows.** Each copy takes `k`
nodes and `q` takes `m`. Then `n` copies followed by `q` take `n * k + m`. -/
theorem «repeat» {p : ℕ → OracleProtocolSpec} {k : ℕ} (each : ∀ i, PricedByNodeCount k (p i)) :
    ∀ (n : ℕ) {m : ℕ} {q : OracleProtocolSpec}, PricedByNodeCount m q →
      PricedByNodeCount (n * k + m) (Choreo.repeatProtocolSpec p n q)
  | 0, m, q, last => by
    rw [Nat.zero_mul, Nat.zero_add]
    exact last
  | n + 1, m, q, last => by
    have step := PricedByNodeCount.repeat each n (append (each n) fun _ => last)
    rw [show (n + 1) * k + m = n * k + (k + m) by rw [Nat.succ_mul]; omega]
    exact step

end PricedByNodeCount

end BinaryJoltQed.Piop.Composition.Full
