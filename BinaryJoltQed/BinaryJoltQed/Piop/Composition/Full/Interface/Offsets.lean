import BinaryJoltQed.Piop.Composition.Full.Interface.Pricing

/-!
# Prices of a protocol run after another

The verifier is a sequence of segments: the host's stages and the add-ons' exchanges. Each segment
has its own ledger rows, and the ledger is the rows of the segments in order. This file shows
that pricing each segment by its own rows prices the whole protocol by the whole ledger.

The condition is exact consumption. Every path of the first segment must take exactly as many
priced draws as its rows have nodes. Then the second segment's draws start right after the first
segment's rows. Each challenge of the second segment then takes the same price from the whole
ledger as from its own rows. Without exact consumption, an unused row would shift every later
draw onto a row of another site.

## Main definitions

* `drawsOn`: the number of priced draws on a path.
* `ExactlyPricedBy`: the rows price the protocol, and every path uses all of them.
* `appendAll`: a list of segments run one after another.

## Main results

* `challengeIndex_appendJoin_left`, `challengeIndex_appendJoin_right`: positions in a protocol run
  after another.
* `pricedBy_append`, `pricedBy_appendAll`: segment prices give a price of the whole protocol.
* `ledgerError_append_left`, `ledgerError_append_right`: each segment's local price is its
  global price.
-/

noncomputable section

universe uA u

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor Interaction.TwoParty.Lens

/-- **The number of priced draws on a path.** Each move adds its `drawWidth`.

Read `drawsOn roles p path` by recursion on the path. A finished protocol has none. -/
def drawsOn {P : PFunctor.{uA, u}} (roles : PFunctor.Lens P rolePoly.{u}) :
    (p : FreeM P PUnit.{u + 1}) → FreeM.Path p → ℕ
  | .pure _, _ => 0
  | .liftBind a next, ⟨b, path⟩ => drawWidth roles a + drawsOn roles (next b) path

section Append

variable {P : PFunctor.{uA, u}} (roles : PFunctor.Lens P rolePoly.{u})

/-- **A node of the first protocol keeps its position** when another protocol follows. -/
theorem challengeIndex_appendJoin_left :
    (p : FreeM P PUnit.{u + 1}) → (q : FreeM.Path p → FreeM P PUnit.{u + 1}) →
    (n : Interactive.Node p) →
    challengeIndex roles (p.append q) (Node.appendJoin p q (.inl n)) = challengeIndex roles p n
  | .pure _, _, n => n.elim
  | .liftBind _ _, _, .inl _ => rfl
  | .liftBind a next, q, .inr ⟨b, m⟩ =>
    congrArg (drawWidth roles a + ·)
      (challengeIndex_appendJoin_left (next b) (fun path => q ⟨b, path⟩) m)

/-- **A node of the second protocol moves by the draws of the first.** After the path `path` of
the first protocol, the node's position is the draws on `path` plus its own position. -/
theorem challengeIndex_appendJoin_right :
    (p : FreeM P PUnit.{u + 1}) → (q : FreeM.Path p → FreeM P PUnit.{u + 1}) →
    (path : FreeM.Path p) → (n : Interactive.Node (q path)) →
    challengeIndex roles (p.append q) (Node.appendJoin p q (.inr ⟨path, n⟩)) =
      drawsOn roles p path + challengeIndex roles (q path) n
  | .pure _, _, ⟨⟩, _ => (Nat.zero_add _).symm
  | .liftBind a next, q, ⟨b, path⟩, n => by
    change drawWidth roles a + challengeIndex roles _ _ =
      drawWidth roles a + drawsOn roles (next b) path + _
    rw [challengeIndex_appendJoin_right (next b) (fun path => q ⟨b, path⟩) path n, Nat.add_assoc]

end Append

/-- **The rows price the protocol and every path uses all of them.** This is exact consumption:
a segment followed by others must leave no row unused, or the next segment's draws would read the
wrong rows. -/
structure ExactlyPricedBy (events : List Ledger.Full.Event) (p : OracleProtocolSpec) : Prop where
  /-- Each priced draw has a row at its position. -/
  priced : PricedBy events p
  /-- Every path takes one priced draw per row node. -/
  exact : ∀ path : FreeM.Path p, drawsOn oracleRoles p path = (ledgerNodes events).length

/-- The ledger nodes of two lists of events are the nodes of the first, then of the second. -/
theorem ledgerNodes_append (e₁ e₂ : List Ledger.Full.Event) :
    ledgerNodes (e₁ ++ e₂) = ledgerNodes e₁ ++ ledgerNodes e₂ :=
  List.flatMap_append

section Split

variable {p : OracleProtocolSpec} {q : FreeM.Path p → OracleProtocolSpec}

/-- A node of the appended protocol that splits into the first protocol has its move. -/
theorem position_of_split_left {n : Interactive.Node (p.append q)} {m : Interactive.Node p}
    (split : Node.appendSplit p q n = .inl m) : n.position (p.append q) = m.position p := by
  rw [Node.position_appendSplit, split]
  rfl

/-- A node of the appended protocol that splits into the second protocol has its move. -/
theorem position_of_split_right {n : Interactive.Node (p.append q)} {path : FreeM.Path p}
    {m : Interactive.Node (q path)} (split : Node.appendSplit p q n = .inr ⟨path, m⟩) :
    n.position (p.append q) = m.position (q path) := by
  rw [Node.position_appendSplit, split]
  rfl

/-- A split node of the first protocol is a challenge node there. -/
theorem owner_of_split_left (n : ChallengeNode oracleRoles (p.append q)) {m : Interactive.Node p}
    (split : Node.appendSplit p q n.1 = .inl m) : owner oracleRoles (m.position p) = .receiver :=
  (position_of_split_left split) ▸ n.2

/-- A split node of the second protocol is a challenge node there. -/
theorem owner_of_split_right (n : ChallengeNode oracleRoles (p.append q)) {path : FreeM.Path p}
    {m : Interactive.Node (q path)} (split : Node.appendSplit p q n.1 = .inr ⟨path, m⟩) :
    owner oracleRoles (m.position (q path)) = .receiver :=
  (position_of_split_right split) ▸ n.2

end Split

/-- **Segment prices give a price of the whole protocol.** The first segment uses all its rows
on every path, and each continuation is priced by the next rows. Then the concatenated rows
price the appended protocol. -/
theorem pricedBy_append {e₁ e₂ : List Ledger.Full.Event} {p : OracleProtocolSpec}
    {q : FreeM.Path p → OracleProtocolSpec} (first : ExactlyPricedBy e₁ p)
    (rest : ∀ path, PricedBy e₂ (q path)) : PricedBy (e₁ ++ e₂) (p.append q) := by
  intro n draw
  rw [ledgerNodes_append, List.length_append]
  rcases split : Node.appendSplit p q n.1 with m | ⟨path, m⟩
  · have joined : n.1 = Node.appendJoin p q (.inl m) := by
      rw [← split, Node.appendJoin_appendSplit]
    have bound := first.priced ⟨m, owner_of_split_left n split⟩
      (by change ¬ Subsingleton (Move oracleRoles _); rwa [← position_of_split_left split])
    rw [joined, challengeIndex_appendJoin_left]
    dsimp only at bound
    omega
  · have joined : n.1 = Node.appendJoin p q (.inr ⟨path, m⟩) := by
      rw [← split, Node.appendJoin_appendSplit]
    have bound := rest path ⟨m, owner_of_split_right n split⟩
      (by change ¬ Subsingleton (Move oracleRoles _); rwa [← position_of_split_right split])
    rw [joined, challengeIndex_appendJoin_right, first.exact path]
    dsimp only at bound
    omega

/-- **A draw of the first segment keeps its local price** in the whole ledger. -/
theorem ledgerError_append_left {e₁ e₂ : List Ledger.Full.Event} {p : OracleProtocolSpec}
    {q : FreeM.Path p → OracleProtocolSpec} (priced : PricedBy e₁ p)
    (n : ChallengeNode oracleRoles (p.append q)) (m : ChallengeNode oracleRoles p)
    (split : Node.appendSplit p q n.1 = .inl m.1) :
    ledgerError (e₁ ++ e₂) (p.append q) n = ledgerError e₁ p m := by
  have range : (challengeSpec oracleRoles (p.append q)).Range n =
      (challengeSpec oracleRoles p).Range m :=
    congrArg (Move oracleRoles) (position_of_split_left split)
  have joined : n.1 = Node.appendJoin p q (.inl m.1) := by
    rw [← split, Node.appendJoin_appendSplit]
  unfold ledgerError
  by_cases single : Subsingleton ((challengeSpec oracleRoles p).Range m)
  · rw [ite_eq_left (range ▸ single), ite_eq_left single]
  · rw [ite_eq_right (by rwa [range]), ite_eq_right single, joined, challengeIndex_appendJoin_left,
      ledgerNodes_append, List.getElem?_append_left (priced m single)]

/-- **A draw of the second segment keeps its local price** in the whole ledger, when the first
segment uses exactly its rows. Its global position is the first segment's node count plus its
local position. -/
theorem ledgerError_append_right {e₁ e₂ : List Ledger.Full.Event} {p : OracleProtocolSpec}
    {q : FreeM.Path p → OracleProtocolSpec}
    (exact : ∀ path, drawsOn oracleRoles p path = (ledgerNodes e₁).length)
    (n : ChallengeNode oracleRoles (p.append q)) (path : FreeM.Path p)
    (m : ChallengeNode oracleRoles (q path)) (split : Node.appendSplit p q n.1 = .inr ⟨path, m.1⟩) :
    ledgerError (e₁ ++ e₂) (p.append q) n = ledgerError e₂ (q path) m := by
  have range : (challengeSpec oracleRoles (p.append q)).Range n =
      (challengeSpec oracleRoles (q path)).Range m :=
    congrArg (Move oracleRoles) (position_of_split_right split)
  have joined : n.1 = Node.appendJoin p q (.inr ⟨path, m.1⟩) := by
    rw [← split, Node.appendJoin_appendSplit]
  unfold ledgerError
  by_cases single : Subsingleton ((challengeSpec oracleRoles (q path)).Range m)
  · rw [ite_eq_left (range ▸ single), ite_eq_left single]
  · rw [ite_eq_right (by rwa [range]), ite_eq_right single, joined, challengeIndex_appendJoin_right,
      exact path, ledgerNodes_append, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]

/-! ### A list of segments -/

/-- **Segments run one after another, then a rest.** Each segment is a protocol spec. -/
def appendAll : List OracleProtocolSpec → OracleProtocolSpec → OracleProtocolSpec
  | [], rest => rest
  | p :: ps, rest => p.append fun _ => appendAll ps rest

/-- **Exactly priced segments price the whole protocol** by their rows in order. Each segment
uses exactly its own rows, and the rest is priced by the rows after them. -/
theorem pricedBy_appendAll (rest : OracleProtocolSpec) (tail : List Ledger.Full.Event)
    (priced : PricedBy tail rest) :
    ∀ segments : List (List Ledger.Full.Event × OracleProtocolSpec),
      (∀ x ∈ segments, ExactlyPricedBy x.1 x.2) →
      PricedBy (segments.flatMap Prod.fst ++ tail) (appendAll (segments.map Prod.snd) rest)
  | [], _ => priced
  | x :: xs, exact => by
    rw [List.flatMap_cons, List.append_assoc]
    exact pricedBy_append (exact x (List.mem_cons_self ..))
      fun _ => pricedBy_appendAll rest tail priced xs
        fun y hy => exact y (List.mem_cons_of_mem _ hy)

end BinaryJoltQed.Piop.Composition.Full
