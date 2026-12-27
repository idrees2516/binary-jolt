import BinaryJoltQed.Piop.Ledger.Defs.Full.Events
import BinaryJoltQed.Piop.Router.Slots.Proofs.Certificates

/-!
# Pricing the challenges of a protocol by a ledger

The ledger lists the priced draws of the verifier in transcript order. A priced draw is a
challenge with more than one possible value. A challenge with a single value, such as a `Unit`
challenge, is deterministic: the verifier draws nothing there and the ledger has no row for it.

This file ties the challenge nodes of a protocol spec to the ledger by position. The `k`-th
priced draw on any path of the protocol takes the `k`-th node of the ledger. A protocol is priced
by a list of events when every priced draw has a node at its position. Its error per node is then
read off the ledger, and a deterministic challenge costs nothing.

## Main definitions

* `drawWidth`: one for a move that is a priced draw, zero otherwise.
* `challengeIndex`: the number of priced draws above a node on its path.
* `ledgerNodes`: the priced nodes of a list of events, in order.
* `PricedBy`: every priced draw of a protocol has a ledger node at its position.
* `ledgerError`: the error of each challenge, read from its ledger node.

## Main results

* `pricedBy_nil_iff`: the empty list prices exactly the protocols without priced draws.
* `pricedBy_done`: the empty protocol is priced by every list.
* `ledgerError_of_subsingleton`: a deterministic challenge costs nothing.
-/

noncomputable section

universe uA u

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor Interaction.TwoParty.Lens
open Router.Slots (Errors)
open scoped ENNReal

open Classical in
/-- **Whether a move uses a ledger row.** The width is one when the receiver moves and its move
has more than one possible value. Prover moves and single-valued challenges have width zero.

Read `drawWidth roles a` at the move `a`. `Move roles a` is the type of the receiver's value. A
subsingleton type means the draw is fixed, so it needs no row. This is the test that
`phasePosition` applies to a sampled protocol.
`crates/binary-jolt-verifier/src/grinding/coverage/bitz.rs::rows` -/
def drawWidth {P : PFunctor.{uA, u}} (roles : PFunctor.Lens P rolePoly.{u}) (a : P.A) : ℕ :=
  if owner roles a = .receiver ∧ ¬ Subsingleton (Move roles a) then 1 else 0

/-- **The position of a node among the priced draws of its path.** It counts the priced draws
strictly above the node. The first priced draw of every path has index zero.

Read `challengeIndex roles p n` by recursion on the node. At the root the count is zero. Below a
move, the count grows by the move's `drawWidth`. A single-valued challenge does not move the
count, so the next draw keeps its row. -/
def challengeIndex {P : PFunctor.{uA, u}} (roles : PFunctor.Lens P rolePoly.{u}) :
    (p : FreeM P PUnit.{u + 1}) → Interactive.Node p → ℕ
  | .pure _, n => n.elim
  | .liftBind _ _, .inl _ => 0
  | .liftBind a next, .inr ⟨b, n⟩ => drawWidth roles a + challengeIndex roles (next b) n

/-- The priced nodes of a list of full ledger events, in transcript order.
`crates/binary-jolt-verifier/src/grinding.rs::PhaseTable::from_statement_schedule` -/
def ledgerNodes (events : List Ledger.Full.Event) : List Ledger.Full.Node :=
  events.flatMap Ledger.Full.Event.nodes

/-- **The events price every draw of the protocol.** The `k`-th priced draw on every path has a
ledger node at position `k`. A single-valued challenge needs no node.

An active exchange cannot pass with an empty list: its first priced draw needs a node. A missing
or extra draw moves every later draw onto a node of another site. -/
def PricedBy (events : List Ledger.Full.Event) (p : OracleProtocolSpec) : Prop :=
  ∀ n : ChallengeNode oracleRoles p, ¬ Subsingleton ((challengeSpec oracleRoles p).Range n) →
    challengeIndex oracleRoles p n.1 < (ledgerNodes events).length

open Classical in
/-- **The error of each challenge, read from the ledger.** A priced draw takes the error of the
node at its position. A single-valued challenge has error zero: any guess of it is right, and the
verifier draws nothing. A priced draw past the end of the list takes error `⊤`. `PricedBy`
rules that out.
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
def ledgerError (events : List Ledger.Full.Event) (p : OracleProtocolSpec) : Errors p :=
  fun n => if Subsingleton ((challengeSpec oracleRoles p).Range n) then 0 else
    (((ledgerNodes events)[challengeIndex oracleRoles p n.1]?).map (·.charge.error)).getD ⊤

/-- **The empty list prices exactly the protocols without priced draws.** This is the check that
an add-on with an active exchange and no ledger row fails. -/
theorem pricedBy_nil_iff (p : OracleProtocolSpec) :
    PricedBy [] p ↔
      ∀ n : ChallengeNode oracleRoles p, Subsingleton ((challengeSpec oracleRoles p).Range n) := by
  simp only [PricedBy, ledgerNodes, List.flatMap_nil, List.length_nil, Nat.not_lt_zero,
    imp_false, not_not]

/-- The empty protocol has no challenge, so every list prices it. -/
theorem pricedBy_done (events : List Ledger.Full.Event) :
    PricedBy events OracleProtocolSpec.done :=
  fun n => (show PEmpty from n.val).elim

/-- **A single-valued challenge costs nothing**, whatever the ledger. -/
theorem ledgerError_of_subsingleton (events : List Ledger.Full.Event) {p : OracleProtocolSpec}
    {n : ChallengeNode oracleRoles p}
    (single : Subsingleton ((challengeSpec oracleRoles p).Range n)) :
    ledgerError events p n = 0 :=
  ite_eq_left single

end BinaryJoltQed.Piop.Composition.Full
