import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.Family

/-!
# The link members of a ported family

A Keccak partition or an Xbigint class does not end with its four record members. Rust appends
the family's late link members after them, inside the same family. This file states those
members and the family that carries them.

## What Rust does

Rust plans a family's record members, then its link members, and runs them in that order
(`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/geometry.rs::FamilyPlan::new`;
`geometry.rs::port_schedule`). The full member list is:

* Keccak partition: `PortAccess`, `PortWrite`, `PortBounds`, `PortOneHot`, then `LinkAddr`.
* Xbigint class: `PortAccess`, `PortWrite`, `PortBounds`, `PortOneHot`, then `LinkAddr` and
  `LinkWeights`.

The kind of link follows the family's kind
(`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/late.rs::LateInputs::links`).
A Keccak family takes the router's flag link, with no weight. An Xbigint class takes the
router's class link and its weight $w_c$. A straddle family has no link.

*Draws.* `LinkAddr` takes its coefficients from the router's link draws
(`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::FamilyEnd::at`, `:123-126`).
`LinkWeights` binds every coefficient to one (`batch/links.rs::link_weights`).
So neither link member reads a parameter draw of the family. The router draws the link before
the batch, so the model reads the link members from the statement.

*Targets.* `LinkAddr`'s target is Keccak's bound address share or a class's $z_{{\rm link},c}$.
`LinkWeights`'s target is $w_c$ (`late.rs::LateInputs::links`, `:90`, `:97`).

*Terminals.* A link member's openings index the family's one endpoint
(`geometry.rs::FamilyPlan::index_openings`). So its terminal reads the block of the
family's first member, and it sends no fields of its own.

*Degrees.* The ledger charges each link member's degrees after the record members' degrees
(`geometry.rs::port_schedule`).

## How the Lean reads it

A `LinkMember` is one link member: its round degrees, and its member and target as functions
of the statement. The member also takes the family's first member index, where its terminal
reads the endpoint. Its shape sends no outputs and does not defer.

`PortedFamily.withLinks` appends link members after `PortBounds` and `PortOneHot`. The family's
contract then lists every member, so each later family's first member index counts them.
`keccakLinks` and `bigintLinks` give the two link lists in Rust's order. Their degrees and
terminal laws belong to the Keccak and Xbigint link developments, not to this file.

## Main definitions

* `LinkMember`, `LinkMember.claim`: one link member and its hosted claim.
* `linkClaims`, `linkDegrees`: the claims and the ledger degrees of a list of link members.
* `PortedFamily.withLinks`: a ported family followed by its link members.
* `keccakLinks`, `bigintLinks`: the link members of each family kind.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript
open BinaryJoltQed.Piop.Hosted (HostedMember MemberShape)

variable {O : OracleBundle} {S : Type}

/-- **One late link member of a ported family**: `LinkAddr` or `LinkWeights`.

How to read it. `degrees` are the member's round degrees over its window of `windowLength`
rounds. `member` is its summand, honest sends and terminal. It takes the statement and the
family's first member index, since its terminal reads the family's endpoint there. `target`
is its claimed sum. Neither takes the family's draws: the router drew the link earlier.

The shape has no outputs, since only the family's first member sends fields. It does not
defer, since the batch rejects a deferred terminal.

`reduce/ports/batch/links.rs::PortFamily::link_members` -/
structure LinkMember (O : OracleBundle) (S : Type) where
  /-- The number of rounds of the member's window. -/
  windowLength : ℕ
  /-- The degree bound of each round of the window. -/
  degrees : Fin windowLength → ℕ
  /-- Every round has positive degree. -/
  degrees_pos : ∀ round, 0 < degrees round
  /-- The member, which reads the family's endpoint at the given first member index. -/
  member : S → ℕ → HostedMember O ⟨windowLength, degrees, degrees_pos, 0, false⟩
  /-- The member's claimed sum: an address share, $z_{{\rm link},c}$ or $w_c$. -/
  target : S → F128

namespace LinkMember

variable (link : LinkMember O S)

/-- The shape of a link member: its window and degrees, no outputs, and no deferral. -/
abbrev shape : MemberShape :=
  ⟨link.windowLength, link.degrees, link.degrees_pos, 0, false⟩

/-- The hosted claim of a link member, with the family's first member index `first`. -/
def claim (statement : S) (first : ℕ) : HostedClaim O :=
  ⟨link.shape, link.member statement first, link.target statement⟩

end LinkMember

/-- The hosted claims of a list of link members, in list order. -/
def linkClaims (links : List (LinkMember O S)) (statement : S) (first : ℕ) :
    List (HostedClaim O) :=
  links.map fun link => link.claim statement first

/-- The link claims have the link members' shapes. -/
theorem linkClaims_shapes (links : List (LinkMember O S)) (statement : S) (first : ℕ) :
    claimShapes (linkClaims links statement first) = links.map LinkMember.shape := by
  simp only [claimShapes, linkClaims, List.map_map]
  rfl

/-- **The ledger degrees of link members**: each member's round degrees as a list, in order.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/geometry.rs::port_schedule` -/
def linkDegrees (links : List (LinkMember O S)) : List (List ℕ) :=
  links.map fun link => List.ofFn link.degrees

/-- **A ported family followed by its link members.** The draws, the record members and the
residual are those of `family`. The members after the write member are `PortBounds`,
`PortOneHot`, then `links` in order.

How to read it. The link members see the statement and the first member index only. So they
never read $\mu'$ or any other draw of the family.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/geometry.rs::FamilyPlan::new` -/
def PortedFamily.withLinks (family : PortedFamily O S) (links : List (LinkMember O S)) :
    PortedFamily O S :=
  { family with
    afterShapes := family.afterShapes ++ links.map LinkMember.shape
    after := fun statement slice first =>
      family.after statement slice first ++ linkClaims links statement first
    after_shapes := fun statement slice first => by
      rw [claimShapes, List.map_append, ← claimShapes, ← claimShapes, family.after_shapes,
        linkClaims_shapes] }

/-- **The link members of a Keccak partition**: `LinkAddr` alone, from the router's flag link.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/late.rs::LateInputs::links` -/
def keccakLinks (address : LinkMember O S) : List (LinkMember O S) :=
  [address]

/-- **The link members of an Xbigint class**: `LinkAddr`, then `LinkWeights` with target $w_c$.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/late.rs::LateInputs::links`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/geometry.rs::FamilyPlan::new` -/
def bigintLinks (address weights : LinkMember O S) : List (LinkMember O S) :=
  [address, weights]

end BinaryJoltQed.Piop.Reduce.Ports.Ported
