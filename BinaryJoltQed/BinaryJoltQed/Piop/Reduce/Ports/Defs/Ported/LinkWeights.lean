import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.LinkMembers
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Degrees

/-!
# The `LinkWeights` member of an Xbigint class

An Xbigint class ends with two link members: `LinkAddr`, then `LinkWeights`. This file states
`LinkWeights` as Rust plans it, with its summand, its terminal and its round degrees.
`Link/Address.lean` states `LinkAddr` (`linkAddressMember`), and `bigintAddressLinks` builds the
whole list from the two members' reads.

## What Rust does

`LinkWeights` sums one product over the class's records $g$:
$$\sum_g E(g)\,\mathrm{live}(g)\,\prod_u \Phi_{r_3,u}(g),$$
which must equal the sent weight $w_c = W_c(r_3)$.
Here $E(g) = \mathrm{eq}(r_{{\rm link},c}, g)$ is the equality column at the class link's record
point. $\mathrm{live}$ is the class's public tile. $\Phi_{r_3,u}$ reads digit $u$ of the cycle
pointer at the link cycle point $r_3$
(`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/links.rs::plan_link_weights`). Every
coefficient is one
(`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/links.rs::link_weights`).

The member uses no lane coordinate, so its window is the record coordinates. Its one product has
two factors before the cycle digits, so each round has degree two plus the number of cycle digits
(`crates/binary-jolt-verifier/src/stages/reduce/ports/builder.rs::Builder::finish`;
`crates/binary-jolt-verifier/src/stages/link/record.rs::RecordCheck::scoped_degrees`).

## How the Lean reads it

`ClassLinkReads` collects what the member reads: the link's record point and target from the
statement, the tile, the cycle digits at $r_3$ on each record, and their readers at the family's
endpoint. The family's descriptor carries no reads at $r_3$: its cycle endpoints are $r_4$ and
$r_5$ only. So the $r_3$ digits enter here.

## Main definitions

* `ClassLinkReads`: the reads of an Xbigint class's `LinkWeights` member.
* `linkWeightsDegree`: its round degree.
* `ClassLinkReads.summand`, `ClassLinkReads.terminal`: its summand and its terminal.
* `linkWeightsMember`: the member.
* `bigintClassLinks`: an Xbigint class's link list, given its `LinkAddr` member.

## Main statements

* `degreeOf_linkWeightsSummand_le`: the summand fits the round degree.
* `linkDegrees_linkWeightsMember`: the ledger charges `LinkWeights` its round degree on every
  record round.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript MvPolynomial
open BinaryJoltQed.Piop.Hosted (HostedMember HostView)

variable {O : OracleBundle} {S : Type}

/-- **What an Xbigint class's `LinkWeights` member reads.**

How to read it. `recordBits` is the class's record exponent $m_P$. `linkPoint` is the class
link's record point $r_{{\rm link},c}$, which the router drew. `tile` is the class's public live
tile. `cycle data u g` is digit `u` of record `g`'s cycle pointer, read at $r_3$.
`cycleValue endpoint u` is that digit's reader at the family's endpoint. `weight` is the sent
weight $w_c$, the member's target.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/links.rs::plan_link_weights` -/
structure ClassLinkReads (O : OracleBundle) (S : Type) (recordBits : ℕ) where
  /-- The number of digits of the cycle pointer. -/
  cycleChunks : ℕ
  /-- The class link's record point $r_{{\rm link},c}$. -/
  linkPoint : S → Fin recordBits → F128
  /-- The class's public live tile. -/
  tile : Vertex recordBits → F128
  /-- Digit `u` of each record's cycle pointer, read at $r_3$. -/
  cycle : O.Data → Fin cycleChunks → Vertex recordBits → F128
  /-- The reader of digit `u` at $r_3$, at the family's endpoint. -/
  cycleValue : PortedEnd → Fin cycleChunks → F128
  /-- The sent weight $w_c = W_c(r_3)$. -/
  weight : S → F128

/-- **The round degree of `LinkWeights`**: the equality column, the tile, and one factor per
cycle digit.

`crates/binary-jolt-verifier/src/stages/link/record.rs::RecordCheck::scoped_degrees` -/
def linkWeightsDegree (cycleChunks : ℕ) : ℕ :=
  cycleChunks + 2

namespace ClassLinkReads

variable {recordBits : ℕ} (reads : ClassLinkReads O S recordBits)

/-- **The summand of `LinkWeights`**: $E(g)\,\mathrm{live}(g)\,\prod_u \Phi_{r_3,u}(g)$, over
the record coordinates.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/links.rs::plan_link_weights` -/
def summand (statement : S) (data : O.Data) : MvPolynomial (Fin recordBits) F128 :=
  equalityPolynomial (reads.linkPoint statement) * recordColumn reads.tile *
    ∏ chunk, recordColumn (reads.cycle data chunk)

/-- **The terminal of `LinkWeights`**: the equality column and the tile at the member's point,
times the endpoint's cycle digit readers. The family's first member has index `first`.

`batch/geometry.rs::FamilyPlan::index_openings` -/
def terminal (statement : S) (first : ℕ) (view : HostView recordBits 0) : F128 :=
  eval view.windowPoint (equalityPolynomial (reads.linkPoint statement)) *
    eval view.windowPoint (recordColumn reads.tile) *
      ∏ chunk, reads.cycleValue (PortedEnd.ofView first view) chunk

end ClassLinkReads

/-- **The summand of `LinkWeights` fits its round degree.** The equality column, the tile and
each cycle digit have degree at most one in every record bit. -/
theorem degreeOf_linkWeightsSummand_le {recordBits : ℕ} (reads : ClassLinkReads O S recordBits)
    (statement : S) (data : O.Data) (round : Fin recordBits) :
    (reads.summand statement data).degreeOf round ≤ linkWeightsDegree reads.cycleChunks := by
  have bound := degreeOf_mul_le_of
    (degreeOf_mul_le_of (degreeOf_equality_le (reads.linkPoint statement) round)
      (degreeOf_recordColumn_le reads.tile round))
    (degreeOf_prod_le_of (k := reads.cycleChunks) (m := 1)
      fun chunk => degreeOf_recordColumn_le (reads.cycle data chunk) round)
  rw [ClassLinkReads.summand, linkWeightsDegree]
  omega

/-- **The `LinkWeights` member of an Xbigint class.** Its window is the record coordinates, each
round of degree `linkWeightsDegree`. Its target is the sent weight $w_c$. It sends no fields and
reads the family's endpoint at the first member index.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/links.rs::link_weights` -/
def linkWeightsMember {recordBits : ℕ} (reads : ClassLinkReads O S recordBits) :
    LinkMember O S where
  windowLength := recordBits
  degrees _ := linkWeightsDegree reads.cycleChunks
  degrees_pos _ := by unfold linkWeightsDegree; omega
  member statement first :=
    { summand := reads.summand statement
      degreeOf_summand_le := degreeOf_linkWeightsSummand_le reads statement
      outputs := fun _ _ i => i.elim0
      expectedFinalClaim := reads.terminal statement first }
  target := reads.weight

/-- **The ledger charges `LinkWeights` its round degree on every record round.**

`crates/binary-jolt-verifier/src/stages/reduce/ports/builder.rs::MemberPlan::degrees_for` -/
theorem linkDegrees_linkWeightsMember {recordBits : ℕ} (reads : ClassLinkReads O S recordBits) :
    linkDegrees [linkWeightsMember reads] =
      [List.replicate recordBits (linkWeightsDegree reads.cycleChunks)] := by
  simp [linkDegrees, linkWeightsMember, List.ofFn_const]

/-- **An Xbigint class's link members**: `LinkAddr`, then the `LinkWeights` member of `reads`.
`bigintAddressLinks` calls it with the `LinkAddr` member of `Link/Address.lean`.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/links.rs::link_members` -/
def bigintClassLinks {recordBits : ℕ} (address : LinkMember O S)
    (reads : ClassLinkReads O S recordBits) : List (LinkMember O S) :=
  bigintLinks address (linkWeightsMember reads)

end BinaryJoltQed.Piop.Reduce.Ports.Ported
