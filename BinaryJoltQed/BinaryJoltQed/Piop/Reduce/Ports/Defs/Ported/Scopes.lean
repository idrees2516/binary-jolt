import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.FromDescriptor

/-!
# The scopes of a ported family's columns and its round degrees

Rust computes a member's round degrees from the scopes of its columns, not from a table. This
file states that rule and applies it to the four members of a ported family.

## The degree rule

A member's window lists the lane bits first, then the record bits. Rust calls the lane bits the
slot rounds and the record bits the call rounds. Each column has a scope: a range of lane bits and
whether it depends on the record bits. A column depends on a round when the round is a lane bit in
its range, or a record bit and the column depends on the record bits.

Each term of a member is a coefficient times a list of factors, each a column. A term's count in
a round is the number of its factors whose column depends on that round. Repeated factors count
each time. The degree of a round is the largest count over the member's terms, and at least one.

Rust sets the scopes when it adds a column to a member:
* the lane mask $[\ell < n]$ depends on every lane bit and on no record bit (`Slot`);
* a pushed weight and an increment word form depend on every lane bit and every record bit
  (`Record`);
* a head read depends on the lane bits of its chunk and every record bit; a head read of a chunk
  with no lane bits depends on the record bits only;
* the equality factor, the selectors, the cycle digits, the carries and the base digits depend on
  the record bits only (`Call`).
The bounds and one-hot members have no lane bits: Rust builds them with `lanes = false`, which
clears every lane range.

Two details of the Rust code do not change the result. It packs the counts into bytes and counts
directly for a term of 256 or more factors. It counts one path of each head, since every path
reads one factor from each chunk with the same scopes. This file counts every head product. The
two agree when, as in Rust, all products of a head have the same scopes.

## Main definitions

* `ColumnScope`, `ColumnScope.uses`: the rounds a column depends on.
* `scopedDegree`: the degree of a round from the scopes of each term's factors.
* `PortedScopes`: the lane ranges of a descriptor's head factors, with the law that each factor
  ignores the lane bits outside its range.
* `PortedScopes.accessDegrees`, `PortedScopes.writeDegrees`, `scopedBoundsDegrees`,
  `scopedOneHotDegrees`: the four members' degrees by the rule.
* `PortedScopes.DegreesAgree`, `PortedScopes.memberDegrees`: a descriptor whose degrees follow
  the rule, and the degree lists that Rust charges.

`crates/binary-jolt-verifier/src/stages/link/record.rs::RecordCheck::scoped_degrees`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/builder.rs::Builder::push_column`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/builder.rs::Builder::finish`
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript

/-- **The rounds a column depends on**: the lane bits from `lanesFrom` up to, not including,
`lanesTo`, and every record bit when `calls` holds.

How to read it. Rust stores a scope kind and a lane range. `Slot` has `calls` false. `Record`
and `Call` have `calls` true; Rust gives `Call` the empty lane range.

`crates/binary-jolt-verifier/src/stages/link/record.rs::ColumnScope` -/
structure ColumnScope where
  /-- The first lane bit the column depends on. -/
  lanesFrom : ℕ
  /-- The lane bit after the last one the column depends on. -/
  lanesTo : ℕ
  /-- Whether the column depends on the record bits. -/
  calls : Bool
  deriving DecidableEq

namespace ColumnScope

/-- **A column of the record bits only**, Rust's `Call` scope. -/
def call : ColumnScope := ⟨0, 0, true⟩

/-- **A column of every lane bit and every record bit**, Rust's `Record` scope over `lanes`
lane bits. -/
def record (lanes : ℕ) : ColumnScope := ⟨0, lanes, true⟩

/-- **A column of the lane bits only**, Rust's `Slot` scope over `lanes` lane bits. -/
def slot (lanes : ℕ) : ColumnScope := ⟨0, lanes, false⟩

/-- **Whether a column depends on a round** of a window whose first `slots` rounds are the lane
bits. A lane round counts when it lies in the lane range. A record round counts when the column
depends on the record bits.

`crates/binary-jolt-verifier/src/stages/link/record.rs::scoped_degrees` -/
def uses (scope : ColumnScope) (slots round : ℕ) : Bool :=
  if round < slots then decide (scope.lanesFrom ≤ round ∧ round < scope.lanesTo)
  else scope.calls

end ColumnScope

/-- **The degree of a round from the scopes of the terms**: the largest number of factors of one
term whose column depends on the round, and at least one.

How to read it. Each term is the list of its factors' scopes. Read `slots` as the number of lane
bits of the window and `round` as the round's index in the window.

`crates/binary-jolt-verifier/src/stages/link/record.rs::RecordCheck::scoped_degrees` -/
def scopedDegree (slots : ℕ) (terms : List (List ColumnScope)) (round : ℕ) : ℕ :=
  terms.foldr (fun term degree => max (term.countP fun scope => scope.uses slots round) degree) 1

variable {O : OracleBundle} {S : Type}

/-- **A grid table ignores lane bit `i`**: flipping that bit of the lane never changes an entry.

How to read it. `table lane record` is the entry at a lane and a record, each a Boolean point.
This is how a column fails to depend on a lane bit outside its scope. -/
def IgnoresLane {lanes records : ℕ} (table : Vertex lanes → Vertex records → F128)
    (i : Fin lanes) : Prop :=
  ∀ lane record bit, table (Function.update lane i bit) record = table lane record

/-- **The scopes of a descriptor's head reads.** Every other column's scope is fixed by its kind,
so a descriptor needs scopes only for the factors of its heads.

How to read it. `headLanes π term factor` is the lane range of the head factor's chunk, from its
first entry up to, not including, its second. An empty range means the factor depends on the
record bits only. The law `head_ignores` says each head factor ignores the lane bits outside its
range. Rust declares this scope and its kernel checks the declaration against the full table.

`crates/binary-jolt-verifier/src/stages/reduce/ports/builder.rs::Builder::head_scope` -/
structure PortedScopes (descriptor : PortedDescriptor O S) where
  /-- The lane range of each factor of each product of the head $H_\pi$. -/
  headLanes : (π : Fin descriptor.ports) → (term : Fin (descriptor.headTerms π)) →
    Fin (descriptor.headFactors π term) → ℕ × ℕ
  /-- Each head factor ignores the lane bits outside its range. -/
  head_ignores : ∀ data π term factor (i : Fin descriptor.laneBits),
    ¬ ((headLanes π term factor).1 ≤ i ∧ (i : ℕ) < (headLanes π term factor).2) →
      IgnoresLane (descriptor.head data π term factor) i

namespace PortedScopes

variable {descriptor : PortedDescriptor O S} (scopes : PortedScopes descriptor)

/-- **The scope of a grid column**: a selector and a cycle digit depend on the record bits only, a
word form on every bit, and a head factor on its lane range and the record bits.

`crates/binary-jolt-verifier/src/stages/reduce/ports/builder.rs::Builder::push_column` -/
def gridScope : descriptor.GridRead → ColumnScope
  | .selector _ => .call
  | .word _ _ => .record descriptor.laneBits
  | .cycle _ _ => .call
  | .head π term factor =>
    ⟨(scopes.headLanes π term factor).1, (scopes.headLanes π term factor).2, true⟩

/-- The scopes of the factors of product `term` of the head $H_\pi$, in factor order. -/
def headScopes (π : Fin descriptor.ports) (term : Fin (descriptor.headTerms π)) :
    List ColumnScope :=
  List.ofFn fun factor => scopes.gridScope (.head π term factor)

/-- **The factors' scopes of one access term**: the pushed weight $\omega_{{\rm In},\pi}$, the
mask when Rust keeps it, the selector, the cycle digits at $r_4$ and one head product.

`crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs::plan_access` -/
def accessTerm (f : Fin descriptor.flavours) (π : Fin descriptor.ports)
    (term : Fin (descriptor.headTerms π)) : List ColumnScope :=
  [.record descriptor.laneBits] ++
    (if descriptor.words f π < 2 ^ descriptor.laneBits then [.slot descriptor.laneBits] else []) ++
    [.call] ++ List.replicate descriptor.cycleChunks .call ++ scopes.headScopes π term

/-- **The terms of the access member**: one per head product of each used port of each flavour.

`crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs::plan_access` -/
def accessTerms : List (List ColumnScope) :=
  (List.finRange descriptor.flavours).flatMap fun f =>
    (List.finRange descriptor.ports).flatMap fun π =>
      if 0 < descriptor.words f π then
        (List.finRange (descriptor.headTerms π)).map (scopes.accessTerm f π)
      else []

/-- **The factors' scopes of one write term**: the selector, the word form, the cycle digits at
one endpoint and one head product. Both endpoints give the same scopes.

`crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs::plan_write` -/
def writeTerm (π : Fin descriptor.ports) (term : Fin (descriptor.headTerms π)) :
    List ColumnScope :=
  [.call, .record descriptor.laneBits] ++ List.replicate descriptor.cycleChunks .call ++
    scopes.headScopes π term

/-- **The terms of the write member**, the residual term included. Each routed port of each
flavour has one term per head product at $r_5$, the same again at $r_4$ for a protected writer,
and the residual term $s_f W_{f,\pi}\, \omega_{{\rm Out},\pi}$.

How to read it. Rust charges the residual term to the write member, though this library proves its
summand separately (`incrementSummand`). Every ported family has the residual.

`crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs::plan_write` -/
def writeTerms : List (List ColumnScope) :=
  (List.finRange descriptor.flavours).flatMap fun f =>
    (List.finRange descriptor.ports).flatMap fun π =>
      if descriptor.routes f π then
        (List.finRange (descriptor.headTerms π)).flatMap (fun term =>
            List.replicate (descriptor.protects.toNat + 1) (scopes.writeTerm π term)) ++
          [[.call, .record descriptor.laneBits, .record descriptor.laneBits]]
      else []

/-- **The access degrees from the scopes**, over the lane bits then the record bits. -/
def accessDegrees (round : Fin (descriptor.laneBits + descriptor.recordBits)) : ℕ :=
  scopedDegree descriptor.laneBits scopes.accessTerms round

/-- **The write degrees from the scopes**, the residual term included. -/
def writeDegrees (round : Fin (descriptor.laneBits + descriptor.recordBits)) : ℕ :=
  scopedDegree descriptor.laneBits scopes.writeTerms round

end PortedScopes

namespace PortedDescriptor

variable (descriptor : PortedDescriptor O S)

/-- **The terms of the bounds member**: per carry product of each used port of each flavour, the
equality factor, the selector and the carry factors. Every column depends on the record bits only.

`crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs::plan_bounds` -/
def boundsTerms : List (List ColumnScope) :=
  (List.finRange descriptor.flavours).flatMap fun f =>
    (List.finRange descriptor.ports).flatMap fun π =>
      if 0 < descriptor.words f π then
        (List.finRange (descriptor.boundProducts f π)).map fun product =>
          [.call, .call] ++ List.replicate (descriptor.boundFactors f π product) .call
      else []

/-- **The terms of the one-hot member**, per port: $E_g A_u \bar A_u$ for each certified digit,
the constant term $E_g$, then $E_g G$ and $E_g G s_f$ when the base has a padding block.

`crates/binary-jolt-verifier/src/stages/link/pointer.rs::mirror_summand` -/
def oneHotTerms : List (List ColumnScope) :=
  (List.finRange descriptor.ports).flatMap fun π =>
    ((List.finRange (descriptor.baseChunks π)).filter (descriptor.baseMirrored π)).map
        (fun _ => [.call, .call, .call]) ++
      [[.call]] ++
      if descriptor.basePadded π then
        [.call, .call] :: List.replicate (descriptor.paddingFlavours π).card [.call, .call, .call]
      else []

/-- **The bounds degrees from the scopes**: the window has no lane bits. -/
def scopedBoundsDegrees (round : Fin descriptor.recordBits) : ℕ :=
  scopedDegree 0 descriptor.boundsTerms round

/-- **The one-hot degrees from the scopes**: the window has no lane bits. -/
def scopedOneHotDegrees (round : Fin descriptor.recordBits) : ℕ :=
  scopedDegree 0 descriptor.oneHotTerms round

end PortedDescriptor

namespace PortedScopes

variable {descriptor : PortedDescriptor O S} (scopes : PortedScopes descriptor)

/-- **The descriptor's degrees are the scoped ones**, as Rust computes them for its four members.

`crates/binary-jolt-verifier/src/stages/reduce/ports/builder.rs::Builder::finish` -/
structure DegreesAgree : Prop where
  /-- The access degrees. -/
  access : descriptor.accessDegrees = scopes.accessDegrees
  /-- The write degrees, the residual term included. -/
  write : descriptor.writeDegrees = scopes.writeDegrees
  /-- The bounds degrees. -/
  bounds : descriptor.boundsDegrees = descriptor.scopedBoundsDegrees
  /-- The one-hot degrees. -/
  oneHot : descriptor.oneHotDegrees = descriptor.scopedOneHotDegrees

/-- **The member degrees that Rust sends to the ledger**, in key order: access, write, bounds,
one-hot, each listing its rounds.

`crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs::member_relations` -/
def memberDegrees : List (List ℕ) :=
  [List.ofFn scopes.accessDegrees, List.ofFn scopes.writeDegrees,
    List.ofFn descriptor.scopedBoundsDegrees, List.ofFn descriptor.scopedOneHotDegrees]

end PortedScopes

end BinaryJoltQed.Piop.Reduce.Ports.Ported
