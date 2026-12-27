import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Degrees
import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.LinkMembers
import BinaryJoltQed.Piop.Ledger.Defs.Full.Events

/-!
# The degree laws of a descriptor with scopes, and what the ledger charges

A descriptor whose degrees are the scoped ones (`PortedScopes.DegreesAgree`) satisfies all the
laws of `PortedDescriptor.DegreeLaws`: each summand fits its degrees, and every degree is
positive. The residual summand that $\mu'$ multiplies fits the scoped write degrees too
(`PortedScopes.degreeOf_incrementSummand_le`). Its term has three factors in scope in a record bit
but only two in a lane bit, since the selector ignores the lanes. Rust charges it so, and so does
the law.

## The ledger

The ledger takes each port family's member degrees and parameter groups as inputs
(`Ledger.Full.PortFamily`). `FullShape.bytecodeMembers` appends `members` for each port family,
and `FullShape.portGroups` draws `parameters` in the family's relation. Nothing in the ledger
computes them. `LedgerCharges` states the inputs that Rust's scoped degrees and parameter groups
give, and `ledgerCharges_members` shows the ledger then charges the descriptor's degrees.

A family's members in the ledger are its four record members, then its link members: `LinkAddr`
for a Keccak partition, `LinkAddr` and `LinkWeights` for an Xbigint class
(`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/geometry.rs::port_schedule`).
`LedgerCharges` takes the link members as a parameter and charges their degrees after the
record members' degrees.

## Main statements

* `PortedScopes.three_le_writeDegrees`: the write degree of a record bit is at least three.
* `PortedScopes.degreeLaws`: the degree laws from the scopes.
* `PortedScopes.LedgerCharges`, `ledgerCharges_members`, `ofDescriptor_groups`: the ledger's
  inputs for a descriptor's family.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript

variable {O : OracleBundle} {S : Type}

namespace PortedScopes

variable {descriptor : PortedDescriptor O S} (scopes : PortedScopes descriptor)

/-- **The scoped write degree of a record bit is at least three** when some port is routed: the
residual term has three factors, all in scope there. -/
theorem three_le_writeDegrees {f : Fin descriptor.flavours} {π : Fin descriptor.ports}
    (routed : descriptor.routes f π) (round : Fin (descriptor.laneBits + descriptor.recordBits))
    (record : descriptor.laneBits ≤ round) : 3 ≤ scopes.writeDegrees round := by
  have count := countP_le_scopedDegree (slots := descriptor.laneBits) (round := (round : ℕ))
    (scopes.residualTerm_mem f π routed)
  have call : ColumnScope.call.uses descriptor.laneBits round = true := by
    simp [ColumnScope.uses, ColumnScope.call, Nat.not_lt.2 record]
  simp [call] at count
  exact count

/-- **The degree laws of a descriptor whose degrees are the scoped ones.**

Read `agree` as "the descriptor's degrees are Rust's scoped degrees". It is the only premise, and
it is real: Rust computes each member's round degrees from the factors' scopes.
Positivity holds since every scoped degree is at least one. Each fit law, the residual summand's
included, is a bound of a summand's degree by its scoped degree.

`crates/binary-jolt-verifier/src/stages/reduce/ports/builder.rs::Builder::finish` -/
theorem degreeLaws (agree : scopes.DegreesAgree) : descriptor.DegreeLaws where
  accessPositive round := by
    rw [agree.access]
    exact one_le_scopedDegree _ _ _
  accessFits statement data round := by
    rw [agree.access]
    exact scopes.degreeOf_access_le statement data round
  writePositive round := by
    rw [agree.write]
    exact one_le_scopedDegree _ _ _
  writeFits slice data round := by
    rw [agree.write]
    exact scopes.degreeOf_write_le slice data round
  incrementFits statement data round := by
    rw [agree.write]
    exact scopes.degreeOf_incrementSummand_le statement data round
  boundsPositive round := by
    rw [agree.bounds]
    exact one_le_scopedDegree _ _ _
  boundsFits slice data round := by
    rw [agree.bounds]
    exact descriptor.degreeOf_bounds_le slice data round
  oneHotPositive round := by
    rw [agree.oneHot]
    exact one_le_scopedDegree _ _ _
  oneHotFits statement slice data round := by
    rw [agree.oneHot]
    exact descriptor.degreeOf_oneHot_le statement slice data round

/-- **A ledger port family charges a descriptor's family as Rust does**: it writes, its record
point has the descriptor's record bits, and its parameter groups are the family's draws. Its
member degrees are the scoped ones of the four record members, then those of `links`.

Read `links` as the family's link members in Rust's order (`keccakLinks` or `bigintLinks`).

`batch/draws.rs::family_parameter_groups`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/builder.rs::Builder::finish`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/geometry.rs::port_schedule` -/
structure LedgerCharges (links : List (LinkMember O S)) (family : Ledger.Full.PortFamily) :
    Prop where
  /-- The family writes RAM. -/
  writes : family.writes = true
  /-- Its record point has the descriptor's record bits. -/
  recordBits : family.recordBits = descriptor.recordBits
  /-- Its parameter groups are the family's draws. -/
  parameters : family.parameters = portedGroups descriptor.protects descriptor.recordBits
    descriptor.ports descriptor.mirrorDraws
  /-- Its member degrees are the scoped ones in key order, then the link members' degrees. -/
  members : family.members = scopes.memberDegrees ++ linkDegrees links

variable {scopes}

/-- **The ledger charges the descriptor's degrees, then the link members' degrees**, member by
member and round by round, when its inputs follow Rust and the descriptor's degrees are the
scoped ones. -/
theorem ledgerCharges_members {links : List (LinkMember O S)} {family : Ledger.Full.PortFamily}
    (charges : scopes.LedgerCharges links family) (agree : scopes.DegreesAgree) :
    family.members = [List.ofFn descriptor.accessDegrees, List.ofFn descriptor.writeDegrees,
      List.ofFn descriptor.boundsDegrees, List.ofFn descriptor.oneHotDegrees] ++
        linkDegrees links := by
  rw [charges.members, memberDegrees, agree.access, agree.write, agree.bounds, agree.oneHot]

/-- **The ledger draws the groups of the descriptor's family with its links**, when its inputs
follow Rust. The link members draw nothing in the family. -/
theorem ofDescriptor_groups {links : List (LinkMember O S)} {family : Ledger.Full.PortFamily}
    (charges : scopes.LedgerCharges links family) (laws : descriptor.DegreeLaws) :
    ((PortedFamily.ofDescriptor descriptor laws).withLinks links).groups = family.parameters := by
  rw [charges.parameters]
  rfl

end PortedScopes

end BinaryJoltQed.Piop.Reduce.Ports.Ported
