import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.Heads
import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.Checks

/-!
# The ported family of a descriptor

This file assembles the four members of a ported family from its descriptor, in Rust's key
order: `PortAccess`, `PortWrite`, `PortBounds`, `PortOneHot`. The write member carries the
increment summand that $\mu'$ multiplies.

## Why the write member and $\mu'$ are always present

Rust keeps `PortWrite` only when the family writes, and draws $\mu'$ only when it has an
increment residual. For a ported port both conditions are the same: the port has an increment
exactly when it has an output view. Every Xkeccak and Xbigint instruction has a written port
(`keccakCall_writes`, `bigintCall_writes`), and a family has at least one called flavour. So
every ported family writes and has a residual, and this file always includes both.

The descriptor's degree laws are the premises: each member's round degrees are positive and fit
its summand. The write degrees also fit the increment summand, which shares the write rounds.

## Main definitions

* `PortedDescriptor.DegreeLaws`: the degree laws of the four members.
* `PortedFamily.ofDescriptor`: the ported family of a descriptor.

## Main statements

* `keccakCall_writes`, `bigintCall_writes`: every ported instruction writes a nonempty port.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript MvPolynomial
open BinaryJoltQed.Piop.Hosted (HostedMember MemberShape)

variable {O : OracleBundle} {S : Type}

namespace PortedDescriptor

/-- **The degree laws of a descriptor's members**: every round degree is positive and fits the
member's summand. The write degrees also fit the increment summand that $\mu'$ multiplies. -/
structure DegreeLaws (descriptor : PortedDescriptor O S) : Prop where
  /-- The access degrees are positive. -/
  accessPositive : ∀ round, 0 < descriptor.accessDegrees round
  /-- The access summand fits the access degrees. -/
  accessFits : descriptor.AccessFits
  /-- The write degrees are positive. -/
  writePositive : ∀ round, 0 < descriptor.writeDegrees round
  /-- The write summand fits the write degrees. -/
  writeFits : descriptor.WriteFits
  /-- The increment summand fits the write degrees. -/
  incrementFits : descriptor.IncrementFits descriptor.writeDegrees
  /-- The bounds degrees are positive. -/
  boundsPositive : ∀ round, 0 < descriptor.boundsDegrees round
  /-- The bounds summand fits the bounds degrees. -/
  boundsFits : descriptor.BoundsFits
  /-- The one-hot degrees are positive. -/
  oneHotPositive : ∀ round, 0 < descriptor.oneHotDegrees round
  /-- The one-hot summand fits the one-hot degrees. -/
  oneHotFits : descriptor.OneHotFits

end PortedDescriptor

open PortedDescriptor

/-- **Every Xkeccak instruction writes a port of at least one word.** The state port of
`KECCAKF` and `KECCAKF_XOR` is read and written. The digest port of the two hash instructions
is written.

Rust gives such a port an output view and so an increment
(`crates/binary-jolt-verifier/src/stages/reduce/ports/direction.rs::PortLowering::new`).
Then `FamilyLowering::writes` and `FamilyLowering::increment_residual` both hold
(`direction.rs::FamilyLowering::writes`, `direction.rs::FamilyLowering::increment_residual`). So the
family has the member `PortWrite`
(`stages/reduce/ports/members.rs::PortFamily::member_relations`, `:103`) and draws $\mu'$
(`members.rs::PortFamily::parameters`, `:115`). A family has at least one called flavour
(`direction.rs::FamilyLowering::new`).

`crates/binary-jolt-isa/src/ports.rs::PortCall::ports` -/
theorem keccakCall_writes (call : Ext.Keccak.Call) :
    ∃ port ∈ call.ports, port.direction.writes = true ∧ 0 < port.words := by
  cases call <;> decide

/-- **Every Xbigint instruction writes a port of at least one word**: its result port. The
consequences for the family's members are those of `keccakCall_writes`.

`crates/binary-jolt-xbigint/src/lib.rs::BigintFlavour::ports`,
`crates/binary-jolt-isa/src/ports.rs::PortCall::ports` -/
theorem bigintCall_writes (call : Ext.Bigint.Call) :
    ∃ port ∈ call.ports, port.direction.writes = true ∧ 0 < port.words := by
  cases call <;> simp [Ext.Bigint.Call.ports, Ext.Direction.writes]

/-- **The ported family of a descriptor.** Its members are `PortAccess` before the write member,
then `PortWrite` with the increment summand of $\mu'$, then `PortBounds` and `PortOneHot`.

How to read it. The draws are those of `portedGroups`, with $\tau_P$ over the record bits and
one $\eta_\pi$ per port. The access member sends the endpoint fields. Every terminal, the
increment terminal included, reads the endpoint at `first`.

`crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs::PortFamily::members`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/members.rs::member_target` -/
def PortedFamily.ofDescriptor (descriptor : PortedDescriptor O S)
    (laws : descriptor.DegreeLaws) : PortedFamily O S where
  protects := descriptor.protects
  tau := descriptor.recordBits
  bounds := descriptor.ports
  mirror := descriptor.mirrorDraws
  pointBits := descriptor.pointBits
  beforeShapes := [⟨_, descriptor.accessDegrees, laws.accessPositive, descriptor.fieldCount, false⟩]
  before statement slice first :=
    [⟨_, descriptor.accessMember laws.accessPositive laws.accessFits first statement slice,
      descriptor.accessTarget statement⟩]
  before_shapes _ _ _ := rfl
  writeShape := descriptor.gridShape descriptor.writeDegrees laws.writePositive
  write _ slice first := descriptor.writeMember laws.writePositive laws.writeFits first slice
  writeTarget statement slice := descriptor.writeTarget statement slice
  incrementSummand := descriptor.incrementSummand
  increment statement first :=
    descriptor.incrementMember descriptor.writeDegrees laws.writePositive laws.incrementFits first
      statement
  increment_summand _ _ := rfl
  residual := descriptor.residualClaim
  afterShapes := [⟨_, descriptor.boundsDegrees, laws.boundsPositive, 0, false⟩,
    ⟨_, descriptor.oneHotDegrees, laws.oneHotPositive, 0, false⟩]
  after statement slice first :=
    [⟨_, descriptor.boundsMember laws.boundsPositive laws.boundsFits first slice, 0⟩,
      ⟨_, descriptor.oneHotMember laws.oneHotPositive laws.oneHotFits first statement slice, 0⟩]
  after_shapes _ _ _ := rfl

end BinaryJoltQed.Piop.Reduce.Ports.Ported
