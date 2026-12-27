import BinaryJoltQed.Piop.Ledger.Defs.Full.Events
import BinaryJoltQed.Spec.Full.Epoch1.Shape

/-!
# The ledger's Keccak partitions, from the shape

The full ledger reads two Keccak partitions, the short one and the sponge one. Each has a local
record exponent, the mirror count of its cycle pointer, its early bytecode members and its RAM
port family. This file computes the local exponent from the header's Keccak capacity, as Rust
does.

The record `KeccakPartitionParts` carries the other three dimensions.
`Shape.keccakPartitionParts` (`CycleMirrors.lean`) fills the mirror count from the trace
exponent. No Lean layer computes the early members or the port family from the shape, so the
ledger's inputs take them as parameters (`LedgerInputParts`).

## Main definitions

* `Shape.keccakCapacity`, `Shape.keccakLocalLog`: a partition's capacity and local exponent.
* `KeccakPartitionParts`: the dimensions other than the local exponent.
* `Shape.keccakLedgerPartition`: the ledger's partition.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open Piop.Ledger.Full (KeccakPartition PortFamily)

/-- **The declared capacity of a Keccak partition**, zero when the header does not list it. The
short partition is `sponge = false` and the sponge partition `sponge = true`.

`crates/binary-jolt-arith/src/keccak.rs::KeccakNative::new` -/
def Shape.keccakCapacity (s : Shape) (sponge : Bool) : ℕ :=
  s.records.capacityOf (.keccak sponge)

/-- **The local record exponent of a Keccak partition**: the bit width of its capacity minus
one, the base-2 logarithm of the capacity rounded up.

`crates/binary-jolt-arith/src/keccak.rs::KeccakNative::new`,
`crates/binary-jolt-arith/src/keccak.rs::KeccakNative::from_local_logs` -/
def Shape.keccakLocalLog (s : Shape) (sponge : Bool) : ℕ :=
  _root_.BinaryJoltQed.Full.clog2 (s.keccakCapacity sponge)

/-- **The dimensions of a Keccak partition other than its local exponent**, each a function of
the partition.

* `recordMirrors`: the mirror coefficients of the cycle pointer, from the pointer's layout.
  `Shape.keccakRecordMirrors` computes it from the shape.
* `earlyMembers`: the early bytecode members, from the link's member degrees.
* `port`: the RAM port family, from the port plan. -/
structure KeccakPartitionParts where
  /-- The mirror coefficients of the partition's cycle pointer.
  `stages/link/keccak_port/link.rs::KeccakPortShape::link_group_lengths` -/
  recordMirrors : Bool → ℕ
  /-- The partition's early bytecode members. -/
  earlyMembers : Bool → List (List ℕ)
  /-- The partition's RAM port family. -/
  port : Bool → PortFamily

/-- **The ledger's Keccak partition.** Its local exponent is read from the header's capacity.
The parts give the rest.

Read `s.keccakLedgerPartition parts sponge`. The ledger reads it only when the header lists the
partition.

`crates/binary-jolt-arith/src/keccak.rs::KeccakNative::new` -/
def Shape.keccakLedgerPartition (s : Shape) (parts : KeccakPartitionParts) (sponge : Bool) :
    KeccakPartition where
  localLog := s.keccakLocalLog sponge
  recordMirrors := parts.recordMirrors sponge
  earlyMembers := parts.earlyMembers sponge
  port := parts.port sponge

end BinaryJoltQed.Spec.Full.Epoch1
