import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Inputs.KeccakPartitions
import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.KeccakLayouts

/-!
# The Keccak cycle pointer's mirror coefficients, from the shape

Each Keccak partition's record phase ends with the mirror coefficients of its cycle pointer.
Rust splits the trace exponent `log_T` into `⌈log_T / 5⌉` balanced digits. Every digit draws a
padding weight, and every digit wider than one bit also draws a mirror weight. Both partitions
use the same cycle pointer, so they draw the same number of coefficients.

This file computes that number from the shape. It fills the `recordMirrors` field of
`KeccakPartitionParts`, and `Shape.ledgerInputs` reads it. The early members and the port family
stay parameters.

## Main definitions

* `Shape.keccakRecordMirrors`: the number of mirror coefficients it draws.
* `Shape.keccakPartitionParts`: the Keccak partition parts with that mirror count.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open Piop.Ledger.Full (PortFamily)

/-- **The mirror coefficients of a Keccak partition's cycle pointer**: one padding weight per
digit, plus one mirror weight per digit wider than one bit. It is the last group of the
partition's record phase. The digits are the trace exponent split into `⌈log_T / 5⌉` balanced
digits (`Piop.Reduce.Ports.Ported.keccakCycleWidths`).

Rust lays the cycle pointer out with affine digits, where only a one-bit digit needs no mirror.
`stages/link/keccak_port/shape.rs::KeccakPortShape::cycle_for_trace`,
`stages/link/keccak_port/link.rs::KeccakPortShape::link_group_lengths`,
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::MirrorCoefficients::draws`,
`crates/binary-jolt-arith/src/mirror.rs::DigitZero::needs_mirror` -/
def Shape.keccakRecordMirrors (s : Shape) : ℕ :=
  Piop.Ledger.mirrorDraws (Piop.Reduce.Ports.Ported.keccakCycleWidths s.logT)

/-- **The Keccak partition parts with the mirror count computed from the shape.** Both
partitions get `Shape.keccakRecordMirrors`. The early members and the port family are
parameters: no Lean layer computes them from the shape.

Read `s.keccakPartitionParts earlyMembers port`. Pass it to `Shape.keccakLedgerPartition`.

`crates/binary-jolt-verifier/src/statement/keccak.rs::KeccakPortFamily::place_selected` -/
def Shape.keccakPartitionParts (s : Shape) (earlyMembers : Bool → List (List ℕ))
    (port : Bool → PortFamily) : KeccakPartitionParts where
  recordMirrors _ := s.keccakRecordMirrors
  earlyMembers := earlyMembers
  port := port

end BinaryJoltQed.Spec.Full.Epoch1
