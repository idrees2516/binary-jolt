import BinaryJoltQed.Spec.Full.Epoch1.Shape

/-!
# The Keccak family group's claims, from the shape

The cycle reduction draws one family coefficient per claim of the Keccak family group. The group
has two parts, as Rust assembles it.

* The routed claims of the Keccak link. Each listed partition sends a checkpoint claim at the
  middle opening and one at the input opening, and two output flag claims. The short partition
  also sends two input flag claims. So the short partition sends 6 claims and the sponge
  partition 4.
* The claims of the Keccak port families: their tensor claims and their deferred claim values.
  These come from the port plan's endpoint plans, which no Lean layer computes from the shape.
  So they stay a parameter here.

## Main definitions

* `Shape.keccakListed`: whether the header lists a Keccak partition.
* `keccakRoutedCount`, `Shape.keccakRoutedClaims`: the routed claims of the Keccak link.
* `Shape.keccakClaims`: the claims of the Keccak family group.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

/-- **Whether the header lists a Keccak partition.** The short partition is `sponge = false`
and the sponge partition `sponge = true`. Admission gives every listed partition a positive
capacity, so a listed partition is occupied.

`crates/binary-jolt-arith/src/keccak.rs::KeccakNative::from_local_logs` -/
def Shape.keccakListed (s : Shape) (sponge : Bool) : Bool :=
  s.records.any fun entry => decide (entry.type = .keccak sponge)

/-- **The routed claims of one Keccak partition**: 6 for the short partition, 4 for the sponge
partition. Both send a checkpoint claim at each of the two openings and two output flag claims.
The short partition also sends two input flag claims.

`crates/binary-jolt-verifier/src/stages/link/keccak.rs::Routing::terminal_count`,
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:492-495` (the routed claims) -/
def keccakRoutedCount (sponge : Bool) : ℕ :=
  if sponge then 4 else 6

/-- **The routed claims of the Keccak link**, summed over the listed partitions.

`crates/binary-jolt-verifier/src/stages/link/keccak.rs::Routing::terminal_count` -/
def Shape.keccakRoutedClaims (s : Shape) : ℕ :=
  (if s.keccakListed false then keccakRoutedCount false else 0) +
    if s.keccakListed true then keccakRoutedCount true else 0

/-- **The claims of the Keccak family group** in the cycle reduction: the routed claims of the
Keccak link, then the claims of the Keccak port families.

Read `s.keccakClaims portClaims`. The parameter `portClaims` counts the Keccak port families'
tensor claims and deferred claim values. Rust appends them in `PortClaims::join`. No Lean layer
computes them from the shape yet.

`crates/binary-jolt-verifier/src/verifier/reduce.rs:126` (`extend_keccak`),
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/claims.rs::PortClaims::join`,
`stages/reduce/cycles/family/claims.rs::FamilyClaims::split_ordered` -/
def Shape.keccakClaims (s : Shape) (portClaims : ℕ) : ℕ :=
  s.keccakRoutedClaims + portClaims

end BinaryJoltQed.Spec.Full.Epoch1
