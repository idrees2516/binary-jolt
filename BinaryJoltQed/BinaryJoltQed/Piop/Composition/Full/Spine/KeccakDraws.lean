import BinaryJoltQed.Piop.Composition.Full.Spine.Exports
import BinaryJoltQed.Piop.Keccak.Link.Ram
import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.Link.EarlyProducts

/-!
# The Xkeccak values that the full host exposes

Xkeccak draws at two places outside its GKR chain.

* Before `spartan.outer`, after the Keccak GKR, the verifier draws one coefficient per RAM
  endpoint. The endpoints add up by source into two RAM gathers, pre-state and post-state.
  These gathers are what Xkeccak hands to `router.slots`. Their products route to the cycles.
* At `memory.bytecode`, each occupied Keccak partition draws its record link. Then the prover
  sends one address value, which the verifier absorbs.

Xkeccak draws nothing inside `spartan.outer`. It adds no value that the host reads after
`router.cycles`.

## Main definitions

* `KeccakRamDraw`, `KeccakRamDraw.gathers`: the RAM endpoints with their coefficients, and the
  two gathers they give.
* `KeccakLinkDraw`, `KeccakLinkDraw.values`: one partition's record link draw, by role and in
  draw order.
* `KeccakPartitionLink`: one partition's link draw and the address that follows it.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Spine

open Spec.Full.Epoch1 (Shape)
open Verifier.Transcript (F128)
open Router.Slots.Virtual (RamSources RoutedGather)

/-! ## Before `spartan.outer` -/

/-- **The Keccak RAM endpoints and their coefficients.** After the Keccak GKR the verifier holds
one RAM equation per endpoint. It draws one coefficient per endpoint, in endpoint order.

How to read the Lean: `coefficients i` is the coefficient of endpoint `i`. The function type
makes the count of coefficients equal to the count of endpoints, as Rust draws them.
`crates/binary-jolt-verifier/src/bitz/bridge/ports.rs::register_port_gathers_with`,
`crates/binary-jolt-verifier/src/stages/link/keccak.rs::RoutedClaims::register_ram` -/
structure KeccakRamDraw : Type where
  /-- The RAM endpoints of the routing finish, in Rust's order. -/
  endpoints : List Keccak.Link.Endpoint
  /-- One coefficient per endpoint. -/
  coefficients : Fin endpoints.length → F128

/-- **The two Keccak RAM gathers**, pre-state first. Each gather adds the endpoints on its side,
each scaled by its coefficient. `router.slots` receives both as prefix claims.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`, `:181` (`register_ram`)
and `:225` (`prefix_claim`) -/
def KeccakRamDraw.gathers {bundle : Interactive.OracleBundle} (d : KeccakRamDraw)
    (sources : RamSources bundle) : List (RoutedGather bundle) :=
  Keccak.Link.registerGathers sources d.endpoints d.coefficients

/-- **There are two Keccak RAM gathers**, one per source side. -/
theorem KeccakRamDraw.gathers_length {bundle : Interactive.OracleBundle} (d : KeccakRamDraw)
    (sources : RamSources bundle) : (d.gathers sources).length = 2 :=
  rfl

/-! ## At `memory.bytecode` -/

/-- **One Keccak partition's record link draw**: two flag coefficients $\rho$, one prefix
coefficient, then the coefficients of each cycle-pointer chunk.

How to read the dimensions: the chunk count is the cycle pointer's chunk count. The full shape
does not give the cycle pointer's layout, so the chunks are a list. Each chunk's coefficients
are a `Piop.Reduce.Ports.Ported.MirrorCoefficients`.
`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::KeccakPortLinkDraw`,
`stages/link/keccak_port/link.rs::KeccakPortShape::parse_link_draws` -/
structure KeccakLinkDraw : Type where
  /-- The two flag coefficients $\rho$. -/
  rho : Fin 2 → F128
  /-- The prefix coefficient. -/
  prefixCoefficient : F128
  /-- The coefficients of each cycle-pointer chunk, in chunk order. -/
  certificate : List Piop.Reduce.Ports.Ported.MirrorCoefficients

/-- **A link draw in draw order**: $\rho$, the prefix coefficient, then each chunk's
coefficients: its mirror coefficient if present, then its padding coefficient. This is the
vector that the record phase draws.
`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::KeccakPortShape::draw_link`,
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::MirrorCoefficients::split` -/
def KeccakLinkDraw.values (d : KeccakLinkDraw) : List F128 :=
  [d.rho 0, d.rho 1, d.prefixCoefficient] ++
    d.certificate.flatMap fun c => c.mirror.toList ++ [c.padding]

/-- **A link draw has three values, then one or two per chunk.** A chunk with a mirror gives
two values, and one without gives one, as `MirrorCoefficients::draws` counts them.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::MirrorCoefficients::draws` -/
theorem KeccakLinkDraw.values_length (d : KeccakLinkDraw) :
    d.values.length =
      3 + (d.certificate.map fun c => c.mirror.toList.length + 1).sum := by
  simp [KeccakLinkDraw.values, List.length_flatMap]
  omega

/-- **One Keccak partition at `memory.bytecode`**: its record link draw, then the address value
that the prover sends and the verifier absorbs. The address is the partition's early port
address, which `reduce` later reads.
`crates/binary-jolt-verifier/src/stages/link/keccak/framework.rs::KeccakChain::draw_records`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/late.rs:36` (`keccak_addresses`) -/
structure KeccakPartitionLink (s : Shape) : Type where
  /-- The record link draw. -/
  draw : KeccakLinkDraw
  /-- The address value that the prover sends after the draw. -/
  address : PortAddress s

end BinaryJoltQed.Piop.Composition.Full.Spine
