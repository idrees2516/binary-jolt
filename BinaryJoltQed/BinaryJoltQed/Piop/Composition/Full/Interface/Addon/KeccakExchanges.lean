import BinaryJoltQed.Piop.Composition.Full.Interface.AddonPricing
import BinaryJoltQed.Piop.Ledger.Defs.Full.Schedule

/-!
# Exact pricing of the Xkeccak RAM gathers and record phases

Xkeccak adds exchanges to the host at two places. Before Spartan, after its GKR, the verifier
draws the RAM gather coefficients. At the start of the bytecode stage, each occupied partition
draws its record phase, and the prover then sends the partition's address. This file prices
both exactly by their ledger rows. The GKR itself is not priced here.

## Main definitions

* `keccakRamProtocolSpec`: the RAM gather coefficients, one vector.
* `keccakRecordsProtocolSpec`: per partition, its record phase, then its address.
* `keccakRecordLengths`: the length of each partition's record phase.

## Main results

* `keccakRam_exactlyPricedBy`: the RAM gathers are exactly priced by their rows.
* `keccakRecords_exactlyPricedBy`: the record phases are exactly priced by their rows.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor Interaction.TwoParty.Lens
open Verifier.Transcript (F128)
open Ledger (ChallengeGroup GroupKind group)
open Ledger.Epoch1 (coordinates)
open Ledger.Full (KeccakShape)

/-! ### The RAM gathers before Spartan -/

/-- **The Xkeccak RAM gather exchange.** The verifier draws one coefficient per RAM endpoint,
`count` in all, and the prover sends nothing.

Rust draws the coefficients one at a time, with nothing between them. The spec draws them as one
vector, as the ledger does. `runDuplexFrom_drawScalars_bind_squeeze` shows that the single draws
are one squeeze of that vector, at every length.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs::RoutedClaims::register_ram`,
`crates/binary-jolt-verifier/src/bitz/bridge/ports.rs::register_port_gathers_with` -/
abbrev keccakRamProtocolSpec (count : ℕ) : OracleProtocolSpec :=
  OracleProtocolSpec.challenge (Fin count → F128) OracleProtocolSpec.done

/-- **The Xkeccak RAM gathers are exactly priced by their rows.** The rows are one plain draw of
two coefficients plus one per partition. It prices the one vector challenge.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
theorem keccakRam_exactlyPricedBy (keccak : KeccakShape) :
    ExactlyPricedBy keccak.ramEvents (keccakRamProtocolSpec (2 + keccak.partitions.length)) := by
  have draw := exactlyPricedBy_vectorDraw .keccakRam (guard := .plain)
    (group (.linear (2 + keccak.partitions.length)) 0) rfl exactlyPricedBy_done
  rw [coordinates_group, List.append_nil] at draw
  exact draw

/-! ### The record phases at the bytecode stage -/

/-- **The groups of a partition's record phase.** Two coefficients, one more in a second
relation, then the mirror coefficients in a third.
`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::KeccakPortShape::record_phase` -/
def keccakRecordGroups (shape : Ledger.Full.KeccakPartition) : List ChallengeGroup :=
  group (.linear 2) 0 ++ group (.linear 1) 1 ++ group (.linear shape.recordMirrors) 2

/-- **The lengths of the record phases**, one per occupied partition, short first. -/
def keccakRecordLengths (partitions : List (Ledger.Full.Partition × Ledger.Full.KeccakPartition)) :
    List ℕ :=
  partitions.map fun (_, shape) => coordinates (keccakRecordGroups shape)

/-- **The Xkeccak record exchange.** Per partition in turn, the verifier draws its record phase,
one vector of `n` elements. The prover then sends the partition's address, one field element,
which the verifier absorbs.
`crates/binary-jolt-verifier/src/stages/link/keccak/framework.rs::KeccakChain::draw_records`,
`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::KeccakPortShape::draw_link` -/
def keccakRecordsProtocolSpec : List ℕ → OracleProtocolSpec
  | [] => OracleProtocolSpec.done
  | n :: lengths => OracleProtocolSpec.challenge (Fin n → F128)
      (OracleProtocolSpec.message F128 fun _ => keccakRecordsProtocolSpec lengths)

/-- An absorb in front adds no ledger node. -/
theorem ledgerNodes_absorb_cons (input : Ledger.Full.Absorb) (es : List Ledger.Full.Event) :
    ledgerNodes (.absorb input :: es) = ledgerNodes es := by
  simp [ledgerNodes, Ledger.Full.Event.nodes]

/-- **The Xkeccak record phases are exactly priced by their rows.** Each partition's phase is one
node, or none with an empty vector. The address is a prover message, and its absorb has no node.
`crates/binary-jolt-verifier/src/stages/link/keccak/framework.rs::KeccakChain::draw_records` -/
theorem keccakRecords_exactlyPricedBy (keccak : KeccakShape) :
    ExactlyPricedBy keccak.recordEvents
      (keccakRecordsProtocolSpec (keccakRecordLengths keccak.partitions)) := by
  unfold KeccakShape.recordEvents
  generalize keccak.partitions = partitions
  induction partitions with
  | nil => exact exactlyPricedBy_done
  | cons head tail ih =>
    obtain ⟨partition, shape⟩ := head
    have address : ExactlyPricedBy (.absorb (.keccakAddress partition) ::
        tail.flatMap fun (partition, shape) =>
          Ledger.Full.draw (.keccakRecords partition) (.phase 1) (keccakRecordGroups shape) ++
            [.absorb (.keccakAddress partition)])
        (OracleProtocolSpec.message F128 fun _ =>
          keccakRecordsProtocolSpec (keccakRecordLengths tail)) :=
      ExactlyPricedBy.message fun _ =>
        ExactlyPricedBy.of_nodes_eq (ledgerNodes_absorb_cons _ _).symm ih
    have phase := exactlyPricedBy_vectorDraw (.keccakRecords partition) (guard := .phase 1)
      (keccakRecordGroups shape) rfl address
    rw [List.flatMap_cons, List.append_assoc]
    exact phase

end BinaryJoltQed.Piop.Composition.Full
