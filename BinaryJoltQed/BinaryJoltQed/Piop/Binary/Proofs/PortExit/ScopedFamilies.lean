import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Link.Readers
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.ScopedDescriptors

/-!
# A linked family over its layouts at its scoped degrees

A linked family over its layouts (`LinkedKeccak.onLayouts`, `LinkedBigint.onLayouts`) takes its
round degrees and their degree laws as inputs. Rust does not take them as inputs: it computes
each member's degrees from the scopes of the member's columns. This file builds each linked
family at those scoped degrees (`keccakScopedDegrees`, `bigintScopedDegrees`), where the degree
laws hold with no premise (`keccakDescriptor_scopedDegreeLaws`,
`bigintDescriptor_scopedDegreeLaws`).

The scoped degrees are stated on a descriptor that some degrees complete. They read only the
geometry's shape, so any degrees give the same ones (`layoutScopedDegrees_eq`). The definitions
below complete it with zero degrees.

## Main definitions

* `LinkedKeccak.onScopedLayouts`: a linked Keccak partition at its scoped degrees.
* `LinkedBigint.onScopedLayouts`: a linked Xbigint class at its scoped degrees.

`crates/binary-jolt-verifier/src/stages/reduce/ports/builder.rs::Builder::finish`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/late.rs::LateInputs::links`
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript
open BinaryJoltQed.Piop.Ports (KeccakPortRecord BigintPortRecord)
open Memory.Read.Epoch1 (Endpoint)

variable {O : OracleBundle} {S : Type}

/-- **A linked Keccak partition over its layouts, at its scoped degrees.** Each member's round
degrees are the ones Rust computes from its columns' scopes, so the descriptor's degree laws
hold by `keccakDescriptor_scopedDegreeLaws`.

`crates/binary-jolt-verifier/src/stages/reduce/ports/builder.rs::Builder::finish`,
`crates/binary-jolt-verifier/src/stages/link/keccak_port/geometry.rs::port_family` -/
abbrev LinkedKeccak.onScopedLayouts {sponge : Bool} (called : Fin 2 → Bool) (capacity : ℕ)
    (records : O.Data → List KeccakPortRecord) (bitPoint : Fin 6 → F128)
    (endpoints : S → List Endpoint) (layouts : PortedLayouts (keccakPortCount sponge))
    (points : PortedPoints)
    (indicator : O.Data → PointerOf → ℕ → Vertex (keccakRecordBits capacity) → ℕ → F128)
    (plan : PortedPlan (keccakRecordBits capacity) 2 (keccakPortCount sponge)) (pointBits : ℕ)
    (claims : PortedClaims S) (address : LinkAddressReads O S (keccakRecordBits capacity)) :
    LinkedKeccak O S sponge :=
  LinkedKeccak.onLayouts called capacity records bitPoint endpoints layouts points indicator plan
    pointBits claims
    (keccakScopedDegrees capacity bitPoint endpoints points pointBits claims sponge called records
      layouts indicator plan ⟨0, 0, 0, 0⟩)
    (keccakDescriptor_scopedDegreeLaws capacity bitPoint endpoints points pointBits claims sponge
      called records layouts indicator plan ⟨0, 0, 0, 0⟩)
    address

/-- **A linked Xbigint class over its layouts, at its scoped degrees.** Each member's round
degrees are the ones Rust computes from its columns' scopes, so the descriptor's degree laws
hold by `bigintDescriptor_scopedDegreeLaws`.

`crates/binary-jolt-verifier/src/stages/reduce/ports/builder.rs::Builder::finish`,
`crates/binary-jolt-verifier/src/statement/bigint/ports.rs::port_family` -/
abbrev LinkedBigint.onScopedLayouts {flavour : Fin 10} (capacity live : ℕ)
    (records : O.Data → List (BigintPortRecord flavour)) (bitPoint : Fin 6 → F128)
    (endpoints : S → List Endpoint) (layouts : PortedLayouts (bigintPortCount flavour))
    (points : PortedPoints)
    (indicator : O.Data → PointerOf → ℕ → Vertex (bigintRecordBits capacity) → ℕ → F128)
    (plan : PortedPlan (bigintRecordBits capacity) 1 (bigintPortCount flavour)) (pointBits : ℕ)
    (claims : PortedClaims S) (address : LinkAddressReads O S (bigintRecordBits capacity))
    (weights : ClassLinkReads O S (bigintRecordBits capacity)) : LinkedBigint O S flavour :=
  LinkedBigint.onLayouts capacity live records bitPoint endpoints layouts points indicator plan
    pointBits claims
    (bigintScopedDegrees capacity bitPoint endpoints points pointBits claims flavour live records
      layouts indicator plan ⟨0, 0, 0, 0⟩)
    (bigintDescriptor_scopedDegreeLaws capacity bitPoint endpoints points pointBits claims flavour
      live records layouts indicator plan ⟨0, 0, 0, 0⟩)
    address weights

end BinaryJoltQed.Piop.Reduce.Ports.Ported
