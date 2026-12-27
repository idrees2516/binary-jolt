import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.NativeTerms
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Epoch1.FullCrossings

/-!
# The port batch's terms agree with crossing tables read from the full placement

`PlacedCapacity` discharges the table law of the crossing terminals for `placedView`, which reads
an epoch-1 `PlacedHeader`. That placement starts with the crossing rectangles. A full placement
puts the Xgf128, Keccak and Zbc rectangles first, and Rust reads the crossings after them
(`statement/straddle.rs::FamilyDescriptor::straddle_rectangles`).

This file restates the crossing statements of `PlacedCapacity` and `NativeTerms` with the view
`Epoch1.fullCrossingView`. Its law `fullCrossingView_unused` holds at every oracle datum and at
every offset, so no statement here takes a table premise. Each statement holds for the supplied
offset `start` and the listed contracts. None of them requires the named Keccak and Xbigint
families to occur in `ids`. A full shape supplies the geometry, the placement and the offset
(`Spec.Full.Epoch1.Shape.crossingView`). Deriving from admission that this offset, the order of
`ids` and the crossing kinds are Rust's is left to the concrete instantiation; this file does not.

## Main statements

* `crossing_familyTermsAgree_full`: a crossing family's claims agree, with no table premise.
* `termsAgree_of_linked_full`: the host's premise when every listed family runs its linked
  contract.
* `termsAgree_of_linked_keccak_bigint_full`: the same for a linked Keccak partition, a linked
  Xbigint class and the crossing families.
* `termsAgree_of_bytecode_host_full`: the same for the bytecode host.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript
open BinaryJoltQed.Piop.Ports (PortId)
open BinaryJoltQed.Piop.Memory.Bytecode (bytecodeNative NativeConfiguration Occupancy Points
  addedDraws)
open Epoch1 (Geometry Input SheetBits fullCrossingView fullCrossingView_unused)
open General

section Generic

variable {O : OracleBundle} {S : Type}
  (contracts : PortId → PortFamilyContract O S) (ids : List PortId)
  {shape : Hosted.NativeShape} (native : Hosted.NativePart O shape)
  (preceding : List (HostedClaim O)) (statement : S)
  (geometry : Geometry) (placement : BinaryJoltQed.Full.Placement) (start : ℕ)
  (bits : O.Data → SheetBits geometry.ports.logCycles placement.logSheets)
  (input : S → Input geometry)

/-- **A crossing family's claims agree in the batch, read from the full placement.** This is
`crossing_familyTermsAgree` with the view `fullCrossingView`, which needs no table premise.

Why each premise is there:
* `listed`, `named`: the batch runs the crossing family under its name.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::expected_final_claim` -/
theorem crossing_familyTermsAgree_full (family : StraddleFamily) {id : PortId}
    (listed : id ∈ ids)
    (named : contracts id =
      crossingContract geometry family (fullCrossingView geometry placement start bits) input) :
    FamilyTermsAgree contracts ids native preceding statement id :=
  crossing_familyTermsAgree contracts ids native preceding statement geometry family _ input
    listed named fun data => fullCrossingView_unused geometry placement start bits data family

/-- **The host's premise when every listed family runs its linked contract**, with the crossing
tables read from the full placement. This is `termsAgree_of_linked` with no table premise.

Why each premise is there:
* `named`: each listed family runs its linked contract, with its reader laws.
* `nativeAgree`, `early`: the native terms and the earlier claims agree.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::with_port_members` -/
theorem termsAgree_of_linked_full
    (named : ∀ id ∈ ids, LinkedFamilyNamed contracts geometry
      (fullCrossingView geometry placement start bits) input id)
    (nativeAgree : Hosted.NativeTermsAgree native)
    (early : PrecedingTermsAgree contracts ids native preceding statement)
    (draws : Draws contracts ids) :
    Hosted.TermsAgree native (membersAt contracts ids preceding statement draws) :=
  termsAgree_of_linked contracts ids native preceding statement geometry _ input named
    (fullCrossingView_unused geometry placement start bits) nativeAgree early draws

/-- **The host's premise for a linked Keccak partition, a linked Xbigint class and the crossing
families**, read from the full placement. This is `termsAgree_of_linked_keccak_bigint` with no
table premise. It holds for any offset `start`, and it does not ask the two named families to be
listed in `ids`. It does not show that `start` is the admitted offset.

Why each premise is there:
* `keccakReaders`, `keccakNamed`: the partition's reader laws and its name.
* `bigintReaders`, `bigintNamed`: the class's reader laws and its name.
* `crossing`: every other listed family is a straddle family over the full placement.
* `nativeAgree`, `early`: the native terms and the earlier claims agree.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::with_port_members` -/
theorem termsAgree_of_linked_keccak_bigint_full {sponge : Bool}
    (keccak : LinkedKeccak O S sponge) (keccakReaders : keccak.ReaderLaws)
    (keccakNamed : contracts (.keccak sponge) = keccak.contract)
    {flavour : Fin 10} (bigint : LinkedBigint O S flavour) (bigintReaders : bigint.ReaderLaws)
    (bigintNamed : contracts (.bigint flavour) = bigint.contract)
    (crossing : ∀ id ∈ ids, id ≠ .keccak sponge → id ≠ .bigint flavour →
      ∃ family, contracts id =
        crossingContract geometry family (fullCrossingView geometry placement start bits) input)
    (nativeAgree : Hosted.NativeTermsAgree native)
    (early : PrecedingTermsAgree contracts ids native preceding statement)
    (draws : Draws contracts ids) :
    Hosted.TermsAgree native (membersAt contracts ids preceding statement draws) :=
  termsAgree_of_linked_keccak_bigint contracts ids native preceding statement keccak
    keccakReaders keccakNamed bigint bigintReaders bigintNamed geometry _ input crossing
    (fullCrossingView_unused geometry placement start bits) nativeAgree early draws

end Generic

variable {S : Type} {admitted : Verifier.Admitted} {bundle : OracleBundle}
  (contracts : PortId → PortFamilyContract bundle S) (ids : List PortId)

/-- **The host's premise for the bytecode host, read from the full placement.** This is
`termsAgree_of_bytecode_host` with the crossing tables read after the Xgf128, Keccak and Zbc
rectangles.

Why each premise is there:
* `keccakReaders` to `bigintNamed`: the two linked families, their reader laws and their names.
* `crossing`: every other listed family is a straddle family over the full placement.
* `split`: the earlier claims are the early members of `partitions`, then `records`, Rust's
  host order.
* `laws`: each record member has the own-terminal law.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::with_port_members` -/
theorem termsAgree_of_bytecode_host_full (trace : bundle.Data → BitTable admitted)
    (native : NativeConfiguration admitted) (occupancy : Occupancy) (points : Points admitted)
    (coefficients : Fin (17 + addedDraws native occupancy) → F128)
    (preceding : List (HostedClaim bundle)) (statement : S)
    {sponge : Bool} (keccak : LinkedKeccak bundle S sponge) (keccakReaders : keccak.ReaderLaws)
    (keccakNamed : contracts (.keccak sponge) = keccak.contract)
    {flavour : Fin 10} (bigint : LinkedBigint bundle S flavour)
    (bigintReaders : bigint.ReaderLaws)
    (bigintNamed : contracts (.bigint flavour) = bigint.contract)
    (geometry : Geometry) (placement : BinaryJoltQed.Full.Placement) (start : ℕ)
    (bits : bundle.Data → SheetBits geometry.ports.logCycles placement.logSheets)
    (input : S → Input geometry)
    (crossing : ∀ id ∈ ids, id ≠ .keccak sponge → id ≠ .bigint flavour →
      ∃ family, contracts id =
        crossingContract geometry family (fullCrossingView geometry placement start bits) input)
    (partitions : List (EarlyPartition bundle)) (records : List (HostedClaim bundle))
    (split : preceding = earlyClaims partitions ++ records)
    (laws : ∀ c ∈ records, OwnTerminalLaw c) (draws : Draws contracts ids) :
    Hosted.TermsAgree (bytecodeNative (bundle := bundle) trace native occupancy points coefficients)
      (membersAt contracts ids preceding statement draws) :=
  termsAgree_of_linked_keccak_bigint_full contracts ids _ preceding statement geometry placement
    start bits input keccak keccakReaders keccakNamed bigint bigintReaders bigintNamed crossing
    (bytecode_nativeTermsAgree trace native occupancy points coefficients)
    (split ▸ precedingTermsAgree_of_early contracts ids _ partitions records statement laws)
    draws

end BinaryJoltQed.Piop.Reduce.Ports.Ported
