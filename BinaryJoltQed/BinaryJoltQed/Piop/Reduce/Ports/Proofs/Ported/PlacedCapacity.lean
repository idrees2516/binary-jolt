import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Link.Terms
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Epoch1.Materialization

/-!
# Crossing tables read from the placed sheets leave the ranks past capacity unused

The crossing terminals agree with their summands under one law of the tables:
`PastCapacityUnused`, the ranks past a family's capacity are unused rows. That premise quantifies
over all oracle data, so it must hold for a dishonest prover too. This file shows it does, for
the tables the verifier actually sees.

## Which case holds

The law holds by construction of the view from the oracle data. Three facts carry it.

* The record pieces of a family span only its allocated ranks. `RecordPieces::new` splits the
  capacity into its binary spans
  (`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/pieces.rs::RecordPieces::new`). The
  endpoint reduces each field to segment reads on the placed blocks and a public constant
  (`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::segment_reads_with`).
* A claim's value is its stored reads over those spans. Rust adds one more term only for digit
  constants: the zero digit of a full pointer, times the mass of the ranks past the capacity
  (`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/claims.rs::tensor_claims_with`,
  `tensor_claims_with`, lines 31 to 54 and 91 to 119). Both pointers of a crossing family are
  affine, so its claims have no such term
  (`crates/binary-jolt-verifier/src/statement/straddle.rs::straddle_geometry`).
* The Lean tables have `2 ^ m` ranks. The view reads each cell from its placed rectangle, and a
  cell with no address reads as zero (`placedRows`). Every rank past the reservation has no
  address, so its row is blank on any committed data (`placedRows_unused`).

So with the view `placedView`, every theorem that took `PastCapacityUnused` as a premise holds
without it. The composed reserved protocol already discharges the premise this way.

This view reads a `PlacedHeader`, whose placement starts with the crossing rectangles. A full
placement puts the Xgf128, Keccak and Zbc rectangles first. `Epoch1.fullCrossingView` reads the
crossings after them, and `Epoch1.fullCrossingView_unused` is the same law for it
(`Piop/Reduce/Ports/Proofs/Epoch1/FullCrossings.lean`).

## Main definitions

* `placedView`: the crossing tables the verifier reads from the oracle data.

## Main statements

* `placedView_unused`: the law holds at every oracle datum.
* `crossing_familyTermsAgree_placed`: a crossing family's claims agree, with no table premise.
* `othersTermsAgree_of_placed_crossing`: the other claims agree when every other family is
  crossing.
* `termsAgree_of_linked_placed`: the host's premise when every listed family runs its linked
  contract.
* `termsAgree_of_linked_keccak_bigint_placed`: the same for a linked Keccak partition, a linked
  Xbigint class and the crossing families.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript
open BinaryJoltQed.Piop.Ports (PortId)
open BinaryJoltQed.Spec.Epoch1 (PlacedHeader)
open Epoch1 (Geometry Input Tables PastCapacityUnused PlacedBits placedRows placedRows_unused)
open General

variable {O : OracleBundle} {S : Type}

/-- **The crossing tables the verifier reads from the oracle data.** Each cell of a row is read
from its placed rectangle in the committed sheets. A cell with no address reads as zero.

Read `bits data` as the committed Boolean table of the datum `data`.

`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/pieces.rs::RecordPieces::new` -/
def placedView (frame : PlacedHeader) (bits : O.Data → PlacedBits frame) :
    O.Data → Tables (Geometry.ofPlaced frame) :=
  fun data => placedRows frame (bits data)

/-- **The placed tables leave every rank past the capacity unused, at every oracle datum.**
Those ranks have no placed cells, so their rows read as blank whatever the prover committed.

`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/pieces.rs::RecordPieces::new` -/
theorem placedView_unused (frame : PlacedHeader) (bits : O.Data → PlacedBits frame) :
    ∀ data family,
      PastCapacityUnused (Geometry.ofPlaced frame) family (placedView frame bits data family) :=
  fun data family => placedRows_unused frame (bits data) family

variable (contracts : PortId → PortFamilyContract O S) (ids : List PortId)
  {shape : Hosted.NativeShape} (native : Hosted.NativePart O shape)
  (preceding : List (HostedClaim O)) (statement : S)

/-- **A crossing family's claims agree in the batch, read from the placed sheets.** This is
`crossing_familyTermsAgree` with the verifier's view, which needs no premise on the tables.

Why each premise is there:
* `listed`, `named`: the batch runs the crossing family under its name.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::expected_final_claim` -/
theorem crossing_familyTermsAgree_placed (frame : PlacedHeader) (bits : O.Data → PlacedBits frame)
    (family : StraddleFamily) (input : S → Input (Geometry.ofPlaced frame)) {id : PortId}
    (listed : id ∈ ids)
    (named : contracts id = crossingContract _ family (placedView frame bits) input) :
    FamilyTermsAgree contracts ids native preceding statement id :=
  crossing_familyTermsAgree contracts ids native preceding statement _ family _ input listed
    named fun data => placedView_unused frame bits data family

/-- **The other claims agree when every other family is crossing**, read from the placed sheets.

Why each premise is there:
* `nativeAgree`, `early`: the native terms and the earlier claims agree.
* `crossing`: every listed family other than `skip` is a straddle family.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::with_port_members` -/
theorem othersTermsAgree_of_placed_crossing (frame : PlacedHeader)
    (bits : O.Data → PlacedBits frame) (input : S → Input (Geometry.ofPlaced frame))
    (skip : PortId) (nativeAgree : Hosted.NativeTermsAgree native)
    (early : PrecedingTermsAgree contracts ids native preceding statement)
    (crossing : ∀ id ∈ ids, id ≠ skip →
      ∃ family, contracts id = crossingContract _ family (placedView frame bits) input) :
    OthersTermsAgree contracts ids native preceding statement skip :=
  othersTermsAgree_of_crossing contracts ids native preceding statement _ _ input skip
    nativeAgree early crossing (placedView_unused frame bits)

/-- **The host's premise when every listed family runs its linked contract**, with the crossing
tables read from the placed sheets. This is `termsAgree_of_linked` with no table premise.

Why each premise is there:
* `named`: each listed family runs its linked contract, with its reader laws.
* `nativeAgree`, `early`: the native terms and the earlier claims agree.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::with_port_members` -/
theorem termsAgree_of_linked_placed (frame : PlacedHeader) (bits : O.Data → PlacedBits frame)
    (input : S → Input (Geometry.ofPlaced frame))
    (named : ∀ id ∈ ids, LinkedFamilyNamed contracts _ (placedView frame bits) input id)
    (nativeAgree : Hosted.NativeTermsAgree native)
    (early : PrecedingTermsAgree contracts ids native preceding statement)
    (draws : Draws contracts ids) :
    Hosted.TermsAgree native (membersAt contracts ids preceding statement draws) :=
  termsAgree_of_linked contracts ids native preceding statement _ _ input named
    (placedView_unused frame bits) nativeAgree early draws

/-- **The host's premise for a linked Keccak partition, a linked Xbigint class and the crossing
families**, read from the placed sheets. This is `termsAgree_of_linked_keccak_bigint` with no
table premise.

Why each premise is there:
* `keccakReaders`, `keccakNamed`: the partition's reader laws and its name.
* `bigintReaders`, `bigintNamed`: the class's reader laws and its name.
* `crossing`: every other listed family is a straddle family over the placed sheets.
* `nativeAgree`, `early`: the native terms and the earlier claims agree.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::with_port_members` -/
theorem termsAgree_of_linked_keccak_bigint_placed {sponge : Bool}
    (keccak : LinkedKeccak O S sponge) (keccakReaders : keccak.ReaderLaws)
    (keccakNamed : contracts (.keccak sponge) = keccak.contract)
    {flavour : Fin 10} (bigint : LinkedBigint O S flavour) (bigintReaders : bigint.ReaderLaws)
    (bigintNamed : contracts (.bigint flavour) = bigint.contract)
    (frame : PlacedHeader) (bits : O.Data → PlacedBits frame)
    (input : S → Input (Geometry.ofPlaced frame))
    (crossing : ∀ id ∈ ids, id ≠ .keccak sponge → id ≠ .bigint flavour →
      ∃ family, contracts id = crossingContract _ family (placedView frame bits) input)
    (nativeAgree : Hosted.NativeTermsAgree native)
    (early : PrecedingTermsAgree contracts ids native preceding statement)
    (draws : Draws contracts ids) :
    Hosted.TermsAgree native (membersAt contracts ids preceding statement draws) :=
  termsAgree_of_linked_keccak_bigint contracts ids native preceding statement keccak
    keccakReaders keccakNamed bigint bigintReaders bigintNamed _ _ input crossing
    (placedView_unused frame bits) nativeAgree early draws

end BinaryJoltQed.Piop.Reduce.Ports.Ported
