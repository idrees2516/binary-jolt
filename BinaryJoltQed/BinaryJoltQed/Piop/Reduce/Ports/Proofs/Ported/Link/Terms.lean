import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.CrossingBatch
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Link.Address
import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.Keccak
import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.Bigint

/-!
# The terms of a port batch agree when each family runs its linked contract

The host needs `Hosted.TermsAgree` for every member of a port batch. This file derives it family
by family. Each occupied family runs its linked contract: a straddle family its crossing
contract, a Keccak partition or an Xbigint class its record members followed by its link
members. The link members are the members Rust plans, with no free member left.

## What Rust does

Rust plans a ported family's record members, then its link members, and runs them in that order
(`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/geometry.rs::FamilyPlan::new`;
`geometry.rs::port_schedule`). The record members are `PortAccess`, `PortWrite`, `PortBounds`,
`PortOneHot` (`crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs::member_relations`).
The kind of link follows the family's kind
(`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/late.rs::LateInputs::links`). So the
member lists are:

* Keccak partition, five members: `PortAccess`, `PortWrite`, `PortBounds`, `PortOneHot`,
  `LinkAddr`. The link is the router's flag link, with no weight.
* Xbigint class, six members: `PortAccess`, `PortWrite`, `PortBounds`, `PortOneHot`,
  `LinkAddr`, `LinkWeights`. The link is the router's class link with its weight $w_c$.
* Straddle family: its crossing members, and no link member.

## How the Lean reads it

`LinkedKeccak` and `LinkedBigint` collect what builds the linked contract of one ported family.
Their `contract` is `PortedFamily.withLinks` of the descriptor's family, with the link list
`keccakAddressLinks` or `bigintAddressLinks`. Their `ReaderLaws` are the reader laws of the
record members and of each link member.

`LinkedFamilyNamed` says which linked contract the batch runs under one `PortId`.
`termsAgree_of_linked` gives the host's premise when every listed family is named so.

## Main definitions

* `LinkedKeccak`, `LinkedKeccak.contract`, `LinkedKeccak.ReaderLaws`: a linked Keccak partition.
* `LinkedBigint`, `LinkedBigint.contract`, `LinkedBigint.ReaderLaws`: a linked Xbigint class.
* `LinkedFamilyNamed`: the linked contract of one occupied family.

## Main statements

* `LinkedKeccak.familyTermsAgree`, `LinkedBigint.familyTermsAgree`: one family's terms agree.
* `familyTermsAgree_of_linked`: the same for any occupied family.
* `termsAgree_of_families`: the host's premise from each family's agreement.
* `termsAgree_of_linked`: the host's premise when every listed family is linked.
* `termsAgree_of_linked_keccak_bigint`: the same for a Keccak partition and an Xbigint class.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript
open BinaryJoltQed.Piop.Ports (PortId KeccakPortRecord BigintPortRecord)
open Epoch1 (Geometry Input Tables PastCapacityUnused)
open Memory.Read.Epoch1 (Endpoint)
open General

/-! ### A linked Keccak partition -/

/-- **A linked Keccak partition**: the Keccak descriptor's inputs, its degree laws, and the reads
of its `LinkAddr` member.

How to read it. `called` lists the flavours that the port plan activates. `records data` is the
committed table, `bitPoint` the bridge's word-bit point $p$, and `endpoints` the bridge's
endpoints. `address` holds what `LinkAddr` reads over the partition's record coordinates.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/late.rs::LateInputs::links` -/
structure LinkedKeccak (O : OracleBundle) (S : Type) (sponge : Bool) where
  /-- The flavours that the port plan activates. -/
  called : Fin 2 → Bool
  /-- The partition's admitted capacity. -/
  capacity : ℕ
  /-- The committed Keccak records. -/
  records : O.Data → List KeccakPortRecord
  /-- The bridge's word-bit point $p$. -/
  bitPoint : Fin 6 → F128
  /-- The bridge's endpoints, each with its coefficient. -/
  endpoints : S → List Endpoint
  /-- The partition's geometry. -/
  geometry : PortedGeometry O S (keccakLaneBits sponge called) (keccakRecordBits capacity) 2
    (keccakPortCount sponge)
  /-- The geometry's round degrees fit the record members. -/
  laws : (keccakDescriptor sponge called capacity records bitPoint endpoints geometry).DegreeLaws
  /-- What the `LinkAddr` member reads. -/
  address : LinkAddressReads O S (keccakRecordBits capacity)

namespace LinkedKeccak

variable {O : OracleBundle} {S : Type} {sponge : Bool} (port : LinkedKeccak O S sponge)

/-- The Keccak descriptor of a linked partition. -/
abbrev descriptor : PortedDescriptor O S :=
  keccakDescriptor sponge port.called port.capacity port.records port.bitPoint port.endpoints
    port.geometry

/-- **The linked contract of a Keccak partition**: its four record members, then `LinkAddr`.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/geometry.rs::FamilyPlan::new` -/
def contract : PortFamilyContract O S :=
  ((PortedFamily.ofDescriptor port.descriptor port.laws).withLinks
    (keccakAddressLinks port.address)).contract

/-- **The reader laws of a linked Keccak partition.** On honest fields, the readers give each
record member's columns and each read of `LinkAddr`. -/
structure ReaderLaws : Prop where
  /-- The record members' readers find each column's value in the honest fields. -/
  opens : port.descriptor.FieldsOpenColumns
  /-- The endpoint's readers give every read of `LinkAddr`. -/
  address : port.address.OpensLinkAddress port.descriptor

end LinkedKeccak

/-! ### A linked Xbigint class -/

/-- **A linked Xbigint class**: the Xbigint descriptor's inputs, its degree laws, and the reads of
its `LinkAddr` and `LinkWeights` members.

How to read it. `live` is the class's live record count. The other descriptor inputs read as in
`LinkedKeccak`. `weights` holds what `LinkWeights` reads, with target $w_c$.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/late.rs::LateInputs::links` -/
structure LinkedBigint (O : OracleBundle) (S : Type) (flavour : Fin 10) where
  /-- The class's admitted capacity. -/
  capacity : ℕ
  /-- The class's live record count. -/
  live : ℕ
  /-- The committed Xbigint records. -/
  records : O.Data → List (BigintPortRecord flavour)
  /-- The bridge's word-bit point $p$. -/
  bitPoint : Fin 6 → F128
  /-- The bridge's endpoints, each with its coefficient. -/
  endpoints : S → List Endpoint
  /-- The class's geometry. -/
  geometry : PortedGeometry O S (bigintLaneBits flavour) (bigintRecordBits capacity) 1
    (bigintPortCount flavour)
  /-- The geometry's round degrees fit the record members. -/
  laws : (bigintDescriptor flavour capacity live records bitPoint endpoints geometry).DegreeLaws
  /-- What the `LinkAddr` member reads. -/
  address : LinkAddressReads O S (bigintRecordBits capacity)
  /-- What the `LinkWeights` member reads. -/
  weights : ClassLinkReads O S (bigintRecordBits capacity)

namespace LinkedBigint

variable {O : OracleBundle} {S : Type} {flavour : Fin 10} (port : LinkedBigint O S flavour)

/-- The Xbigint descriptor of a linked class. -/
abbrev descriptor : PortedDescriptor O S :=
  bigintDescriptor flavour port.capacity port.live port.records port.bitPoint port.endpoints
    port.geometry

/-- **The linked contract of an Xbigint class**: its four record members, then `LinkAddr` and
`LinkWeights`.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/geometry.rs::FamilyPlan::new` -/
def contract : PortFamilyContract O S :=
  ((PortedFamily.ofDescriptor port.descriptor port.laws).withLinks
    (bigintAddressLinks port.address port.weights)).contract

/-- **The reader laws of a linked Xbigint class.** On honest fields, the readers give each record
member's columns, each read of `LinkAddr` and each cycle digit of `LinkWeights`. -/
structure ReaderLaws : Prop where
  /-- The record members' readers find each column's value in the honest fields. -/
  opens : port.descriptor.FieldsOpenColumns
  /-- The endpoint's readers give every read of `LinkAddr`. -/
  address : port.address.OpensLinkAddress port.descriptor
  /-- The endpoint's readers give the cycle digits of `LinkWeights` at $r_3$. -/
  cycle : port.weights.OpensLinkCycle port.descriptor

end LinkedBigint

/-! ### Each family's terms agree -/

variable {O : OracleBundle} {S : Type}
  (contracts : PortId → PortFamilyContract O S) (ids : List PortId)
  {shape : Hosted.NativeShape} (native : Hosted.NativePart O shape)
  (preceding : List (HostedClaim O)) (statement : S)

/-- **A linked Keccak partition's claims agree in the batch.** Every claim of its five members
is its summand at its point, with the batch's honest blocks.

Why each premise is there:
* `listed`, `named`: the batch runs the partition's linked contract under its name.
* `readers`: the reader laws of the record members and of `LinkAddr`.

The proof uses `withLinks_claims_agree` at the block of the family's first member, which holds
the honest fields at the batch's mirror draws.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::with_port_members` -/
theorem LinkedKeccak.familyTermsAgree {sponge : Bool} (port : LinkedKeccak O S sponge)
    (readers : port.ReaderLaws) (listed : PortId.keccak sponge ∈ ids)
    (named : contracts (.keccak sponge) = port.contract) :
    FamilyTermsAgree contracts ids native preceding statement (.keccak sponge) :=
  ported_familyTermsAgree contracts ids native preceding statement port.laws readers.opens
    (LinkAddressReads.keccakAddressLinks_readFields readers.address) listed named

/-- **A linked Xbigint class's claims agree in the batch.** Every claim of its six members is
its summand at its point, with the batch's honest blocks.

Why each premise is there:
* `listed`, `named`: the batch runs the class's linked contract under its name.
* `readers`: the reader laws of the record members, `LinkAddr` and `LinkWeights`.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::with_port_members` -/
theorem LinkedBigint.familyTermsAgree {flavour : Fin 10} (port : LinkedBigint O S flavour)
    (readers : port.ReaderLaws) (listed : PortId.bigint flavour ∈ ids)
    (named : contracts (.bigint flavour) = port.contract) :
    FamilyTermsAgree contracts ids native preceding statement (.bigint flavour) :=
  ported_familyTermsAgree contracts ids native preceding statement port.laws readers.opens
    (LinkAddressReads.bigintAddressLinks_readFields readers.address readers.cycle) listed named

/-- **The linked contract that the batch runs under one family.** A Keccak partition runs a
`LinkedKeccak` contract, an Xbigint class a `LinkedBigint` contract, each with its reader laws.
A straddle family runs a crossing contract, with the batch's geometry, tables and input map.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/late.rs::LateInputs::links` -/
def LinkedFamilyNamed (geometry : Geometry) (view : O.Data → Tables geometry)
    (input : S → Input geometry) : PortId → Prop
  | .keccak sponge => ∃ port : LinkedKeccak O S sponge,
      port.ReaderLaws ∧ contracts (.keccak sponge) = port.contract
  | .bigint flavour => ∃ port : LinkedBigint O S flavour,
      port.ReaderLaws ∧ contracts (.bigint flavour) = port.contract
  | .straddleLoad => ∃ family, contracts .straddleLoad = crossingContract geometry family view input
  | .straddleStore => ∃ family,
      contracts .straddleStore = crossingContract geometry family view input

/-- **A listed family that runs its linked contract has agreeing terms.**

Why each premise is there:
* `listed`, `named`: the batch runs family `id` under its linked contract.
* `unused`: the crossing tables leave every family's ranks past its capacity unused. Only a
  straddle family needs it.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::with_port_members` -/
theorem familyTermsAgree_of_linked (geometry : Geometry) (view : O.Data → Tables geometry)
    (input : S → Input geometry)
    (unused : ∀ data family, PastCapacityUnused geometry family (view data family))
    {id : PortId} (listed : id ∈ ids)
    (named : LinkedFamilyNamed contracts geometry view input id) :
    FamilyTermsAgree contracts ids native preceding statement id := by
  cases id <;> simp only [LinkedFamilyNamed] at named
  case keccak sponge =>
    obtain ⟨port, readers, same⟩ := named
    exact port.familyTermsAgree contracts ids native preceding statement readers listed same
  case bigint flavour =>
    obtain ⟨port, readers, same⟩ := named
    exact port.familyTermsAgree contracts ids native preceding statement readers listed same
  case straddleLoad =>
    obtain ⟨family, same⟩ := named
    exact crossing_familyTermsAgree contracts ids native preceding statement geometry family
      view input listed same (unused · family)
  case straddleStore =>
    obtain ⟨family, same⟩ := named
    exact crossing_familyTermsAgree contracts ids native preceding statement geometry family
      view input listed same (unused · family)

/-! ### The batch's terms agree -/

/-- **The host's premise from each family's agreement.** If the native terms, the earlier claims
and the claims of every listed family agree, the batch's terms agree at every draw.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::with_port_members` -/
theorem termsAgree_of_families (nativeAgree : Hosted.NativeTermsAgree native)
    (early : PrecedingTermsAgree contracts ids native preceding statement)
    (families : ∀ id ∈ ids, FamilyTermsAgree contracts ids native preceding statement id)
    (draws : Draws contracts ids) :
    Hosted.TermsAgree native (membersAt contracts ids preceding statement draws) := by
  refine ⟨nativeAgree, memberTermsAgree_of_claims native _
    (General.portClaims_shapes contracts ids statement (drawOf contracts ids draws) preceding) ?_⟩
  intro data point c member
  simp only [General.portClaims, List.mem_append, List.mem_flatMap] at member
  rcases member with earlier | ⟨id, listed, own⟩
  · exact early draws data point c earlier
  · exact families id listed draws data point c own

/-- **The host's premise when every listed family runs its linked contract.** The batch's terms
agree at every draw.

Why each premise is there:
* `named`: each listed family runs its linked contract, with its reader laws.
* `unused`: the crossing tables leave the ranks past each capacity unused.
* `nativeAgree`, `early`: the native terms and the earlier claims agree.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::with_port_members` -/
theorem termsAgree_of_linked (geometry : Geometry) (view : O.Data → Tables geometry)
    (input : S → Input geometry)
    (named : ∀ id ∈ ids, LinkedFamilyNamed contracts geometry view input id)
    (unused : ∀ data family, PastCapacityUnused geometry family (view data family))
    (nativeAgree : Hosted.NativeTermsAgree native)
    (early : PrecedingTermsAgree contracts ids native preceding statement)
    (draws : Draws contracts ids) :
    Hosted.TermsAgree native (membersAt contracts ids preceding statement draws) :=
  termsAgree_of_families contracts ids native preceding statement nativeAgree early
    (fun id listed => familyTermsAgree_of_linked contracts ids native preceding statement
      geometry view input unused listed (named id listed))
    draws

/-- **The host's premise for a batch with a linked Keccak partition and a linked Xbigint class.**
The batch runs partition `sponge` and class `flavour` under their linked contracts, of five and
six members. Every other listed family is a crossing family. Then the batch's terms agree at
every draw.

Why each premise is there:
* `keccakReaders`, `keccakNamed`: the partition's reader laws and its name.
* `bigintReaders`, `bigintNamed`: the class's reader laws and its name.
* `crossing`, `unused`: every other family is a straddle family whose tables leave the ranks
  past its capacity unused.
* `nativeAgree`, `early`: the native terms and the earlier claims agree.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::with_port_members` -/
theorem termsAgree_of_linked_keccak_bigint {sponge : Bool} (keccak : LinkedKeccak O S sponge)
    (keccakReaders : keccak.ReaderLaws)
    (keccakNamed : contracts (.keccak sponge) = keccak.contract)
    {flavour : Fin 10} (bigint : LinkedBigint O S flavour) (bigintReaders : bigint.ReaderLaws)
    (bigintNamed : contracts (.bigint flavour) = bigint.contract)
    (geometry : Geometry) (view : O.Data → Tables geometry) (input : S → Input geometry)
    (crossing : ∀ id ∈ ids, id ≠ .keccak sponge → id ≠ .bigint flavour →
      ∃ family, contracts id = crossingContract geometry family view input)
    (unused : ∀ data family, PastCapacityUnused geometry family (view data family))
    (nativeAgree : Hosted.NativeTermsAgree native)
    (early : PrecedingTermsAgree contracts ids native preceding statement)
    (draws : Draws contracts ids) :
    Hosted.TermsAgree native (membersAt contracts ids preceding statement draws) := by
  refine termsAgree_of_families contracts ids native preceding statement nativeAgree early
    (fun id listed => ?_) draws
  by_cases isKeccak : id = .keccak sponge
  · subst isKeccak
    exact keccak.familyTermsAgree contracts ids native preceding statement keccakReaders listed
      keccakNamed
  by_cases isBigint : id = .bigint flavour
  · subst isBigint
    exact bigint.familyTermsAgree contracts ids native preceding statement bigintReaders listed
      bigintNamed
  obtain ⟨family, same⟩ := crossing id listed isKeccak isBigint
  exact crossing_familyTermsAgree contracts ids native preceding statement geometry family view
    input listed same (unused · family)

end BinaryJoltQed.Piop.Reduce.Ports.Ported
