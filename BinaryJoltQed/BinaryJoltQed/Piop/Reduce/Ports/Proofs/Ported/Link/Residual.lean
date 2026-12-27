import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Link.Terms
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Residual
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Keccak.CornerTable
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Keccak.Flags

/-!
# The port reduction checks a linked Keccak corner's increment residual

A Keccak corner's committed table is padded to its capacity with idle rows. Its family runs five
members: the four record members, then its `LinkAddr` member. This file proves that the port
reduction checks the corner's increment residual against the true increment of that table.

The residual step uses `cubeSum_keccakIncrement_of_idle`, which allows idle rows. A key's plan
activates both flavours, so each row is called or idle once at most one flag is set
(`keccakCalledOrIdle_of_flags`). The link's `GroupFlags` check gives that exclusivity.

## Main statements

* `keccakCorner_checked_residual_linked`: the check, given that the batch's terms agree.
* `keccakCorner_checked_residual_of_readers`: the same, with the terms' agreement derived from
  the corner's reader laws and the agreement of every other family.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Interaction Verifier.Transcript
open BinaryJoltQed.Piop.Ports (PortId KeccakPortRecord)
open BinaryJoltQed.Piop.Keccak.Link (CornerRecords cornerCapacity cornerPartition partitionSponge)
open Ledger.Full (KeccakShape)
open BinaryJoltQed.Full.Epoch1 (RecordEntries)
open Router.Slots (Checked)
open Memory.Bytecode.HostComposition (errors)
open Memory.Read.Epoch1 (Endpoint)
open General

variable {O : OracleBundle} {S : Type}
  (contracts : PortId → PortFamilyContract O S) (ids : List PortId)
  {shape : Hosted.NativeShape} (native : Hosted.NativePart O shape)
  (preceding : List (HostedClaim O)) (nativeTargets : Fin shape.claimCount → F128)

/-- **The port reduction checks a linked Keccak corner's increment residual.** If the bridge's
claim $c_{\Delta,P}$ for corner `c` is not the true increment of the corner's committed table,
the verifier accepts with output `post` only on a bad draw. The error is the phase error and the
host error.

How to read it. `corner data` is the Keccak records that `data` commits, by corner and rank. The
descriptor's records are corner `c`'s table, padding included, and its capacity is the corner's
admitted capacity. Its flavours are those of a key's plan, `keccakKeyCalls`. The contract lists
the record members, then the `LinkAddr` member that `address` describes.

Why each premise is there:
* `laws`: the geometry's round degrees fit the record members, so the family exists.
* `listed`, `named`: the batch runs the corner's linked contract under its name.
* `others`: every other family of the batch is lawful. This one is, by
  `withLinks_contract_lawful`.
* `agree`: every member's terminal is its summand at the point.
* `finish`: the host's final output check, as in `portProtocol_checked_of_lawful`.
* `exclusive`: at most one flag per row, which the link's `GroupFlags` member checks. Idle rows
  are allowed.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/pipeline.rs::prepare_ports`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs::plan_write` -/
theorem keccakCorner_checked_residual_linked {keccak : KeccakShape} {entries : RecordEntries}
    (corner : O.Data → CornerRecords keccak entries) (c : Fin keccak.partitions.length)
    (p : Fin 6 → F128) (endpoints : S → List Endpoint)
    (geometry : PortedGeometry O S (keccakLaneBits (partitionSponge (cornerPartition keccak c))
      keccakKeyCalls) (keccakRecordBits (cornerCapacity keccak entries c)) 2
      (keccakPortCount (partitionSponge (cornerPartition keccak c))))
    (laws : (keccakDescriptor (partitionSponge (cornerPartition keccak c)) keccakKeyCalls
      (cornerCapacity keccak entries c) (fun data => cornerPortTable (corner data) c) p endpoints
      geometry).DegreeLaws)
    (address : LinkAddressReads O S (keccakRecordBits (cornerCapacity keccak entries c)))
    (statement : S) (data : O.Data)
    (listed : PortId.keccak (partitionSponge (cornerPartition keccak c)) ∈ ids)
    (named : contracts (.keccak (partitionSponge (cornerPartition keccak c))) =
      ((PortedFamily.ofDescriptor (keccakDescriptor (partitionSponge (cornerPartition keccak c))
        keccakKeyCalls (cornerCapacity keccak entries c)
        (fun data => cornerPortTable (corner data) c) p endpoints geometry) laws).withLinks
        (keccakAddressLinks address)).contract)
    {post : PortOutput contracts ids ×
      Hosted.HostOutput shape (claimShapes preceding ++ General.portShapes contracts ids) →
        O.Data → Prop}
    (others : ∀ id ∈ ids, id ≠ .keccak (partitionSponge (cornerPartition keccak c)) →
      (contracts id).Lawful)
    (agree : ∀ draws,
      Hosted.TermsAgree native (membersAt contracts ids preceding statement draws))
    (finish : ∀ draws result e, result.2.2.2.2.isNone = true →
      post (portOutput contracts ids draws preceding result, result) e →
      (result, e) ∈ Hosted.hostOutputLanguage native
        (membersAt contracts ids preceding statement draws))
    (exclusive : ∀ record ∈ cornerPortTable (corner data) c, KeccakFlagsExclusive record) :
    Checked (portProtocol contracts ids native preceding nativeTargets statement) data
      (geometry.residualClaim statement =
        (keccakReads (partitionSponge (cornerPartition keccak c)) (cornerPortTable (corner data) c)
          (endpoints statement)).incrementPart p)
      post
      (errors (drawErrors contracts ids) (errors (q := OracleProtocolSpec.done)
        (Hosted.hostRbrError shape (claimShapes preceding ++ General.portShapes contracts ids))
        (fun _ => 0))) := by
  have lawful : ∀ id ∈ ids, (contracts id).Lawful := fun id hid => by
    by_cases h : id = .keccak (partitionSponge (cornerPartition keccak c))
    · subst h
      rw [named]
      exact PortedDescriptor.withLinks_contract_lawful laws _
    · exact others id hid h
  exact (portProtocol_checked_residual_of_lawful contracts ids native preceding nativeTargets
      ((PortedFamily.ofDescriptor _ laws).withLinks _) statement data _ listed named lawful agree
      finish).weaken
    (fun h => h.trans (cubeSum_keccakIncrement_of_idle _ keccakKeyCalls _ _ p endpoints geometry
      statement data (cornerPortTable_fits (corner data) c) fun record hr =>
        keccakCalledOrIdle_of_flags (exclusive record hr) (keccakFlagsCalled_keyCalls record)))
    fun _ _ h => h

/-- **The port reduction checks a linked Keccak corner's increment residual, from reader laws.**
This is `keccakCorner_checked_residual_linked` with its premise `agree` derived.

Why each new premise is there:
* `opens`: the Keccak descriptor's readers find each column's value in the honest fields.
* `addressOpens`: the endpoint's readers give every read of `LinkAddr`.
* `families`: every other listed family's claims agree. `familyTermsAgree_of_linked` gives it
  for each family that runs its linked contract.
* `nativeAgree`, `early`: the native terms and the earlier claims agree.

The other premises are those of `keccakCorner_checked_residual_linked`.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/pipeline.rs::prepare_ports`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::with_port_members` -/
theorem keccakCorner_checked_residual_of_readers {keccak : KeccakShape}
    {entries : RecordEntries} (corner : O.Data → CornerRecords keccak entries)
    (c : Fin keccak.partitions.length) (p : Fin 6 → F128) (endpoints : S → List Endpoint)
    (geometry : PortedGeometry O S (keccakLaneBits (partitionSponge (cornerPartition keccak c))
      keccakKeyCalls) (keccakRecordBits (cornerCapacity keccak entries c)) 2
      (keccakPortCount (partitionSponge (cornerPartition keccak c))))
    (laws : (keccakDescriptor (partitionSponge (cornerPartition keccak c)) keccakKeyCalls
      (cornerCapacity keccak entries c) (fun data => cornerPortTable (corner data) c) p endpoints
      geometry).DegreeLaws)
    (address : LinkAddressReads O S (keccakRecordBits (cornerCapacity keccak entries c)))
    (statement : S) (data : O.Data)
    (listed : PortId.keccak (partitionSponge (cornerPartition keccak c)) ∈ ids)
    (named : contracts (.keccak (partitionSponge (cornerPartition keccak c))) =
      ((PortedFamily.ofDescriptor (keccakDescriptor (partitionSponge (cornerPartition keccak c))
        keccakKeyCalls (cornerCapacity keccak entries c)
        (fun data => cornerPortTable (corner data) c) p endpoints geometry) laws).withLinks
        (keccakAddressLinks address)).contract)
    {post : PortOutput contracts ids ×
      Hosted.HostOutput shape (claimShapes preceding ++ General.portShapes contracts ids) →
        O.Data → Prop}
    (others : ∀ id ∈ ids, id ≠ .keccak (partitionSponge (cornerPartition keccak c)) →
      (contracts id).Lawful)
    (opens : (keccakDescriptor (partitionSponge (cornerPartition keccak c)) keccakKeyCalls
      (cornerCapacity keccak entries c) (fun data => cornerPortTable (corner data) c) p endpoints
      geometry).FieldsOpenColumns)
    (addressOpens : address.OpensLinkAddress (keccakDescriptor
      (partitionSponge (cornerPartition keccak c)) keccakKeyCalls (cornerCapacity keccak entries c)
      (fun data => cornerPortTable (corner data) c) p endpoints geometry))
    (families : ∀ id ∈ ids, id ≠ .keccak (partitionSponge (cornerPartition keccak c)) →
      FamilyTermsAgree contracts ids native preceding statement id)
    (nativeAgree : Hosted.NativeTermsAgree native)
    (early : PrecedingTermsAgree contracts ids native preceding statement)
    (finish : ∀ draws result e, result.2.2.2.2.isNone = true →
      post (portOutput contracts ids draws preceding result, result) e →
      (result, e) ∈ Hosted.hostOutputLanguage native
        (membersAt contracts ids preceding statement draws))
    (exclusive : ∀ record ∈ cornerPortTable (corner data) c, KeccakFlagsExclusive record) :
    Checked (portProtocol contracts ids native preceding nativeTargets statement) data
      (geometry.residualClaim statement =
        (keccakReads (partitionSponge (cornerPartition keccak c)) (cornerPortTable (corner data) c)
          (endpoints statement)).incrementPart p)
      post
      (errors (drawErrors contracts ids) (errors (q := OracleProtocolSpec.done)
        (Hosted.hostRbrError shape (claimShapes preceding ++ General.portShapes contracts ids))
        (fun _ => 0))) := by
  have own := ported_familyTermsAgree contracts ids native preceding statement laws opens
    (LinkAddressReads.keccakAddressLinks_readFields addressOpens) listed named
  refine keccakCorner_checked_residual_linked contracts ids native preceding nativeTargets corner c
    p endpoints geometry laws address statement data listed named others
    (termsAgree_of_families contracts ids native preceding statement nativeAgree early
      fun id hid => ?_) finish exclusive
  by_cases h : id = .keccak (partitionSponge (cornerPartition keccak c))
  · subst h
    exact own
  · exact families id hid h

end BinaryJoltQed.Piop.Reduce.Ports.Ported
