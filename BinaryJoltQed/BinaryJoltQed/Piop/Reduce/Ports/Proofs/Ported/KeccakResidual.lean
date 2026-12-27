import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Keccak
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Residual
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.LinkMembers

/-!
# The port reduction checks the Keccak increment residual

The bridge sends the increment claim $c_{\Delta,P}$ of a Keccak partition. This file proves that
the port reduction checks it against the true increment: the `RamPost` weights on the committed
Keccak increments. It combines the residual check of a ported family
(`portProtocol_checked_residual_of_lawful`) with the increment laws of the Keccak descriptor.

## Where the terminal reads come from

The access member sends the endpoint fields of the family. A terminal reads its selector, word,
cycle, head, carry, base and padding values from those fields. The descriptor's laws
`PortedDescriptor.GridReadsHonest` and `PortedDescriptor.RecordReadsHonest` say the fields are
the committed columns at the member's point. The port batch evaluates each terminal on the
fields the prover sent. It returns those fields as port endpoints
(`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::with_port_members`). The
verifier turns each one into a tensor claim of a later batch
(`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/claims.rs::PortClaims::new_fused`),
which reduces it to an opening of a committed column. So this theorem takes the fields' honesty as
the premise `agree`: with honest reads, each Keccak member's terminal is its summand at the point
(`accessMember_terminal` and its siblings). The link member `LinkAddr` reads the same fields.

## Main statements

* `keccak_checked_residual`: the port reduction is sound for "the Keccak residual is the true
  increment".
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Interaction Verifier.Transcript
open BinaryJoltQed.Piop.Ports (PortId KeccakPortRecord)
open Router.Slots (Checked)
open Memory.Bytecode.HostComposition (errors)
open Memory.Read.Epoch1 (Endpoint)
open General

variable {O : OracleBundle} {S : Type}
  (contracts : PortId → PortFamilyContract O S) (ids : List PortId)
  {shape : Hosted.NativeShape} (native : Hosted.NativePart O shape)
  (preceding : List (HostedClaim O)) (nativeTargets : Fin shape.claimCount → F128)

/-- **The port reduction checks the Keccak increment residual.** If the bridge's claim
$c_{\Delta,P}$ for Keccak partition `sponge` is not the true increment, the verifier accepts with
output `post` only on a bad draw. The error is the phase error and the host error.

How to read it. The batch lists the partition under `PortId.keccak sponge`, with the contract of
the Keccak descriptor. The true increment is `FamilyReads.incrementPart` of the committed records
at the bridge's bit point `p`.

Why each premise is there:
* `laws`: the geometry's round degrees fit the members, so the family exists.
* `listed`, `named`: the batch runs this family under its name. Its contract lists the record
  members, then the link members in Rust's order (`keccakLinks`).
* `address`: the family's `LinkAddr` member. The residual check holds whatever it is.
* `others`: every other family of the batch is lawful. This one is, by
  `withLinks_contract_lawful`.
* `agree`: every member's terminal is its summand at the point. For the Keccak members this
  follows from honest endpoint reads.
* `finish`: the host's final output check, as in `portProtocol_checked_of_lawful`.
* `fits`, `active`: the records fill the table and set one flag of a called flavour.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/pipeline.rs::prepare_ports`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs::plan_write` -/
theorem keccak_checked_residual (sponge : Bool) (called : Fin 2 → Bool) (capacity : ℕ)
    (records : O.Data → List KeccakPortRecord) (p : Fin 6 → F128) (endpoints : S → List Endpoint)
    (geometry : PortedGeometry O S (keccakLaneBits sponge called) (keccakRecordBits capacity) 2
      (keccakPortCount sponge))
    (laws : (keccakDescriptor sponge called capacity records p endpoints geometry).DegreeLaws)
    (statement : S) (data : O.Data) (listed : PortId.keccak sponge ∈ ids)
    (address : LinkMember O S)
    (named : contracts (.keccak sponge) =
      ((PortedFamily.ofDescriptor (keccakDescriptor sponge called capacity records p endpoints
        geometry) laws).withLinks
        (keccakLinks address)).contract)
    {post : PortOutput contracts ids ×
      Hosted.HostOutput shape (claimShapes preceding ++ General.portShapes contracts ids) →
        O.Data → Prop}
    (others : ∀ id ∈ ids, id ≠ .keccak sponge → (contracts id).Lawful)
    (agree : ∀ draws, Hosted.TermsAgree native (membersAt contracts ids preceding statement draws))
    (finish : ∀ draws result e, result.2.2.2.2.isNone = true →
      post (portOutput contracts ids draws preceding result, result) e →
      (result, e) ∈ Hosted.hostOutputLanguage native
        (membersAt contracts ids preceding statement draws))
    (fits : (records data).length ≤ capacity)
    (active : ∀ record ∈ records data, KeccakCalled called record) :
    Checked (portProtocol contracts ids native preceding nativeTargets statement) data
      (geometry.residualClaim statement =
        (keccakReads sponge (records data) (endpoints statement)).incrementPart p)
      post
      (errors (drawErrors contracts ids) (errors (q := OracleProtocolSpec.done)
        (Hosted.hostRbrError shape (claimShapes preceding ++ General.portShapes contracts ids))
        (fun _ => 0))) := by
  have lawful : ∀ id ∈ ids, (contracts id).Lawful := fun id hid => by
    by_cases h : id = .keccak sponge
    · subst h
      rw [named]
      exact PortedDescriptor.withLinks_contract_lawful laws _
    · exact others id hid h
  exact (portProtocol_checked_residual_of_lawful contracts ids native preceding nativeTargets
      ((PortedFamily.ofDescriptor _ laws).withLinks _) statement data _ listed named lawful agree finish).weaken
    (fun h => h.trans (cubeSum_keccakIncrement sponge called capacity records p endpoints geometry
      statement data fits active))
    fun _ _ h => h

end BinaryJoltQed.Piop.Reduce.Ports.Ported
