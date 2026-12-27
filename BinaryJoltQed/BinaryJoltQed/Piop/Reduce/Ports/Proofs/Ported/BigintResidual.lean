import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Bigint
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Residual
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.LinkMembers

/-!
# The port reduction checks the Xbigint increment residual

The bridge sends the increment claim $c_{\Delta,P}$ of an Xbigint class. This file proves that
the port reduction checks it against the true increment: the `RamPost` weights on the committed
increments $\Delta_C$ of the class. It combines the residual check of a ported family
(`portProtocol_checked_residual_of_lawful`) with the increment laws of the Xbigint descriptor.

As for a Keccak partition, the terminal reads of the class's members, its link members
included, enter through the premise `agree`. The port batch returns the endpoint fields
(`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::with_port_members`). A later
batch reduces each field to an opening of a committed column
(`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/claims.rs::PortClaims::new_fused`).

## Main statements

* `bigint_checked_residual`: the port reduction is sound for "the Xbigint residual is the true
  increment".
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Interaction Verifier.Transcript
open BinaryJoltQed.Piop.Ports (PortId BigintPortRecord)
open Router.Slots (Checked)
open Memory.Bytecode.HostComposition (errors)
open Memory.Read.Epoch1 (Endpoint)
open General

variable {O : OracleBundle} {S : Type}
  (contracts : PortId → PortFamilyContract O S) (ids : List PortId)
  {shape : Hosted.NativeShape} (native : Hosted.NativePart O shape)
  (preceding : List (HostedClaim O)) (nativeTargets : Fin shape.claimCount → F128)

/-- **The port reduction checks the Xbigint increment residual.** If the bridge's claim
$c_{\Delta,P}$ for the class of `flavour` is not the true increment, the verifier accepts with
output `post` only on a bad draw. The error is the phase error and the host error.

How to read it. The batch lists the class under `PortId.bigint flavour`, with the contract of
the Xbigint descriptor. The true increment is `FamilyReads.incrementPart` of the committed
records at the bridge's bit point `p`.

Why each premise is there:
* `laws`: the geometry's round degrees fit the members, so the family exists.
* `listed`, `named`: the batch runs this family under its name. Its contract lists the record
  members, then the link members in Rust's order (`bigintLinks`).
* `address`, `weights`: the class's `LinkAddr` and `LinkWeights` members. The residual check
  holds whatever they are.
* `others`: every other family of the batch is lawful. This one is, by
  `withLinks_contract_lawful`.
* `agree`: every member's terminal is its summand at the point. For the Xbigint members this
  follows from honest endpoint reads.
* `finish`: the host's final output check, as in `portProtocol_checked_of_lawful`.
* `fits`, `table`: the capacity holds the live records, and the committed table has a row for
  each. The residual is the true increment of the first `live` rows.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/pipeline.rs::prepare_ports`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs::plan_write` -/
theorem bigint_checked_residual (flavour : Fin 10) (capacity live : ℕ)
    (records : O.Data → List (BigintPortRecord flavour)) (p : Fin 6 → F128)
    (endpoints : S → List Endpoint)
    (geometry : PortedGeometry O S (bigintLaneBits flavour) (bigintRecordBits capacity) 1
      (bigintPortCount flavour))
    (laws : (bigintDescriptor flavour capacity live records p endpoints geometry).DegreeLaws)
    (statement : S) (data : O.Data) (listed : PortId.bigint flavour ∈ ids)
    (address weights : LinkMember O S)
    (named : contracts (.bigint flavour) =
      ((PortedFamily.ofDescriptor (bigintDescriptor flavour capacity live records p endpoints
        geometry) laws).withLinks
        (bigintLinks address weights)).contract)
    {post : PortOutput contracts ids ×
      Hosted.HostOutput shape (claimShapes preceding ++ General.portShapes contracts ids) →
        O.Data → Prop}
    (others : ∀ id ∈ ids, id ≠ .bigint flavour → (contracts id).Lawful)
    (agree : ∀ draws, Hosted.TermsAgree native (membersAt contracts ids preceding statement draws))
    (finish : ∀ draws result e, result.2.2.2.2.isNone = true →
      post (portOutput contracts ids draws preceding result, result) e →
      (result, e) ∈ Hosted.hostOutputLanguage native
        (membersAt contracts ids preceding statement draws))
    (fits : live ≤ capacity) (table : live ≤ (records data).length) :
    Checked (portProtocol contracts ids native preceding nativeTargets statement) data
      (geometry.residualClaim statement =
        (bigintReads flavour ((records data).take live) (endpoints statement)).incrementPart p)
      post
      (errors (drawErrors contracts ids) (errors (q := OracleProtocolSpec.done)
        (Hosted.hostRbrError shape (claimShapes preceding ++ General.portShapes contracts ids))
        (fun _ => 0))) := by
  have lawful : ∀ id ∈ ids, (contracts id).Lawful := fun id hid => by
    by_cases h : id = .bigint flavour
    · subst h
      rw [named]
      exact PortedDescriptor.withLinks_contract_lawful laws _
    · exact others id hid h
  exact (portProtocol_checked_residual_of_lawful contracts ids native preceding nativeTargets
      ((PortedFamily.ofDescriptor _ laws).withLinks _) statement data _ listed named lawful agree finish).weaken
    (fun h => h.trans (cubeSum_bigintIncrement flavour capacity live records p endpoints geometry
      statement data fits table))
    fun _ _ h => h

end BinaryJoltQed.Piop.Reduce.Ports.Ported
