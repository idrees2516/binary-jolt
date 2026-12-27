import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Link.Terms
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.BigintResidual

/-!
# The port reduction checks a linked Xbigint class's increment residual

An Xbigint class runs six members: the four record members, then `LinkAddr` and `LinkWeights`.
`bigint_checked_residual` proves that the port reduction checks the class's increment residual,
given that every member's terminal is its summand. This file derives that premise for a linked
class from its reader laws (`LinkedBigint.ReaderLaws`) and the agreement of every other family.

## Main statements

* `bigint_checked_residual_of_readers`: the residual check of a linked Xbigint class.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Interaction Verifier.Transcript
open BinaryJoltQed.Piop.Ports (PortId)
open Router.Slots (Checked)
open Memory.Bytecode.HostComposition (errors)
open General

variable {O : OracleBundle} {S : Type}
  (contracts : PortId → PortFamilyContract O S) (ids : List PortId)
  {shape : Hosted.NativeShape} (native : Hosted.NativePart O shape)
  (preceding : List (HostedClaim O)) (nativeTargets : Fin shape.claimCount → F128)

/-- **The port reduction checks a linked Xbigint class's increment residual, from reader laws.**
If the bridge's claim $c_{\Delta,P}$ for class `flavour` is not the true increment of its first
`live` committed records, the verifier accepts with output `post` only on a bad draw. The error
is the phase error and the host error.

Why each premise is there:
* `listed`, `named`: the batch runs the class's linked contract under its name.
* `readers`: the reader laws of the record members, of `LinkAddr` and of `LinkWeights`.
* `others`: every other family of the batch is lawful.
* `families`: every other listed family's claims agree. `familyTermsAgree_of_linked` gives it
  for each family that runs its linked contract.
* `nativeAgree`, `early`: the native terms and the earlier claims agree.
* `finish`: the host's final output check, as in `portProtocol_checked_of_lawful`.
* `fits`, `table`: the capacity holds the live records, and the table has a row for each.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/pipeline.rs::prepare_ports`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::with_port_members` -/
theorem bigint_checked_residual_of_readers {flavour : Fin 10} (port : LinkedBigint O S flavour)
    (readers : port.ReaderLaws) (statement : S) (data : O.Data)
    (listed : PortId.bigint flavour ∈ ids) (named : contracts (.bigint flavour) = port.contract)
    {post : PortOutput contracts ids ×
      Hosted.HostOutput shape (claimShapes preceding ++ General.portShapes contracts ids) →
        O.Data → Prop}
    (others : ∀ id ∈ ids, id ≠ .bigint flavour → (contracts id).Lawful)
    (families : ∀ id ∈ ids, id ≠ .bigint flavour →
      FamilyTermsAgree contracts ids native preceding statement id)
    (nativeAgree : Hosted.NativeTermsAgree native)
    (early : PrecedingTermsAgree contracts ids native preceding statement)
    (finish : ∀ draws result e, result.2.2.2.2.isNone = true →
      post (portOutput contracts ids draws preceding result, result) e →
      (result, e) ∈ Hosted.hostOutputLanguage native
        (membersAt contracts ids preceding statement draws))
    (fits : port.live ≤ port.capacity) (table : port.live ≤ (port.records data).length) :
    Checked (portProtocol contracts ids native preceding nativeTargets statement) data
      (port.geometry.residualClaim statement =
        (bigintReads flavour ((port.records data).take port.live)
          (port.endpoints statement)).incrementPart port.bitPoint)
      post
      (errors (drawErrors contracts ids) (errors (q := OracleProtocolSpec.done)
        (Hosted.hostRbrError shape (claimShapes preceding ++ General.portShapes contracts ids))
        (fun _ => 0))) := by
  have own := port.familyTermsAgree contracts ids native preceding statement readers listed named
  refine bigint_checked_residual contracts ids native preceding nativeTargets flavour
    port.capacity port.live port.records port.bitPoint port.endpoints port.geometry port.laws
    statement data listed (linkAddressMember port.address) (linkWeightsMember port.weights) named
    others (termsAgree_of_families contracts ids native preceding statement nativeAgree early
      fun id hid => ?_) finish fits table
  by_cases h : id = .bigint flavour
  · subst h
    exact own
  · exact families id hid h

end BinaryJoltQed.Piop.Reduce.Ports.Ported
