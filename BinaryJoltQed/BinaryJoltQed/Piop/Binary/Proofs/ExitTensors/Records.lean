import BinaryJoltQed.Piop.Binary.Proofs.ExitTensors.Linked
import BinaryJoltQed.Piop.Binary.Proofs.FamilyTensors

/-!
# The earlier record members' outputs as tensor claims

The host runs the earlier record claims before the port members. Rust turns each record
member's outputs into tensor claims of the cycle reduction. It reads the member's reported
outputs and the host endpoint point (`member.output_claims()` with `endpoint.point`,
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`). Each claim's value is one
reported output plus a public constant (`value + read.constant()`,
`crates/binary-jolt-verifier/src/bitz/bridge/certificate.rs::PointerCertificate::claims_with`). Its
weight is fixed by the record's certificate and the point.

This file models that step and proves `RecordMembersFromTensors` from true record claims.

## How to read the model

`RecordTensors` holds each record member's weights and public terms. They depend on the earlier
output and the host point. Its claims are one per output of the member, in output order, valued
at the host output's reported outputs. `RecordTensors.Reads` is the law each record kind proves:
the weights, summed against the committed cells, give the member's true outputs plus the term.

## Main definitions

* `RecordTensors`: the weights and public terms of the record members' claims.
* `RecordTensors.claims`: one record member's tensor claims.
* `RecordTensors.Reads`: the weights compute the members' true outputs.

## Main statements

* `recordMembersFromTensors_of_records`: true record claims give the record members' outputs.
* `recordClaims_listed_of_family`: the cycle reduction's input lists the record claims when its
  family claims do.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive Verifier.Transcript Hosted
open Reduce.Cycles (TableView BatchShape ConfiguredInput AddedColumnClaim TensorClaim familySize)
open Reduce.Ports (HostedClaim claimShapes)
open Reduce.Ports.General
open BinaryJoltQed.Piop.Ports (PortId)
open Memory.Bytecode (NativeConfiguration Occupancy Points addedDraws bytecodeShape)

variable {admitted : Verifier.Admitted} {O : OracleBundle} {S : Type}
  {contracts : PortId → PortFamilyContract O S} {ids : List PortId}
  {preceding : List (HostedClaim O)} {view : TableView admitted O}

section Records

variable (contracts ids preceding view) (A : Type) (shape : NativeShape)

/-- **How the record members' outputs become tensor claims.** At an earlier output `a` and host
point `point`, `weight a point member k` is the cell weight of output `k` of `member`, and
`offset a point member k` its public value term.

How to read it. Rust computes both from the record's certificate and the endpoint point
(`claims_with`). The record kinds are abstract here, so both are parameters.

`crates/binary-jolt-verifier/src/bitz/bridge/certificate.rs::claims_with` -/
structure RecordTensors where
  /-- The cell weight of output `k` of a member. -/
  weight : A → (Fin (hostRounds shape (claimShapes preceding ++ portShapes contracts ids)) → F128) →
    Fin (claimShapes preceding ++ portShapes contracts ids).length → ℕ →
    Fin (2 ^ admitted.logT) → Fin (256 * 2 ^ view.logCommittedSheets) → F128
  /-- The public term added to output `k` of a member: Rust's `read.constant()`. -/
  offset : A → (Fin (hostRounds shape (claimShapes preceding ++ portShapes contracts ids)) → F128) →
    Fin (claimShapes preceding ++ portShapes contracts ids).length → ℕ → F128

variable {contracts ids preceding view A shape}

/-- **One record member's tensor claims**: one claim per output, in output order. The value is
the host output's reported output plus the public term.

`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (`verifier_claims`) -/
def RecordTensors.claims (t : RecordTensors contracts ids preceding view A shape) (a : A)
    (out : HostOutput shape (claimShapes preceding ++ portShapes contracts ids))
    (member : Fin (claimShapes preceding ++ portShapes contracts ids).length) :
    List (TensorClaim view) :=
  List.ofFn fun k : Fin ((claimShapes preceding ++ portShapes contracts ids).get member).outputCount =>
    ⟨t.weight a out.1 member k.val, out.2.2.2.1 member k + t.offset a out.1 member k.val⟩

/-- **The weights read the record members' true outputs.** At every earlier output, statement,
draw vector, datum and host point, the weight of output `k` of a record member, summed against
the committed cells, is the member's true output `k` plus the public term.

How to read it. A record member is one of the first `preceding.length` members. Its own point is
the tail of the host point.

Why it is a law and not a theorem. The record kinds are abstract here. Each concrete record
(integer, binary, Xbigint, Keccak) must prove that its weights compute its outputs. -/
def RecordTensors.Reads (t : RecordTensors contracts ids preceding view A shape) : Prop :=
  ∀ (a : A) (statement : S) (draws : Draws contracts ids) (data : O.Data)
    (point : Fin (hostRounds shape (claimShapes preceding ++ portShapes contracts ids)) → F128)
    (member : Fin (claimShapes preceding ++ portShapes contracts ids).length),
    member.val < preceding.length →
    ∀ k : Fin ((claimShapes preceding ++ portShapes contracts ids).get member).outputCount,
      ∑ j, ∑ z, t.weight a point member k.val j z * view.cells data j z =
        (membersAt contracts ids preceding statement draws member).outputs data
          (tailPoint ((claimShapes preceding ++ portShapes contracts ids).get member).windowLength
            point) k + t.offset a point member k.val

end Records

section Members

variable {A X : Type} {shape : NativeShape} {sh : BatchShape admitted}

/-- **True record claims give the record members' outputs.** Let each record member's claims be
among the cycle reduction's family claims. If those claims are true, and the weights read the
members' outputs, every record member reports its true outputs.

How to read it. An output `x` has an earlier output `earlier x`, a draw vector `draws x` and a
host output `host x`. The conclusion is `RecordMembersFromTensors` on these outputs.

Why each premise is there.
* `reads`: the weights compute the record members' outputs.
* `listed`: every record claim is one of the cycle reduction's family claims.

`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (the record claims),
`crates/binary-jolt-verifier/src/verifier/reduce.rs::family_claims` -/
theorem recordMembersFromTensors_of_records (t : RecordTensors contracts ids preceding view A shape)
    (reads : t.Reads) (project : X → ConfiguredInput view sh) (earlier : X → A)
    (draws : X → Draws contracts ids)
    (host : X → HostOutput shape (claimShapes preceding ++ portShapes contracts ids))
    (statement : A → S) (data : O.Data)
    (listed : ∀ x member, member.val < preceding.length →
      ∀ c ∈ t.claims (earlier x) (host x) member, ∃ i, (project x).family i = c) :
    RecordMembersFromTensors contracts ids preceding project host
      (fun x => membersAt contracts ids preceding (statement (earlier x)) (draws x)) data := by
  intro member below _ x claims
  funext k
  obtain ⟨i, found⟩ := listed x member below
    ⟨t.weight (earlier x) (host x).1 member k.val,
      (host x).2.2.2.1 member k + t.offset (earlier x) (host x).1 member k.val⟩
    (List.mem_ofFn.2 ⟨k, rfl⟩)
  have holds := claims i
  rw [found] at holds
  exact add_right_cancel (holds.symm.trans
    (reads (earlier x) (statement (earlier x)) (draws x) data (host x).1 member below k))

/-- **The cycle reduction's input lists the record claims when its family claims do.** Let the
family claims built from an earlier output, a packet and a host output contain each record
member's claims. Then the cycle reduction's input at any exit output lists them.

How to read it. `exitCycleInput` takes its family claims from `family` at the earlier output,
the packet and the host output. So the premise transfers as it stands.

`crates/binary-jolt-verifier/src/verifier/reduce.rs::family_claims` -/
theorem recordClaims_listed_of_family {P : Type} (sh : BatchShape admitted)
    (t : RecordTensors contracts ids preceding view A (bytecodeShape admitted))
    (native : NativeConfiguration admitted) (occupancy : Occupancy) (points : A → Points admitted)
    (coefficients : A → Fin (17 + addedDraws native occupancy) → F128)
    (upstream : A → UpstreamCycleClaims)
    (added : A → Fin sh.addedCount → AddedColumnClaim view.traceColumns)
    (family : A → P →
      HostOutput (bytecodeShape admitted) (claimShapes preceding ++ portShapes contracts ids) →
      Fin (familySize sh) → TensorClaim view)
    (contains : ∀ a p h member, member.val < preceding.length →
      ∀ c ∈ t.claims a h member, ∃ i, family a p h i = c)
    (x : A × (P × HostOutput (bytecodeShape admitted)
      (claimShapes preceding ++ portShapes contracts ids)))
    (member : Fin (claimShapes preceding ++ portShapes contracts ids).length)
    (below : member.val < preceding.length) :
    ∀ c ∈ t.claims x.1 x.2.2 member, ∃ i,
      (exitCycleInput view sh native occupancy points coefficients upstream added family x).family
        i = c :=
  contains x.1 x.2.1 x.2.2 member below

end Members

end BinaryJoltQed.Piop.Binary
