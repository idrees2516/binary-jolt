import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Link.CycleClaims
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Link.BlockReads

/-!
# The Keccak link stage's routed claims, and the early opening they give

The cycle reduction takes its family claims as a free field (`Cycles.Upstream.family`). This file
states which claims the Keccak link stage hands it, as Rust builds them. One law then says that
each of them is a family claim. `EarlyClaimsInFamily` follows by membership.

## What Rust does

Each partition's early link ends with `finish_link`, which returns the partition's early tensor
claims (`crates/binary-jolt-verifier/src/stages/link/keccak/framework.rs::finish_records`). `finish`
joins them in partition order. It puts them before the GKR stage's routed claims
(`crates/binary-jolt-verifier/src/stages/link/keccak/framework.rs::finish`;
`crates/binary-jolt-verifier/src/stages/link/keccak.rs::prepend_record_claims`). The port batch then
appends its Keccak port claims
(`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/claims.rs::join`). The cycle reduction
registers the whole list as the Keccak group of its family claims
(`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/claims.rs::extend_keccak`).

## How to read the model

`KeccakRoutedClaims.native` stands for every claim after the early ones: the GKR claims and the
port claims. The law `RoutedClaimsInFamily` asks that each routed claim be a family claim. It
does not fix the order of the family claims. The Lean cycle stage does not yet build its family
claims from these groups, so the law stays a premise.

## Main definitions

* `KeccakEarlyEndpoint`, `KeccakEarlyEndpoint.claims`: one partition's early link at its
  endpoint, and the claims Rust sends to the opening.
* `KeccakRoutedClaims`, `KeccakRoutedClaims.claims`: the routed claims, early claims first.
* `RoutedClaimsInFamily`: each routed claim is a family claim.

## Main statements

* `earlyClaimsInFamily_of_routedClaimsInFamily`: the law gives `EarlyClaimsInFamily`.
* `keccakEarlyPartition_sentOutputsAreColumns`: the sent early outputs of a Keccak partition are
  its record columns, from true family claims and the law.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier Verifier.Transcript

variable {logT : ℕ} {O : OracleBundle}

/-- **One Keccak partition's early link at its endpoint**, with the outputs the prover sent.

How to read it. The committed table of `view` has $2^{\log T}$ rows and
$256 \cdot 2^{s}$ committed columns, for $s$ committed sheets. `link` is the partition's link on
that table. `point` is the five members' common record endpoint. `sent` is the partition's
record outputs.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::finish_link` -/
structure KeccakEarlyEndpoint (view : Cycles.SizedTable logT O) where
  /-- The number of early outputs of the partition. -/
  wire : ℕ
  /-- The partition's early link on the committed table. -/
  link : KeccakEarlyLink O wire (2 ^ logT) (256 * 2 ^ view.logCommittedSheets)
  /-- The common record endpoint of the five early members. -/
  point : Fin link.recordBits → F128
  /-- The early outputs the prover sent. -/
  sent : List F128

/-- **The early claims of one partition**: the tensor claims Rust sends to the opening, from the
link's reads at the endpoint and the sent outputs.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::finish_link` -/
def KeccakEarlyEndpoint.claims {view : Cycles.SizedTable logT O}
    (endpoint : KeccakEarlyEndpoint view) :
    List (EarlyTensorClaim (2 ^ logT) (256 * 2 ^ view.logCommittedSheets)) :=
  earlyLinkClaims (endpoint.link.reads endpoint.point) endpoint.sent

/-- **The Keccak link stage's routed claims**, as the cycle reduction receives them.

How to read it. `partitions` lists each partition's early link, in partition order. `native`
lists the claims Rust places after the early ones: the GKR stage's routed claims, then the
Keccak port claims.

`crates/binary-jolt-verifier/src/stages/link/keccak.rs::RoutedClaims` -/
structure KeccakRoutedClaims (view : Cycles.SizedTable logT O) where
  /-- Each partition's early link at its endpoint, in partition order. -/
  partitions : List (KeccakEarlyEndpoint view)
  /-- The claims after the early ones: GKR claims, then port claims. -/
  native : List (Cycles.TensorClaim view)

/-- **The routed claims in Rust's order**: each partition's early claims, partition after
partition, then the other claims.

`crates/binary-jolt-verifier/src/stages/link/keccak/framework.rs::finish`,
`crates/binary-jolt-verifier/src/stages/link/keccak.rs::prepend_record_claims` -/
def KeccakRoutedClaims.claims {view : Cycles.SizedTable logT O}
    (routed : KeccakRoutedClaims view) : List (Cycles.TensorClaim view) :=
  routed.partitions.flatMap (fun endpoint => endpoint.claims.map EarlyTensorClaim.toCycles) ++
    routed.native

/-- **Each routed claim is a family claim** of the cycle reduction.

Which step of Rust this stands for. The cycle reduction registers the routed claims as the
Keccak group of its family claims. The Lean cycle stage takes the family claims as a free field,
so this registration is a premise here. `family` is the cycle stage's list of family claims.

`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/claims.rs::extend_keccak`,
`crates/binary-jolt-verifier/src/verifier/reduce.rs::family_claims` -/
def RoutedClaimsInFamily (view : Cycles.SizedTable logT O) {n : ℕ}
    (family : Fin n → Cycles.TensorClaim view) (routed : KeccakRoutedClaims view) : Prop :=
  ∀ claim ∈ routed.claims, ∃ index, family index = claim

/-- **A partition's early claims are among the family claims**, when every routed claim is.

`member` says the partition is one of the routed partitions. -/
theorem earlyClaimsInFamily_of_routedClaimsInFamily {view : Cycles.SizedTable logT O} {n : ℕ}
    {family : Fin n → Cycles.TensorClaim view} {routed : KeccakRoutedClaims view}
    (inFamily : RoutedClaimsInFamily view family routed)
    {endpoint : KeccakEarlyEndpoint view} (member : endpoint ∈ routed.partitions) :
    EarlyClaimsInFamily view family endpoint.claims := fun claim early =>
  inFamily _ (List.mem_append_left _
    (List.mem_flatMap.2 ⟨endpoint, member, List.mem_map.2 ⟨claim, early, rfl⟩⟩))

/-- **The sent early outputs of a Keccak partition are its record columns.**

This is `EarlyPartition.sentOutputsAreColumns_of_familyClaims` for `keccakEarlyPartition`. Its
`ColumnsAreReads` premise comes from `keccakEarlyPartition_columnsAreReads`. Its
`EarlyClaimsInFamily` premise comes from the routed claims.

Why each premise is there. `member`: the partition is one of the routed partitions, with this
endpoint and these outputs. `passed`: the checks Rust makes at once pass. `holds`: the cycle
reduction's family claims are true of `data` (`InputClaimsHold.familyClaimsHold` gives it from the
input claims). `inFamily`: each routed claim is a family claim.
`sameTable`: the link reads the committed table of the cycle reduction.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::finish_link`,
`crates/binary-jolt-verifier/src/stages/link/keccak/framework.rs::finish` -/
theorem keccakEarlyPartition_sentOutputsAreColumns {view : Cycles.SizedTable logT O} {n : ℕ}
    {family : Fin n → Cycles.TensorClaim view}
    (shape : KeccakEarlyShape) (draws : KeccakEarlyDraws shape)
    (link : KeccakEarlyLink O shape.wire (2 ^ logT) (256 * 2 ^ view.logCommittedSheets))
    (data : O.Data) (point : Fin link.recordBits → F128) (sent : List F128)
    (routed : KeccakRoutedClaims view)
    (member : (⟨shape.wire, link, point, sent⟩ : KeccakEarlyEndpoint view) ∈ routed.partitions)
    (passed : ConstantChecksPass (link.reads point) sent)
    (holds : FamilyClaimsHold view family data)
    (inFamily : RoutedClaimsInFamily view family routed)
    (sameTable : link.cells data = view.cells data) :
    (keccakEarlyPartition shape draws link).SentOutputsAreColumns data point sent := by
  have columns := keccakEarlyPartition_columnsAreReads shape draws link data point
  rw [sameTable] at columns
  exact (keccakEarlyPartition shape draws link).sentOutputsAreColumns_of_familyClaims data point
    (link.reads point) sent passed holds
    (earlyClaimsInFamily_of_routedClaimsInFamily inFamily member) columns

end BinaryJoltQed.Piop.Reduce.Ports.Ported
