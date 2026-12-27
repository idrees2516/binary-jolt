import BinaryJoltQed.Piop.Reduce.Cycles.Defs.Languages
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Link.Opening

/-!
# The early claims hold when the cycle reduction's family claims hold

The early link claims join the tensor claims of the cycle reduction's family member. That stage
takes them as input claims about the committed table. This file proves that true family claims
give `EarlyClaimsHold`, the premise of the early opening.

The statements read a committed table of $2^{\log T}$ cycles (`Cycles.SizedTable`) and a list of
family claims indexed by `Fin n`. They need no admitted statement, so a full shape's table, which
has none, meets them. One lemma, `InputClaimsHold.familyClaimsHold`, takes the family clause from
the cycle reduction's input claims at an admitted statement.

## The two forms agree

An early tensor claim and a cycle tensor claim have the same form. Both are a weight on each
cell, indexed by cycle row and committed column, and a claimed value. Both say that the weighted
sum of the cells is the value. So the translation keeps the weight and the value
(`EarlyTensorClaim.toCycles`), and the two statements are the same sum.

## The one missing fact

The cycle stage names its family claims by index. Nothing here says that the early claims
are among them. That is `EarlyClaimsInFamily`. The Keccak link stage supplies it. Rust places each
partition's early claims before the GKR record claims
(`crates/binary-jolt-verifier/src/stages/link/keccak/framework.rs::finish`;
`crates/binary-jolt-verifier/src/stages/link/keccak.rs::prepend_record_claims`).

No Lean model of the link stage exposes those claims yet. The cycle stage's record projection
takes its family claims as a free field (`Cycles.Upstream.family`). The one field it needs is the
link stage's routed claims, each partition's early claims first, with the law that each routed
claim is a family claim. `EarlyClaimsInFamily` then follows by membership.

## Main definitions

* `EarlyTensorClaim.toCycles`: an early claim as a tensor claim of the cycle reduction.
* `FamilyClaimsHold`: every family claim is true of the committed table.
* `EarlyClaimsInFamily`: every early claim is one of the family claims.

## Main statements

* `InputClaimsHold.familyClaimsHold`: the cycle input claims give `FamilyClaimsHold`.
* `earlyClaimsHold_of_familyClaimsHold`: true family claims give `EarlyClaimsHold`.
* `EarlyPartition.sentOutputsAreColumns_of_familyClaims`: the sent outputs are the record
  columns, from true family claims.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier Verifier.Transcript

variable {logT : ℕ} {O : OracleBundle}

/-- **An early claim as a tensor claim of the cycle reduction**: the same cell weights and the
same value.

The early claim's grid is indexed by the cycle rows and the committed columns of `view`.

`crates/binary-jolt-verifier/src/stages/reduce/cycles/family.rs::TensorClaim` -/
def EarlyTensorClaim.toCycles {view : Cycles.SizedTable logT O}
    (claim : EarlyTensorClaim (2 ^ logT) (256 * 2 ^ view.logCommittedSheets)) :
    Cycles.TensorClaim view :=
  ⟨claim.weight, claim.value⟩

/-- **Every family claim is true of the committed table**: the weighted sum of `view.cells data`
is the claimed value. This is the family clause of `Cycles.InputClaimsHold`. -/
def FamilyClaimsHold (view : Cycles.SizedTable logT O) {n : ℕ}
    (family : Fin n → Cycles.TensorClaim view) (data : O.Data) : Prop :=
  ∀ i, ∑ j, ∑ z, (family i).weight j z * view.cells data j z = (family i).value

/-- **The cycle input claims give the family clause.** -/
theorem InputClaimsHold.familyClaimsHold {admitted : Admitted}
    {view : Cycles.TableView admitted O} {shape : Cycles.BatchShape admitted}
    {input : Cycles.ConfiguredInput view shape} {data : O.Data}
    (holds : Cycles.InputClaimsHold view shape input data) :
    FamilyClaimsHold view input.family data :=
  holds.2.2.2.2.2.1

/-- **The early claims are among the family claims.**

Each claim of `claims` is, after `toCycles`, the family claim at some index. The Keccak link stage
supplies this fact: it hands each partition's early claims to the cycle reduction.

`crates/binary-jolt-verifier/src/stages/link/keccak/framework.rs::finish`,
`crates/binary-jolt-verifier/src/stages/link/keccak.rs::prepend_record_claims` -/
def EarlyClaimsInFamily (view : Cycles.SizedTable logT O) {n : ℕ}
    (family : Fin n → Cycles.TensorClaim view)
    (claims : List (EarlyTensorClaim (2 ^ logT) (256 * 2 ^ view.logCommittedSheets))) : Prop :=
  ∀ claim ∈ claims, ∃ index, family index = claim.toCycles

/-- **An early claim holds exactly when its cycle form does.** Both say that the weighted sum of
`view.cells data` is the claimed value. -/
theorem EarlyTensorClaim.holds_iff_toCycles {view : Cycles.SizedTable logT O}
    (claim : EarlyTensorClaim (2 ^ logT) (256 * 2 ^ view.logCommittedSheets))
    (data : O.Data) :
    claim.Holds (view.cells data) ↔
      ∑ j, ∑ z, claim.toCycles.weight j z * view.cells data j z = claim.toCycles.value :=
  Iff.rfl

/-- **True family claims give the early opening's premise.**

Read the premises as follows. `holds`: each family claim is true of `view.cells data`. `placed`:
each early claim is one of those family claims. -/
theorem earlyClaimsHold_of_familyClaimsHold {view : Cycles.SizedTable logT O} {n : ℕ}
    {family : Fin n → Cycles.TensorClaim view} {data : O.Data}
    {claims : List (EarlyTensorClaim (2 ^ logT) (256 * 2 ^ view.logCommittedSheets))}
    (holds : FamilyClaimsHold view family data)
    (placed : EarlyClaimsInFamily view family claims) :
    EarlyClaimsHold (view.cells data) claims := by
  intro claim member
  obtain ⟨index, same⟩ := placed claim member
  have claimHolds := holds index
  rw [same] at claimHolds
  exact (claim.holds_iff_toCycles data).2 claimHolds

/-- **The sent early outputs are the record columns, from true family claims.**

This is `EarlyPartition.sentOutputsAreColumns_of_checks` with its opening premise discharged by
the family claims. `passed`: the checks Rust makes at once pass. `holds` and `placed`: the family
claims hold, and the early claims are among them. `columnsAreReads`: the model's record columns
are what the reads compute from the committed cells. -/
theorem EarlyPartition.sentOutputsAreColumns_of_familyClaims {view : Cycles.SizedTable logT O}
    {n : ℕ} {family : Fin n → Cycles.TensorClaim view}
    (P : EarlyPartition O) (data : O.Data) (point : Fin P.recordBits → F128)
    (reads : Fin P.wire → EarlyOutputRead (2 ^ logT) (256 * 2 ^ view.logCommittedSheets))
    (sent : List F128) (passed : ConstantChecksPass reads sent)
    (holds : FamilyClaimsHold view family data)
    (placed : EarlyClaimsInFamily view family (earlyLinkClaims reads sent))
    (columnsAreReads : P.ColumnsAreReads data point reads (view.cells data)) :
    P.SentOutputsAreColumns data point sent :=
  P.sentOutputsAreColumns_of_checks data point reads (view.cells data) sent passed
    (earlyClaimsHold_of_familyClaimsHold holds placed) columnsAreReads

end BinaryJoltQed.Piop.Reduce.Ports.Ported
