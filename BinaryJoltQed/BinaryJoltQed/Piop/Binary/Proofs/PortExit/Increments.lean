import BinaryJoltQed.Piop.Binary.Proofs.PortedExit
import BinaryJoltQed.Piop.Router.Slots.Proofs.KeepsOutput

/-!
# The port reduction's check of the increment claims, and the whole port exit

The bridge sends one increment claim $c_{\Delta,P}$ per provider. `reduce.ports` takes it as the
residual of the provider's family. It draws $\mu'$ and adds $\mu'\,c_{\Delta,P}$ to the target
of the family's write member. The member's sum gains $\mu'$ times the provider's `RamPost`
weights on its committed increments.

This file states what the port reduction must give as a named property
(`PortInventory.IncrementsChecked`), for any model of the reduction. It then joins the two
checks. A false port exit is a false memory claim or a false increment claim. The read batch
prices the first and the port reduction the second. The memory segment keeps its data, so the
port reduction runs on the exit's own data. The joined run returns both outputs (`bindPair`), so
its output test can read the memory segment's output and the statement built from it.

`PortExit/Residual.lean` proves the property for ported families (`incrementsChecked_of_ports`)
and the join for them (`holds_checked_of_ports`).

## Main definitions

* `PortInventory.IncrementsChecked`: the port reduction's segment result for the increment
  claims.

## Main results

* `PortInventory.holds_checked`: a data-keeping memory segment and the increment segment, run in
  order, check the whole port exit.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open scoped ENNReal
open Interactive Interaction PFunctor OracleComp Verifier.Transcript
open Router.Slots (Checked Errors bindPair pairErrors)

namespace PortInventory

variable {O : OracleBundle} {A B : Type} {p q : OracleProtocolSpec}
  [Choreo.HasUniformChallenges p] [Choreo.HasUniformChallenges q]

/-- **The port reduction checks the increment claims.** This is the segment result that a model
of `reduce.ports` with increment residuals must give on the exit's committed data `data`.

How to read it. `reduction a` is the port reduction, run after an earlier stage returned `a`.
`passed a` is what the earlier stage's output test says of `a`. Whenever it holds, the
reduction's state is every increment equation. So when some increment claim is false, the
reduction passes its checks with `post a` true only on a bad draw, priced by `err`.

Why `passed` is there. The reduction's statement is built from `a`. Its soundness may need facts
about `a` that only the earlier stage's output test gives, such as `trueIncrement` in
`incrementsChecked_of_ports`. The output test of the joined run asks for that test too.

`batch/pipeline.rs::PortBatchInputs::new`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/members.rs::member_target`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs::PortFamily::plan_write` -/
def IncrementsChecked (inventory : PortInventory O)
    (claims : PortedClaims inventory.providerCount) (data : O.Data)
    (reduction : A → Choreo .oracle (.base O) O Unit Unit B q) (passed : A → Prop)
    (post : A → B → O.Data → Prop) (err : Errors q) : Prop :=
  ∀ a, passed a → Checked (reduction a) data (inventory.IncrementsHold claims data) (post a) err

section Join

variable {view : BinaryView O} {drawCount : ℕ}
  {outerSpec preSpec afterSpec bytecodeSpec : OracleProtocolSpec}
  [Choreo.HasUniformChallenges preSpec] [Choreo.HasUniformChallenges afterSpec]
  {stage : CycleStage O}
  {host : BinaryHost view drawCount outerSpec (stage.joinSpec preSpec afterSpec) bytecodeSpec}

omit [Choreo.HasUniformChallenges preSpec] [Choreo.HasUniformChallenges afterSpec] in
/-- **The memory segment and the increment segment check the whole port exit.** Run a segment
`s` that checks the memory claim and keeps its data, then a segment `reduction` that checks the
increment claims. The joined run returns both outputs. If the port exit's claims are false, the
two segments pass their checks with both output tests true only on a bad draw.

How to read it. The output test reads the pair `(a, b)`. It asks that `a` passes `s`'s output
test `checkedOut` on `data`, and that `b` passes `post a`. A false exit has a false memory claim
or a false increment claim. In the first case `memory` prices the bad draws in `s`. In the
second case `increments` prices them in `reduction`, when `a` passes `checkedOut`. The error of
each challenge is that of its own segment (`pairErrors`).

Why each premise is there. `keeps` says `s` returns the data it starts from, so `reduction`
runs on `data`. The pair read batch keeps its data (`pairBatch_keeps`), and
`memoryHolds_checked` gives `memory` for it.

`crates/binary-jolt-verifier/src/bitz/bridge/ports/prefix.rs::PortExit::trace`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/pipeline.rs::prepare_ports` -/
theorem holds_checked (link : host.CycleJoin stage) (inventory : PortInventory O)
    (sent : link.Pre → PortedClaims inventory.providerCount)
    (reported : host.Joined → PortedClaims inventory.providerCount)
    (reported_after : ∀ u out (data : O.Data) tr,
      reported ((link.after u out).eval data tr).2.1 = sent u)
    (claims : PortedClaims inventory.providerCount) (data : O.Data)
    {s : Choreo .oracle (.base O) O Unit Unit A p}
    {reduction : A → Choreo .oracle (.base O) O Unit Unit B q}
    {checkedOut : A → O.Data → Prop} {post : A → B → O.Data → Prop} {readErr : Errors p}
    {portErr : Errors q}
    (memory : Checked s data (inventory.MemoryHolds claims data) checkedOut readErr)
    (keeps : ∀ tr, (s.eval data tr).2.2 = data)
    (increments : inventory.IncrementsChecked claims data reduction (fun a => checkedOut a data)
      post portErr) :
    Checked (bindPair s reduction) data
      ((link.portedExit inventory sent reported reported_after).Holds claims data)
      (fun out e => checkedOut out.1 data ∧ post out.1 out.2 e) (pairErrors readErr portErr) := by
  refine Checked.bindPair_of_keeps
    (mid := fun a d => checkedOut a d ∧ inventory.IncrementsHold claims data)
    (post := fun a b e => checkedOut a data ∧ post a b e) ?_ keeps fun a => ?_
  · by_cases hIncrements : inventory.IncrementsHold claims data
    · exact memory.weaken (fun h => ⟨h, hIncrements⟩) fun _ _ h => h.1
    · exact Checked.impossible fun _ h => hIncrements h.2
  · by_cases hOut : checkedOut a data
    · exact (increments a hOut).weaken (fun h => ⟨hOut, h⟩) fun _ _ h => h.2
    · exact Checked.impossible fun _ h => hOut h.1

end Join

end PortInventory

end BinaryJoltQed.Piop.Binary
