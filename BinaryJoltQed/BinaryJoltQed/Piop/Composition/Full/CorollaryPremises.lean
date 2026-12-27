import BinaryJoltQed.Piop.Composition.Full.HeadlineCorollaries
import BinaryJoltQed.Piop.Composition.Full.Embedding.HonestInput

/-!
# What the two unproved corollaries still need

`HeadlineCorollaries.lean` states `CompleteIsEpoch1` and `RbrKnowledgeSoundIsEpoch1`, both
unproved. Each says that at today's shapes a full statement is the epoch-1 statement. The
epoch-1 statements are theorems. So each corollary is the full statement at today's shapes
(`completeIsEpoch1_iff`, `rbrKnowledgeSoundIsEpoch1_iff`). This file proves those reductions
and lists what a proof of the full statements at today's shapes still needs.

## Completeness

The full honest input at today's statements contains every epoch-1 honest input
(`honestRun_of_honestProverInput`, with no premise beyond the full admission). The rest is open.

* The statements. `CompleteAt` ranges over every full public statement of the shape. Only
  `todayStatement` connects a statement to an epoch-1 instance. That every statement of an
  admitted plain shape is one is unproved. The embedding of `Instance.ofEpoch1` should supply it.
* The header. `HonestRun` fixes each live count, not each capacity. The epoch-1 honest input
  asks the ladder header to match (`IndexedHonest.header`), which rounds each count. So a full
  honest input is an epoch-1 ladder input only when the shape's capacities are the ladder's.
  Otherwise it is an input of the profile policy of the shape's capacities, which epoch-1
  `binaryJolt_policyComplete` covers. That it is such an input is unproved.
* The prover. The parts' honest prover must send today's sheets (`SheetsAreTodays`) and an
  empty advice table. The prover package that builds `P.sheets` should supply it.
* The verifier. The parts' batches must pull back to today's script (`remainingAt_of_today`).
  The scheduled host meets this when it matches the parts (`HostMatches`) and its batches are
  `todayBatches` on a plain shape. The host package should supply the second fact.
* The challenge oracles. The two protocols have different message trees: the full one sends the
  advice table. A completeness transfer needs an oracle map along the path map. None exists.

## Knowledge soundness

* The relation agrees: `fullRelation_shapeOf_iff` proves it at every admitted `shapeOf` shape.
* The verifier agrees under the premise of `remainingAt_of_today`, as for completeness.
* The epoch-1 theorem assumes `Integer.PublishedPrimeCountBound`. So does this reduction.
* The node errors do not agree. Take a shape with two family groups, M and crossings. Write
  `e(row)` for the error of a ledger row. Near cycle reduction the full ledger reads
  `native, γ_M, γ_cross, batching, round 1, ...`. The compressed epoch-1 ledger drops both
  family rows: `native, batching, round 1, ...`. Epoch-1 draws one joint challenge, priced
  `e(native)`. Rust draws the native challenges, then one scalar per family claim
  (`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::draw_family`). On a
  path that draws every row, the path sums are
  `Σ_path epoch-1 = total - e(γ_M) - e(γ_cross)` and `Σ_path full = total`.
  Both are at most the same total (`TodayShape.total_eq`). Neither knowledge-soundness bound
  implies the other. The two trees have different challenge nodes. Round-by-round soundness bounds
  each node's flip given its prefix. A bound of `e(native)` on the joint draw does not bound the
  flip on the last of three draws given the first two. The reverse fails as well: three
  separate bounds do not give `e(native)` for the joint draw. A proof needs a lemma that splits
  the joint challenge into Rust's three draws, with the family rows as their errors.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

namespace FullProtocolParts

variable {P : FullProtocolParts} {mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors}

/-- **`CompleteIsEpoch1` is full completeness at today's shapes.** The epoch-1 side is the
theorem `Configured.Epoch1.binaryJolt_complete`, since each `TodayShape` is in scope. So the
equivalence at each shape holds exactly when its full side does.
`crates/binary-jolt-prover/src/prover.rs::prove` -/
theorem completeIsEpoch1_iff :
    P.CompleteIsEpoch1 mirrors ↔
      ∀ core, TodayShape mirrors core → P.CompleteAt (todayFullShape mirrors core) :=
  ⟨fun h core today =>
      (h core today).mpr (Configured.Epoch1.binaryJolt_complete core today.scope),
    fun h core today =>
      iff_of_true (h core today) (Configured.Epoch1.binaryJolt_complete core today.scope)⟩

/-- **Under the prime-count bound, `RbrKnowledgeSoundIsEpoch1` is full knowledge soundness at
today's shapes.** The epoch-1 side is the theorem `Configured.Epoch1.binaryJolt_rbrKnowledgeSound`.
Why `primeCount`: that theorem assumes the published lower bounds on prime counts.
`crates/binary-jolt-verifier/src/verifier/entry.rs::verify` -/
theorem rbrKnowledgeSoundIsEpoch1_iff (primeCount : Integer.PublishedPrimeCountBound) :
    P.RbrKnowledgeSoundIsEpoch1 mirrors ↔
      ∀ core, TodayShape mirrors core → P.RbrKnowledgeSoundAt (todayFullShape mirrors core) :=
  ⟨fun h core today =>
      (h core today).mpr
        (Configured.Epoch1.binaryJolt_rbrKnowledgeSound primeCount core today.scope),
    fun h core today => iff_of_true (h core today)
      (Configured.Epoch1.binaryJolt_rbrKnowledgeSound primeCount core today.scope)⟩

end FullProtocolParts

end BinaryJoltQed.Piop.Composition.Full
