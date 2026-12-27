import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.SharedTicks
import BinaryJoltQed.Piop.Ledger.Proofs.Full.MergedKeccakChain

/-!
# The shared ticks step with the full Keccak stream

The schedule runs the integer and Keccak chains as one step, `sharedTicksStep`. In the full
configuration its Keccak stream is `fullKeccakSplitStream s a keccak`, on the joint oracles. This
file bounds the error of that step's chain by the ledger's tick schedule, for any BitZ stream with
the costs the chain needs.

## Main results

* `sharedTicksStep_fullKeccak_pathError_le`: the step's wire starts with the chain, and the
  chain's errors along every execution sum to at most the ledger's tick schedule.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Schedule

open scoped ENNReal
open Interactive Interaction PFunctor FreeM Choreo
open BinaryJoltQed.Verifier.Transcript
open Chains (LayerStream mergedChainsSpec mergedChainsError)
open Ledger.Full (BitzChainCosts KeccakShape eventsError fullKeccakSplitStream tickSchedule)
open Keccak.Link (gkrShape)

/-- **The shared ticks step at the full Keccak stream has the ledger's tick error.**

Run the step with the BitZ stream `first` and the Keccak split stream
`fullKeccakSplitStream s a keccak`. Its wire is the joint chain's wire followed by the rest of
the verifier. Along every execution
of the chain, the errors sum to at most `eventsError (tickSchedule a keccak)`.

Read the premises as follows.
* `first` runs over the joint oracles `Integer.jointOracles s a (gkrShape keccak)`: the integer
  protocol's oracles beside the Keccak tables, as the chain needs one bundle.
* `hbitz` gives the BitZ costs the chain needs (`BitzChainCosts`), for the schedule `a`.
* `get` and `put` read and store the two chains' statements, as in `sharedTicksStep`.

`crates/binary-jolt-verifier/src/chains.rs::Chains::ticks` -/
theorem sharedTicksStep_fullKeccak_pathError_le {I σ X : Type} (s : Integer.LeafSources)
    (a : Integer.ExponentSchedule s.system.logBits) (keccak : KeccakShape)
    (first : LayerStream (Integer.jointOracles s a (gkrShape keccak)) X)
    (hbitz : BitzChainCosts a first)
    (get : σ → X × Keccak.LayerState (gkrShape keccak) F128)
    (put : σ → X × Keccak.LayerState (gkrShape keccak) F128 → σ) (q : OracleProtocolSpec) :
    (sharedTicksStep (I := I) (some first) (some (fullKeccakSplitStream s a keccak)) get
        put).wire q =
        FreeM.append (mergedChainsSpec (some first) (some (fullKeccakSplitStream s a keccak)))
          (fun _ => q) ∧
      ∀ path : Path (mergedChainsSpec (some first) (some (fullKeccakSplitStream s a keccak))),
        ∑ node ∈ challengeNodesOn oracleRoles
            (mergedChainsSpec (some first) (some (fullKeccakSplitStream s a keccak))) path,
          mergedChainsError (some first) (some (fullKeccakSplitStream s a keccak)) node ≤
            eventsError (tickSchedule a keccak) :=
  ⟨sharedTicksStep_wire _ _ get put q, fun path =>
    Ledger.Full.keccakMergedChain_pathError_le_tickSchedule_of_costs a keccak
      Keccak.Concrete.ghashParams Keccak.Concrete.packing_correct rfl
      (Integer.keccakRoute s a (gkrShape keccak)) first hbitz path⟩

end BinaryJoltQed.Piop.Composition.Full.Schedule
