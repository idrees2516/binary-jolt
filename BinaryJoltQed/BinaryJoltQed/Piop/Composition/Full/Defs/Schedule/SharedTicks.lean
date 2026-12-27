import BinaryJoltQed.Piop.Chains.Defs
import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Host

/-!
# The Keccak chain inside the integer front

Some configurations run two chains of layer sum-checks: the exponent forest of the integer front
and the Keccak GKR chain. When both are present, Rust runs them as one end-aligned chain. The
longer chain first runs its extra layers alone. Then each tick batches one layer of each chain,
and the two end together. This is `Chains.mergedChains`: each shared tick draws the Keccak
product point and the two batching coefficients as one challenge, as Rust does.

The stage table marks these configurations with the derived fact `sharedTicks`. There the stage
`keccakNative` is off, and the integer front runs the joint chain at its exponent forest. This
file gives the joint chain as a schedule step. The front's host step, of M or of Xbigint, places
it. The two chains are parameters: their layers come from the integer and Keccak packages.
`Interface/Addon/ScheduledTicks.lean` shows that this chain is the tick part of the priced front
(`tickPart_eq_mergedChainsSpec`) and prices the step's wire with the ledger's tick rows.

## Main definitions

* `sharedTicksStep`: the end-aligned chain of the integer and Keccak layers, as a step.

## Main results

* `sharedTicksStep_wire`: the step's wire is the chain's wire followed by the rest.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Schedule

open Interactive Interaction PFunctor
open Chains (LayerStream SplitStream mergedChains mergedChainsSpec)

variable {I : Type} {B : OracleBundle} {σ X Y : Type}

/-- **The integer and Keccak chains with shared ticks, as a step.** The integer stream has
statements of type `X` and the Keccak stream statements of type `Y`. Either may be absent. Each
Keccak layer comes with its opening split at the product point (`SplitStream`).

* `get x` reads the two chains' input statements from the incoming value.
* `put x out` stores their output statements in the value passed on.

Read `Chains.mergedChains` for the protocol: the longer chain runs its extra layers alone, then the
two share their last ticks.
`crates/binary-jolt-verifier/src/chains.rs::Chains::ticks`,
`crates/binary-jolt-verifier/src/chains.rs::Chains::has_shared_ticks`,
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::verify_chains` -/
def sharedTicksStep (integer : Option (LayerStream B X)) (keccak : Option (SplitStream B Y))
    (get : σ → X × Y) (put : σ → X × Y → σ) : Step I B σ :=
  Step.ofScript (mergedChainsSpec integer keccak) (fun _ x => mergedChains integer keccak (get x))
    put

/-- **The wire of the shared ticks**: the joint chain's wire, then the rest of the verifier. -/
theorem sharedTicksStep_wire (integer : Option (LayerStream B X))
    (keccak : Option (SplitStream B Y)) (get : σ → X × Y) (put : σ → X × Y → σ)
    (q : OracleProtocolSpec) :
    (sharedTicksStep (I := I) integer keccak get put).wire q =
      FreeM.append (mergedChainsSpec integer keccak) fun _ => q :=
  rfl

end BinaryJoltQed.Piop.Composition.Full.Schedule
