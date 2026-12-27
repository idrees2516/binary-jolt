import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Inputs.Arithmetic

/-!
# The BitZ front at a given sampler run

The prime sampler reads raw draws from the transcript until it accepts a candidate. Its run is
the offset of the accepted candidate and the number of extra draws. The shape does not fix the
run. `Full.JointPlan.toFrontShape` sets it to zero. This file makes the run a parameter.

The run enters the ledger in two places only.

* The selected modulus `q` reads the offset. The `𝔽_q` nonces read `q`
  (`Epoch1.Squeeze.nonce`, `Epoch1.Window.nonces`). Their prices read only the plan's lower
  bound on `q`.
* The sampler's draw counts the extra draws. Its price reads only the plan's row, interval
  column and residual bound.

So the run changes some nonces but no price. The proofs are in
`Piop/Composition/Full/Proofs/Schedule/Inputs/SamplerRun.lean`.

## Main definitions

* `Piop.Ledger.Epoch1.FrontShape.withSampler`, `Piop.Ledger.Full.ArithmeticFront.withSampler`,
  `Piop.Ledger.Full.FullShape.withSampler`: a front, or the Xbigint front of a full shape, at
  another run.
* `Full.JointPlan.toFrontShapeAt`, `Shape.arithmeticInputAt`: the front of the joint plan at a
  given run.
-/

namespace BinaryJoltQed.Piop.Ledger

/-- **The front at the sampler run `run`.** Every other field stays.

`crates/binary-jolt-verifier/src/bitz/prime/sampler.rs::sample` -/
def Epoch1.FrontShape.withSampler (front : Epoch1.FrontShape) (run : Epoch1.SamplerRun) :
    Epoch1.FrontShape :=
  { front with sampler := run }

/-- **The front under Xbigint at the sampler run `run`.** The occupation flags stay. -/
def Full.ArithmeticFront.withSampler (arithmetic : Full.ArithmeticFront)
    (run : Epoch1.SamplerRun) : Full.ArithmeticFront :=
  { arithmetic with front := arithmetic.front.withSampler run }

/-- **A full shape whose front under Xbigint runs the sampler as `run`.** The M front of the
base, used without Xbigint, stays. -/
def Full.FullShape.withSampler (full : Full.FullShape) (run : Epoch1.SamplerRun) :
    Full.FullShape :=
  { full with arithmetic := full.arithmetic.map (·.withSampler run) }

end BinaryJoltQed.Piop.Ledger

namespace BinaryJoltQed.Spec.Full.Epoch1

open Piop.Ledger.Epoch1 (FrontShape SamplerRun)

/-- **The BitZ front of a joint plan** at the M capacities `capacities` and the sampler run
`run`. It is `Full.JointPlan.toFrontShape` with the run replaced.

`crates/binary-jolt-verifier/src/bitz/prime/sampler.rs::sample`,
`crates/binary-jolt-verifier/src/bitz/auxiliary/mod.rs::AuxSource::schedule` -/
def _root_.BinaryJoltQed.Full.JointPlan.toFrontShapeAt
    (plan : _root_.BinaryJoltQed.Full.JointPlan) (capacities : Fin Verifier.mClassCount → ℕ)
    (run : SamplerRun) : FrontShape :=
  (plan.toFrontShape capacities).withSampler run

/-- **The BitZ front under Xbigint, from the shape, at the sampler run `run`.** It is the front of
the shape's joint plan at that run, or `emptyFront` without a joint plan.

Read `s.arithmeticInputAt run`. The ledger's error does not depend on `run`
(`Shape.ledgerError_arithmeticInputAt`).

`crates/binary-jolt-verifier/src/bitz/prime/sampler.rs::sample` -/
def Shape.arithmeticInputAt (s : Shape) (run : SamplerRun) : FrontShape :=
  (s.plan.map (·.toFrontShapeAt s.core.integerCapacity run)).getD
    (emptyFront s.core.integerCapacity)

end BinaryJoltQed.Spec.Full.Epoch1
