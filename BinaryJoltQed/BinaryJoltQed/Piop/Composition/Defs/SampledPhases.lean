import BinaryJoltQed.Piop.Composition.Defs.FrontPhases

/-!
# The phases of the front with Rust's prime sampler

Rust's verifier samples the prime from raw 128-bit draws and rejects when the sampler aborts.
The model draws all the raw values the sampler may read as one challenge, then rejects if the
sampler aborted. That challenge takes the place of the ideal sampler's uniform prime and
carries the same phase label, so the ledger still prices it as the prime projection.

## Main definitions

* `sampledRaw` labels the front whose prime node is the challenge of raw draws.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.PhaseMap

open Interactive Interaction PFunctor FreeM Integer

/-- The phase labels of the front with a sampled prime, when the verifier draws the raw values
of Rust's sampler (`RawDraws`) instead of a uniform prime. The raw draws are draw zero of the
outer arithmetic layer, the prime projection that the ledger prices as `primeSample`, and the
modular argument starts one draw later, as with the ideal sampler. The labels depend neither on
the interval nor on the sampler's work meter.
`crates/binary-jolt-verifier/src/bitz/prime/sampler.rs::sample`,
`crates/binary-jolt-verifier/src/grinding/coverage/bitz.rs::arithmetic_rows` -/
def sampledRaw (system : IntegerSystem) (interval : SamplingInterval) (work : SamplerWork) :
    PhaseMap (bitzFrontProtocolSpec (.sampled interval work) system) :=
  append (primeProtocolSpec (.sampled interval work)) (modularFrontProtocolSpec system)
    (fun _ => some ⟨.bitzArithmetic, 0, .draw 0⟩) (modular system true)

end BinaryJoltQed.Piop.Composition.PhaseMap
