import BinaryJoltQed.Piop.Integer.Defs.Stage

/-!
# Rust's prime sampler reads only the endpoints of its interval

A sampling interval carries its endpoints $L < H$ and a lower bound $P$ on the number of primes
between them. Rust's sampler draws odd candidates $L + 2v + 1$ with $v$ below the number of odd
offsets, $(H - L) / 2$, and never reads $P$
(`crates/binary-jolt-verifier/src/bitz/prime/sampler.rs:150-153`). So two intervals with the same
endpoints give the same sampled prime, the same abort event and the same prime-field prefix of
the integer front. $P$ enters only the soundness price of the prime draw.

This is what lets a protocol stated over `Composition.idealInterval`, which stores $P = 1$, carry
the price of `Integer.publishedInterval`, which stores the published floor.

## Main statements

* `Integer.searchCandidates_eq_of_endpoints`: the candidate search reads only the endpoints.
* `Composition.Configured.PrimePrice.endpoints_sampled`: equal endpoints give the same sampled
  prime and the same prime-field prefix.
-/

namespace BinaryJoltQed.Piop.Integer

/-- **The candidate search reads the interval only through its low end and its number of odd
offsets**: two intervals with the same endpoints give the same search, for every meter, raw
draws and candidate count. `crates/binary-jolt-verifier/src/bitz/prime/sampler.rs:150-153` -/
theorem searchCandidates_eq_of_endpoints {i j : SamplingInterval} (work : SamplerWork)
    (draws : RawDraws) (low : i.low = j.low) (high : i.high = j.high) (n : ℕ) :
    searchCandidates i work draws n = searchCandidates j work draws n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [searchCandidates, SamplingInterval.oddCount, low, high, ih]

end BinaryJoltQed.Piop.Integer

namespace BinaryJoltQed.Piop.Composition.Configured.PrimePrice

open Interactive Interaction Integer

/-- With Rust's sampler, equal endpoints give the same sampled prime and the same front: the
sampler reads only the endpoints of the interval, never its prime-count floor. Thus
`idealInterval` and `publishedInterval` give the same front.
`crates/binary-jolt-verifier/src/bitz/prime/sampler.rs::sample` -/
theorem endpoints_sampled (s : IntegerStage) {i j : SamplingInterval} (work : SamplerWork)
    (low : i.low = j.low) (high : i.high = j.high) :
    drawPrime i work = drawPrime j work ∧
    s.modularPrefix (.sampled i work) = s.modularPrefix (.sampled j work) := by
  have draw : drawPrime i work = drawPrime j work := by
    funext draws
    simp only [drawPrime, runSampler, searchCandidates_eq_of_endpoints work draws low high]
  have sampled : sampledPrime i work = sampledPrime j work := by
    funext draws
    simp only [sampledPrime, draw]
  have choose (bundle : OracleBundle) :
      choosePrimeOn bundle (.sampled i work) = choosePrimeOn bundle (.sampled j work) := by
    rw [choosePrimeOn.eq_2, choosePrimeOn.eq_2, draw, sampled]
  have front (system : IntegerSystem) (bundle : OracleBundle) (bits : bundle.Data → system.Bits) :
      bitzFrontOn system bundle bits (.sampled i work) =
        bitzFrontOn system bundle bits (.sampled j work) := by
    delta bitzFrontOn
    rw [choose]
    rfl
  refine ⟨draw, ?_⟩
  rw [IntegerStage.modularPrefix, IntegerStage.modularPrefix, front]
  rfl

end BinaryJoltQed.Piop.Composition.Configured.PrimePrice
