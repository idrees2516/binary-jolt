import BinaryJoltQed.Piop.Integer.Exponent.Proofs.Security

/-!
# The whole front over split sources

The whole front runs the modular front and then the exponent argument on the same configured
records. Its completeness and round-by-round soundness need of the sources only the split
identity (`SplitSources.SplitSumEq`), through the exponent argument. This file states both over
any split sources with that identity, proves them, and shows that `FullBitzFrontComplete` and
`FullBitzFrontRoundByRoundSound` are their M-extension instances.

## Main statements

* `SplitFullBitzFrontComplete`, `SplitFullBitzFrontRoundByRoundSound`: the generic statements.
* `splitFullBitzFront_complete`, `splitFullBitzFront_round_by_round_sound`: their proofs.
* `fullBitzFrontComplete_of_split`, `fullBitzFrontRoundByRoundSound_of_split`: the M-extension
  instances.
-/

namespace BinaryJoltQed.Piop.Integer

open Interactive

/-- **Completeness of the whole front with Rust's prime source over any split sources** whose
honest class values sum to the logical claim (`SplitSources.SplitSumEq`). The rest is
`FullBitzFrontComplete`: if the carried claims and the integer equations hold and the schedule
admits every prime of the source, the honest run succeeds with true pending claims except with
the sampler's abort probability. `FullBitzFrontComplete` is its M-extension instance.
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic` -/
def SplitFullBitzFrontComplete : Prop :=
  ∀ (sources : SplitSources), sources.SplitSumEq →
    ∀ (schedule : ExponentSchedule sources.system.logBits) (context : FullFrontContext sources)
      (source : PrimeSource), schedule.AdmitsSource source →
      (Choreo.oracleReduction (fullBitzFront sources schedule context source)).completeness
        (.ofStateless ⟨Choreo.uniformDraw
          (fullBitzFrontProtocolSpec source sources.system schedule sources)⟩)
        {input | input.1 ∈ FullFrontContext.inputLanguage sources context}
        {output | output.1 ∈ FullFrontContext.outputLanguage sources schedule context}
        (primeAbortProbability source)

/-- **Round-by-round soundness of the whole front with Rust's prime source over any split
sources** whose honest class values sum to the logical claim (`SplitSources.SplitSumEq`), with
the errors of `fullBitzFrontRoundError`. A fixed prime must satisfy $2^D \le q$.
`FullBitzFrontRoundByRoundSound` is its M-extension instance.
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic` -/
def SplitFullBitzFrontRoundByRoundSound : Prop :=
  ∀ (sources : SplitSources), sources.SplitSumEq →
    ∀ (schedule : ExponentSchedule sources.system.logBits) (context : FullFrontContext sources)
      (source : PrimeSource),
      (∀ prime hPrime hLarge hFits, source = .fixed prime hPrime hLarge hFits →
        2 ^ sources.system.logBound ≤ prime) →
      (Choreo.oracleVerifier (fullBitzFront sources schedule context source)).rbrSoundness
        (FullFrontContext.inputLanguage sources context)
        (FullFrontContext.outputLanguage sources schedule context)
        (fullBitzFrontRoundError source sources.system schedule sources)

/-- The whole front over split sources with the split identity is complete up to the sampler's
abort. -/
theorem splitFullBitzFront_complete : SplitFullBitzFrontComplete :=
  fun s sum a ctx source hadm =>
    FullFront.complete_on s a ctx (splitExponentFront_perfectly_complete s sum a) source hadm

/-- The whole front over split sources with the split identity is round-by-round sound. -/
theorem splitFullBitzFront_round_by_round_sound : SplitFullBitzFrontRoundByRoundSound :=
  fun s sum a ctx source hlarge =>
    FullFront.sound_on s a ctx (splitExponentFront_round_by_round_sound s .boolean sum a) source
      hlarge

/-- **The M-extension instance of the generic completeness**: the split identity of the
M-extension sources is `CompiledSourceSumEq`. -/
theorem fullBitzFrontComplete_of_split (h : SplitFullBitzFrontComplete) :
    FullBitzFrontComplete :=
  fun s => h s (compiledSourceSum_eq s)

/-- **The M-extension instance of the generic round-by-round soundness**: the split identity of
the M-extension sources is `CompiledSourceSumEq`. -/
theorem fullBitzFrontRoundByRoundSound_of_split (h : SplitFullBitzFrontRoundByRoundSound) :
    FullBitzFrontRoundByRoundSound :=
  fun s => h s (compiledSourceSum_eq s)

end BinaryJoltQed.Piop.Integer
