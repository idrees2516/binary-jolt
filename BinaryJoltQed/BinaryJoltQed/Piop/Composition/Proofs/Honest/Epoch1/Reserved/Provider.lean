import BinaryJoltQed.Piop.Composition.Epoch1.Complete.Reserved
import BinaryJoltQed.Piop.Integer.Bridge.Proofs.Statements.Join

/-!
# The honest M provider in the cycle join

`fromM` registers the epoch-5 provider `mProvider` unchanged. Its honest facts are the
epoch-5 lemmas `mGathers_residual_sum` and `mProvider_sourcesAgree`.

## Main results

* `mProvider_honest`: `MProviderHonest`.
-/

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness

open Integer.Bridge

/-- **The honest M provider passes the slot prefix and the cycle join.** M's gather residuals
sum to zero for every coverage draw. Its source values are true at every slot and cycle point.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs::RegisteredCoverage::register` -/
theorem mProvider_honest : MProviderHonest := by
  intro O view coverage pointer data pointers virtual live sum
  exact ⟨mGathers_residual_sum view coverage pointer data pointers virtual live sum,
    fun bitPoint cyclePoint native agree =>
      mProvider_sourcesAgree view _ _ pointer data bitPoint cyclePoint native agree⟩

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness
