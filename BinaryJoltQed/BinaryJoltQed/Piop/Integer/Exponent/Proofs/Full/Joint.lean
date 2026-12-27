import BinaryJoltQed.Piop.Integer.Exponent.Proofs.Full.Split
import BinaryJoltQed.Piop.Integer.Proofs.Bigint.JointMLeaves

/-!
# The whole front at a joint M and Xbigint layout

At a shape with both M-extension and Xbigint records the whole front runs over the classes of
both, the M classes first, on one logical vector
(`crates/binary-jolt-verifier/src/bitz/leaves/compile/sizes.rs:16-86`, `original_sizes`). This
file instantiates the generic whole-front statements at those sources: the M leaves of the
layout (`JointMLeaves`) and an Xbigint layout, with the logical bits outside both regions public.

## Main definitions

* `JointMLeaves.jointSources`: the split sources of the joint front.

## Main statements

* `JointMLeaves.fullBitzFront_complete`: completeness of the whole front at the joint sources.
* `JointMLeaves.fullBitzFront_round_by_round_sound`: its round-by-round soundness.
-/

namespace BinaryJoltQed.Piop.Integer

open Interactive

namespace JointMLeaves

variable {base : SplitBase} (m : JointMLeaves base) (layout : XbigintLayout base.system.logBits)
  (xRegion : Finset base.Index) (pad : base.Index → Bool)

/-- **The split sources of the joint front**: the M classes on their region, then the Xbigint
classes, with the logical bits outside both regions public padding `pad`. -/
@[reducible]
noncomputable def jointSources : SplitSources :=
  layout.jointSources m.part (m.region ∪ xRegion) pad

variable {xRegion pad}

/-- **Completeness of the whole front at a joint M and Xbigint layout**, with Rust's prime
source. If the carried claims and the integer equations of the joint layout hold and the
schedule admits every prime of the source, the honest run succeeds with true pending claims on
the M and Xbigint classes except with the sampler's abort probability.

The premises that remain are facts about the joint layout:
* `disjoint`: the M layout's placed positions and the Xbigint region do not meet;
* `covers`: the Xbigint classes read each bit of their region once and no other bit;
* `padded`: the joint logical bits outside both regions are the public padding.
The M classes need no premise: `JointMLeaves.regionEq_bits` derives their identity.
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic` -/
theorem fullBitzFront_complete (disjoint : Disjoint m.region xRegion)
    (covers : layout.Covers xRegion) (padded : base.Padded (m.region ∪ xRegion) pad base.bitEntry)
    (schedule : ExponentSchedule base.system.logBits)
    (context : FullFrontContext (m.jointSources layout xRegion pad)) (source : PrimeSource)
    (hadm : schedule.AdmitsSource source) :
    (Choreo.oracleReduction
        (fullBitzFront (m.jointSources layout xRegion pad) schedule context source)).completeness
      (.ofStateless ⟨Choreo.uniformDraw (fullBitzFrontProtocolSpec source base.system schedule
        (m.jointSources layout xRegion pad))⟩)
      {input | input.1 ∈ FullFrontContext.inputLanguage _ context}
      {output | output.1 ∈ FullFrontContext.outputLanguage _ schedule context}
      (primeAbortProbability source) :=
  splitFullBitzFront_complete _ (m.joint_splitSumEq layout disjoint covers padded) schedule
    context source hadm

/-- **Round-by-round soundness of the whole front at a joint M and Xbigint layout**, with Rust's
prime source and the errors of `fullBitzFrontRoundError` at the joint sources. If a carried claim
or an integer equation of the joint layout fails, acceptance with true pending claims on the M
and Xbigint classes requires a bad challenge. A fixed prime must satisfy $2^D \le q$.

The premises that remain are those of `fullBitzFront_complete`: `disjoint`, `covers` and
`padded`, all facts about the joint layout; the M classes need none.
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic` -/
theorem fullBitzFront_round_by_round_sound (disjoint : Disjoint m.region xRegion)
    (covers : layout.Covers xRegion) (padded : base.Padded (m.region ∪ xRegion) pad base.bitEntry)
    (schedule : ExponentSchedule base.system.logBits)
    (context : FullFrontContext (m.jointSources layout xRegion pad)) (source : PrimeSource)
    (hlarge : ∀ prime hPrime hLarge hFits, source = .fixed prime hPrime hLarge hFits →
      2 ^ base.system.logBound ≤ prime) :
    (Choreo.oracleVerifier
        (fullBitzFront (m.jointSources layout xRegion pad) schedule context source)).rbrSoundness
      (FullFrontContext.inputLanguage _ context)
      (FullFrontContext.outputLanguage _ schedule context)
      (fullBitzFrontRoundError source base.system schedule (m.jointSources layout xRegion pad)) :=
  splitFullBitzFront_round_by_round_sound _ (m.joint_splitSumEq layout disjoint covers padded)
    schedule context source hlarge

end JointMLeaves

end BinaryJoltQed.Piop.Integer
