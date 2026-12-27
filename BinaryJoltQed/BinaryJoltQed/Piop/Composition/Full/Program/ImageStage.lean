import BinaryJoltQed.Piop.Composition.Full.Program.ImageLink

/-!
# The image claim that `memory.value` receives from a committed key

With a committed key, `memory.value` does not compute its image term. The prover reports it as a
scalar at the start of `memory.image`. This module names the data of that hand-off in one run
(`ImageHandoff`). The RAM size is the frame's. The point is the final point of `memory.read`.
The scalar is the reported one, and the output is that of the image reduction. Its fields hold the
equalities that Rust checks between them and the input of `memory.value`.

One fact about a hand-off is named. `ImageStageVerified`: on an accepting run, the output's 128
partial claims are those of the image face. The verifier does not check this in `memory.image`.
That stage forwards the scalar and point, and keeps the 256 column values. `slice_claims` later
forms the 128 opening claims from them. Their truth holds under the soundness of the static
opening.

The truth of the reported scalar is not a premise anywhere. A deterministic implication from
acceptance to it is false: a forged output passes with small probability. The image batch's
soundness bounds that probability by `imageBatchError`
(`committedImageBatch_forgery_round_by_round_sound`). The replay of a committed source does not
read the scalar. It reads the encoding, which makes the image claim true at every point.

## The hand-off as a function of the transcript

A composition statement over the full wire needs the hand-off of a transcript
`tr : OracleTranscript (fullWire ...)`. Its fields are these projections of `tr`, at $a$ =
`logKRam` of the frame's widths.

* `readPoint`: the final point of `memory.read` (`Stage.memoryRead`), of length $a + 6$. Its
  first $a$ coordinates are `addressPoint`. Its last six are `bitPoint`.
* The router bits: `bitPoint` equals the first six coordinates of the router-slot point
  `router_slots.x` (`Stage.routerSlots`). `from_upstream` rejects otherwise. The projection must
  carry this equality.
* `scalar`: `ram_initial_image`, the first value that `memory.image` (`Stage.memoryImage`) reads
  from its stream. The batch draws no challenge before it: its challenge type is
  `NoChallenges`. The batch then draws its coefficient, runs its rounds, and reads its columns
  and column point, in that order.
* `output`: the output of the `memory.image` reduction on `(readPoint, scalar)`.
* `valuePoint`: the final point of `memory.read` again. `memory.value` (`Stage.memoryValue`)
  asks for the image claim there.

The schedule must expose these projections. The stages are the rows of `Schedule/Order.lean`.
`fullWire` in `Schedule/Compose.lean` assembles their steps, so that module, or one beside it,
must name the projections of a transcript of `fullWire`. With them, the hand-off is a
definition, and its equalities are the acceptance checks of the three stages.
`crates/binary-jolt-verifier/src/stages/memory/image/verify.rs::from_upstream`,
`crates/binary-jolt-verifier/src/stages/memory/image/verify.rs::verify_stream`,
`crates/binary-jolt-verifier/src/stages/memory/image/verify.rs::Output::checked_ram_initial_image`,
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::Output::final_point`,
`crates/binary-jolt-verifier/src/stages/memory/value/verify.rs::from_upstream_with_evaluators`

## Main definitions

* `ImageHandoff`: the image stage's data in one run, with its equalities.
* `ImageStageVerified`: the checked partials.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Program

open BinaryJoltQed.Bytecode (Configuration)
open BinaryJoltQed.Verifier.Transcript (F128)
open BinaryJoltQed.Piop.Memory.Image (ImagePoint ImageOutput imagePartialOutput)
open BinaryJoltQed.Spec.Full.Epoch1 (ValidMetadata)

variable {cfg : Configuration}

/-- **The image stage's data in one run, with a committed key.** The RAM has $2^{\mathtt{logKRam}}$
words. Fix it to the frame's size: the size is not chosen here.

* `readPoint`: the final point of `memory.read`, split at the RAM size into $(a, r)$.
* `scalar`: the image claim $v$ that the prover reports, Rust `ram_initial_image`.
* `output`: the output of the image reduction on `(readPoint, scalar)`.
* `valuePoint`: the point where `memory.value` reads its image term.

The three equality fields are the ones Rust enforces. The output keeps the input point and
scalar. `memory.value` reads at the read point, or the verifier rejects. `valueInput` reuses the
output's claim by definition, so it needs no field.
`crates/binary-jolt-verifier/src/stages/memory/image/verify.rs::from_upstream`,
`crates/binary-jolt-verifier/src/stages/memory/image/verify.rs::finish`,
`stages/memory/image/verify.rs::Output::checked_ram_initial_image` -/
structure ImageHandoff (key : ValidMetadata cfg) (logKRam : ℕ)
    (fits : key.imageStart.toNat + 2 ^ key.logImageWords ≤ 2 ^ logKRam) where
  /-- The final point of `memory.read`, as the image batch's input point. -/
  readPoint : ImagePoint (committedImageShape key logKRam fits)
  /-- The image claim that the prover reports. -/
  scalar : F128
  /-- The output of the image reduction. -/
  output : ImageOutput (committedImageShape key logKRam fits)
  /-- The point where `memory.value` reads its image term. -/
  valuePoint : ImagePoint (committedImageShape key logKRam fits)
  /-- The output keeps the input point. -/
  outputPoint : output.point = readPoint
  /-- The output keeps the reported scalar. -/
  outputClaim : output.claim = scalar
  /-- `memory.value` reads at the image batch's point. -/
  samePoint : valuePoint = readPoint

/-- **The input of `memory.value`'s image term:** its point and the output's claim. -/
def ImageHandoff.valueInput {key : ValidMetadata cfg} {logKRam : ℕ}
    {fits : key.imageStart.toNat + 2 ^ key.logImageWords ≤ 2 ^ logKRam}
    (handoff : ImageHandoff key logKRam fits) :
    ImagePoint (committedImageShape key logKRam fits) × F128 :=
  (handoff.valuePoint, handoff.output.claim)

/-- **The image output's partial claims are those of the image face.** On an accepting run, the
128 partial claims of the output's column values are those of the image face of `table`.

Three steps lead here. `memory.image` reads 256 column values and forwards them with the scalar
and point. `slice_claims` folds them into 128 opening claims. The static opening's soundness makes
those claims true. No single check proves this, so it is a premise. It says nothing about the
truth of the reported scalar.
`crates/binary-jolt-verifier/src/stages/memory/image/verify.rs::verify_stream`,
`crates/binary-jolt-verifier/src/stages/memory/image/verify.rs::finish`,
`crates/binary-jolt-verifier/src/whir/bridge.rs::slice_claims` -/
def ImageStageVerified (key : ValidMetadata cfg) (logKRam : ℕ)
    (fits : key.imageStart.toNat + 2 ^ key.logImageWords ≤ 2 ^ logKRam)
    (table : CommittedTable (StaticShape.ofKey key)) (Accepts : Prop)
    (handoff : ImageHandoff key logKRam fits) : Prop :=
  Accepts → (handoff.output, table) ∈ imagePartialOutput (committedImageView key logKRam fits)

end BinaryJoltQed.Piop.Composition.Full.Program
