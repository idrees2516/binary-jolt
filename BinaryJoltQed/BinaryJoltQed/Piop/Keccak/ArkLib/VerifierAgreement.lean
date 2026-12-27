import BinaryJoltQed.Piop.Keccak.ArkLib.Reduction

/-!
# Accepting alike: the ArkLib Keccak GKR verifier against `verifyReduction`

Two verifiers of the Keccak GKR exist in this library. `verifyReduction` is a plain function of
the messages and challenges; the Keccak link reads its openings (`NativeTail.ofReduction`). The
oracle reduction `keccakGkr` is a script; its soundness theorems are about its oracle verifier.
The link may use the soundness of `keccakGkr` only if both verifiers accept the same transcripts
with the same openings. This module defines what it means for one transcript and one run to
accept alike.

## Where the agreement is proved

* `TailAgreement.lean` proves that each tail transcript accepts alike with its decoded run
  (`tailAcceptsAlike_decoded`), and each run with its encoded transcript
  (`tailAcceptsAlike_encoded`).
* `ReductionAgreement.lean` decodes a whole transcript into its own messages and challenges. It
  states the agreement on each transcript as `KeccakGkrVerifierMatches` and proves it. The
  statement lives there because it names the decoder.

One difference bounds the agreement: the script draws each product point `s` from
`params.productPoints`, and `verifyReduction` takes any field element. So a run is the decoding
of a transcript only when its product points lie in `params.productPoints`.

## Main definitions

* `ProductPointsDrawn`: every product point of a run lies in the script's challenge set.
* `AcceptsAlike`: one transcript of the script and one run of `verifyReduction` accept the same
  openings.
* `TailAcceptsAlike`: the same notion for the tail.
-/

namespace BinaryJoltQed.Piop.Keccak

open Interactive Interaction Choreo

variable {F : Type} [Field F] [DecidableEq F] (params : Params F) {shape : Shape}

/-- **The product points of a run lie in the script's challenge set.** Every layer's product
point `s` is in `params.productPoints`. The script draws `s` only from that set.
`crates/binary-jolt-keccak-gkr/src/transcript.rs:130`, `product_point` -/
def ProductPointsDrawn (challenges : ReductionChallenges shape F) : Prop :=
  ∀ k, (challenges.2.1 k).1 ∈ params.productPoints

/-- **A transcript of the script and a run of `verifyReduction` accept alike.** For every
openings `claims`, the script accepts transcript `tr` with output `claims` exactly when
`verifyReduction` returns `claims` on `messages` and `challenges`.

Read the left side as the script's acceptance: every check of `Choreo.eval` holds, and its output
statement is `claims`. `Choreo.oracleVerifier_verifyWith_eq_some_iff` turns it into acceptance
by the oracle verifier of `keccakGkr`. The tables `tables` are the input oracle data. The
verifier never queries them, so they change nothing.
`crates/binary-jolt-keccak-gkr/src/verify.rs:255`, `verify` -/
def AcceptsAlike (output : OutputClaim shape F) (tables : KeccakTables)
    (tr : OracleTranscript (keccakGkrProtocolSpec params shape))
    (messages : ReductionMessages shape F params.rmfe.productBits)
    (challenges : ReductionChallenges shape F) : Prop :=
  ∀ claims : Claims shape F,
    ((∀ chk ∈ ((keccakGkr params shape output).eval tables tr).1, chk.holds = true) ∧
        ((keccakGkr params shape output).eval tables tr).2.1 = claims) ↔
      verifyReduction params output messages challenges = some claims

/-- **A tail transcript and a run of `verifyTail` accept alike.** For every openings `claims`,
the tail script accepts transcript `tr` with output `claims` exactly when `verifyTail` returns
`claims` on `messages` and `challenges`.

Read it as `AcceptsAlike` for the tail alone. The tail starts from the layer state `state`, after
the head challenges `head` and the committed scalar `committed`.
`crates/binary-jolt-keccak-gkr/src/verify.rs:441`, `verify_tail_inner` -/
def TailAcceptsAlike (output : OutputClaim shape F) (head : HeadChallenges shape F)
    (committed : F) (state : LayerState shape F) (tables : KeccakTables)
    (tr : OracleTranscript (tailProtocolSpec shape F)) (messages : TailMessages shape F)
    (challenges : TailChallenges shape F) : Prop :=
  ∀ claims : Claims shape F,
    ((∀ chk ∈ ((keccakTail params output head committed state).eval tables tr).1,
        chk.holds = true) ∧
        ((keccakTail params output head committed state).eval tables tr).2.1 = claims) ↔
      verifyTail params output head committed state.claim messages challenges = some claims

end BinaryJoltQed.Piop.Keccak
