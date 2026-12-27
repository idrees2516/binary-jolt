import BinaryJoltQed.Piop.Keccak.ArkLib.Reduction

/-!
# Statements about the Keccak GKR oracle reduction

The security statements of `keccakGkr` as ArkLib defines them: perfect completeness,
round-by-round knowledge soundness with the error `keccakGkrRoundError` of each challenge, and
the bound of these errors along every execution by `reductionError`. Each statement is a `Prop`.
`keccakGkr_complete` proves completeness, `keccakGkr_knowledgeSound` proves knowledge soundness,
and `keccakGkr_pathError_le` proves the path bound.

Soundness is round-by-round soundness of the interactive protocol with uniform challenges. The
Fiat–Shamir transform and the hash sponge are outside these statements.

## Main statements

* `KeccakGkrComplete`: the honest prover makes the verifier accept with true openings.
* `KeccakGkrKnowledgeSound`: round-by-round knowledge soundness with `keccakGkrRoundError`.
* `KeccakGkrPathErrorLe`: along every execution the errors sum to at most `reductionError`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak

open scoped ENNReal
open Interactive Interaction PFunctor FreeM OracleComp

/-- **Perfect completeness of the Keccak GKR.** Suppose the output claim holds on the committed
tables. Then the honest prover makes the verifier pass every check. The openings it outputs hold
on the same tables. This holds with probability one, for every way to answer the challenges.

Read `(Choreo.oracleReduction (keccakGkr params shape)).completeness oracle L L' 0` as: inputs in
`L` lead to outputs in `L'` except with probability `0`.

The field has characteristic two because the round updates use that `1 + 1 = 0`. The packing must
be correct (`params.rmfe.Correct`) for the honest product to pass the product check. The word
tail must be defined (`params.WordTailDefined`) for the word claims to describe the tables.

Completeness is perfect because the verifier draws each product point from `productPoints`.
This models Rust's four draws given that they succeed. Rust's verifier also rejects an honest
proof when all four draws land in the subfield of order `2 ^ 64`. `fourDraw_fail` computes this
probability for four independent uniform draws from a finite field `F` and any subset `sub`:
`(|sub| / |F|) ^ 4`. It becomes `(2 ^ 64 / 2 ^ 128) ^ 4` at each product point under two
assumptions. Rust's four draws must be independent and uniform on `F`, and the cardinalities must
be `|F| = 2 ^ 128` and `|sub| = 2 ^ 64`.
`crates/binary-jolt-keccak-gkr/src/verify.rs:255`, `verify` -/
def KeccakGkrComplete : Prop :=
  ∀ {F : Type} [Field F] [DecidableEq F] [CharP F 2] (params : Params F) (shape : Shape),
    params.rmfe.Correct → params.WordTailDefined →
    ∀ oracle : StatefulOracle unifSpec
        (challengeSpec oracleRoles (keccakGkrProtocolSpec params shape)),
      (Choreo.oracleReduction (keccakGkr params shape)).completeness oracle
        {pair | pair.1 ∈ inputLanguage params shape} {pair | pair.1 ∈ outputLanguage shape F} 0

/-- **Round-by-round knowledge soundness of the Keccak GKR.** Suppose the output claim is false on
the committed tables. Then any prover makes the verifier accept with true openings only after a
bad challenge. Each challenge is bad with probability at most its `keccakGkrRoundError`:
* the head point, `(segLog + 10) / |F|`;
* each product point `s`, `(productBits - 1) / |S|`, with `S` the set `productPoints`;
* each pack, segment and position round, `3 / |F|`, and each `β`, `2 / |F|`;
* each middle, low and input slot round, `2 / |F|`, and `ρ`, `6 / |F|`.

Read the `letI` line as: every challenge is uniform on its type. The witness is empty (`Unit`):
the committed tables are the oracle data.

The premises are those of `reduction_sound`. The field is finite so that uniform challenges exist.
It has characteristic two because the round updates use that `1 + 1 = 0`. The packing must be
correct (`params.rmfe.Correct`) for the product check to bind the layer claim. The word tail must
be defined (`params.WordTailDefined`) for the word claims to describe the tables. The two
samplers draw the field elements and the product points.
`crates/binary-jolt-keccak-gkr/src/verify.rs:255`, `verify` -/
def KeccakGkrKnowledgeSound : Prop :=
  ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] [SampleableType F]
    (params : Params F) (shape : Shape) [SampleableType params.productPoints],
    params.rmfe.Correct → params.WordTailDefined →
    letI := Choreo.HasUniformChallenges.sampleableOracle (keccakGkrProtocolSpec params shape)
    (Choreo.oracleVerifier (keccakGkr params shape)).rbrKnowledgeSoundness
      (fun input (_ : Unit) => input ∈ inputLanguage params shape)
      (fun _ _ output (_ : Unit) => output ∈ outputLanguage shape F)
      (keccakGkrRoundError params shape)

/-- **The errors of one execution sum to at most `reductionError`.** An execution (a `Path`) is
one sequence of prover messages and verifier challenges. Along it the errors of the challenges
sum to at most `reductionError`, whatever messages an adaptive prover sends. So the
round-by-round errors give no weaker bound than the existing soundness of `verifyReduction`.
`crates/binary-jolt-keccak/src/schedule.rs:67`, `challenge_policy` -/
def KeccakGkrPathErrorLe : Prop :=
  ∀ {F : Type} [Field F] [Fintype F] (params : Params F) (shape : Shape)
    (path : Path (keccakGkrProtocolSpec params shape)),
    ∑ node ∈ challengeNodesOn oracleRoles (keccakGkrProtocolSpec params shape) path,
        keccakGkrRoundError params shape node
      ≤ reductionError params shape

end BinaryJoltQed.Piop.Keccak
