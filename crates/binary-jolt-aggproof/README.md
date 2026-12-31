# binary-jolt-aggproof — the streaming aggregate lane

A streaming proof-aggregation service over the fork's own stack. Any lane's
reduction — a hash permutation's, a signature check's, a zkVM chunk's final
openings — arrives as a **member**: the vanishing residuals its constraints
leave and the evaluation claims its openings leave. The service commits every
member's tables under **kestrel** (standard unstructured MSIS, transparent),
batches the residuals through one **BinaryShout** walk and the evaluation
claims through one **BinaryTwist** walk over one **Keccak lane transcript**,
and streams members on the **Guan** scheduler's frontier.

```
lane witness ──StatementReducer──▶ Member { residuals, evaluations }
                                         │
             kestrel stacked commit ─────┤  digest = transcript session id
                                         │
       LaneKeccak challenger ── shout (residuals vanish) ── twist (evaluations)
                                         │
             Revealed: complete today    |    Succinct: walks + leftover
```

## Use

```rust
use binary_jolt_aggproof::aggregate::{self, Mode};
use binary_jolt_aggproof::profile::{Profile, StatementReducer, SyntheticReducer};
use binary_jolt_aggproof::statement::AggParams;

let profile = Profile { cells_log: 12, residuals_per_member: 2, evaluations_per_member: 2 };
let reducer = SyntheticReducer::new(profile, seed);
let members: Vec<_> = (0..256).map(|i| reducer.reduce(&i).expect("shape")).collect();

let outcome = aggregate::prove(Mode::Succinct, &profile, &members, &params).expect("honest");
let leftover = aggregate::verify(&outcome.statement, &outcome.proof).expect("valid");
// Succinct mode: authenticate `leftover` (one evaluation per walk) against
// the stacked commitment — the caller's PCS opening, the roadmap item below.
```

Streaming:

```rust
let mut stream = StreamingAggregator::new(params, profile, scheduler_seed, Mode::Succinct)?;
for member in members { stream.push(member)?; }
let frontier = stream.frontier();          // one complete batch per set bit
assert!(stream.scheduler_agrees());        // the Guan oracle's frontier
```

## Plugging a lane in

Implement `StatementReducer` for your lane's witness type: return the
residual tables (every cell must vanish — the zero-check's constraints) and
the evaluation claims (true evaluations at public points) the lane's own
reduction leaves. The aggregate validates the result: a non-vanishing residual
or a false evaluation fails the prove with a typed error, never the verify.
`SyntheticReducer` is the reference implementation.

Statement families the fork already proves for land here: a Keccak-f[1600]
permutation's residuals and openings (Ethereum's hash), a BLS12-381 or
secp256k1 signature check's (validator and transaction signatures), a KZG
opening's (EIP-4844 blobs), or an epoch-1 chunk's final openings. The lane is
shaped for them; their reducers are follow-ups.

## Modes and security

- **Revealed** — complete and sound today: the verifier re-derives the
  stacked commitment from the reveal, checks the digest (an MSIS collision
  otherwise), and checks every residual vanishes and every value is its
  table's true evaluation.
- **Succinct** — the two walks; the returned `Leftover` is the caller's to
  authenticate against the stacked commitment, the deferral contract every
  reduction lane in this fork carries. The kestrel folding/quotient sumcheck
  closes it; until then the revealed mode is the complete one.

Not claimed: a Fiat–Shamir (QROM) analysis of the composed transcript (the
stack's lanes defer the same statement). The test battery pins both modes'
rejections, including a systematic sweep over every field of the succinct
proof.

## Benchmark

A no-harness bench, like the prover's:

```sh
cargo bench -p binary-jolt-aggproof --bench aggproof_bench
# AGGPROOF_LADDER, AGGPROOF_CELLS_LOG, AGGPROOF_RESIDUALS, AGGPROOF_EVALUATIONS, AGGPROOF_KAPPA override the sweep
```

Numbers on the four-vCPU InstaBox host, the honest reading of them, and the
reproduction steps are in `docs/reports/aggproof-lane.md`.
