# The Guan IVC compiler: the scheduler's laws and the PCD composition's throughput

This report records the throughput of the `binary-jolt-guan` crate: the Part 2
pieces of the plan — the Bentley–Saxe online interval-merging scheduler, the
two witness lanes (deterministic IVC-for-P and streaming NP), the
proof-carrying-data composition, and the host-only material's guards. The
fold algebra here is the reference one — Blake3 cascades, localized
challenges so any subtree verifies standalone — and the per-step proofs it
composes are the caller's; this sheet measures the composition layer
itself, the same way the router sheet measured its plumbing.

## Method

One warmup run, then repetitions sized to a fifteen-second budget per
measurement (at least five, at most twenty-five), single-threaded, on an
otherwise idle host. Medians carry the interquartile range. The harness is
`crates/binary-jolt-guan/examples/throughput.rs` (`--json=PATH`, `--quick` for
a smoke run). The deterministic lane's `P` is the seeded digest source — one
Blake3 digest per step, recomputable per step on the verifier side; the
streaming lane pushes the same statements with thirty-two-byte witnesses,
captured host-side and never serialized. The sweep runs
2^10 through 2^16 steps: the composition's costs are the measurements, the
artifact rides the leak-scanned codec, and the composability row exports a
completed half-chain segment, verifies it standalone, adopts it into a fresh
chain and closes the whole — the proof-carrying-data property, timed.

## Host

| Host | vCPUs | Memory | Notes |
| --- | ---: | ---: | --- |
| binary-jolt-6vgem | 2 | 4 GiB | resized since the router sheet; `--release`, one thread |

## The deterministic lane

| Steps | push (s) | Steps per push-second | close (s) | verify (s) | Receipts | Artifact bytes |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1,024 | 0.002352 (IQR 0.000025, 25) | 435,330 | 0.0000011 | 0.002300 (IQR 0.000010, 25) | 1,023 | 209,945 |
| 4,096 | 0.009443 (IQR 0.000043, 25) | 433,710 | 0.0000013 | 0.009212 (IQR 0.000017, 25) | 4,095 | 839,705 |
| 16,384 | 0.037242 (IQR 0.000253, 25) | 440,121 | 0.0000021 | 0.037050 (IQR 0.000173, 25) | 16,383 | 3,358,745 |
| 65,536 | 0.147869 (IQR 0.000245, 25) | 443,324 | 0.0000032 | 0.147314 (IQR 0.000220, 25) | 65,535 | 13,434,905 |

The streaming lane mirrors it — push 0.002362 / 0.009489 / 0.037961 /
0.151904 s and verify 0.002164 / 0.008672 / 0.034725 / 0.138655 s across
the same sweep — because the witness bytes are host-only material: they
cost the capture and the release bookkeeping and never an artifact byte.

## The composability row

| Steps | export, standalone verify, adopt, close (s) |
| ---: | ---: |
| 65,536 | 0.182950 (IQR 0.001469, 25) |

## The composition, stated

Push holds at 2.2–2.3 microseconds per increment across four orders of
magnitude — the per-increment work is three transcript absorbs for the leaf
plus the amortized one fold's receipt absorbs, all Blake3 cascades, and the
scheduler's bookkeeping is nanoseconds against the hashing. The O(log n)
frontier never surfaces in the timing: at 2^16 steps the frontier's
absorbs are one more hash per push among ~thousands. The close is the root
flush — `log2 n` skewed folds, microseconds at every width measured.

Verification is the same hash sequence walked again — the verifier replays
the scheduler exactly, recomputes every fold challenge and parent claim,
and on the deterministic lane recomputes every statement from the source
besides: the near-equality of push and verify is the measurement of the
IVC-for-P discipline, the one extra digest per leaf the only difference.
The streaming lane's walk is the same replay without the recompute, and it
verifies faster by exactly that digest — the lane's statements are the
input's own claims, the io relation the caller's per-step proof.

The artifact is the honest number: ~205 bytes per receipt, `n − 1`
receipts, linear proof bytes. The reference algebra's receipts pin every
fold's inputs and outputs; the real compiler's receipts would ride the
caller's folding proofs (the Virtual Spartan lane's), and the artifact's
on-chain publishable claim is not the log — it is the 32-byte frontier
digest the transcript derives, O(1) per increment. The composition's
publishable claim and its verifiable log are separate things, and the
sheet keeps them separate.

The composability row is the PCD property as a cost: exporting a completed
half-chain segment, verifying it standalone — the full sub-walk — then
adopting it into a fresh chain and closing the whole costs 1.24× the
donor's own chain time, the overhead being the standalone verify's second
walk of the exported material plus the adoption's transcript absorb. The
adopted material embeds in the heir's artifact and the heir's verification
re-walks it nested; the nesting's codec bound is sixty-four deep.

## Security profile

The scheduler is exact bookkeeping — the module tests its laws as
identities over sweeps of `n`, no assumption. The fold algebra and the
sequential transcript are Blake3 cascades: receipts and the public digest
bind their inputs collision-resistently in the random-oracle model; no QROM
analysis is claimed. The reference leaf attestation binds the statement's
fields and does not prove the io relation — on the deterministic lane the
verifier recomputes every statement from the source, on the streaming lane
the io relation's soundness is the caller's per-step proof. Host-only
material — pending prover configuration, captured streaming witnesses —
never serializes: the crate carries no serde at all, the artifact types
cannot reach the host types, and every encoding is scanned against the
host canary before it leaves the prover; the streaming budget rejects a
push rather than drop material, and eager merging keeps the retained
witness at the one dangling step between folds — the budget is a backstop
against oversized arrivals, measured in the tests.

## Open items

- The per-step proofs are the caller's: the driver's fold hooks are where
  the Virtual Spartan lane's folding proofs ride, and the reference
  receipts stand in for them until that lane lands on this scheduler.
- The on-chain crossover measurement stays with the aggregation lane's own
  sheet — the IVC lane's on-chain claim is the 32-byte frontier digest;
  its gas sheet is owed separately.
- The admission nesting is depth-capped at sixty-four by the codec; relay
  chains deeper than that need the flattened form.
- Deferred-merge scheduling — the Bentley–Saxe retention-versus-depth
  trade — is unmeasured: the reference algebra's release-on-fold policy
  holds retention at one witness, but real per-step witnesses (R1CS
  instances the prover must hold until the interval's proof) change that
  arithmetic, and the deferred schedule is the open comparison.
