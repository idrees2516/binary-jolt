# The Guan IVC compiler: the scheduler's laws, the PCD composition's throughput, and the paper's benchmark replicated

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

## The paper's benchmark, replicated

The Guan paper's own implementation is benchmarked on iterated SHA-256;
this sheet replicates that benchmark shape in this system: the workload
is `Sha256ChainSource` — one SHA-256 iteration per step over a 32-byte
state, the statement of step `i` the state after `i + 1` iterations —
on the deterministic IVC-for-P lane, at the fixed trace lengths, with the
contract metrics. The paper's own numbers are not quoted here: its ePrint
listing was unreachable from this host, so the comparison is the
workload, the lane and the widths, all replicated — and this system's
numbers, measured. The harness is `--paper` (`--json=PATH` writes the
same rows machine-readably after every row).

| Steps | SHA-256 alone (s) | push (s) | steps/s | verify (s) | Receipts | Proof bytes | Peak RSS (MiB) |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1,048,576 | 0.054 | 2.328 (7 reps) | 450,713 | 2.310 (7 reps) | 1,048,575 | 214,958,106 | 418 |
| 4,194,304 | 0.216 | 9.429 (5 reps) | 444,861 | 9.181 (5 reps) | 4,194,303 | 859,832,346 | 1,677 |
| 8,388,608 | 0.432 | 18.784 (5 reps) | 446,576 | 18.484 (5 reps) | 8,388,607 | 1,719,664,666 | 3,337 |
| 16,777,216 | — | — | — | — | — | — | skipped, insufficient memory |

The bare workload runs at 19–20 million SHA-256 iterations per second;
the composition holds 2.2 microseconds per increment across the three
widths — the per-increment work is the workload's own digest plus the
three transcript absorbs and the amortized one fold's receipt absorbs,
all Blake3. Verification is the same sequence walked again with the
statements recomputed from the verifier's own memoized source: the
near-equality of push and verify is the IVC-for-P discipline measured at
the paper's widths. The 2^24 width is skipped and recorded, never
estimated: the artifact-holding shape of the reference algebra — `n − 1`
receipts at ~205 bytes each — needs ~3.4 GiB at 2^23 and would need
~6.9 GiB at 2^24, past the 4 GiB host. The O(1) publishable claim — the
32-byte frontier digest — is width-independent; it is the verifiable log
that is linear in the reference algebra.

## The deferred-merge trade, measured

The Bentley–Saxe retention-versus-depth trade, the open comparison of
the earlier sheet: the deferred policy (cap 8) holds the frontier at
eight segments and folds only at the cap.

| Steps | eager push (s) | deferred push (s) | eager close (s) | deferred close (s) | Peak RSS eager/deferred (MiB) |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1,048,576 | 2.328 | 2.363 | 0.0087 | 0.0096 | 418 / 432 |
| 4,194,304 | 9.429 | 9.440 | 0.0367 | 0.0369 | 1,677 / 1,700 |
| 8,388,608 | 18.784 | 19.197 | 0.0875 | 0.0946 | 3,337 / 3,393 |

The push times are within 2% of eager across all widths: the fold count
during pushes is `n − 8` against eager's `n − popcount n` — barely
fewer — and both are dominated by the same per-step hashing, so the
composition's timing does not see the policy. What the policy changes is
the shape, and the shape's laws are measured in the scheduler tests:
the deferred frontier holds its cap (`min n 8` open segments), the fold
tree skews — the tallest segment's height tracks the merge count, one
growth per fold, against eager's `⌊log2 n⌋` — and a step's witness stays
pending until one of the deferred folds closes it, against eager's
release-with-the-pair-fold. At these widths the retention trade is
neutral in time; it is a real difference for per-step witnesses that are
expensive to hold (the R1CS instances the streaming lane will carry),
which is the lane the aggregation sheet measures when it rides this
scheduler.

## The bounded PCD relay

The codec carries admission nesting at most 64 levels deep. A relay —
a chain of chains — would overflow that bound linearly; the `PcdRelay`
flattens by rolling over: when the current chain's nesting approaches
the bound it closes the chain into a standalone message, records it,
and continues a fresh chain at the closed interval's end. The relay's
artifact is the flat log of closed messages — each an ordinary
artifact that verifies standalone, the intervals contiguous, the
relay's own public digest a Blake3 cascade over the messages' segments
and claims — with nothing nested deeper than the bound: the DAG shape,
not the linear nest.

The relay row of the quick sweep: at 4,096 steps, adopting a half-chain
message, pushing the remaining half and closing flat costs 0.0057 s
(IQR 0.0002) and the relay's end-to-end verification — every message
verified standalone, the continuity checked, the digest recomputed —
costs 0.0055 s (IQR 0.0001). The full-width relay row at 2^23 exceeded
the host: the donor and the relay both hold artifacts in the harness's
rep count, and the cgroup stopped the run — the width row above stands
without it.

## The Lean corpus

`BinaryJoltQed/Guan/` proves the composition's exact-bookkeeping laws
in core Lean, no Mathlib, no axiom beyond the kernel's own:

- the eager frontier is the binary expansion of the push count — the
  strictly ascending set bits whose weights sum to `n` exactly;
- the eager fold tree is balanced — every open segment's height `h`
  satisfies `2^h ≤ n`;
- the coverage law — the frontier tiles the pushed steps, lengths
  summing to `n`;
- the merge-count law — `n = open segments + folds`;
- the fold algebra's binding — leaf, challenge and parent claims
  determine their inputs — carried by the hash's injectivity as a
  hypothesis, the random-oracle statement with the assumption stated
  where it is used.

The deferred policy's laws stay with the Rust tests (the scheduler's
identity sweeps); `lake build` checks the corpus, `gen_index.py --check`
carries it in the module table, and no Guan name sits in
`owed-proofs.txt`.

## Open items

- The per-step proofs are the caller's: the driver's fold hooks
  (`FoldHook`) are where the Virtual Spartan lane's folding proofs ride,
  host-side only and never serialized, and the reference receipts stand
  in for them until that lane lands on this scheduler.
- The on-chain crossover measurement stays with the aggregation lane's own
  sheet — the IVC lane's on-chain claim is the 32-byte frontier digest;
  its gas sheet is owed separately.
- The deferred giant's height law and the deferred cap law are Rust-tested
  identities, not yet Lean theorems; the eager corpus is.
- The paper's own numbers remain unquoted from this host: the ePrint
  listing was unreachable, so the replication above is the workload,
  the lane and the widths — this system's numbers, all measured.

## The paper, cited (2027-01-02)

The lane now carries the citation the report deferred: the construction
follows **Ziyi Guan, *Incrementally Verifiable Computation in the Random
Oracle Model*, IACR ePrint 2026/3552** (ia.cr/2026/3552, listed
2025-12-25). The crate's header states the exact claim: the
scheduler-and-receipts discipline — the interval-merging frontier, the
per-fold receipts, the proof-carrying-data composition — is that paper's
compiler shape; the paper's own theorems are not reproduced here, and no
QROM analysis of this crate is claimed. The comparison against the
paper's own numbers remains open until someone reads it against this
lane on a host that can reach the listing.

## The fold digest chain and the proof-carrying hook (2027-01-02)

Two additions land with the citation:

- **`pcd::fold_digest_chain`** — the Blake3 root over the receipts'
  canonical fields in fold order, domain-labeled
  `binary-jolt-guan/fold-chain/v1`. The chain root pins the whole fold
  log the way each receipt pins its fold's claims, so a verifier that
  holds the root (32 bytes) and the frontier's receipts can check any
  claimed receipt against the root without the artifact carrying all
  `n − 1` of them. This is the logarithmic-artifact primitive: the
  linear `IvcArtifact` format still carries the full receipt log today,
  and the codec's versioned switch to root-plus-frontier is the format
  change this API readies. Three tests pin determinism, order and field
  binding, and the empty/single distinction.
- **`hooks::ProofFoldHook`** — the fold hook that carries the caller's
  real per-fold proofs: an attach closure returns each fold's proof blob
  (a lane's own proof over the folded union — the aggregate walk
  re-proving the members the fold merges), and the hook collects them
  host-side, never serialized. The `FoldHook` trait gains
  `proof_count` for the generic hook's counting view. The test drives
  64 pushes through the driver with a blob-producing attach and checks
  63 collected blobs, one per fold — the seam the aggproof streaming
  aggregator's real proofs ride.
