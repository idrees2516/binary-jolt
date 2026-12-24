# Flock queue backend: amortization behind the port-call queues, and the memory-bounded schedule

This report records the throughput of the `binary-jolt-flock` crate's queue
backend — the batch-Boolean proving backend behind the SHA-256,
Keccak-f[1600] and Merkle-step port-call queues — and the memory-bounded
batch schedule's residency, Part 3A and Part 3B of the flock lane. The
backend collects the port calls a workload issues and proves each family's
calls as one flat reduction per family: every call of a family is one
instance of that family's netlist, so repeated compressions, permutations and
updates amortize the protocol's per-run costs — the layer zero-checks'
shared weight tables and the single final sum-check — across the whole
queue. The schedule then splits a queue far larger than one batch under a
byte budget: each batch's witness is generated, proved and dropped before
the next, so the residency is the budget's, not the queue's.

The families: the SHA-256 compression netlist (24,552 ANDs at depth 5, 208
boundary words), the Keccak-f[1600] Boolean netlist (twenty-four rounds of
1,600 χ ANDs over a fifty-word boundary, 38,400 ANDs, no check gates — the
permutation is fully determined), and the Merkle-step netlist (two chained
compressions with the initial chaining value and the padding block folded
into the forms, 384 boundary words, the mid words chaining the two through
the boundary). The Keccak netlist's evaluation matches the
`binary-jolt-keccak-f` reference on random states, and the Merkle netlist's
rows pass every check — the families' own tests hold both.

## Method

One warmup run, then repetitions sized to a fifteen-second budget per
measurement (at least five, at most twenty-five; the streaming section's
long runs at least two), single-threaded, on an otherwise idle host.
Medians carry the interquartile range, minimum and maximum. The residency
readings are `VmHWM` from `/proc/self/status`, reset through
`/proc/self/clear_refs` before each repetition — this kernel allows it, so
each reading is its own run's peak. The harness is
`crates/binary-jolt-flock/examples/queue-throughput.rs` (`--json=PATH`,
`--quick` for a smoke run; the `stream-sumcheck` feature carries the
schedule). The peak model is the prove path's own allocations — the wider of
the zero-check kernel's phase and the final sum-check's phase, over the
instances' bits and boundary rows; the process's own baseline (the binary,
the resident netlists) is beside it, not inside it.

## Host

| Host | vCPUs | Memory | Notes |
| --- | ---: | --- | --- |
| small host (this box) | 2 | 4 GiB | Intel Xeon, `--profile build-fast`, one thread |

## Part 3A — the queue backend's amortization

Each family's queue, swept over the batch dimension; the rate column is the
amortization's own measurement — calls per prove-second rising as the batch
grows, because the protocol's per-run costs spread over more calls.

| Family | Calls | prove (s) | verify (s) | calls per prove-second | proof elements |
| --- | ---: | ---: | ---: | ---: | ---: |
| sha256-compression | 4 | 0.051 | 0.014 | 78.2 | 355 |
| sha256-compression | 8 | 0.095 | 0.022 | 84.2 | 378 |
| sha256-compression | 16 | 0.181 | 0.038 | 88.5 | 401 |
| sha256-compression | 32 | 0.353 | 0.069 | 90.6 | 424 |
| sha256-compression | 64 | 0.716 | 0.135 | 89.4 | 447 |
| sha256-compression | 128 | 1.445 | 0.263 | 88.6 | 470 |
| sha256-compression | 256 | 2.926 | 0.520 | 87.5 | 493 |
| keccak-f1600 | 4 | 0.129 | 0.060 | 31.1 | 1,375 |
| keccak-f1600 | 8 | 0.210 | 0.075 | 38.2 | 1,474 |
| keccak-f1600 | 16 | 0.369 | 0.112 | 43.3 | 1,573 |
| keccak-f1600 | 32 | 0.693 | 0.192 | 46.2 | 1,672 |
| keccak-f1600 | 64 | 1.327 | 0.330 | 48.2 | 1,771 |
| merkle-step | 4 | 0.106 | 0.029 | 37.7 | 378 |
| merkle-step | 8 | 0.195 | 0.045 | 41.0 | 401 |
| merkle-step | 16 | 0.381 | 0.076 | 41.9 | 424 |
| merkle-step | 32 | 0.767 | 0.142 | 41.7 | 447 |
| merkle-step | 64 | 1.506 | 0.268 | 42.5 | 470 |
| merkle-step | 128 | 3.012 | 0.537 | 42.5 | 493 |

The three families' amortization is the flat reduction's own shape: the
proof is per-batch, so its element count grows by twenty-three elements per
doubling of the batch — the zero-check rounds' count — while the prove work
per call falls until the tables dominate. The SHA-256 family's 256-call row
carries 493 elements for what a per-call proving path would cost 256
protocols; the queue's caller holds one opening per family. The Keccak
family's rows are the deepest flat table's own cost — 65,536 flat
coordinates, twenty-four layers — and its rate rises to 48 calls per
prove-second at 64; its sweep caps at 64 calls where this host's memory sets
the cap, as the SHA-256 sweep capped at 256. The Merkle family's step costs
two compressions' worth of gates and proves at 42.5 calls per second — the
chained step rides the same five layers, its second compression's forms
folded constants making its rows cheaper than two compressions would be.

## Part 3B — the memory-bounded schedule

A queue of 2^10 = 1,024 SHA-256 compressions — the signature-aggregation
lane's working size — proved whole and scheduled under two budgets; the
mixed queue holds 256 compressions, 64 Keccak-f[1600] permutations and 128
Merkle steps, 448 calls, under the 192 MiB budget, its batches two SHA-256
batches of 128, one Keccak batch of 64 and two Merkle batches of 64.

| Policy | Batches | prove (s) | verify (s) | peak RSS (KiB) | model per batch (KiB) | proof elements |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| monolithic, one 2^10 batch | 1 | 12.305 | 2.296 | 894,576 | 820,576 | 539 |
| scheduled, 192 MiB budget | 8 × 2^7 | 11.535 | 2.123 | 156,320 | 109,292 | 3,760 |
| scheduled, 64 MiB budget | 16 × 2^6 | 11.332 | 2.161 | 107,100 | 58,486 | 7,152 |
| mixed queue, 192 MiB budget | 2+1+2 | 7.228 | 1.404 | 264,144 | — | 3,651 |

The residency is the schedule's statement: the monolithic queue's 873 MiB
peak — the model's 801 MiB plus the process's own baseline, the model 8.3%
under the measurement — collapses to 153 MiB under the 192 MiB budget and
105 MiB under the 64 MiB one, and the prove time does not pay for it: the
scheduled runs prove faster than the monolithic one (11.5 and 11.3 against
12.3 seconds), the smaller working sets' cache locality paying for the
per-batch protocol heads. The proof grows — 539 elements to 3,760 and
7,152 — the per-batch proof elements' linear count, the schedule's own
price; the bytes are the caller's commitment material, and the publishable
claim per batch is the opening the caller authenticates.

The measured scheduled peaks sit above the per-batch model plus the
baseline: the model covers one batch's prove path, while the reading
carries the process's baseline (17 MiB with the SHA-256 family's netlist
resident), the cross-batch allocator retention and the receipt itself. The
mixed queue's 258 MiB peak is the resident material of all three families —
the Keccak family's netlist and its claims' decompositions, `3 × 24`
vectors of the 65,536-wide flat table, alone about 75 MiB — and that fixed
material is why a budget that admits no batch for a family is an error the
schedule states rather than a mode it degrades into: at 32 MiB the Keccak
family has no admissible batch, and `prove_scheduled` says so.

## Security

The queue backend and the schedule are completeness- and soundness-critical
compositions without a Fiat-Shamir analysis: the `Challenger` contract is
the caller's, as in the family reductions they sequence. Each family's
proof opens its own flat table — the caller authenticates every returned
opening against its commitment before accepting. The schedule is one
sequential transcript — every batch's challenges are conditioned on the
batches before it, so truncated or reordered receipts fail; standalone
batch verification is the IVC lane's localized-challenge discipline, not
this schedule's. The batches' shapes are host-side bookkeeping in the
receipt, never witness material, and the netlists are fixed circuits built
once per process.
