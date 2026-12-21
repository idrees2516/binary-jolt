# SHA-256 compression netlist: kernel and reduction throughput

This report records the throughput of the fixed SHA-256 compression netlist's
RMFE-packed product kernel and its layered GKR reduction, and of the BLAKE2s
family that rides the same generalized reduction (`binary-jolt-blake2s-gkr`), as
the per-host calibration the book's open items ask for
(`docs/book/src/future/open-items.md`, Measurements). It replaces the earlier
single-run sheet for the same hosts: every number below is a median over an
adaptive repetition count with the interquartile range beside it, and every
field-multiplication count is exact, measured through `jolt-field`'s
`binary-mul-count` counters. The RMFE kernel now rides inside the reduction
itself — the round-zero product table of every layer's sumcheck — so the kernel's
measured gain appears in the end-to-end prove numbers, not only in the isolated
kernel.

## Method

One warmup run, then repetitions sized to a fifteen-second budget per measurement
(at least five, at most twenty-five; the kernel's cheap repetitions take the
maximum), single-threaded, on otherwise idle hosts. Medians carry the
interquartile range, minimum and maximum; the multiplication counts are one exact
run each (`F128::take_multiplication_counts`), and they are deterministic across
hosts. Timings come from a build without the `mul-count` feature (its counters
slow the field path); counts from a second build with it. The harness is
`examples/throughput.rs`, which prints the tables below and writes the same
numbers to JSON (`--json=PATH`, `--quick` for a smoke run). The batch sweep is
`2^2 .. 2^10` instances; at `2^3` both `8{,}192`-gate layers are exactly `2^16`
instance-gate cells wide, the layer width the kernel section measures in
isolation, and `2^10` reaches a `2^23`-wide heaviest layer.

## Hosts

| Host | vCPUs | Memory | Notes |
| --- | ---: | ---: | --- |
| small host (this box) | 2 | 4 GiB | Intel Xeon, PCLMULQDQ, `--profile build-fast`, one thread |
| instabox binary-jolt-6vgem | 4 | 8 GiB | InstaBox `agent-browser` template, AMD EPYC |
| instabox binary-jolt-yznfyh | 4 | 8 GiB | InstaBox `agent-browser` template, AMD EPYC |

## The packed RMFE kernel

The workload is the AND of the gate-input form values, the product term of the
heaviest, unpadded round: the scalar reference multiplies one field element per
cell, the packed kernel rides the reverse multiplication-friendly embedding,
sixteen cells per field multiplication, with the projection recovering the
sixteen ANDs.

| Cells | Scalar (ms) | Packed (ms) | Wall ratio | Scalar multiplications | Packed multiplications |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 4,096 | 0.03 – 0.05 | 0.01 – 0.02 | 0.24 – 0.58 | 4,096 | 256 |
| 65,536 | 0.52 – 0.87 | 0.22 – 0.49 | 0.25 – 0.84 | 65,536 | 4,096 |
| 1,048,576 | 8.3 – 13.9 | 5.3 – 8.1 | 0.40 – 0.90 | 1,048,576 | 65,536 |

The ranges collect the three hosts' medians; each host's twenty-five repetitions
give an interquartile range within a few percent of its median. The packing
removes exactly fifteen of sixteen field multiplications at every width —
`0.0625` per cell, `4,096` for a `2^16`-wide layer — and on the EPYC hosts it
also wins the wall clock (2.5 – 4×); on the PCLMULQDQ small host the scalar
multiplication of two bit-valued elements is already cheap, so the packing's gain
appears in the multiplication counts and at the protocol level below, not in the
kernel's own wall ratio.

## The reduction end to end

The batched layered GKR: five cubic layer sumchecks and one boundary sumcheck,
one commitment-shaped opening per proof. Prove medians in seconds, with the
interquartile range and repetition count; verify medians beside them.

| Batch | small host prove | 6vgem prove | yznfyh prove | verify (all hosts) | Proof elements |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 2^2 (4) | 0.084 (±0.001, 25) | 0.064 (±0.003, 25) | 0.089 (±0.001, 25) | 0.028 – 0.043 | 394 |
| 2^3 (8) | 0.129 (±0.002, 25) | 0.097 (±0.002, 25) | 0.142 (±0.001, 25) | 0.029 – 0.043 | 417 |
| 2^4 (16) | 0.217 (±0.003, 25) | 0.164 (±0.004, 25) | 0.249 (±0.004, 25) | 0.026 – 0.043 | 440 |
| 2^6 (64) | 0.762 (±0.028, 20) | 0.573 (±0.003, 25) | 0.880 (±0.007, 18) | 0.026 – 0.041 | 486 |
| 2^8 (256) | 3.003 (±0.068, 5) | 2.224 (±0.010, 7) | 3.402 (±0.029, 5) | 0.026 – 0.041 | 532 |
| 2^10 (1024) | 12.192 (±0.074, 5) | 8.969 (±0.077, 5) | 14.024 (±0.025, 5) | 0.028 – 0.042 | 578 |

Throughput, compressions per prove-second: the small host reaches 48 at `2^2`
and 84 at `2^10`; 6vgem 63 and 114; yznfyh 45 and 73. The verifier is flat across
batches — its work is the netlist's fixed gate structure, one fold per claim
vector per round, independent of the batch dimension — and the proof is 394 – 578
field elements, the opening point `log_instances + 13` coordinates, at the
netlist's fixed size of 24,552 ANDs at depth 5 and 5,632 advice bits per
compression.

## Phase attribution at `2^10` instances (yznfyh)

| Phase | Share of prove |
| --- | ---: |
| netlist evaluation over all instances | 5.7% |
| layer 5: weight / forms / products / rounds / buses | 0.5 / 2.1 / 0.2 / 7.5 / 2.3% |
| layer 4: weight / forms / products / rounds / buses | 0.9 / 1.0 / 0.1 / 7.6 / 2.0% |
| layer 3: weight / forms / products / rounds / buses | 2.4 / 3.6 / 0.3 / 15.3 / 1.6% |
| layer 2: weight / forms / products / rounds / buses | 1.6 / 1.0 / 0.1 / 7.6 / 1.3% |
| layer 1: weight / forms / products / rounds / buses | 4.2 / 2.9 / 0.3 / 15.3 / 0.6% |
| boundary sumcheck | 12.0% |

The sumcheck rounds carry ~53% of the prove, the table builds (weight and forms)
~20%, the boundary sumcheck 12%, the absorbed-claim values ~8%. The packed
product tables (`products`) are 0.1 – 0.3% per layer: the kernel removed the
multiplications they replaced.

## The packing inside the reduction, and the measured optimization

Three changes to the prover, all value-exact, none touching the protocol or the
verifier:

1. **The round-zero product table rides the kernel.** The zeroth round of each
   layer's sumcheck runs over the full `(instance, gate)` cube, where the form
   tables are bits; its even-cell products `a_0 · b_0` now arrive precomputed
   through the packed kernel — one field multiplication per sixteen cells. At the
   `2^16`-wide layer (`2^3` instances, both `8{,}192`-gate layers) that is
   65,536 scalar products become 4,096 field multiplications, the kernel
   section's own numbers, now measured inside the real prover.
2. **Bits multiplied by weights become conditional adds.** The absorbed claims'
   inner sums (wire-bus and boundary dots) and the zeroth round's product and
   carry terms multiply bits by general weights: in characteristic two the term
   is the weight itself or zero, so the code adds it exactly when the bit is set.
   The buses phase drops from one multiplication per gate per instance to one
   per instance.
3. **In-place folds and zero-weight skips.** The round tables fold into their
   front halves instead of reallocated copies, and the weight build skips the
   zero gate weights (the residual claim's vector is sparse).

The exact multiplication counts, before and after (single runs, deterministic
across hosts):

| Batch | prove multiplications, before | after | verify |
| ---: | ---: | ---: | ---: |
| 2^2 | 5,337,624 | 3,355,644 | 724,073 |
| 2^3 | 10,296,064 | 6,332,104 | 724,345 |
| 2^4 | 20,212,944 | 12,285,024 | 724,861 |
| 2^6 | 79,714,224 | 48,002,544 | 727,845 |
| 2^8 | 317,719,344 | 190,872,624 | 739,613 |
| 2^10 | 1,269,739,824 | 762,352,944 | 786,517 |

Thirty-seven to forty percent fewer prove multiplications, and the wall clock
follows: on yznfyh the medians moved from 0.108, 0.181, 0.327, 1.200, 4.729,
19.935 s across the sweep to the 0.089, 0.142, 0.249, 0.880, 3.402, 14.024 s of
the table above (−18 to −30%); the small host and 6vgem moved likewise. The
verifier is untouched and its timings show it.

The earlier sheet's single-run numbers do not survive repetition: the same
machine, the earlier commit, thirty runs gives a median 0.111 s at `2^2` where
the sheet recorded 0.070 s once — a cold-run artifact the repetitions here
remove. What the protocol still owes is the packing of the deeper rounds: the
instance dimension riding packed elements through the normalized-equality
rounds, the Keccak GKR's own machinery (`crates/binary-jolt-keccak-gkr`), which
would carry the packing past round zero into every round; that is the next step
the README records.

## The BLAKE2s family through the generalized reduction

The BLAKE2s crate is the second consumer of the shared reduction: the same
family-generic sumcheck, the same RMFE-packed round zero, its own netlist of depth
2 with 14,880 ANDs (186 per G call), and the boundary table that prompted the
generalization — 355 words zero-padding to the 512-word table, fourteen word
coordinates against SHA-256's thirteen. The harness is
`binary-jolt-blake2s-gkr`'s `examples/throughput.rs`, the same adaptive method
(fifteen-second budget, at least five repetitions, medians with interquartile
ranges). These rows are the small host; the batch is `2^n` BLAKE2s compressions,
`--profile build-fast`, one thread.

| Batch | prove (s) | verify (s) | Compressions per prove-second | Proof elements | Opening coordinates |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 2^2 (4) | 0.097 (±0.001, 25) | 0.054 | 41 | 188 | 16 |
| 2^3 (8) | 0.146 (±0.001, 25) | 0.053 | 55 | 199 | 17 |
| 2^4 (16) | 0.230 (±0.002, 25) | 0.051 | 69 | 210 | 18 |
| 2^6 (64) | 0.775 (±0.007, 20) | 0.051 | 83 | 232 | 20 |
| 2^8 (256) | 3.055 (±0.046, 5) | 0.052 | 84 | 254 | 22 |
| 2^10 (1024) | 12.275 (±0.039, 5) | 0.051 | 83 | 276 | 24 |

The rate plateaus at 83 – 84 compressions per prove-second from `2^6` on, the
small host's own SHA-256 plateau (84 at `2^10`), though the circuits differ in
opposite directions: BLAKE2s has forty percent fewer ANDs (14,880 against
24,552) but the wider boundary table (16,384 bit coordinates against 8,192) and
a heaviest layer twice SHA-256's at the same batch (16,384 padded gates against
8,192 at `2^3`), so the sumcheck rounds and the boundary phase grow what the
AND count saves. The verifier is flat at 0.051 – 0.054 s across the sweep, its
work the netlist's fixed structure — and slightly above SHA-256's 0.028 – 0.043 s
because the boundary sumcheck folds 14 word coordinates of twice-wider claim
vectors; the proofs are 188 – 276 field elements with the opening point
`log_instances + 14` coordinates.

Phase attribution of the `2^10` prove: netlist evaluation 19.9%, boundary
sumcheck 12.7%, and the two layers — layer 2 (the boundary-linear checks):
weight / forms / packed products / rounds / buses = 0.5 / 9.4 / 0.4 / 12.2 /
2.1%; layer 1 (the carry-save wires and the `s2`, `s4` checks): 1.8 / 14.5 /
0.9 / 24.1 / 1.4%. The two layers' sumcheck rounds carry ~36% of the prove
against SHA-256's ~53% over five layers — the depth-2 shape concentrates the
rounds where the packing cannot help — and the packed product tables stay under
one percent per layer, the kernel's own signature: the multiplications they
replaced are gone.

## Reproduce

```sh
cargo nextest run --locked -p binary-jolt-sha256-gkr
cargo run --profile build-fast -p binary-jolt-sha256-gkr --features test-utils \
  --example throughput -- --json=throughput.json          # timings
cargo run --profile build-fast -p binary-jolt-sha256-gkr --features test-utils,mul-count \
  --example throughput -- --json=throughput-counts.json    # exact counts
cargo nextest run --locked -p binary-jolt-blake2s-gkr
cargo run --profile build-fast -p binary-jolt-blake2s-gkr \
  --example throughput -- --json=blake2s-throughput.json   # timings
```
