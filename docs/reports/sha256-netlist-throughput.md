# SHA-256 compression netlist: kernel and reduction throughput

This report records the throughput of the fixed SHA-256 compression netlist's
RMFE-packed product kernel and its layered GKR reduction, as one small-host column
for the per-host calibration the book's open items ask for
(`docs/book/src/future/open-items.md`, Measurements). The book's cost models rest
on estimates; the numbers below are measured on this repository's
`examples/throughput.rs`, with the field-multiplication counts that
`jolt-field`'s `binary-mul-count` feature reports.

## Hosts

| Host | vCPUs | Memory | Notes |
| --- | ---: | ---: | --- |
| small host (this box) | 2 | 4 GiB | Intel Xeon, PCLMULQDQ, `--profile build-fast`, one thread |
| instabox binary-jolt-6vgem | 4 | 8 GiB | InstaBox `agent-browser` template, Rust 1.99.1 in `/opt/rust` |
| instabox binary-jolt-yznfyh | 4 | 8 GiB | InstaBox `agent-browser` template, Rust 1.99.1 in `/opt/rust` |

## The packed RMFE kernel at a 2^16-wide layer

The workload is the AND of the gate-input form values of 65,536 instance-gate
cells, the product term of the heaviest, unpadded round. The scalar reference
multiplies one field element per cell; the packed kernel rides the Keccak GKR's
reverse multiplication-friendly embedding, sixteen cells per field multiplication,
with the projection recovering the sixteen ANDs.

| Host | Scalar (s) | Packed (s) | Scalar multiplications | Packed multiplications | Multiplications per cell |
| --- | ---: | ---: | ---: | ---: | ---: |
| small host | 0.001 | <0.001 | 65,536 | 4,096 | 1.000 / 0.0625 |
| instabox 6vgem | <0.001 | <0.001 | 65,536 | 4,096 | 1.000 / 0.0625 |
| instabox yznfyh | <0.001 | <0.001 | 65,536 | 4,096 | 1.000 / 0.0625 |

The packed kernel removes exactly fifteen of sixteen field multiplications. The
wall-clock ratio depends on the host: on a PCLMULQDQ host the scalar multiplication
of two bit-valued elements is already cheap, so the packing's gain appears at the
protocol level, where the instance dimension rides packed elements through the
normalized-equality rounds, and in the kernels the Keccak GKR runs. The
multiplication counts are the invariant the packing keeps.

## The reduction end to end

The batched layered GKR: five cubic layer sumchecks and one boundary sumcheck,
with the round computation the straightforward table-folding version, one
commitment-shaped opening per proof.

| Host | 2^2 instances: prove (s) | verify (s) | 2^3 instances: prove (s) | verify (s) | Proof elements |
| --- | ---: | ---: | ---: | ---: | ---: |
| small host | 0.106 | 0.046 | 0.170 | 0.043 | 394 / 417 |
| instabox 6vgem | 0.087 | 0.031 | 0.142 | 0.030 | 394 / 417 |
| instabox yznfyh | 0.070 | 0.035 | 0.101 | 0.032 | 394 / 417 |

The proof is about 400 field elements and the opening point carries
`log_instances + 13` coordinates, at the netlist's fixed size of 24,552 ANDs at
depth 5 and 5,632 advice bits per compression.

## Method

Each row is `cargo run --profile build-fast -p binary-jolt-sha256-gkr --features
test-utils,mul-count --example throughput` on an otherwise idle host, one warm
compilation, single run; the hosts with more cores ran with the same single thread.
The instabox hosts also ran the crate's full test suite, nine tests each, passing.
Reproduce with the command above; the counts are exact, the timings indicative.
