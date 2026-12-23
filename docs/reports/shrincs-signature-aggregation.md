# The SHRINCS/SHA-256 signature aggregation: throughput of the quasi-integration

This report records the throughput of the `binary-jolt-shrincs` crate: the
signature-aggregation lane that resolves the aggregation question for
hash-based signatures — the quasi-integration. Hash-based one-time
signatures have no algebraic aggregation, so what aggregates is the
verification work: one Virtual Spartan proof over the whole batch of chain
links (every link one compression instance of the fixed netlist) plus one
BinaryRouter routing check of the chaining, with the chain heads and ends
the public signature and key chunks' extension constants and the digest
relation public.

## Method

One warmup run, then repetitions sized to a fifteen-second budget per
measurement (at least five, at most twenty-five), single-threaded, on an
otherwise idle host. Medians carry the interquartile range. The harness is
`crates/binary-jolt-shrincs/examples/throughput.rs` (`--json=PATH`, `--quick`
for a smoke run). The signature layer is the classic Winternitz structure
over the one-compression SHA-256: sixty-eight nibble chunks — sixty-four of
the digest plus four of the checksum — chains fifteen deep, so one
signature's verification walks `≈ 510` chain links at an average digest.
The sweep stops at two signatures: the flat table the compression proof
opens is about four times the layered GKR's boundary table, and this host's
memory sets the cap. The authentication column is the caller's
commitment-oracle stand-in: the full flat-table extension at the opening
point, the cost a real commitment would amortize to its query structure.

## Host

| Host | vCPUs | Memory | Notes |
| --- | ---: | ---: | --- |
| binary-jolt-6vgem | 4 | 8 GiB | Intel Xeon, `--release`, one thread |

## The aggregation lane

| Signatures | Chain links | Instances | plain (s) | batch (s) | prove (s) | verify (s) | authenticate (s) | Proof elements |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 435 | 2^9 | 0.000026 | 0.000026 | 2.244 (IQR 0.008, 7) | 0.220 (IQR 0.0026, 25) | 0.480 | 280 |
| 2 | 930 | 2^10 | 0.000055 | 0.000055 | 4.721 (IQR 0.034, 5) | 0.418 (IQR 0.0035, 25) | 0.921 | 293 |

## The trade, stated

The plain baselines are what they are: one signature verifies in
twenty-five microseconds — the host's SHA-256 is fast, and the batch pass
is the same work in one loop. The aggregate lane costs two and a quarter seconds of
proving per signature and a fifth of a second of verification per
signature-batch, plus the authentication. On this host's CPU, plain
verification wins by four orders of magnitude, and the crossover this
sheet can measure is nowhere in sight.

So the honest statement of the quasi-integration is narrower, and the
sheet records it: the aggregate lane is not a faster verifier on the CPU —
it is a proof-carrying verification. The 280–293 proof elements cover every
link of every signature's verification — the verifier checks a fixed-size
proof instead of re-executing `≈ 510·N` compressions — and the setting
where that trade pays is the one where re-execution is expensive: the
on-chain verifier, where each plain compression is a precompile call and
each re-executed link is gas, while the aggregate verification is the two
sum-check walks' field arithmetic. The CPU sheet here measures the
protocol costs and the proof sizes; the on-chain crossover — the gas of
`N` plain verifications against the gas of one aggregate verification — is
the open item the next sheet owes, and the lane's plumbing (the batch, the
chaining routing, the public endpoints) is exactly the piece that sheet
will need.

The proof size is the other honest number: 280 elements at one signature is
about nine kilobytes — four times the signature's own 2,176 bytes. The
aggregate proof is not smaller than what it attests; it is
constant-per-batch, which is the property the aggregation wanted.

## Security profile

The signature layer rides the ROM with the classic W-OTS structure — no
W-OTS+ address-keyed tweaks, the one-time discipline the caller's. The two
reductions carry the family's caveat: no Fiat-Shamir analysis, the
challenger contract the caller's, the openings ordinary multilinear
evaluations the caller authenticates against its commitment — in this
harness the flat boundary table stands in for the oracle. The witness is
host-side material; the proof bytes carry none of it.

## Harness output

`crates/binary-jolt-shrincs/examples/throughput.rs` writes the same numbers
machine-readably (`--json=PATH`).
