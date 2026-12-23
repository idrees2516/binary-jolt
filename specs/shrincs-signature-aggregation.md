# Spec: The SHRINCS/SHA-256 signature-aggregation benchmark

| Field       | Value                          |
|-------------|--------------------------------|
| Author(s)   | Jolt Contributors             |
| Created     | 2026-12-23                    |
| Status | proposed |
| PR          |                                |

## Summary

The signature-aggregation lane lands as the new crate
`binary-jolt-shrincs`: the hash-based one-time signature layer — the
classic Winternitz structure over the one-compression SHA-256, every
chain link exactly one instance of the fixed compression netlist — and
the quasi-aggregation that resolves the aggregation question for
hash-based signatures: hash-based signatures have no algebraic
aggregation, so what aggregates is the verification work — one Virtual
Spartan proof over the whole batch of chain links, one BinaryRouter
routing check of the chaining (continuation blocks routed from
predecessor outputs, chain heads and ends the public signature and key
chunks' extension constants), and the digest relation public. The
aggregate verification of `N` signatures costs the two sum-check walks
plus the caller's authentications in place of `≈ 510·N` recomputed
links; the trade is measured, not promised, and the benchmark reports
where the crossover sits.

## Intent

### Goal

Give the post-quantum lane a working, honest answer to "can hash-based
signature verification aggregate": a benchmark whose signature layer,
compression proof and routing check are all pinned to the fixed SHA-256
netlist the repository already proves, with the quasi-integration stated
exactly — the aggregation is of verification work through one proof,
not of signature bytes — and the assumption profile recorded (ROM, the
challenger contract is the caller's, the openings are the caller's to
authenticate).

### Invariants

- Every chain link is one compression instance of the fixed netlist:
  the initial chaining value and the padded block of a thirty-two-byte
  string.
- The chaining routing is public and verifier-constructible from the
  items' digests, signatures and public keys; the zero-value chunks are
  clear checks (the signature chunk already is the public chunk).
- The prover verifies the batch first: a failing item leaves nothing to
  prove.
- The statement the aggregate proof covers is the compressions' honesty
  (the magnetar reduction's own), the block columns' chaining (the
  router's), and the public endpoints; the digest relation stays the
  verifier's own one compression per message.
- The flat boundary table stands in for the commitment oracle in the
  tests and the benchmark, as the magnetar crate's own tests do; the
  witness is host-side material, never part of the proof bytes.

### Non-Goals

- A production signature scheme: no W-OTS+ address-keyed tweaks, no key
  derivation, the one-time discipline is the caller's.
- A polynomial commitment scheme; any change to the existing families'
  proof bytes.
- BLS12-381 bridging: the temporary bridge stays outside this lane; this
  is the hash-based side of the strategy.

## Evaluation

### Acceptance Criteria

- [ ] The signature layer round trips against the sha2 reference, and
      the compression view of the chain function agrees with the
      reference digest.
- [ ] The pinned counts hold: sixty-eight chunks, chains fifteen deep,
      the link batch the chunk values select, the routing's routed and
      constant target counts.
- [ ] The aggregate proof round trips on a two-item batch with authentic
      openings: the flat table's extension equals the claimed value, the
      routing claims match the boundary slices.
- [ ] A bad signature never proves; tampered compression or routing
      messages and claims are rejected.
- [ ] The benchmark runner measures the plain baselines, the aggregate
      prove and verify, the authentication and the proof sizes across
      the signature-count sweep, with the repository's discipline.

### Testing Strategy

Integration tests in `binary-jolt-shrincs` keep the tags of the test
policy: `(a)` the signature layer round trip against the sha2 reference
and the aggregate round trip with authentic openings, `(c)` the pinned
counts, and `(e)` tampered signatures, chunks and proofs rejected. The
crate changes no proof bytes of the existing families, so no wire
fixtures change.

## Design

### Architecture

- **`ots`**: the signature layer — the chain function `H1`, the chunk
  values with the checksum, keygen, sign, verify and the plain batch
  verify.
- **`aggregate`**: the aggregation lane — the link batch, the chaining
  routing table and the boundary slices, the compression proof, the
  routing proof and the claims the caller authenticates.

### Alternatives Considered

- **SLH-DSA guests alone**: the pq-sig guest lane proves whole
  verifications inside the tracer; this lane keeps the fixed-netlist
  model where the links are the compression instances the flat lanes
  already prove, so the aggregation rides the same reduction.
- **True signature aggregation**: hash-based signatures admit none; the
  honest resolution is aggregation of the verification work, which is
  what this lane measures.

## Documentation

The crate's README holds the model and the quasi-integration statement;
the book's `In the code` map gains the crate. The measurements land in
`docs/reports/shrincs-signature-aggregation.md` under the repository's
method.

## References

- The fixed netlist and the RMFE kernel: `crates/binary-jolt-sha256-gkr`.
- The reductions the lane rides: `crates/binary-jolt-magnetar`,
  `crates/binary-jolt-router`.
- The pq-sig guest lane: `crates/binary-jolt-prover/benches/guests/pq-sig`.
