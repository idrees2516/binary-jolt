# Spec: Commonware signature and consensus guests

| Field       | Value                          |
|-------------|--------------------------------|
| Author(s)   | Jolt Contributors             |
| Created     | 2026-12-22                    |
| Status | proposed |
| PR          |                                |

## Summary

Commonware's signatures and consensus artifacts as pq-sig guest statements: an
Ed25519 verifier with the ZIP-215/216 semantics commonware pins to, written
from scratch for the guest (GF(2^255-19) on five 51-bit limbs, twisted
Edwards points in extended coordinates, SHA-512, scalars mod the group
order), the `union_unique` namespace framing of the commonware codec, and a
Simplex finalization certificate over an Ed25519 roster under the `N3f1`
fault model. Two guests land with it: `cw-ed25519` (a batch of namespaced
verifications) and `cw-simplex-cert` (the 2f+1 quorum certificate), both
algebra-free, no_std and allocation-free, both fixed-shape over public claims
and untrusted advice. The fixtures are generated with the real
`commonware-cryptography` implementation and the guest's own verifier agrees
byte for byte before they are written.

## Intent

### Goal

Prove commonware's signature and consensus artifacts inside Binary Jolt: the
same byte sequences a commonware light client or bridge would check —
`union_unique(namespace, varint(epoch) || varint(view) || varint(parent) ||
payload)` under a `2f+1` quorum of an Ed25519 roster — as guest statements
with the pq-sig guests' claims/advice discipline and the four-metric
measurement the other guests get.

### Non-Goals

- No BLS12-381 threshold certificates (the `bridge` example's scheme): a
  second curve and a pairing, postponed until the KZG/EIP-4844 lane of the
  Ethereum precompile coverage lands.
- No ML-DSA, SLH-DSA-BLAKE3, FN-DSA or FAEST guests here: the SHA-2/SHAKE
  families already have netlists or ports, and the BLAKE3 family is `current`
  — each is a follow-up guest on this template, not part of this spec.
- No SHA-512 netlist or Ed25519 port-call precompile: the guests run
  plain RV64IM+Zicclsm+Xkeccak and measure what that costs first, per the
  paper's port-call discipline (a precompile lands only with its measured
  trade).

## Design

### The verifier

`cw/field.rs` holds GF(2^255-19) on five 51-bit limbs (the portable
backend's radix), `cw/point.rs` twisted Edwards points in extended
coordinates with the unified RFC 8032 addition, `cw/scalar.rs` the group
order and the 512-bit SHA-512 output's reduction mod L, `cw/sha512.rs` the
80-round hash over 128-byte blocks with a multi-part challenge (nothing is
joined), and `cw/ed25519.rs` the check: canonical `s`, decompressed `R` and
`A`, `k = SHA-512(R || A || parts) mod L`, and the cofactored equation
`[8](sB - R - kA) = 0` — the only equation commonware's verifier accepts
(the RFC's alternate form is rejected with it).

Decompression follows ZIP-215: non-canonical `y` encodings are accepted as
their residue, the `x` sign bit selects the parity of the recovered root
with the root's own parity re-normalized, `x = 0` with the sign bit set is
accepted (ZIP-216), and a non-square `u/v` ratio fails. The low-order point
set and its non-canonical aliases all verify with `s = 0`, the 196 pairs of
the commonware test.

### The framing

The commonware codec's varint (seven bits per byte, continuation bit
`0x80`), `union_unique(namespace, msg) = varint(len(ns)) || ns || msg`, and
the simplex namespaces: `union(base, "_FINALIZE")` over
`Proposal::encode() = varint(epoch) || varint(view) || varint(parent) ||
payload`. The N3f1 quorum is `n - (n-1)/3`.

### The statements

`finalization_certificate` (claims: `varint(n)`, the roster's Keccak-256
digest, the subject, the base namespace; advice: the roster's keys, the
signer bitmap, `varint(q)` and the signatures) parses with a byte cursor,
hashes the roster streaming, rejects any bitmap bit set beyond the roster —
the participant lookup commonware's own certificate would fail on — checks
`popcount == q >= quorum(n)`, and verifies each signer's signature over the
framed subject. `ed25519_batch` (claims: a count, the namespace, then each
key and message; advice: the signatures) verifies each under the framing.
Both return Keccak-256 of the claims. Neither allocates: fixed buffers, two
passes over the advice's known offsets.

## Trade-offs

- From-scratch verifier instead of vendoring the commonware crate: the guest
  stays no_std without `alloc`, and the byte-exact semantics (the 196
  ZIP-215 pairs, the non-canonical acceptance) are pinned by tests against
  the commonware implementation itself — the fixtures are only written after
  the guest's verifier agrees with commonware's signatures.
- Plain-instruction SHA-512 and curve arithmetic first: the cycle count is
  the measurement that justifies the SHA-512 family spec and an Ed25519
  precompile later; the port-call ABI takes them with the same discipline
  SHA-256 and the BLAKE family landed with.
- The roster digest binds the advice's roster to the claims: the bridge
  statement stays honest about what is public (the validator set's
  commitment) and what is untrusted (the keys and signatures).

## Alternatives considered

- Vendoring `commonware-cryptography-curve25519` into the guest: pure Rust
  and no_std, but it pulls `commonware-codec`, `commonware-math`,
  `commonware-simd` and `sha2` through, and the allocation-free lane form
  the other pq-sig verifiers use would be lost.
- A BLS12-381 threshold certificate guest first (the `bridge` example's
  actual scheme, one 96-byte signature): the smallest certificate by bytes,
  but it needs the pairing stack the Ethereum precompile coverage spec
  already sequences behind KZG.

## Status

- `cw/field.rs`, `cw/point.rs`, `cw/scalar.rs`, `cw/sha512.rs`,
  `cw/ed25519.rs`, `cw/simplex.rs`: landed with this spec, host-tested
  (RFC 8032 vectors 1-3, the 196 ZIP-215 pairs, boundary digests) and
  integration-tested against the committed fixtures with exhaustive
  one-bit mutation rejection.
- Guests `cw-ed25519` and `cw-simplex-cert` build through the pq-sig
  `build.sh`; fixtures generate through `scripts/perf/cw_guests` with the
  real commonware implementation.
- Measured through `pq_sig_measure` on the committed fixtures (2 threads, 4 GiB
  sandbox): `cw-simplex-cert` — 9,932,706 cycles (padded to 2^24), 0.87 s trace,
  36.5 s prove, 3.73 GiB peak RAM, 493,408 proof bytes, 7.4 ms verification; and
  `cw-ed25519` — 13,260,417 cycles, 1.10 s trace, 45.0 s prove, 3.75 GiB peak RAM,
  500,496 proof bytes, 8.1 ms verification. About 3.3 million cycles per Ed25519
  verification on plain RV64IM+Zicclsm+Xkeccak: the number the SHA-512 family and an
  Ed25519 precompile are measured against.
