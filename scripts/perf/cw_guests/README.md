# Commonware guest fixtures

`generate.rs` writes the commonware guests' measurement fixtures: the public input, the
untrusted advice and the expected digest for the two statements in the pq-sig guest crate:

- `cw-simplex-cert`: a 3-of-4 Simplex finalization certificate — four deterministic Ed25519
  validators (commonware's `PrivateKey::from_seed`), three signing the subject
  `(epoch, view, parent, payload)` under the `cw-guest_FINALIZE` namespace through the
  commonware `Signer`'s `union_unique` framing, plus the roster, its Keccak-256 digest, the
  signer bitmap and the signatures.
- `cw-ed25519`: a batch of four namespaced Ed25519 verifications under `cw-batch`.

The generator signs with the real `commonware-cryptography` implementation and then runs the
guest's own statement on the host, panicking if the guest's verifier disagrees — the fixtures
are only written after the guest's from-scratch Ed25519 (field, points, SHA-512) has verified
commonware's signatures byte for byte.

The committed fixtures live in
`crates/binary-jolt-prover/benches/guests/pq-sig/guest/tests/fixtures/cw-{simplex-cert,ed25519}/`,
so the host-side tests run without the monorepo. Regenerating needs the two path dependencies:

- `research/monorepo` — a clone of https://github.com/commonwarexyz/monorepo next to this
  repository;
- the pq-sig guest crate, at its in-repo path.

Adjust the two `path` entries in `Cargo.toml` if the layout differs, then:

```sh
cargo run --release --manifest-path scripts/perf/cw_guests/Cargo.toml -- OUT_DIR
```

`OUT_DIR` then holds `cw-simplex-cert/` and `cw-ed25519/` with `input.bin`, `advice.bin` and
`expected.bin`, the layout the prover's `pq_sig_measure` example reads next to the guest ELF
the `pq-sig` `build.sh` writes.
