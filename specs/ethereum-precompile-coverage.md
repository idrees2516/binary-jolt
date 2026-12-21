# Spec: Ethereum precompile coverage — ModExp, KZG, RIPEMD-160

| Field       | Value                          |
|-------------|--------------------------------|
| Author(s)   | Jolt Contributors             |
| Created     | 2026-12-21                    |
| Status | proposed |
| PR          |                                |

## Summary

Binary Jolt already proves Keccak-f, SHA3, secp256k1, P-256 and BN254 natively;
hashing workloads gained SHA-256, BLAKE2s and BLAKE3 this branch, and EIP-152's
BLAKE2F half gained the BLAKE2b u64 netlist (`binary-jolt-blake2s-gkr`'s `wide`
module, `specs/blake2b-port-calls.md`) — the EIP's own test vectors pinned, the
netlist's reduction proved end to end. Full
Ethereum execution proving still lacks three precompiles: ModExp (EIP-198,
variable-length big-int modular exponentiation), KZG point evaluation
(EIP-4844, BLS12-381) and RIPEMD-160 (EIP-152's other half). This spec is the
coverage roadmap: the netlist shapes, how each rides the existing machinery
(BitZ integer checks for ModExp, the BN254 layer's companion for KZG, the
SHA-256 template for RIPEMD), and the order of work. Nothing here beyond the
BLAKE2F netlist is integrated into the prover; each lands as its own spec
when it starts.

## Intent

### Goal

Every Ethereum precompile provable at native speed: the guest calls the
precompile, the verifier checks it through the same port-call ABI and batch
machinery the hash families use.

### Invariants

- One circuit and one batch per family, skipped when a proof has no calls to
  it (the book's shared choices).
- Inputs and outputs through the read and write ports; midstates in RAM.
- Wire compatibility: `FORMAT_EPOCH` increments when each family lands.

### Non-Goals

- Gas accounting (the fee schedule is the guest's business).
- BLS12-381 pairings beyond what the KZG check needs (the full precompile 8
  set is BN254's path, later).
- Frozen-block blob verification (L1 consensus, not execution proving).

## The three families

### ModExp (EIP-198)

Variable-length big-int `B ^ E mod M`, lengths up to 2,048 bits as words on
the port window. The proving path is BitZ's multi-level integer checks —
Binary Jolt's `xbigint`/BitZ machinery for M and Xbigint — with the
square-and-multiply ladder as a fixed sequence of mulmod/mod operations on
the committed limbs, each a BitZ-checked product with its carry hints
(`specs/carry-hint-zerocheck.md` is the carry template). The window (64-KiB
parameters) needs the port-call ABI's largest record; the estimate is a
per-call circuit of roughly the multiplication count of the worst ladder,
each 2,048-bit mulmod a BitZ batch — the design owed before code, on the
BitZ paper's own cost model. EIP-198's zero-exponent and zero-modulus
edge cases are guest-visible and the netlist must mirror them.

### KZG point evaluation (EIP-4844)

The precompile checks a BLS12-381 KZG opening: a G1 point, a commitment, an
input point and a claimed quotient, one Miller-loop-style pairing-free
evaluation. Binary Jolt's BN254 layer already proves the pairing machinery;
BLS12-381 is a second field and curve — 64-byte-per-coordinate limbs, the
same GKR/BitZ approach — with the evaluation being one 2,384-bit field
arithmetic chain over the committed witnesses. The netlist shape is the
BN254 layer's, re-parameterized; the family lands after ModExp (the blob
transaction path needs it before Pectra-era guests verify).

### RIPEMD-160 (EIP-152)

The low-priority row: a 160-bit-state compression over five 32-bit lanes
per round — 64-bit adds, XORs and rotations, the SHA-256 netlist's own
template (checked sums, carry relations, the BLAKE2s record shape). About
18,000 ANDs at depth 5 on the SHA-256 estimate; the book's table carries it
with the other hashes once measured. It serves EIP-152's `ripemd160`
half-address hashing only; nothing else in execution proving needs it.

## Evaluation

### Acceptance Criteria

- [ ] ModExp: guests running EIP-198 vectors (the
      `ethereum/tests` PrecompiledContracts set) verify against the
      `num-bigint` reference.
- [ ] KZG: EIP-4844's `kzg-point-evaluation` vectors verify against the
      `blst`/`c-kzg` reference.
- [ ] RIPEMD-160: EIP-152's vectors verify against the `ripemd160` crate.
- [ ] Each family's counts pinned by its crate's tests before integration.

### Testing Strategy

Per family: a netlist crate on the SHA-256 template (counts `(c)`, honest
acceptance `(c)`, tamper `(e)`, round trips `(a)`), then the prover and
verifier integration suites. All three alter proof and key bytes; fixtures
regenerate per family.

### Performance

Paired runs of `binary-jolt-bench-prod` on an EVM-shaped workload before and
after each family. ModExp's batch floor is the one to measure first: the
2,048-bit worst case is the largest single precompile record.

## Order of work

ModExp (BitZ machinery exists; the biggest win — it is the slowest
precompile in guests), then KZG (blob verification gates real Ethereum
guests), then RIPE-160 last.

## References

- The book's precompile chapter: `docs/book/src/future/precompiles.md`.
- The BitZ integer machinery: `docs/book/src/protocol/bitz.md`,
  `crates/binary-jolt-integer`, `crates/binary-jolt-xbigint`.
- The hash-family template this branch built:
  `crates/binary-jolt-sha256-gkr`, `crates/binary-jolt-blake2s-gkr`.
- EIP-198, EIP-4844, EIP-152.
