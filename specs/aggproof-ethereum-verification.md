# Spec: Verifying aggregate proofs on Ethereum

| Field       | Value                          |
|-------------|--------------------------------|
| Author(s)   | idrees2516                     |
| Created     | 2027-01-01                     |
| Status | proposed |
| PR          | `proof-aggregation` → `main`   |

## Summary

The streaming aggregate lane produces one proof for a batch of members
(`specs/aggproof-streaming-aggregation.md`), and its complete mode binds the
witness with the fork's own WHIR bits commitment under the Keccak-256 hash
suite. This spec is the plan for checking that proof on Ethereum with the
fork's own post-quantum parts — no BN254 or BLS12-381 — and for the parts of
the plan the measurements already settle: the transcript and the field
arithmetic are on-chain and tested against the fork's fixtures, the WHIR
query phase is measured out of a block, and the on-chain binding is the
settlement commitment of the fork's `ars-pcs` line behind the lane's binding
seam.

## Intent

### Goal

An EVM verifier for an aggregate proof whose cost is a few million gas and
independent of the member count's public statement, built from the fork's
GF(2^128), its Keccak-f, its lane transcript and its own polynomial
commitment schemes.

### Invariants

- **The on-chain transcript is a transcript the prover ran.** The lane's
  challenger is the Keccak-f duplex (`crates/binary-jolt-aggproof/src/challenger.rs::LaneChallenger`),
  and its section is statement-linear in permutations, so the on-chain path
  is a challenger with a `keccak256` sponge in the same file that the
  prover selects for on-chain verification; the contract derives every
  challenge with the `keccak256` precompile from the same byte stream. The
  duplex stays the default and the off-chain reference, and its Solidity
  port is what the precompile form is checked against. Enforced by
  `evm/src/LaneKeccak.sol` against the fork's fixtures; pinned by
  `evm/test/LaneKeccak.t.sol::test_Scripts`, `test_Draws` and `test_Powers`.
- **The field is the fork's field.** Addition, multiplication, squaring and
  inversion on-chain agree with `F128` bit for bit. Enforced by
  `evm/src/F128.sol`; pinned by `evm/test/F128.t.sol::test_Products`,
  `test_Inverses` and `test_SquaresAreProducts` over the products generated
  from the Lean development.
- **The permutation is the fork's permutation.** The on-chain Keccak-f agrees
  with `crates/binary-jolt-keccak-f`. Enforced by `evm/src/KeccakF.sol`;
  pinned by `evm/test/KeccakF.t.sol::test_IntermediateValues` over the Keccak
  team's intermediate values.
- **The leftover closing does not name its binding.** Residual vanishing and
  the evaluation claims are F₂₁₂₈-linear functionals of the committed
  tables; the lane batches them under the transcript's challenges into one
  functional and one quadratic-message sum-check, and the binding only has to
  authenticate one evaluation of the committed witness
  (`crates/binary-jolt-aggproof/src/whir.rs::verify_binding`). Enforced by
  `crates/binary-jolt-aggproof/src/whir.rs::verify_reduce` and the closing
  product `crates/binary-jolt-aggproof/src/whir.rs::column_claim`; pinned by
  `whir_mode_rejects_a_non_vanishing_residual` and the ground-truth test in
  `crates/binary-jolt-aggproof/tests/aggregate.rs`.
- **Nothing is trusted from the prover's statement that the chain can
  recompute.** The contract checks the aggregate against a digest of the
  members' public parts; the per-member data that today makes the verifier's
  cost linear in the statement lives behind that digest. Enforced by the
  settlement statement (Design); not yet built.

### Non-Goals

- A pairing-based aggregation layer (SnarkPack and its relatives): pre-quantum
  and trust-setting; the fork's bets are hash-based and lattice-based.
- Porting the WHIR query phase to the EVM: measured out of reach (Performance).
- A Falcon reducer for real Falcon statements in this spec: the sound route is
  known and is a separate spec (Alternatives Considered lists why the naive
  one fails).
- The epoch-1 `ProofKind` for an aggregate: the lane keeps its own statement
  and proof types until the format spec admits them.

## Evaluation

### Acceptance Criteria

- [x] The on-chain field, permutation, duplex and Keccak-256 transcript
  match the fork's fixtures (`cd evm && forge test`: 14 tests over the
  Lean, Rust and independent Keccak-256 vectors).
- [x] The gas of every primitive is measured on the Cancun EVM and recorded
  (`evm/README.md`).
- [ ] The settlement commitment's verifier on the EVM: the Merkle paths, the
  Reed–Solomon checks and the sum-check of one aggregate, against fixtures a
  Rust prover generates.
- [x] The lane's `keccak256`-sponge challenger on the prover's side
  (`crates/binary-jolt-aggproof/src/challenger.rs::KeccakSponge`, selected
  by `crates/binary-jolt-aggproof/src/aggregate.rs::prove_with` and
  recorded in the proof), and the contract's precompile transcript
  agreeing with it on the fixtures an independent Keccak-256 generates
  (`evm/test/KeccakTranscript.t.sol`).
- [ ] An end-to-end fixture: one aggregate's proof and statement verified by
  the contract for the cost recorded in Performance.
- [ ] The statement digest, so the contract's gas does not grow with the
  member count's public statement.

### Testing Strategy

The EVM tests are Solidity tests over generated JSON fixtures
(`scripts/evm/make_fixtures.py`); they change no Rust test, proof byte or key
byte. The settlement verifier's fixtures come from a Rust prover run and are
regenerated by the same script. No CUDA coverage: nothing here runs on the
prover's device path.

### Performance

Measured on the Cancun EVM (`evm/README.md`): a field multiplication 5,620
gas, an inversion 143,110, a Keccak-f permutation 119,390, one transcript
challenge 128,805.

| route | what the contract does | cost | verdict |
|---|---|---|---|
| the WHIR binding as it stands | about 50,000 field multiplications to fold the queries, about 3,700 node hashes | about 280M gas in multiplications alone | out of reach: over the block gas limit |
| the Keccak-f duplex as the on-chain transcript | about 141 permutations for the WHIR section of a 65,536-member aggregate, about 60 for the walks, about 3 per member | about 17M gas before any field work, and 26 billion with the members' binding | replaced by a `keccak256`-sponge challenger on the prover's side |
| the Keccak-256 sponge as the on-chain transcript | one precompile call a transcript event | 510 gas an absorb, about 2,000 a challenge, against 128,805 | the on-chain transcript; the lane's statement digest is still needed for the members' binding |
| a settlement commitment (the fork's `ars-pcs`/`gust-pcs` line) | about 150–330 Merkle paths and a few hundred field operations | estimated at a few million gas: 7,000 precompile hashes near 150 gas each and 500 multiplications; not yet measured | the on-chain route |

The statement is the second cost: the lane's verifier derives per-member
weights, and the public statement of 65,536 members is about 12.6 MB. The
chain verifies against a digest of that statement, and the members' data is
supplied off-chain to whoever checks the digest.

## Design

### Architecture

```
prover (off-chain)                                     Ethereum
──────────────────────                                 ──────────────────────────────
members ──▶ stacked cells ──▶ WHIR bits commit         statement digest (calldata)
                 │              (Keccak-256 suite)          │
                 │                                            ▼
                 ├─ reduce: σ, τ, γ, β ──▶ sum-check    keccak256 transcript
                 │        (LaneKeccak)                   = the prover's challenges
                 │                                            │
                 └─ leftover = linear functional ◀────────────┤
                              │                              ▼
                   settlement binding                 F128 arithmetic (evm/src)
                   (ars-pcs / gust-pcs behind          Merkle paths through keccak256
                    whir.rs::verify_binding)
```

1. **Field, permutation and duplex** (`evm/src`): done, tested against the
   fork's fixtures.
2. **Transcript** (done): the lane's challenger has a `keccak256`-sponge
   form — absorb hashes the state with the message's length and the
   message, squeeze takes challenges from the state's hash — that the
   prover selects for on-chain verification, so
   the contract's cost per transcript event is one precompile call instead
   of a 119k-gas permutation. The binding already hashes with Keccak-256
   (`crates/binary-jolt-aggproof/src/whir.rs::HASH_SUITE`), so the same
   precompile checks the Merkle paths. The duplex form stays the default;
   both forms are pinned against each other's fixtures.
3. **Binding**: the lane's complete mode needs a commitment to the stacked
   cells with an opening the contract can check. The fork's `ars-pcs`
   (Guruswami–Zheng projected Reed–Solomon over GF(2^128)) and `gust-pcs`
   (SHA-256-derived weights, no public weights) are the settlement-tier
   candidates; `gust-pcs` is preferred on-chain because it ships no public
   weights. Both verifiers are hash-dominated, which the precompile makes
   cheap. The lane's `whir.rs` binding is the shape to implement.
4. **Statement**: the contract takes a digest; the per-member weights are
   recomputed off-chain and the contract checks the aggregate against the
   digest's claims.

### Alternatives Considered

- **The WHIR verifier on-chain.** Measured: the query folding alone is about
  280M gas. Rejected.
- **Keccak-f in Solidity for the transcript.** 17M gas for one aggregate's
  WHIR section before the members' binding, which is 3.3 permutations a
  member. Rejected in favour of a `keccak256`-sponge challenger on the
  prover's side; it changes the lane's proof bytes, once and deliberately.
- **A naive Falcon reducer.** The Falcon residuals carry no soundness weight
  on their own, and `binary-jolt-falcon-gkr` squares raw residues, so
  negative coefficients fail the norm bound. The sound route needs a
  post-commit GKR hook, bit-level authentication of the Falcon rows (a bit
  walk), shared-table claims and public-input binding; it is a spec of its
  own.
- **Verifying inside the zkVM and posting the recursion proof.** The fork's
  recursion is hash-based too, so the chain still verifies a hash-based
  proof; it moves work off-chain but not the on-chain verifier question.

## Documentation

The book's protocol chapter's "Reduction and aggregation" section gains an
"On-chain verification" subsection when the settlement verifier lands: the
digest-first statement, the precompile transcript and the settlement
binding, at the book's level. Until then `evm/README.md` carries the
measurements.

## Execution

Done on `proof-aggregation`: the complete mode's walk-free leftover closing
under the Keccak-256 suite, the lane's `keccak256`-sponge challenger,
`evm/` (field, permutation, duplex, transcript, fixtures, measured gas).
Next, in order: the settlement verifier
on the EVM against Rust-generated fixtures; the statement digest; then the
Falcon reducer spec.

## References

- The lane spec: `specs/aggproof-streaming-aggregation.md`; its report:
  `docs/reports/aggproof-lane.md`.
- The fork's PQ commitment line: `idrees2516/ars-pcs` (`docs/integration.md`
  for the Binary Jolt adapter it describes, `docs/GUST.md` for the
  weights-free variant).
- *Fast Proofs for General Boolean Circuits* (Bootle, Bünz, Chen, Rothblum;
  IACR 2026/3707): the linear-time Boolean-circuit prover the lane's
  sum-check shape follows.
