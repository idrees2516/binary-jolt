# Spec: The streaming aggregate lane

| Field       | Value                          |
|-------------|--------------------------------|
| Author(s)   | idrees2516                     |
| Created     | 2026-12-31                     |
| Status | proposed |
| PR          | `proof-aggregation` → `main`   |

## Summary

The fork carries every ingredient of proof aggregation — the flat-lattice
commitment (kestrel), the batched vanishing and evaluation checks (shout,
twist), the Keccak lane transcript, and the interval-merging scheduler
(guan) — but no lane composes them: each reduction lane ends in openings
"the caller authenticates", no lane is attached to a commitment or the real
transcript, and nothing reduces the claims of many statements into one
proof. This lane is that composition: a streaming aggregation service that
takes members — any lane's reduction, as vanishing residuals and evaluation
claims — and produces one aggregate proof per batch, committed under
kestrel, batched through one shout walk and one twist walk over one
transcript, with the Guan scheduler owning the streaming frontier; the
complete mode binds the same witness with the fork's WHIR bits commitment
under the Keccak-256 hash suite and closes every leftover without a walk.
The
service is shaped so statement families the fork already proves for — a
hash permutation, a signature check, a zkVM chunk's final openings — feed it
through one seam.

## Intent

### Goal

Build a streaming proof-aggregation service over the fork's own stack,
with the member model as its architectural boundary: a `Profile` names the
reduction shape, a `Member` carries one unit's residuals and evaluation
claims, and a lane plugs in by implementing `StatementReducer` for its
witness type (`crates/binary-jolt-aggproof/src/profile.rs::StatementReducer`).

### Invariants

- **Both walks balance under one transcript.** The shout and the twist run
  on one challenger whose session id is the stacked commitment's digest and
  whose binding absorbs the statement's public part in a canonical order;
  both sides reconstruct it identically. Enforced by
  `crates/binary-jolt-aggproof/src/aggregate.rs::prove` and
  `crates/binary-jolt-aggproof/src/aggregate.rs::verify` through
  `crates/binary-jolt-aggproof/src/statement.rs::AggregateStatement::bind`;
  pinned by `honest_aggregates_verify_in_both_modes` and
  `proving_is_deterministic`.
- **The commitment binds every table the walks read.** The stacked witness
  is every member's residuals and evaluation tables, member-major, under
  standard unstructured MSIS. Enforced by
  `crates/binary-jolt-aggproof/src/aggregate.rs::stack_and_commit`; the
  revealed mode's digest equality is the check, pinned by
  `revealed_mode_rejects_a_swapped_member`.
- **The prover never proves a false member.** A non-vanishing residual or
  a value that is not its table's evaluation fails the prove with a typed
  error. Enforced by `crates/binary-jolt-aggproof/src/aggregate.rs::prove`
  (`ProveError::Shout`, `ProveError::Twist`); pinned by
  `the_prover_refuses_a_false_claim` and
  `streaming_push_refuses_a_non_vanishing_member`.
- **Every field of the succinct proof is load-bearing.** Flipping any one
  field element is rejected. Pinned by
  `mutation_sweep_rejects_every_field_flip` and the per-field tamper tests.
- **The complete mode's leftover is one linear functional of a committed
  witness.** Two stacked cells share one WHIR row; residual vanishing and
  the evaluation claims batch under the transcript's σ, τ, γ and β into
  one F₂₁₂₈-linear functional, one quadratic-message sum-check reduces it
  to the witness's value at a point, and the bit-column opening, combined
  with the parity challenge, must equal the sum-check's running value. A
  non-vanishing residual or a false claimed value fails the verification.
  Enforced by `crates/binary-jolt-aggproof/src/whir.rs::verify_reduce`,
  `crates/binary-jolt-aggproof/src/whir.rs::verify_binding` and
  `crates/binary-jolt-aggproof/src/aggregate.rs::verify_whir`; pinned by
  `whir_mode_rejects_a_non_vanishing_residual` and the ground-truth test.
- **The streaming frontier is the scheduler's frontier.** After every push
  the lane's standing batch count equals the oracle's frontier length and
  its merges equal the oracle's folds; at a power-of-two count the single
  standing proof is byte-equal to the one-shot aggregate. Enforced by
  `crates/binary-jolt-aggproof/src/incremental.rs::StreamingAggregator::scheduler_agrees`;
  pinned by `streaming_frontier_agrees_with_the_scheduler_and_verifies`
  and `streaming_frontier_at_non_power_of_two_holds_one_batch_per_set_bit`.

### Non-Goals

- Authenticating the deferred succinct mode's leftovers against the kestrel
  commitment. The finding stands: the leftovers are F₂₁₂₈-linear
  functionals of the member tables, and the stacked commitment packs each
  cell as four 32-bit words over `R_q` with odd `q` — binary-field
  multiplication does not linearize through that packing, so no
  ring-linear argument over this commitment can check them. The complete
  mode binds the same witness with the fork's WHIR bits commitment
  (`crates/binary-jolt-aggproof/src/whir.rs`) instead. The deferred
  succinct mode keeps the fork's standard deferral contract for callers
  that want the kestrel binding.
- A real-statement Falcon reducer: a naive one is unsound, because Falcon's
  residuals carry no soundness weight on their own and the GKR lane squares
  raw residues; the sound route is specified separately
  (`specs/aggproof-ethereum-verification.md`).
- A new `ProofKind` in the epoch-1 format: the lane defines its own
  statement and proof types and does not touch the verifier's admission.
- A Fiat–Shamir (QROM) analysis of the composed transcript; the stack's
  lanes defer the same statement.
- Ethereum statement families themselves: the reducer seam is where they
  land; this spec ships the service and the reference reducer only.

## Evaluation

### Acceptance Criteria

- [x] Honest aggregates verify in both modes over members carrying both
      walks (`honest_aggregates_verify_in_both_modes`).
- [x] Profiles of residuals alone or evaluations alone prove with the
      matching walk alone (`single_walk_profiles_verify`).
- [x] A systematic mutation sweep over every succinct field rejects every
      flip (`mutation_sweep_rejects_every_field_flip`).
- [x] The streaming frontier agrees with the scheduler after every push
      and equals the one-shot aggregate at power-of-two counts.
- [x] The benchmark runs the ladder on a four-vCPU host with both walks
      measured (`cargo bench -p binary-jolt-aggproof --bench aggproof_bench`).
- [x] The complete mode verifies an honest aggregate and rejects a
      non-vanishing residual or a false claimed value
      (`whir_mode_rejects_a_non_vanishing_residual`).

### Testing Strategy

No existing test changes: the crate adds a workspace member and two path
entries. The new tests carry their keep classes in
`crates/binary-jolt-aggproof/tests/aggregate.rs`. The change alters no
proof or key bytes — the epoch-1 format is untouched — so no wire fixture
regenerates. CPU coverage only; the lane has no CUDA path.

### Performance

The provers' per-member work splits across the rayon pool behind the lane's
default `parallel` feature (which switches `binary-jolt-twist`'s provers to
the pool too); the proofs are byte-identical to the serial provers', which
the serial verifiers and the twist suite run both ways pin.

The benchmark reports, per `(members, cells_log)` cell of the ladder: the
commit, shout and twist stages, the one-shot succinct prove and verify, the
proofs-per-second rate, the naive direct-verification baseline, the succinct
and revealed proof sizes, and the streaming frontier's amortized cost and
walk ledger against the one-shot batch. Measured on a four-vCPU host: the
commit stage is linear in witness bits and the witness rate holds at
0.15–0.21 GB/s across the ladder, so the proofs-per-second figure is a
function of the member's witness size — 83,604/s for 2 KB members at
`cells_log = 5` (110,974/s on a quiet host), 664/s for 64 KB members at
`cells_log = 12`. The succinct
verifier's advantage over the naive baseline opens with the cube (parity at
`cells_log = 5`, 30× at `cells_log = 12`); the succinct proof is logarithmic
in the cube and linear in the member count until the leftover
authentication lands; the streamed walk work is the binary counter's
`log₂ n` factor over the one-shot batch. The complete mode at
`cells_log = 5`: 0.869 s for 65,536 members (75,415 proofs/s), a 269 KB
proof (4.1 bytes per member) and a 57 ms verification — under the fork's
SIMD Keccak-f and NTT (`arch`); its commit and opening are half the prove,
so the lane's own stages are the remaining hill-climb to 100,000/s.

## Design

### Architecture

```
lane witness ──StatementReducer──▶ Member { residuals, evaluations } (Profile)
                                         │
            push ──▶ StreamingAggregator ─┤  guan DeterministicIvc (structure oracle)
                                         │
              carry = re-prove union ────┤
                                         ▼
        stack all tables ──▶ kestrel flat commit ──▶ digest = session id
                                         │
        LaneKeccak challenger ◀──────────┘
             ├─ shout: m·r residuals vanish      ──▶ one walk, one leftover
             └─ twist: m·e evaluation claims     ──▶ one walk, one leftover
                                         │
              Revealed: + members (complete)  |  Succinct: walks + Leftover

        stack all cells ──▶ paired rows ──▶ WHIR bits commit (Keccak-256 suite)
                                         │
        LaneKeccak challenger ◀───────────┘   σ, τ, γ, β
             └─ one linear functional ──▶ one quadratic-message sum-check
                                         │
                  bit-column opening ────┴──▶ Whir (complete, walk-free)
```

A member is the shape every lane's reduction has: the residuals its
constraints force to zero and the evaluation claims its openings leave
(`crates/binary-jolt-aggproof/src/profile.rs::Member`). The aggregate stacks
every member's tables into one flat-lattice witness and commits
(`crates/binary-jolt-aggproof/src/packing.rs::stacked_witness`), then drives
the shout (`crates/binary-jolt-twist/src/shout.rs::prove_shout`) and the twist
(`crates/binary-jolt-twist/src/twist.rs::prove_twist`) over one challenger
bound to the digest (`crates/binary-jolt-aggproof/src/challenger.rs::LaneChallenger`).
The streaming aggregator mirrors the scheduler's binary-expansion law with
real proofs (`crates/binary-jolt-aggproof/src/incremental.rs::StreamingAggregator::push`).

### Alternatives Considered

- **Aggregating complete epoch-1 proofs by circuitizing the WHIR verifier.**
  Rejected: crosses field worlds and duplicates the recursion tree; the
  research assessment priced it very hard for the value.
- **A SnarkPack/BN254 aggregation layer.** Rejected for the critical path:
  pre-quantum and trusted-setup; the fork's hash-based and lattice bets are
  transparent.
- **Homomorphic combination of per-member commitments.** The flat root's
  digit decomposition is not linear in the witness, so the combination does
  not fold homomorphically; the stacked single commitment is the honest
  shape today.
- **A ring-linear argument for the leftovers over the flat packing.**
  Rejected as impossible as posed: the walks' claims are linear over F₂₁₂₈
  and GHASH multiplication mixes the packed 32-bit words nonlinearly in
  `R_q`; the conductor bridge (`R(3)/2R(3) ≅ F₂^162`) is the paper's answer
  and needs the binary packing — a different commitment lane from the flat
  one the deferred modes commit under.
- **The kestrel commitment as the complete mode's binding.** Rejected for
  the same reason; the WHIR bits commitment takes that role, one row per
  cell, and the kestrel stacked commitment stays the deferred and revealed
  modes' binding.
- **A lane-specific frontier.** Rejected in favour of driving the structure
  from the Guan scheduler and cross-checking agreement, so the lane inherits
  the scheduler's proved laws instead of restating them.

## Documentation

The book's protocol chapter gains a "Reduction and aggregation" section
when this lands: the member model, the two walks over one transcript, the
two modes, and the streaming frontier's law — at the book's design level,
with an "In the code" paragraph naming `binary-jolt-aggproof`. Until then
the crate's README and `docs/reports/aggproof-lane.md` carry the design.

## Execution

The implementation is on branch `proof-aggregation`: the profile and
reducer seam, the challenger over both contracts, the packing, the
statement binding, the aggregate in three modes (the complete mode
walk-free over paired rows), the streaming aggregator, the test battery,
and the no-harness benchmark. Follow-ups: the on-chain verifier
(`specs/aggproof-ethereum-verification.md`); the lane's non-PCS stages to
100,000 complete proofs per second; a
`ProofKind::Aggregate` envelope admitted through a registered descriptor
row once the format spec is written; Lean statements for the frontier
agreement laws beside the Guan scheduler's own in `BinaryJoltQed`.

## References

- *Birds of a Feather Fold Together* (IACR ePrint 2026/3585) — Kestrel,
  KestrelF2, Peregrine; the flat commitment's paper.
- The fork's lane reports: `docs/reports/kestrel-adoptions.md`,
  `docs/reports/guan-ivc-pcd.md`, `docs/reports/virtual-spartan-throughput.md`.
- The FluxePay integration research (the lane's design brief): the
  deferred matrix-fold and the typed-table architecture it priced.
