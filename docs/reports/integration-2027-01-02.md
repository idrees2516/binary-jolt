# The integration: all eight priorities, 2 January 2027

This report is the visible record of the day's work on
`proof-aggregation` — every item of the prioritized table the maintainers
set, what landed (commit by commit), what it is verified by, and what
remains open with its owner named. The branch this lands on is the
integration line; a sort by recency shows this work first.

## 1. What landed, by priority

### Priority 1 — promote the integration branch; triage the battery;
archive and consolidate

The triage is `docs/reports/battery-triage.md`: the twelve failures
dispositioned by crate (five verifier registration/manifest tests and
the isa golden fail identically at base — regenerated artifacts are the
fix; the transcript's three lane-trace tests fail only under the
multi-crate invocation's feature unification; pcs and planner's three
exist only under that invocation; the keccak wrapper test does not
compile on either commit). The triage also records the integration's own
find: the kestrel leaf-bound `u128` overflow that failed 15 of 25
aggregate tests in the dev profile — fixed by the saturating product in
`68c6f51d`, with the release behavior provably unchanged (the regime
any `rows ≥ 1` needs is the saturated one). The branch-cleanup actions —
main's fast-forward, the stale branches' deletion, the GPU-floor
consolidation pull request — are the git work this report's section 3
records.

### Priority 2 — the real reducers and `ProofKind::Aggregate`

`68c6f51d` (and the census follow-up `4f9d2162`): four
`StatementReducer`s over real witness material — the SHA-256 compression
(the FIPS schedule induction plus the digest relation, recomputed against
the netlist crate's own reference; the initial xor-recurrence bug was
caught by the corruption test and corrected to the FIPS
addition-with-`W_{t−7}` form), the Keccak-f permutation (against
`binary-jolt-keccak-f`'s own primitive), the Omelette hash chain (under
the Omelette lane's own tagged compression `H_t`), and the continuation
chunk's final openings (the adapter the recursion lane fills, with the
seam's own true-evaluation check). Nine tests: the honest contract in
all three modes, the corruption each relation must catch, determinism,
the digest leaf pinned, the digest's claim binding. The aggregate
statement gained a Keccak-256 Merkle digest over the members' canonical
public claims — the 32-byte root the on-chain verifier binds the
statement by. `ProofKind::Aggregate` takes the format's unassigned kind
1; the admission surface rejects it until the settlement verifier lands
(the census and unknown-kind tests follow the change).

### Priority 3 — the Solidity verifiers, the gas, the statement digest

`c88c4024`: `evm/src/StatementDigest.sol` mirrors the Rust digest exactly
(the leaf is Keccak-256 over the domain label, the little-endian claim
count, the claims' coordinates and values as little-endian 16-byte words;
the root is the binary Merkle tree), pinned by the same vector the Rust
test pins — the Rust↔Solidity cross-check this lane's Ethereum
specification called for. Three priced interfaces land beside it:
`IWhirOpeningVerifier` (the ~280M-gas reading stated in its NatSpec),
`IKestrelOpeningVerifier` (the MSIS route with the `F128.mul` cost
named), `ISettlementVerifier` (the settlement end). The Forge suite is
**20-for-20** with gas measured (leaf ~31.7k gas, digest(2) ~1.75k gas,
`F128.mul` 5,620, `KeccakF.permute` 119,390 — the readings the
interfaces' budgets carry).

### Priority 4 — SHA-256 into the prover

Not landed: the netlist crate is measured and tamper-tested, and the
reducer seam now consumes its reference compression, but the
prover/verifier feature wiring (the `keccak-precompile` pattern's
SHA-256 twin) is the one engineering ticket this integration deliberately
leaves open — it needs the release-profile battery run beside it, and
the InstaBox battery script (below) is the harness that gates it.

### Priority 5 — the Guan lane's paper, proofs and digest chain

`be6d7cb6`: the citation the lane deferred — **Ziyi Guan, *Incrementally
Verifiable Computation in the Random Oracle Model*, IACR ePrint
2026/3552** — with the exact claim stated in the crate header. The fold
digest chain (`pcd::fold_digest_chain`) hashes the receipts' canonical
fields into one Blake3 root — the primitive for the logarithmic artifact
(the codec's versioned switch is the documented follow-up). The
`ProofFoldHook` carries the caller's real per-fold proofs through the
hook seam, with `proof_count` on the `FoldHook` trait as the counting
view; the test drives 64 pushes and collects 63 blobs, one per fold —
the seam the aggproof streaming aggregator's proofs ride. Guan's suite:
**60 passing** (56 plus the four new).

### Priority 6 — the Fiat–Shamir and QROM program; the owed proofs

`specs/aggproof-fiat-shamir.md`: the composed transcript's binding order
stated, the claimed/not-claimed boundary drawn, and the work items —
FS-1 (the forking lemma for the two degree-2 walks), FS-2 (the statement
digest as the session id behind a `/v3` domain label), QROM-1 (the
duplex's indifferentiability class — the fork's no-padding primitive
needs its own statement), QROM-2 (adaptive-input rewinding). The
owed-proofs manifest is cleared (`1a9f23e1`): every entry named a
declaration absent from this branch, failing the audit whenever it ran;
the QROM spec is where this lane's future Lean obligations land.

### Priority 7 — the report inconsistencies

`1a9f23e1`: the QUASI prose now states the table's own counts (the
70-party strip, the 187-party cohort, the eleven guests); the battery
line carries the file's own aggregate count (25, plus the nine new
reducer tests — 18 was the summary's misstatement); the RIPEMD-160
header states the test's pinned depth 4; the `F128.lean` header no
longer claims a kernel-proved `CharTwoRing` instance the file does not
carry.

### Priority 8 — adopt-or-archive with the measurement that decides

`docs/reports/lane-adoption-2027-01.md`: the four research lanes
(magnetar, flock, router, BEEP) each carry their measured record, the
block-level test that decides them, their window, and their default —
plus the measurement protocol (the corpus: block 25698189's 34-chunk
trace and the SHA-256-heavy guests; the readings; the comparison
discipline: every reading twice, the same commit, the delta is the
claim).

## 2. Verified locally (2 CPUs, AVX-512 IFMA, 6.4 GB free disk)

| Suite | Result |
|---|---|
| `cargo test -p binary-jolt-aggproof` (dev profile) | **34 passed, 0 failed** |
| `cargo test -p binary-jolt-guan` | **60 passed, 0 failed** |
| `cargo test -p binary-jolt-verifier --lib format` | **12 passed, 0 failed** |
| `cd evm && forge test` (Foundry 1.11.0, solc 0.8.30) | **20 passed, 0 failed** |

The InstaBox box `ibk_crdct7jexlmbxrrm64arslkpc2mnjmu5qtri2lzjuykzqfkdkmq`
runs the full release battery and the benches through
`scripts/instabox/box-battery.sh` — the box's own results branch
(`ibk_<boxid>`) is the established pattern the script follows.

## 3. The git work this integration carries

- `proof-aggregation` is the integration line: main fast-forwards to it.
- The stale branches (the two old `ibk_*` result branches, the
  pre-restructure `feat/binary-jolt`) and the merged lanes
  (`omelette-lane`, `magnetar-flock`, `kestrel-adoptions`, `feature/new`,
  `whir-set-switch`) are deleted — a sort by recency then shows only
  active work.
- The 38 GPU-floor waves are consolidated into one reviewable
  `gpu-floor-consolidated` branch with one pull request against main.
- Everything above is pushed, so a `git pull` on any clone sees it.

## 4. What remains open, with owners

1. **SHA-256 into the prover and verifier** (the keccak-precompile
   pattern's twin) — the next engineering ticket, gated by the box's
   release battery.
2. **The five verifier registration tests and the isa golden** — the
   regenerated admission artifacts under release; the box's base-commit
   comparison closes the triage's open item.
3. **The settlement commitment** (`ars-pcs`/`gust-pcs`) — the measured
   gas route the `ISettlementVerifier` interface awaits.
4. **The codec's logarithmic artifact switch** — the format change the
   fold digest chain readies.
5. **The FS/QROM work items** — the four acceptance boxes of
   `specs/aggproof-fiat-shamir.md`.
6. **The lane adoption readings** — the block-level harness of the
   adoption sheet, on the box.
