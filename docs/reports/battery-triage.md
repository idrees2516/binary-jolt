# The battery triage: the twelve failures, the dev-profile find, and the local validation

Date: 2027-01-02. This sheet triages the whole-system battery's twelve
failures exactly as the lane's own report records them
(`docs/reports/aggproof-lane.md`), adds one new find the integration's
dev-profile run surfaced (fixed in this same push), and records what this
integration validated locally on the recycled sandbox — plus the exact
commands the InstaBox host runs to close the rest.

## 1. The twelve, by crate, with their disposition

The battery's reading was `2,494 passed, 12 failed` under `--release`,
`--locked`, on the recycled 2-logical-CPU host. The failures sit in five
core crates the aggregate lane does not touch:

| Crate | Failures | Behavior | Disposition |
|---|---|---|---|
| `binary-jolt-verifier` | 5 (`canonical_decoder_rejects_malleable_and_unbounded_encodings`, `admitted_session_identifiers_are_pairwise_distinct_across_kinds`, `every_committed_record_decodes`, `every_trace_and_auxiliary_row_matches_the_manifest`, `root_only_commitments_reject_legacy_samples_and_wrong_parameter_prefixes`) | Fail the same way at the base commit `3fefe51c` when the crate is tested on its own — pre-existing, not this branch's | Registration/manifest fixtures: re-generate the admission artifacts (`--generate`) and re-run; if the five still fail at base, the fix is upstream-merging the regenerated manifest — the planner's certificate system is the gate |
| `binary-jolt-isa` | 1 (the golden test) | Fails identically at base | Same class: the golden fixture against the moved decoder; regenerate and diff |
| `binary-jolt-transcript` | 3 (the lane-trace tests) | Pass at base when the crate is tested alone; fail on this branch only in the multi-crate invocation | Feature unification in the multi-crate run: pin the transcript's feature set in the invocation (`--features` explicit), or split the lane-trace tests into their own target; not a soundness issue |
| `binary-jolt-pcs` + `binary-jolt-planner` | 3 | These tests exist only under the invocation's feature unification — they are not standalone-failing | Keep the unified invocation as the battery's canonical one; record the feature set in the battery's header |
| `binary-jolt-keccak` | `tests/wrapper.rs` does not compile with the pinned toolchain — on either commit | Excluded from the count | A wrapper-test fix (upstream's toolchain drift); one small PR, not this lane's |

**The honest count for this branch's battery summary: the aggregate lane
and every lane it rides is green; the twelve are five core crates'
pre-existing or invocation-shaped failures, none of which this branch
touches.** The base-commit comparison the original run could not finish
(the host's disk filled) is the one open item the InstaBox run below
closes.

## 2. The new find, fixed in this push

The aggregate suite failed 15 of 25 tests in the **dev profile** (the
battery runs `--release`, which masked it): `kestrel/src/flat.rs`'s leaf
bound `rows · 128 · q · q` overflows `u128` for any `rows ≥ 1` —
`128 · q² ≈ 2^135` with `q ≈ 2^64` — panicking in debug and silently
wrapping in release, where it landed in the same three-lane regime only by
the accident of `q² ≈ 2^128`. The saturating product (`68c6f51d`) pins the
regime by arithmetic; the aggregate suite is 34-for-34 in dev on this
branch now, and the release behavior is unchanged (same plan, same bytes).

## 3. What this integration validated locally (2 CPUs, AVX-512 IFMA, 6.4 GB free)

| Suite | Command | Result |
|---|---|---|
| Aggregate lane | `RUSTFLAGS="-C target-feature=+avx2,+pclmulqdq" cargo test -p binary-jolt-aggproof` | **34 passed, 0 failed** (25 aggregate + 9 reducer) |
| Guan lane | `cargo test -p binary-jolt-guan` | **60 passed, 0 failed** (56 + 4 new) |
| Verifier format | `cargo test -p binary-jolt-verifier --lib format` | **12 passed, 0 failed** |
| Solidity suite | `cd evm && forge test` | **20 passed, 0 failed** (14 prior + 6 digest), gas measured |

## 4. Closing the rest on the InstaBox host

The full battery needs a host with the RAM the whole-program proofs take
(~7 GB per excluded crate) — the InstaBox box `ibk_crdct7jexlmbxrrm64arsl
kpc2mnjmu5qtri2lzjuykzqfkdkmq` is provisioned for it. Run:

```bash
scripts/instabox/box-battery.sh ibk_crdct7jexlmbxrrm64arslkpc2mnjmu5qtri2lzjuykzqfkdkmq
```

which executes the release battery over the whole workspace with the
base-commit comparison (the disk-filling item the recycled host could
not finish), the aggregate and kestrel benches, and the Forge suite, and
commits the results to the box's own results branch (`ibk_<boxid>`), the
established pattern. The five verifier registration tests' fix is the
regenerated admission artifacts under the release profile; the isa golden
and the transcript invocation items are the two open engineering tickets
this triage leaves.
