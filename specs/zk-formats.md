# Spec: Zero-knowledge formats and admission in epoch 1

| Field | Value |
|---|---|
| Author(s) | An engineering reviewer |
| Created | 2026-12-22 |
| Status | proposed |
| PR | [#12](https://github.com/a16z/binary-jolt/pull/12) |

## Summary

A verifier must know whether to check a clear or a zero-knowledge (ZK) execution before it
reads any proof messages. A clear proof reveals execution data, even if it proves the same
public result. This specification adds a registered ZK proof kind, a separate catalogue of
WHIR schedules and distinct transcript domains inside epoch 1. The caller selects the
protocol through an admitted registration descriptor. Every existing proof, program key,
descriptor and transcript keeps its bytes.

## Intent

### Goal

Give each admitted ZK execution one canonical encoding and one verification path while
preserving every clear execution.

A **row** is a registration descriptor that fixes the commitment backend (the scheme),
parameter set, hash suite, configuration, program mode, permitted sizes and continuation
scope. A **route** determines which execution forms the row permits. A **role** says where
the execution occurs in a run. A **catalogue** lists parameter sets and their uses. A set
selects a complete rule for deriving schedules from public dimensions.

ZK version 1 covers single executions through certification, including committed programs,
advice and BitZ integer arithmetic. The first implementation covers public programs without
advice on the CPU in every configuration outside BitZ (no M or Xbigint), for executions that
reserve no record class. Flat private continuations follow certification. Recursion comes later,
with ZK only at the root. These are implementation stages within the same format epoch.

### Invariants

- Only `crates/binary-jolt-verifier/src/admission/descriptor/admission.rs::Admission::admit`
  constructs the admission used by preprocessing. Policy checks apply to the entire row.
  `crates/binary-jolt-verifier/src/admission/descriptor/policy/tests.rs::certificate_checks_the_whole_domain`
  pins the coverage rule.
- The prover and verifier derive the same kind, session, schedule and resource bounds from
  the row and checked public inputs. The verifier rejects a known kind outside its prefix allowlist
  with `FormatError::DisallowedKind` before reading the payload. The matrix tests below
  cover both directions.
- Each set ID has one definition across catalogues. Each generator searches only the
  supplied candidates. Full table comparisons pin every clear choice, including choices
  that carry no set ID.
- A ZK integer row fixes the BitZ model even when all live counts vanish. A mismatched
  model fails with `PlanError::FrontierVersion`. A missing schedule cannot select a clear
  fallback. The capacity and cache tests below enforce both rules.
- Release requires a reviewed argument for adaptive non-interactive zero knowledge with
  hiding error at most `2^-128` and the book's soundness guarantee. The owner set this
  target. A residual zero-check proves the remaining nonlinear
  equations on hidden values. The verifier requires the binary check and, when
  arithmetic runs, the separate prime check. The finalizer must discharge every
  opening obligation. Evidence and finalization tests enforce both gates.

### Non-Goals

This spec fixes dispatch, framing, identity, byte encodings and compatibility.
The stage, WHIR, hidden-shape, BitZ and continuation designs determine the
relations, message contents and dependencies. Schedule certification and changes
to clear admission are outside this spec. Version 1 has no standalone ZK
arithmetic parts, ZK chunk decoder, recursive ZK verifier or CUDA requirement.

## Evaluation

### Acceptance Criteria

- [ ] A table-driven test enumerates every matrix cell, including omitted combinations.
  Each enabled route verifies a matching fixture. Crossed keys, schemes, sets, modes,
  roles, policies and kinds fail at the first specified check. Use only a prefix
  for kind rejection. Truncate valid headers at every byte and check error offsets.
- [ ] Generation rejects duplicate IDs within and across catalogues. Admission rejects
  unallocated IDs, non-byte set values and rows outside policy. A ZK fixture passes only the
  experimental gate until its certificate covers the full row. Omit an approval,
  change its revision, model, schedule, statement, horizon or bound, or supply
  conflicting reviews. The generator must omit the cell. Remove one required
  cell and check release rejection. Leave either residual, a single linear term
  or an opening pending and check that finalization rejects without a seal.
- [ ] An independent encoder reproduces every offset, preimage, ID, instance,
  digest, nonce and draw below. Compare full event logs against the prover and
  stream verifier across suites, modes, profiles and enabled purposes. Check
  that the V1 verifier rejects every disabled purpose. Preserve every clear vector. Full
  schedule tests require the generated records and vectors under Open points.
- [ ] Regeneration from the legacy candidates matches the checked-in schedule manifest,
  Rust tables and Lean outputs byte for byte. Adding a cheaper ZK join tail, leaving a gap
  in the IDs or reordering the ZK inputs changes no clear selection or auxiliary rate.
- [ ] The BitZ generator reproduces its separate ZK table. The boundary fixture below
  reproduces the offline one-column cutoff. Interleaving clear and ZK
  requests in either order agrees with fresh uncached selection.
- [ ] The wire job checks the hash of the frozen clear compatibility table (see [Compatibility](#compatibility)) before testing and reports that
  `compatibility::registered_bytes` ran and passed against the frozen table.
  The complete clear golden suite passes with every original vector unchanged.
- [ ] A dependency check finds no normal, build or development edge from an existing
  crate to a ZK crate. A verifier-only build rejects the ZK prefix with the typed error
  below. A downstream build verifies it with a matching ZK fixture.

### Testing Strategy

Give each new test a `// keep: (x) <reason>` comment. The classes below follow the
repository's [test policy](../.claude/skills/test-policy/SKILL.md).

| New test | Keep class and independent check |
|---|---|
| Route conformance | (a) Exercise each enabled entry point with its public program or registered key, including the base verifier's exact error. |
| Wrong route and malformed input | (e) Swap one field at a time, including the registration digest, commitment prefix and pinned model. Reject wrong epochs, missing bytes, nonzero padding, excessive lengths, trailing bytes and unfinished checks. |
| Policy boundary | (e) Try uncovered sizes, a clear certificate on a ZK row, an auxiliary ID as a trace, a chunk on a single row and a recursive request on a flat row. |
| Halt boundary | (e) Change an endpoint lane and check the transcript and the lookup. Withhold release without the private halt. |
| Root advice | (e) Check both private branches under the root convention. Reject a crossed convention, a malformed internal length and nonzero fill on each branch. |
| Approval and finalization | (e) Remove or corrupt each evidence input and each required obligation separately. Reject stale projections and incomplete transcripts. |
| Seeded transcripts | (d) Compare the independent codec vectors and all scheduled events including retry windows, least nonces, root spacing and seals. |
| Frame replay | (d) Match all Keccak, shared tick, opening, transition and spacing vectors, including permutation counts. Compare full two-level and joined logs against S3's scheduled replay. |
| Private cells | (c) Compare the bridge image and all seed tuples with the independent encoder, including a one-level trace, a later level and both boundary uses. |
| Malformed opening | (e) Reject a substituted bridge square, a surplus seed request, a wrong frame, reordered overflow or incomplete path. |
| Sampler failure | (e) Force each rejection limit, an out-of-range nonce and a failed check. Verify the first error and final cursor. |
| Catalogue isolation | (c) Compare against a fixed list of legal pairs and rates. Inject duplicates, a missing ID and a cheaper foreign source and tail. |
| Planner and session vectors | (d) Compare all legacy records and new ZK preimages, session IDs and initial draws against independent fixtures. |
| Component map and sizing | (c) Enumerate every site against the generated records. At logical `log_T` 11, 12, 15 and 16 compare physical capacity with S3's floor and verify unchanged logical lengths. |
| Static reuse | (c) Replay one key at two horizons with different certified query modes or counts. Compare the fixed fields and check each row's queries. Reject a changed entrance even with the original root. |
| Admission failures | (e) Remove, duplicate or swap a component mapping. Reject each bad map, an undersized physical trace and any private exhaustive level. |
| BitZ model | (c) Compare the generated frontier and both caches with constrained enumeration, including the one-column boundary of 136,682 work units below and different live counts at fixed capacities. |
| Clear compatibility | (d) Recreate the clear objects from fixed inputs and compare their full digests with the frozen values. |

Run these checks on the implementation. The focused command requires the compatibility test
described under Compatibility. An empty selection fails the gate.

```sh
set -eu
unset UPDATE_REGISTERED_GOLDEN
printf '%s  %s\n' 7abb29d860b35e111a5387cd5da9fd736a32c31dc3c513f12ed86761c0c355b4 \
  crates/binary-jolt-prover/tests/proof_golden/compatibility.golden | shasum -a 256 -c -
cargo nextest run --locked --cargo-quiet -p binary-jolt-prover --features test-utils \
  --test proof_golden -E 'test(=compatibility::registered_bytes)'
cargo nextest run --locked --cargo-quiet -p binary-jolt-prover --features test-utils --test proof_golden
cargo nextest run --locked --cargo-quiet -p binary-jolt-verifier --features test-utils --lib
cargo nextest run --locked --cargo-quiet -p binary-jolt-planner
cargo run --locked -p binary-jolt-planner --bin gen_whir_schedules -- --check
cargo nextest run --locked --cargo-quiet -p binary-jolt-lean-gen --test current
python3 -B crates/binary-jolt-prover/tests/vectors/generate_key_vectors.py --check
python3 -B crates/binary-jolt-prover/tests/vectors/generate_digest_vectors.py --check
python3 -B crates/binary-jolt-verifier/tests/vectors/generate_session_vectors.py --check
```

Run the new integration tests downstream on the CPU. Keep existing clear CUDA coverage.
When a CUDA prover supports ZK, compare its bytes and transcript with the CPU prover's
for identical inputs and seed. Add separate ZK fixtures. Do not regenerate clear fixtures.

### Performance

Keep catalogue search offline. Admission and verification look up the selected set directly
and check bounds before allocating for the proof. Clear proofs and keys have zero added
bytes by design. Compare paired clear runs in `binary-jolt-bench-prod` on identical
workloads, checking proof size, peak memory and proving and verification time. The clear compatibility
baseline fixes bytes only and establishes no timing tolerance. Set the tolerance from paired runs of
the unchanged binary before comparing revisions.

## Design

### Architecture

#### Identifiers and ownership

This spec (S7) is the sole registry for ZK identifiers, bytes, domains and
tags. The existing numeric encodings below are computed from the cited source. New ID
allocations and domain literals are proposals in this spec. Version numbers, test inputs
and owner requirements are protocol choices. Measurements and cost estimates are labelled
where used.

| Namespace | Existing values, computed from source | Proposed allocation |
|---|---|---|
| Format epoch | `1` | Keep `1`. |
| Backend | `1` WHIR, `2` TransparentBits in tests | `3` ZkWhir |
| Proof kind | `1` unassigned, `2` RegisteredNative, `3` Integer, `4` Bigint, `5` StagedNative, `6` Arithmetic, `7` Advised | `8` ZkExecution |
| Key kind | `2` Registered | Reuse `2` for a committed ZK program. |
| Parameter set | `1–6` trace, `7–10` auxiliary | Reserve `128–255` for ZK. Allocate `128` for singles. Reserve `129–131` for the later profiles below. Leave `0` and `11–127` unassigned. |

The high bit of the set ID partitions the parameter space without a catalogue length or a contiguous
scan. It never suffices for admission. Recognize only the listed descriptor
pairs at parameter validation. At route lookup reject a recognized pair if its
schedule is missing or its role is disabled. Check the union of both catalogues
for duplicate definitions. TransparentBits refers to
the baseline set `1` without defining another set. A ZK set cannot alias a clear set even
when their rates coincide. Never recycle an ID or change the rules behind an allocated ID.

Keep the base verifier responsible for the prefix, policy and checked row. Define the ZK
catalogue and domains in `binary-jolt-zk-common`. A downstream generator projects the
allocated pairs, roles, model identities and certificate data into checked-in admission
tables for the base verifier. Compare that projection with the catalogue in downstream CI.
The base verifier needs no dependency on the generator or the ZK implementation.
`binary-jolt-zk-verifier` implements
`crates/binary-jolt-verifier/src/commitment.rs::BitsCommitmentScheme` for ZkWhir.
`binary-jolt-zk-prover` supplies its own driver with that associated scheme, through the
driver trait `crates/binary-jolt-prover/src/commitment/driver.rs::BitsCommitmentDriver` that
main already has. The caller chooses the appropriate entry point. No feature flag or untrusted byte switches drivers.

#### Admission matrix

Expand the tables as a Cartesian product. **V1** permits the cell in version 1 only
after all its checks. **Later** reserves it but rejects it even under experimental
policy in version 1. **Never** covers all omitted cells, including every unassigned kind.
An ID reservation alone enables no schedule. For each pair run every configuration
class, mode, scope, advice policy and role below, including the negative cases.
Enumerate every mask accepted by
`crates/binary-jolt-arith/src/configuration.rs::Configuration::from_mask`.
The `ALL` list alone misses Xbigint. Use valid sizes and domain masks for
each positive fixture.

| Backend | Descriptor set | Family | Eligible policy |
|---|---|---|---|
| 1 | 5 | C | Covered clear rows or experimental |
| 1 | 1 | T1 | Experimental only |
| 2 | 1 | T2 | Test or `test-utils` build, experimental only |
| 3 | 128 | Z | Single, experimental until certified |
| 3 | 129 | Z | Later flat package with state hash |
| 3 | 130 | Z | Later flat package with state tables |
| 3 | 131 | Z | Later last node only |
| All other pairs | Including clear trace sets 2–4 and 6, auxiliary and unallocated sets | None | Never |

For C, T1 and T2 use bare kind `b` = 2 with neither integer extension, 3 with M
alone, 4 with Xbigint alone or both. Other add-ons do not change `b`. Write `A` for
advised kind 7. A listed kind means V1. A slash permits either kind subject to policy.
A dash means Never. The three chunk columns also require the indicated continuation checks.

| Clear scope | Program | Configuration | Single | First | Middle | Last |
|---|---|---|---|---|---|---|
| SingleOnly | Public | Neither | b | - | - | - |
| SingleOnly | Public | M, Xbigint or both | b | b* | b* | b* |
| SingleOnly | Committed | Neither | b | - | - | - |
| SingleOnly | Committed | M alone | b | b* | b* | b* |
| SingleOnly | Committed | Xbigint with or without M | b/A | b* | b* | b* |
| SingleAdvised | Committed | Xbigint with exact domains, with or without M | A | - | - | - |
| SingleAdvised | Committed | All other cases | b/A | - | - | - |
| Advised | Committed | Zicclsm with exact domains | A | A | A | A |
| TestChunks | Either | All, test builds only | b | b* | b* | b* |

An asterisk requires test support and experimental continuation policy at
`crates/binary-jolt-verifier/src/preprocessing.rs::VerifierPreprocessing::has_continuation_profile`.
For advised chunks require a matching profile or permitted experimental cap.
Exact means the canonical record domains for the configuration and maximum trace
exponent. Apply
`crates/binary-jolt-verifier/src/admission/descriptor/route.rs::DescriptorFields::classify_route`,
`crates/binary-jolt-verifier/src/admission/descriptor/route.rs::RegistrationDescriptor::supports_single_advice`
and `crates/binary-jolt-verifier/src/admission/descriptor/route.rs::RegistrationDescriptor::requires_advice_envelope`.
For each nonempty clear cell, cross its eligible kinds with the caller policy.
This table gives the surviving kinds. A dash leaves no valid proof.

| Eligible | Forbid | Permit | Require |
|---|---|---|---|
| b | b | b | - |
| b/A | b | b/A | A |
| A | - | A | A |

Kind 7 retains its advice header and padding before the registered execution header
and its padding. Never nest another proof prefix. Kinds 5 and 6 remain components
of a checked clear integer context only. Reject 8 on every clear entry.

Node and Root are Never in the clear table except C, committed, kind 7, with the
exact single-advised node registration from
`crates/binary-jolt-verifier/src/admission/descriptor/rows.rs::node_fields` (V1 for both).
Both are Single executions. At the tree entry
`crates/binary-jolt-recursion/src/recursion_root.rs::verify_root_with_replay`
returns `RootError::Disabled` before inspecting children without recursion opt-in.
It then checks base admission before the request and the node frame. Check the
node's own execution against the pinned registration, key and required envelope.

| ZK trace ID and scope, kind 8 only | Program | Single | First | Middle | Last | Node | Root |
|---|---|---|---|---|---|---|---|
| 128 SingleOnly | Public or committed | V1 | Never | Never | Never | Never | Never |
| 128 SingleAdvised | Committed | V1 | Never | Never | Never | Never | Never |
| 129 or 130 Advised, exact Zicclsm | Committed | Never | Later | Later | Later | Never | Never |
| 131 SingleAdvised, root guest | Committed | Never | Never | Never | Never | Never | Later |

Apply every configuration class in the BitZ execution model table to each Z
row, subject to its stated restrictions and the admitted program. For Z, derive
advice presence strictly from scope. Never apply the clear M chunk
exception or the clear exact-Xbigint node test to an ordinary ZK single. Check the
admitted role family against the trusted entry. Within a flat package derive First,
Middle or Last from its checked index and count. Never read a role selector from a
proof. The first flat profile requires committed programs, advice and Zicclsm
([S6, Certified continuation profiles](zk-continuations.md#certified-continuation-profiles)).
Public and unadvised flat runs remain closed pending a separate digest rule, role
constraints and fixtures. A later root proves the committed guest over clear children.

**First failing check.** Cross one input at a time with an otherwise valid fixture.
Check the following in order, reporting the indicated inner error through the entry's
normal wrapper. Keep failures at distinct entry points separate.

| Crossing | First rejection |
|---|---|
| Unrecognized backend, wrong pair or set width | Descriptor parameter checks in step 2 below, before route lookup |
| Invalid mode mask | `DomainError::Unknown("program modes")` after checking the pair. A valid but incompatible mode fails route classification or metadata validation below. |
| Impossible scope, missing certificate or disabled role on a recognized pair | `AdmissionError::RouteUndefined` at route or coverage check, or `AdmissionError::JoinUncertified` for a committed ZK row, whose trace joins its static table. Missing continuation profile after coverage gives `AdmissionError::ContinuationNotCertified`. |
| Unknown expected key registration, then wrong carried registration | `DomainError::NotAdmitted`, then `DomainError::Context("key registration")` respectively at `crates/binary-jolt-verifier/src/key/staged.rs::ProgramKey::from_bytes_descriptor` |
| Wrong scheme, configuration, program mode on valid key metadata | `DomainError::Context` with `"commitment backend"`, `"configuration"` or `"program mode"` at `crates/binary-jolt-verifier/src/admission/descriptor/domain.rs::RegistrationDescriptor::validate_metadata` |
| Wrong proof prefix or kind | Step 4 below. On the ordinary clear execution entry, Forbid removes A, Require removes b, Permit removes neither. A required envelope always removes b. Reject a removed or unrelated kind with `DisallowedKind(received)`. |
| Clear Single entry with continuation, or permitted A but no eligible advice row or committed key | `ContinuationRequiresJoin` after kind inspection, or `AdviceError::Admission` after a well-formed advice header at `crates/binary-jolt-verifier/src/advice/mod.rs::scoped_row_for_entry` |
| ZK role outside the trusted entry, then mismatched advice policy | `DomainError::Context("continuation scope")`, then `AdviceError::Forbidden` for advised with Forbid or `AdviceError::Required` for bare with Require. Permit accepts either eligible scope. |
| Wrong proof registration, then bad reservations | Step 5 below, then `DomainError::Declarations` for malformed or disallowed entries |
| Wrong context set or forbidden chunk scope | `DomainError::Context("parameter set")` or `DomainError::Context("continuation scope")` at `crates/binary-jolt-verifier/src/admission/descriptor/domain.rs::RegistrationDescriptor::validate_context` |
| Out-of-profile request after descriptor admission | `BinaryJoltVerifierError::ContinuationUncertified` at `crates/binary-jolt-verifier/src/preprocessing.rs::VerifierPreprocessing::check_continuation_edge` |

For the ordinary clear entry use
`crates/binary-jolt-verifier/src/proof/execution_header.rs::read_execution_kind`.
It can admit A at prefix inspection even when scope later forbids it. The dedicated
Integer and PinnedInteger entries first require kind 3, check the configured kind,
then check the bare advice profile and policy. Require fails with `AdviceError::Required`
on a valid bare profile. A pinned chunk entry with no continuation fails with
`DomainError::Context("advised continuation registration")`. See
`crates/binary-jolt-verifier/src/proof/execution_header/stream.rs::StreamAdmission::check`.

#### Epoch rule and decoding order

Amend the book's one-format rule as follows. A build understands one epoch. Within that
epoch a fresh kind or set may add a canonical encoding for a previously inadmissible
combination. Each admitted combination still has exactly one reader. Adding an assignment
cannot make an old valid object mean something else. No reader tries another grammar on
failure. The owner permits small, explicitly reviewed edits to existing encodings for ZK
integration or simpler code. Such an edit requires a separate list of affected pins and
a coordinated update. This proposal uses no such exception. Incompatible replacements
still require a new epoch.

In the encodings below, `||` concatenates bytes. Magic values are ASCII. `LE32` and
`LE64` encode unsigned integers in little-endian order. The kind literals `02` and `08`
each denote a single hex byte.

1. Decode the bounded canonical descriptor with
   `crates/binary-jolt-verifier/src/admission/descriptor/policy.rs::DescriptorPolicy::admit_row`.
   Replace the backend-independent set check in
   `crates/binary-jolt-verifier/src/admission/descriptor/mod.rs::supported_set` with the
   exact pair lookup above. Apply it in
   `crates/binary-jolt-verifier/src/admission/descriptor/mod.rs::RegistrationDescriptor::check_parameters`
   and during metadata validation. Only TransparentBits gets the non-WHIR test override
   to set `1` in
   `crates/binary-jolt-verifier/src/admission/descriptor/admission.rs::Admission::fixture_under`.
2. Keep the descriptor schema. Backend and set are little-endian `u16` fields in a
   variable-length descriptor. Check conversion of the set to `u8` before lookup.
   Return `DomainError::Unknown("commitment backend")` for an unknown backend and
   `DomainError::Unknown("parameter set")` for an invalid pair or width. Recompute the
   registration digest as SHA3-256 over the literal `binary-jolt/registration-descriptor/v1`,
   a zero byte, the little-endian `u32` byte length and the original canonical bytes under
   either suite. See
   `crates/binary-jolt-verifier/src/admission/descriptor/codec.rs::DescriptorFields::encode`
   and `crates/binary-jolt-verifier/src/admission/descriptor/codec.rs::DescriptorDigest::of_bytes`.
3. Check scheme, mode and configuration against trusted preprocessing. For committed
   programs, read `BJKY || LE32(1) || 02 || registration_digest` before the key body.
   Resolve that digest against the admitted row and replay the ZK static session before
   accepting the static commitment. Preserve the key digest rule in
   `crates/binary-jolt-verifier/src/key.rs::ProgramKey::new_under`. It already binds the
   registration.
   For a ZK key use the order in `crates/binary-jolt-verifier/src/key.rs::write_key`.
   Replace only the static-key slot with `byte(convention) || C(static)`. The convention
   enters both static replay and the key digest. Use the exact key body
   from the program digest through the continuation extension as the
   `write_key` input to the existing hash rule. Keep the program digest, metadata
   words, family list and conditional continuation extension in their existing codecs.
   Public programs have no serialized key.
4. On the proof entry check magic, little-endian epoch, existence of a kind byte,
   assignment and route, in order. See `crates/binary-jolt-verifier/src/format.rs::ProofKind::inspect`
   and `crates/binary-jolt-verifier/src/format.rs::read_epoch`. Bad complete fields give
   `WrongMagic`, `WrongEpoch`, `UnknownKind(received)` or `DisallowedKind(received)`.
   An old verifier reports `UnknownKind(8)`. An updated base verifier without the ZK
   crate recognizes 8 but returns
   `BinaryJoltVerifierError::ProofDecode(ProofDecodeError::Format(FormatError::DisallowedKind(8)))`
   before any payload. The ZK entry similarly rejects a clear kind.
5. Write `BJPF || LE32(1) || 08 || registration_digest || byte(log_T) || byte(log_ram)`.
   The digest occupies bytes [9,41), including for advised proofs. Require its presence in
   `crates/binary-jolt-verifier/src/admission/descriptor/envelope.rs::check_registration`.
   `crates/binary-jolt-verifier/src/admission/descriptor/admission/identity.rs::Prefix::read`
   already extracts it for every non-Advised kind.
   `crates/binary-jolt-verifier/src/admission/descriptor/admission/identity.rs::Prefix::check`
   calls `crates/binary-jolt-verifier/src/admission/descriptor/admission/identity.rs::check_row_digest`
   before the trace exponent. Fail with `DomainError::Context("header registration")`
   on inequality.
6. Write `byte(n)` then `byte(id) || LE32(capacity)` for each reservation in strictly
   increasing global record ID order. Validate the full vector as required by
   [S4, Admission and header](zk-hidden-shape.md#admission-and-header). On advised
   routes only append `LE32(n_max) || execution_digest || LE64(A) || I(advice)`.
   Append the raw proof nonce on every route. Append the minimum zero fill to make
   the entire header length a multiple of eight. There is no earlier alignment gap.
   No live count, actual advice length or final PC appears. Check the geometry and
   proof bound before the body, then require exact consumption. The private trace
   opening's bound uses the clear opening's counter: the base close's `D + 3` fields
   replace the clear final vector, each level adds one mask claim, and each positive
   site, the bridge, entry and base sites included, counts one word once. The body
   starts with `C(trace)` and follows the event schedule below.
   The first stage starts at the byte after the last answer of `C(trace)`, with no
   alignment gap. The prover plans the stages by replaying the front over a
   `C(trace)` with zero root and answers. Only the experimental admission
   reaches the body: its reader reads through the residual and the opening and
   requires the proof to end where the opening ends, and the release refusal
   before the body stands. The opening section of a Single holds, in S3's event
   order, the nonce of each positive padding site, the nonce of a positive joint
   site, `U_0 || … || U_127` as raw fields, the nonce of a positive `δ` site,
   `A` as a raw field, then the ordered private opening of the trace, which starts
   with the bridge (`η`) nonce. Each nonce sits immediately before its site's
   draw. The section's bound adds one word for each positive finalizer site and
   the 129 fields to the private opening's bound, which completes the bound of
   the body.

**Commitment framing.** `byte` is one checked unsigned octet. Each digest and
root is 32 raw bytes. A nonce other than a grinding nonce is 16 raw bytes.
Use W and F from [Sessions and transcript domains](#sessions-and-transcript-domains).
In these tables a dash means no bytes. Each table maps events to bytes.
Use [S3, Leaves, commitments and sessions](zk-whir.md#leaves-commitments-and-sessions)
for sample presence, count `s`, order, support and retries (P2 and P6,
per an unreviewed analysis by an outside model reviewer). Use
[Opening sites](#opening-sites) for squeeze windows and grinds. Apply root
spacing on each absorb. All frame widths below follow from these codecs.
They exclude a separate identity nonce, transcript fill and scheduled grinds.

**Standalone commitment C.** Use this frame outside the opening for trace,
static, advice, auxiliary, boundary and certificate commitments. In wire order
`C(j) = ff || byte(component_set) || root || answers`. Here `ff` is one
hex byte. The transcript uses a word for the ID in place of the wire prefix.

| Event | Wire | Absorb | Squeeze |
|---|---|---|---|
| Parameter prefix | `ff` and component byte | `W(component_set)` | - |
| Root | Root | Root | - |
| Sample draws, if present | - | - | S3 sample windows |
| Sample answers | `s` raw F | Same fields | - |

C takes `34 + 16s` bytes, 66 for private and 34 for trusted static.
An independent private identity `I(j) = commitment_nonce || C(j)` takes
82 bytes. Retain its original nonce on replay. Inline trace and auxiliary
use the proof nonce without a second copy. Static uses no private nonce.
Derive the width and ID from the checked component map before reading.
Check the marker and planned ID before decoding answers. Reject a wrong marker as
`ProofDecodeError::Scheme` and a wrong ID as `DomainError::Context("parameter set")`.
After a complete marker and set byte, a frame that no schedule plans, such as an
advised trace frame, fails with `DomainError::Context("advice frame")` before the ID
check. Bytes too short for the marker and set fail with truncation first.
Never apply the clear set-1 exception in
`crates/binary-jolt-verifier/src/whir/wire.rs::WhirCommitment::encoded_parameters`.

**Ordinary transition.** Use [S3, Opening event order](zk-whir.md#opening-event-order) for the fields and
their order. Let `o` be its predecessor overflow count. The frame takes
`32 + 16(o+s)` bytes. The plan fixes the next level. There is no prefix,
set word, nonce copy or alignment. The switch depends on P2 (unreviewed outside analysis).

| Event | Wire | Absorb | Squeeze |
|---|---|---|---|
| Next root | Root | Root | - |
| Predecessor overflow | `o` raw F | Same fields | - |
| Sample draws | - | - | S3 sample windows |
| Sample answers | `s` raw F | Same fields | - |

**Joined transition.** Use [S3, Opening event order](zk-whir.md#opening-event-order)
for the fields and their order and [S3, BitZ and source selection](zk-whir.md#bitz-and-source-selection)
for source order. Let `o_j` be the transmitted
overflow count for source j. The frame takes `32 + 16(Σ_j o_j + s)` bytes.
Use no prefix, set word, nonce copy, source delimiter or alignment. The
joined switch requires P2 and P3 (unreviewed outside analysis).

| Event | Wire | Absorb | Squeeze |
|---|---|---|---|
| Joined root | Root | Root | - |
| Source overflow | `o_j` raw F per contributing source | Same fields | - |
| Sample draws | - | - | S3 sample windows |
| Sample answers | `s` raw F | Same fields | - |

The rows are lookups, never an alternative event schedule. Neither
transition uses C. Charge each transition once, including its overflow.
Account separately for terminal overflow, which has no successor.
Reject a wrong form at the planned site. Never infer a prefix from
the first bytes of a root.

**Offset fixture.** Use the synthetic mixed vector below with two reservations and
a two-answer advice schedule. These offsets are computed from this grammar.

| Half-open byte range | Field |
|---|---|
| [0,9), [9,41), [41,43) | Prefix, registration, trace and RAM exponents |
| [43,44), [44,49), [49,54) | Count, first entry, second entry |
| [54,58), [58,90), [90,98) | Horizon, common execution digest, capacity |
| [98,114), [114,116), [116,148), [148,180) | Advice nonce, parameter prefix, root, masked answers |
| [180,196), [196,200) | Proof nonce, zero padding. The trace starts at 200. |

Test truncation at every byte of every field in bare and advised proofs. Use `Wire { at, error: Truncated }`
at the first incomplete field's start, including 0, 4, 8, 9, 41, 42 and 43, then each
entry ID and capacity, advice subfield, answer, nonce and padding span. Preserve
`crates/binary-jolt-verifier/src/proof/execution_header/stream.rs::format_error` for
the prefix. A complete wrong epoch wins over a missing kind. A complete wrong digest
wins over a missing exponent. A fixed-width block, such as the advised horizon, digest and capacity, is read whole before its fields are checked, so a cut inside the block fails with truncation before any field error of that block, the horizon's included. Test wrong padding and trailing bytes separately.

#### Policy and certification

Start under `DescriptorPolicy::experimental()`, available only to tests or with
`test-utils`. This relaxes certificate coverage alone for single executions. Keep the
pair, route, parameter, resource and full-capacity checks. A mock opening can exercise
tests but cannot yield a verified execution. A ZK row reaches the experimental route
once the shape fields of its schedule records are complete and checked. Until the
resource fields are complete too, the release entry refuses before the proof body,
and the experimental entry reads and verifies the whole body
([S3, Catalogue and certification](zk-whir.md#catalogue-and-certification)).

**Private halt.** Run M5-9 only under `DescriptorPolicy::experimental()`. Its
verifier reads the final program counter (PC) only in the private endpoint vector
of [S4, Shape columns and check order](zk-hidden-shape.md#shape-columns-and-check-order),
after `Tag(shape)`, and checks its halt by the endpoint lookup. No admitted ZK
proof carries a public final PC. Release requires the M6-7 private halt in
[S4, Private halt and advice](zk-hidden-shape.md#private-halt-and-advice).

For `DescriptorPolicy::release()`, dispatch on the pair before
`crates/binary-jolt-verifier/src/admission/descriptor/soundness.rs::Certificate::covers`.
Keep the clear certificate restricted to `(1, 5)`. Generate ZK cells separately, keyed by
backend, set, configuration, suite, mode, route, placement rule and applicable execution
model. Require the entire descriptor domain to fit, including sizes, capacities and
resource caps. Reject an undefined route or missing coverage with
`AdmissionError::RouteUndefined`, or with `AdmissionError::JoinUncertified`
for a committed ZK row. Until the joint certificate generates joined-site
records, the experimental policy derives a committed row's join sites from
its trace schedule as
[S3, Joint entrance for several sources](zk-whir.md#joint-entrance-for-several-sources)
states, and admits the row only when every requested trace exponent has a
level-0 width of 3 and a second level. Neither a valid example nor a matching clear certificate
establishes coverage. Promote a row only after review of the stage, opening, bridge,
BitZ where applicable, hidden-shape and Fiat–Shamir arguments and their combined bounds.

`DescriptorPolicy::with_continuations` retains the release catalogue check. It cannot
enable a Later cell. When flat continuations ship, extend the lookup in
`crates/binary-jolt-verifier/src/admission/descriptor/continuation/profile.rs::RegistrationDescriptor::profile_for`
to check the backend as well as the set and existing dimensions. Require a certified
private hand-off for release and return `AdmissionError::ContinuationNotCertified` for missing coverage.
Do not reuse a clear profile. Recursion requires its own later review and explicit policy.

**Release evidence.** The planner computes a profile digest independent of the
review records. Use `SHA3-256(Tag(profile) || P(descriptor) || W(role,variant,
horizon) || concat P(artifact))`. The horizon word is the largest chunk count
the profile certifies. Use 1 for a bare Single, the certified limit for an
advised Single or package, and B for a last node. Reject an instance declaration
above the limit. Neither the declaration nor the actual count replaces the
certified limit, even for an advised execution with one chunk.

Use seven artifacts in order. They are the statement and convention rules,
algorithm and model definitions, schedule and placement tables, capacity and
size domain, replay inventory including grinds and resource bounds, SHA3-256
of the P6 record, and the computed component and combined bounds. The P6
record binds the game and all limits in [S1, Combined hiding statement](zk-overview.md#combined-hiding-statement),
including query, invocation and session budgets. Use the exact checked-in
bytes of each input, an empty string only for an inapplicable component,
and zero for an absent variant. Include all
roles in a package's inventory. Use the package marker 10 for the aggregate
profile. Exclude approvals, generated release projections and the digest itself.
Do not include instance values such as a particular program key or the root
guest's digest-bearing input in the profile definition.

For each applicable proof require one trusted approval record containing that
profile digest, the same P6 record digest, proof ID, SHA3-256 of the reviewed
proof revision, named reviewer, decision date and explicit approval.
Require P1, P2, P3, P5, P6 and P9, plus P4
for integer configurations, P7 for flat packages and P8 and recursive soundness
for the last node. Verify revision hashes against the actual reviewed files
and reviewer identities against the project's trusted approval list. Human
reviewers decide approval. The generator must withhold a cell on missing,
conflicting, stale or negative evidence, failed bounds or an unsupported role.
Check the whole horizon, including smaller counts unless monotonicity is proved.
Release reads only the checked projection. CI regenerates it and fails on drift.
No evidence comes from the prover.

**Inputs to P6.** [S1, Combined hiding statement](zk-overview.md#combined-hiding-statement) defines the adaptive
game, oracle and invocation budgets, allowed retries and composition at every
horizon. Supply the complete public byte and event view including lengths,
identifiers, statement, masks visible on the wire, tree paths, root positions,
nonce draws, seed derivation, honest search and discarded trials, squeeze windows,
rejection and abort outcomes, plus role multiplicities and the S2–S6 component
bounds. Deterministic injective framing introduces no independent sampling error.
Account for seed expansion, nonce collisions and pre-squeeze prediction, hash and
duplex queries, grinding, retries and composition in P6. Supply the leaf term
from P9. Do not assign these terms zero or infer the combined bound from a single
session. These inputs remain provisional and come from an unreviewed outside analysis.
Require the reviewed
whole-proof hiding bound from Intent and a separate soundness check.

#### Catalogue and generators

Freeze `crates/binary-jolt-verifier/src/whir/params.rs::PARAMETER_SETS` in ID order.
The following pairs are `(log_inverse_rate, shrink)`, computed from source.
The rate is two raised to minus the first coordinate.

| IDs in order | Pairs in order | Use |
|---|---|---|
| `1, 2, 3, 4` | `(1,1), (2,1), (3,1), (4,1)` | Trace and eligible auxiliary rates |
| `5, 6` | `(1,2), (2,2)` | Trace, with `5` the default |
| `7, 8, 9, 10` | `(5,1), (6,1), (7,1), (8,1)` | Auxiliary only |

A global candidate list can change a clear join even when its configured set stays fixed.
An unreviewed experiment appended trace set ID 11 with set 5's pair `(1,2)` to the global
list and left the checked-in tables unchanged. The drift checks against those tables failed:
the Lean generator and its two table tests, 10 of 42 planner tests and the schedule check of
the old manifest. A separate fresh generation and certification succeeded, and its output
left all 320 old trace slots and 5,376 committed selections unchanged. Verifier tests that
hard-code the trace-set roles, manifest rows and session ID list also failed. Separate the inputs before search. Filtering finished rows cannot undo a different
choice of tail.

Pass an immutable ordered catalogue explicitly to every generator, checker and search.
Validate byte range, uniqueness across both catalogues, role, and completeness of the
requested grid before use. The caller supplies the candidate list in ascending ID order,
and `Candidates::new` rejects any other order, so generation is deterministic. Keep the
list of requested outputs distinct from the eligible sources and tails.

| Consumer | Required input and behavior |
|---|---|
| `crates/binary-jolt-planner/src/search.rs::parameter_sets`, `crates/binary-jolt-planner/src/search.rs::trace_parameter_sets` | Enumerate the supplied definitions, then filter by trace role where required. Never probe all byte values to discover candidates. |
| `crates/binary-jolt-planner/src/search.rs::jobs`, `crates/binary-jolt-planner/src/search.rs::generate` | Build jobs from the selected catalogue and its size domains. Keep legacy static, snapshot and auxiliary pricing jobs in the legacy run. |
| `crates/binary-jolt-planner/src/join.rs::committed_openings`, `crates/binary-jolt-planner/src/join.rs::select`, `crates/binary-jolt-planner/src/join.rs::trace_sources` | Pass ordered trace sources and tails explicitly through all three calls. Try the configured source first. For clear set `5`, fix the source and still search all legacy trace tails. Preserve compatibility checks, prices and tie order. |
| `crates/binary-jolt-verifier/src/bitz/auxiliary/mod.rs::parameter_set` | Supply the ordered legacy IDs `[1,2,3,4,7,8,9,10]` for rate logs `[1,2,3,4,5,6,7,8]`. Require shrink `1` and the requested rate. Return `AuxError::Rate` if absent. Never stop at the first ID gap. Supply ZK rates separately. |
| `crates/binary-jolt-planner/src/bin/gen_whir_schedules.rs::main`, `crates/binary-jolt-planner/src/catalogue/generators.rs::whir`, `crates/binary-jolt-planner/src/certificate.rs::check` | Use the same selected list for manifest parsing, expected jobs, row counts, certification, reports and drift checks. Pass it through sweeps and grinding reports too. |
| `crates/binary-jolt-planner/src/rust_table.rs::johnson_tables`, `crates/binary-jolt-planner/src/rust_table.rs::johnson_trace_text`, `crates/binary-jolt-planner/src/rust_table/committed.rs::johnson_committed_text` | Render each catalogue separately. Preserve legacy indexing and empty slots. Static and snapshot choices have no set key, so keep their old tables intact and emit any ZK choices separately. |
| `crates/binary-jolt-lean-gen/src/whir.rs::render_tables` | Enumerate the explicit legacy catalogue. Check its trace and auxiliary roles and emit only its trace schedules. Check global uniqueness separately downstream against both lists, even for sets omitted from Lean. Generate ZK registrations, schedules and transcript data separately. |

**Component map.** Before routing any ZK row, including under the experimental
policy, publish the actual S7 component IDs with the generated ZK manifest, tables
and admission projection, and the shape fields of each schedule record. Before the
release entry accepts a proof body for the row, publish the resource fields too, as
S3's two tiers require. The experimental entry, which serves tests, reads and verifies
the whole body without them. Use [S3, Catalogue and certification](zk-whir.md#catalogue-and-certification)
for the required records and [S3, BitZ and source selection](zk-whir.md#bitz-and-source-selection)
for applicable sources. Index by admitted trace set, row, role, public
geometry and scheduled commitment site, including source and level.
For each opening return one checked byte ID and its complete S3 schedule record per site,
including implicit transitions. Check global uniqueness of definitions,
role eligibility and the static key's fixed entrance. At key creation return
the static component ID, geometry, entrance (width, padding and lane order)
and root. Require exact equality of these fields at every size and horizon.
For an opening, complete the mapping with the static query mode and count
from that opening row. S3 selects them with the rest of the schedule and
they may differ between rows for the same key. Verify that every
reachable site resolves exactly once and the generated projection matches.
Reject absent, ambiguous, stale or incompatible mappings before parsing
commitments. Only standalone frames transmit a component ID. Keep the
admitted trace ID in session preimages. The synthetic IDs below allocate
no component.

Pass the relative counts and ordered inputs from
[S2, Public layout and private coordinates](zk-pads-and-residual.md#public-layout-and-private-coordinates),
[S4, Shape columns and check order](zk-hidden-shape.md#shape-columns-and-check-order)
and [S5, Integer pads](zk-bitz.md#integer-pads) to
[S3, Public layout and one offset function](zk-whir.md#public-layout-and-one-offset-function).
Require its complete checked map, including integer storage, contiguous
logical ranges, final alignment, zero fill and verifier padding checks. Reject overflow or no fit before
allocation. Use [S3, Sizing and schedule selection](zk-whir.md#sizing-and-schedule-selection)
for the owner's V1 trace floor, physical lifts for other sources, smallest
feasible fit and tie rule. Preserve logical dimensions and placement.
Keep pads and masks small. Allow doubling a one-sheet trace only for
approved measured exceptions.

Reject a private level that opens every leaf. Check every size, including
joins, small advice and auxiliary inputs and later boundary and certificate
commitments (P6 and P9, unreviewed outside analysis). Enforce the minimum
fold width and rounded per-lane seed allocation from
[S3, Lane geometry and encoding](zk-whir.md#lane-geometry-and-encoding)
and its dedicated sample coordinates at every private level (P2 and P9,
unreviewed outside analysis). Reject a short allocation even if the overall
codeword has spare space.

Refresh the source hashes tracked by
`crates/binary-jolt-planner/src/catalogue/manifest.rs::SOURCES` in
`crates/binary-jolt-planner/data/binary-jolt-verifier-data-manifest.json` when the
admission code changes, even if every generated clear schedule stays fixed. Keep clear
artifact hashes distinct from source hashes. Include new generated artifacts in the
epoch inventory.

#### Sessions and transcript domains

**Primitive encodings.** Concatenate fields in written order. `W(x)` means LE64,
`W(a,b,...)` the concatenation of those words, and `P(x)` means `W(len(x)) || x`
followed by the minimum zero fill to a multiple of eight. Use
`crates/binary-jolt-verifier/src/transcript/session.rs::PaddedBytes` with checked
length arithmetic. All lengths count bytes unless specified. Fixed-width values
have no length or padding. Booleans are words 0 or 1. `F` is the raw 16-byte
little-endian polynomial-basis field encoding. Use `H` for the admitted suite's
32-byte digest. `D(x)` is the literal ASCII `binary-jolt/zk/` followed by the
listed suffix `x` and `/v1`, with no length or terminator. `Tag(x) = P(D(x))`.
Main implements this framing as `crates/binary-jolt-verifier/src/transcript/tag.rs::tag` over
`crates/binary-jolt-transcript/src/event.rs::domain`.
Compare a derived value against any copy on the wire before using it. Reject any
range error, unknown discriminant, unexpected field or noncanonical fill.

**Session registry.** Use the first 32 bytes of SHAKE128 on

`D(purpose) || LE32(1) || W(suite_word, profile_word, mode_word, trace_set_id)`.

Use SHA3-256 = 0 or Keccak-256 = 1 from
`crates/binary-jolt-verifier/src/hash_suite.rs::HashSuite::session_word`, the add-on
mask plus one from `crates/binary-jolt-arith/src/configuration.rs::Configuration::profile_word`
and public = 0 or committed = 1 from
`crates/binary-jolt-verifier/src/transcript/session.rs::ProgramMode`. Descriptor
mode masks are 1 and 2. Widen the admitted trace ID to a little-endian `u64`,
even in a component session. The backend and catalogue size are absent, as in
`crates/binary-jolt-verifier/src/transcript/session.rs::Identity::write_preimage`
(widths computed from source). The registration binds the backend. Use these
suffixes exactly. The role codes extend the existing execution codes of
`crates/binary-jolt-verifier/src/continuation.rs::Role` only in the ZK registry.

| Purpose | Role code | Domain suffix | Availability |
|---|---|---|---|
| Single execution | 0 | `transcript` | V1 |
| Static key | 5 | `static-key` | V1 committed |
| Advice commitment | 6 | `advice-commit` | V1 advised |
| First, Middle, Last | 1, 2, 3 | `first`, `middle`, `last` respectively | Later |
| Last node | 4 | `last-node` | Later |
| Boundary object | 7 | `boundary` | Later |
| Certificate commitment | 8 | `cut-commit` | Later |
| Cut equality | 9 | `cut-equality` | Later |

The duplex absorbs the identifier, then the instance below, then scheduled events.
Never absorb the ASCII session preimage itself. Apply root spacing while absorbing,
including inside instances. It does not change wire bytes, hash preimages or length
words. Preserve all clear domains, instances and identity inputs. In particular
`crates/binary-jolt-verifier/src/transcript.rs::static_descriptor_session` uses
committed set 1 with the registered configuration and suite for a clear key, and the
`static-key` purpose with the admitted trace set for a ZK key. Clear snapshots and
advice keep their fixed committed RV64I SHA3-256 identities at sets 1 and 3
respectively. No catalogue growth changes any old preimage.

**Inputs and maxima.** Let `R` be the admitted registration digest and `K` the
trusted program digest or checked key digest. The following definitions specify the
actual bytes before spacing. Derive all words from checked inputs, except for the
explicit wire fields above. No string below denotes a field name to absorb. The sections on events,
reserved formats and root spacing complete the session encoders.

- `S = W(log_T, log_K_bytecode, log_ram, lowest_address, entry_pc) || L ||
  P(inputs) || P(outputs) || W(panic) || K`. Use the 18 words `L` in
  `crates/binary-jolt-verifier/src/transcript.rs::memory_layout_words` order, as in
  `crates/binary-jolt-verifier/src/transcript.rs::statement_instance`. Bound each
  public byte string by both its layout maximum and the admitted statement cap.
  Check every dimension, address and layout word against the program and row.
- `V = W(n) || concat W(id + (capacity << 8))` in header order. Use the length
  and capacity words of `crates/binary-jolt-arith/src/family/capacity/entries.rs::StatementWords`
  with no live-count words. No outer `P`. Limit n to the enabled record types
  and the byte range. The zero-knowledge entry checks n as soon as it reads it, so a count above the number of enabled types fails with `Declarations` before the reader looks for an identifier; a clear proof keeps its first error. Check the positive u32 capacities before widening.
- `c` is the guest advice convention. Use 0 for no advice, 1 for raw bytes and
  2 for framed bytes version 1. Reserve 3 exclusively for the set-131 last-node
  wrapper, including its key, static session and advice metadata. The trusted
  registration of `(R,K)` must contain
  exactly one matching convention for every advised key. Reject missing, conflicting
  or unknown declarations and replay of the same key under another convention.
  Apply [S4, Private halt and advice](zk-hidden-shape.md#private-halt-and-advice)
  for each convention's prefix, including the full-capacity root wrapper.
  Require a crossed-convention rejection fixture before enabling framed guests.
- `A` is the layout's maximum untrusted advice size. Derive the start word and
  logical word exponent by `crates/binary-jolt-verifier/src/advice/mod.rs::AdviceRegion::new`
  with capacity as its size argument. Apply the row cap, alignment and rounding
  checks, then S3's physical padding independently. Use
  `M = W(1,2,1,advice_set,log_words,start_word,A,c)` for version, untrusted role,
  little-endian packed words, component ID, logical size, start, capacity and convention.
  Never append the actual length slot of
  `crates/binary-jolt-verifier/src/advice/mod.rs::AdviceRegion::metadata`.
- `J(j) = commitment_nonce || W(component_set) || root || answers` is the
  transcript form of an already completed independent identity. Its width is
  `56 + 16s`. The receiver validates the wire prefix before widening the set.
  `Q` is the two public predicates defined below for flat or recursive base
  statements. For an ordinary Single and the outer guest's own statement Q is
  empty. `N = 1` outside a flat package. Require `1 ≤ N ≤ n_max` and check the
  horizon against both caller and row when advised. An advised Single can
  declare a larger horizon than its actual count. The outer guest's own
  horizon is one. Bare proofs have no horizon field.

**Active sessions.** Append the standalone commitment frame from
[Epoch rule and decoding order](#epoch-rule-and-decoding-order) at each new
commitment below. For an already completed identity absorb J without
repeating the sample draws in the consuming session.

1. Static instance = `W(1) || R || W(c) || static_words ||
   program_digest`. The first word is the envelope version from
   `crates/binary-jolt-verifier/src/admission/descriptor/mod.rs::ENVELOPE_VERSION`.
   Use the eight words in
   `crates/binary-jolt-verifier/src/key/staged.rs::static_session`,
   including the final static row exponent. Append the static commitment as above.
   Replay this before computing K. The key convention byte must agree with scope.
2. Advice instance = `advice_nonce || R || K || M`. Commit once, complete its
   sample answers and verify that identity before the genesis opening. Bind a
   fresh identity even for identical advice. For advised executions recompute

   `E = H(Tag(common) || R || S || V || Q || W(N,n_max) || M || J(advice))`.

   This is the common execution digest, also the run binding for flat proofs.
   It includes neither a chunk index nor any cut, seal or claimed advice length.
   Reject a different carried digest. The zero-knowledge entry rejects it as `crates/binary-jolt-verifier/src/advice/execution.rs::AdvisedExecutionError::Binding`. In E, `n_max` is the horizon that the advised header declares, and the `advice_set` of M is the component set of the advice commitment, which J also carries. Define `Ablock = E || M || J(advice)`.
   On a bare path omit the entire block, including E. No presence byte is needed.
3. Execution instance = `proof_nonce || W(8,role) || S || W(c) || Q || cuts ||
   native_R || V || integer_R || B || Ablock`. For configurations without
   integer extensions, `native_R = R` and `integer_R` is empty. For M or
   Xbigint interchange those two fields. In `W(8,role)`, 8 is the kind byte of the execution header, and `role` is the session role code. For a Single, S takes `log_T` and `log_ram` from the header and the other dimensions from the program metadata. `B` is the model block below. The
   `cuts` field is empty except in a flat package. The common statement S uses
   genesis data throughout the run. These positions preserve the relative order
   of `crates/binary-jolt-verifier/src/bitz/placement.rs::commit_preamble` and
   `crates/binary-jolt-verifier/src/verifier/commitments.rs::bind_trace`.
   Bind placement and model before advice, then append the trace commitment.
   Complete all its answers before prime selection or stage challenges.

#### BitZ execution model

Use the cap and terminal rule of [S5, Planner and admission](zk-bitz.md#planner-and-admission)
for the selected configuration. There is one provisional Xbigint cap. Reprice S5's
[offline replay population](zk-bitz.md#offline-replay-population) before enabling that model on set 128. Reserve `D(bitz/m)` for M
without Xbigint and `D(bitz/xbigint)` whenever Xbigint is enabled. A changed
released cap or terminal rule requires a new label and set. The same rules apply
to a future role's own set. Do not allocate an alternative model for the one-column minimum below.

The row fixes the model. The positive integer reservations alone select the tag
and arithmetic. Ignore unrelated add-ons. A dash rejects disabled classes as
`DomainError::Declarations`. Each other entry gives the model and tag code.

| Enabled integer extensions | Neither reserved | M only | Xbigint only | Both |
|---|---|---|---|---|
| Neither | none / 0 | - | - | - |
| M | m / 0 | m / 1 | - | - |
| Xbigint | xbigint / 0 | - | xbigint / 2 | - |
| Both | xbigint / 0 | xbigint / 1 | xbigint / 2 | xbigint / 3 |

For no model, B is empty. For either model, let `t` be the code, and `U` the
subsequence of integer reservations encoded like V with its own count. Define

`placement = H(Tag(placement) || R || W(placement_rule_version,log_T,log_ram,t) || V || U)`

`B = Tag(p7) || placement || Tag(bitz/model) || W(terminal_columns,cap,t)`.

Substitute `m` or `xbigint` for `model`. Write `terminal_columns = 1`, the one terminal column of S5, and `cap` as 262,144 for m and 160,000 for xbigint. Write `placement_rule_version` as `crates/binary-jolt-arith/src/family/planner.rs::PLACEMENT_RULE_VERSION`, and `log_ram` as the header's `log_ram` byte. This digest commits to the complete
public inputs for deterministic record placement under the registered rule. Use
the checked capacity-only layout required by [S4, Admission and header](zk-hidden-shape.md#admission-and-header).
For empty integer placement use `U = W(0)` even when binary classes are present.
Code 0 skips all arithmetic events. Nonzero codes run S5 even with no live
records. Never select the clear live-count-dependent placement tag. Check the
registration and exact named model in every pinned recipe and cache key.

- Extend `crates/binary-jolt-verifier/src/bitz/plan/version.rs::BitzVersion::check_execution_model`
  to check exact named models. Merely editing a clear budget triggers
  `PlanError::FrontierVersion`. Filter for terminal column log zero **before** final
  pruning in `crates/binary-jolt-verifier/src/bitz/plan/schedule/generate.rs::prune_bucket`.
  Generate and check a distinct ZK frontier, the table of candidate chains remaining
  after pruning. Filtering the clear winners can discard all valid ZK candidates.
- Include the model identity, terminal rule and budget in the key alongside the full
  request and version at
  `crates/binary-jolt-verifier/src/bitz/plan/schedule.rs::ScheduleRequest::plan`.
  Partition the price cache and the cut planner's
  `crates/binary-jolt-verifier/src/bitz/plan/schedule/cut.rs::BigintFrontier` by the
  same identity. Never reuse a clear cached success or failure for ZK.
- Check the complete capacity vector against the record law, placement and work cap.
  Use checked arithmetic. Reject an unschedulable declaration before the body. A trace
  size limit alone cannot account for the separate spans priced by
  `crates/binary-jolt-verifier/src/bitz/plan/frontend.rs::multiplications`.

Use the one-column minimum of 136,682 work units only in the offline selector replay.
[S5, Offline replay population](zk-bitz.md#offline-replay-population) defines the replayed
capacity vectors and the minimum's basis. Reject one unit below it in that replay. Do not
use it in the production registry or transcript.

#### Events, randomness and grinding

**Body grammar.** Expand the public schedule using
[S2, Order of events](zk-pads-and-residual.md#order-of-events),
[S4, Shape columns and check order](zk-hidden-shape.md#shape-columns-and-check-order)
and [S5, Commitments and draws](zk-bitz.md#commitments-and-draws).
They decide the event inventories, dependencies and supports. Number expanded
events from zero per session, including skipped actions. Retries consume
windows within their original event and never shift later ordinals. The plan
determines each width and event. Never transmit or absorb a stage index, count
or vector length. Expand each event into the explicit absorbs below.
Use each **absorb-only** tag once at its listed event. For stage blocks
insert it before the first event and any associated grind. The opening
tag belongs to the target codec in [Opening sites](#opening-sites).

| Suffix for Tag | First event |
|---|---|
| `prime-residual` | First S5 prime residual round |
| `sparse` | S5 sparse prologue, even if its difficulty is zero |
| `shape` | S4 private endpoint vector |
| `intermediates` | S2 intermediate block, even when empty |
| `binary-residual` | S2 residual mask sum |
| `opening` | S3's public target vector, at its scheduled absorb |

**Stage frames.** Let `L(x)` mean two absorbs, `W(1)` then `P(x)` for
literal label bytes x. Let `F2(v)` mean two absorbs, `W(2)` then v's
16 bytes. For a vector apply F2 separately to every element. A new
labelled vector `New(x,V)` takes one `L(D(x))` for the vector and one
F2 per element of V. Frames, labels and block tags are transcript-only.
A block tag and a vector label are distinct absorbs. Apply the block tag
first when both occur at the same site.

| Event | Wire | Absorbs |
|---|---|---|
| Inherited positional stage send | Encoded vector | Same raw fields |
| Wrapper binding | None | `L(binary-jolt-keccak-wrapper-v1)`, then each raw public instance F |
| Native GKR label | None | `L(binary-jolt-keccak-gkr-v1)` |
| Native public observation | None | F2 per shape, depth or repeated output value from S2 |
| Native GKR message, including standalone round | Encoded vector | F2 per transmitted field |
| Shared BitZ and Keccak round | One joint compressed vector | Raw joint vector once at the inner recorder |
| ZK-only stage send | Encoded vector | `New(stage-send,V)` for each nonempty send V |
| Other S2 public observation | None | Public typed payload in its inherited codec |
| Skip or reused handle | None | None |

The wrapper binds its own instance in
`crates/binary-jolt-keccak/src/wrapper.rs::PermutationStatement::bind`.
Preserve the label and field calls of
`crates/binary-jolt-keccak/src/wrapper.rs::Adapter::observe_label` and
`crates/binary-jolt-keccak/src/wrapper.rs::Adapter::observe`.
Use [S2, Order of events](zk-pads-and-residual.md#order-of-events) for public
expressions and aliases. Partition sends outside the adapter keep their own
positional encoding. At a shared layer preserve the native product and
terminal frames from `crates/binary-jolt-keccak-gkr/src/schedule.rs::gkr_phases_with_ticks`.
Bind the joint round at
`crates/binary-jolt-prover/src/bitz/exponent/wire.rs::TickRecorder::absorb_round_with_encoding`.
The later write and second member produce no further absorb, grind or draw.

Classify by the scheduled message, even when its fields are masked or its
capacity changes. Preserve the clear codec for replacements at a clear
site. Use `stage-send` for additions with no clear site. All fields the
supplier sends together at one step form one vector in its lane order.
Count one event ordinal, absorb one label and frame each field separately.
Never split a step into scalar sends or combine successive steps. An empty
vector sends nothing and takes no label. Keep any scheduled skip and
absorb-only block tag. Commitment and opening events have their own tables.

The following widths count transmitted fields per new event. The supplier
determines which steps occur. A wider vector at an inherited site still
uses that site's frame. The intermediate block takes the next expanded
event ordinal `o` after the stage tape, and integer event `k` of
[S5, Integer pads](zk-bitz.md#integer-pads) takes `o+1+k`.

| Event | Width | Supplier |
|---|---|---|
| Intermediate block | Number of reserved intermediate slots | [S2, Intermediate products](zk-pads-and-residual.md#intermediate-products) |
| Binary residual mask sum, each round, endpoint | 1, compressed degree `d`, 3 respectively | [S2, One residual zero-check](zk-pads-and-residual.md#one-residual-zero-check) |
| Added terminal reads at a separate step | Number of new private reads after alias removal | [S4, Public weights and hidden products](zk-hidden-shape.md#public-weights-and-hidden-products) |
| Register vector | Number of present sides | [S4, Shape columns and check order](zk-hidden-shape.md#shape-columns-and-check-order) |
| Shape endpoint | Incoming PC bit count if present, plus the lengths of `f` and `h`, plus one for an outgoing edge or, on Single, one for `p(r_3)` | [S4, Shape columns and check order](zk-hidden-shape.md#shape-columns-and-check-order) |
| Each new host round | Host's individual degree | [S4, Shape columns and check order](zk-hidden-shape.md#shape-columns-and-check-order) |
| Each nonempty host exit | Number of private terminal lanes after excluding public values and reuses | [S4, Shape columns and check order](zk-hidden-shape.md#shape-columns-and-check-order) |
| New Keccak output observation per boundary batch | Number of packed output words sent together | [S4, Shape columns and check order](zk-hidden-shape.md#shape-columns-and-check-order) and [S2, Order of events](zk-pads-and-residual.md#order-of-events) |
| Each prime residual round, endpoint before the batch draw | 2 per round, 2 at the endpoint | [S5, Prime-field events](zk-bitz.md#prime-field-events) |
| Each new multisource split | Number of pieces in the split | [S5, Committed quotient and binary opening](zk-bitz.md#committed-quotient-and-binary-opening) |
| Each cut equality evaluation | 1 | [S6, Opening schedule and cut certificate](zk-continuations.md#opening-schedule-and-cut-certificate) |

Use F for binary lanes and 16-byte little-endian canonical residues strictly
below q for prime lanes. Reject noncanonical residues before absorption.
Frame the exact transmitted values after compression and padding, including
structural zeros. A width-k send costs `16k` wire bytes before grinding.
Each scheduled positive site adds eight.
Count inline C and all S3 opening bytes separately, counting no tag or spacing
fill on the wire. For the planner replay every actual absorb and squeeze including
discarded windows on the submitted branch. Supply that byte and permutation trace
to [S5, Planner and admission](zk-bitz.md#planner-and-admission).

One fresh additive pad per sent stage field and one residual zero-check apply
to **binary** stage sends only. For prime sends import
[S5, Integer pads](zk-bitz.md#integer-pads) and
[The prime-field residual](zk-bitz.md#the-prime-field-residual), including
the widened integer pads (P6, unreviewed outside analysis), modular reduction
and the scaled endpoints. Never add a second offset. Use
[S5, Prime-field events](zk-bitz.md#prime-field-events) for all
post-selection retry limits and supports. A window is 40 squeezed bytes as a
little-endian unsigned integer (`w = 320`, as in the book's Transcript chapter).
Use S5 rejection before reduction. Reject a plan unless `w − b ≥ 128`.
Use [S5, Prime selection and retries](zk-bitz.md#prime-selection-and-retries)
for projection, candidate and base draws, raw caps and meter rollback. Preserve
its existing 16-byte little-endian sampler draws. Never send or absorb q.

Use consecutive F windows for binary draws, including the packed position
batches in [Opening sites](#opening-sites). Follow
[S2, Challenges and grinding](zk-pads-and-residual.md#challenges-and-grinding)
and [S5, Committed quotient and binary opening](zk-bitz.md#committed-quotient-and-binary-opening)
for sites and exceptions. For S4 use one schedule difficulty before each nonempty
initial host draw group and before each round challenge. No grind for a reused
draw. In both residuals enforce the respective cover exclusions of zero and one
(P6, unreviewed outside analysis). Consume rejected windows without tags, messages or
another grind. Propagate the specified typed exhaustion. Never restart a proof.

Use standalone `C(auxiliary)` at the site in
[S5, Commitments and draws](zk-bitz.md#commitments-and-draws).
Submit [S2's opening list](zk-pads-and-residual.md#opening-contract) once,
or [S6's cut equations](zk-continuations.md#opening-schedule-and-cut-certificate)
for a certificate. Reject pending residuals and missing, duplicate or
unused opening obligations before acceptance or seal generation.

#### Opening sites

Use [S3, Opening event order](zk-whir.md#opening-event-order) for traversal,
multiplicities and grinding sites. Import the ordered sources from
[S3, BitZ and source selection](zk-whir.md#bitz-and-source-selection). The following table is a codec lookup, independent
of traversal order. Require an ordered record with draw supports and
retry limits for every source under
[S3, Catalogue and certification](zk-whir.md#catalogue-and-certification).
Use [Checked equations and packing](zk-whir.md#checked-equations-and-packing)
for padding, targets, joint batching and packing,
[Affine opening at a private level](zk-whir.md#affine-opening-at-a-private-level)
and [Joint entrance for several sources](zk-whir.md#joint-entrance-for-several-sources)
for entries and transitions, and [Affine base case and closing](zk-whir.md#affine-base-case-and-closing)
for the last level. Use [Leaves, commitments and sessions](zk-whir.md#leaves-commitments-and-sessions)
for sample exchanges and the restricted draw limit. Require the same traversal for the counter,
prover and verifier. Reject a missing site or conflicting record.

Each raw field occupies one F. A draw consumes one consecutive F window per
coordinate unless the position rule applies. A dash means no operation.
Only rows with an explicit label or frame add one. At each S3 grind site
use the nonce row once at the scheduled difficulty. No other row implies
a nonce. Derived weights and powers consume no windows.

| Site | Wire | Absorb | Squeeze |
|---|---|---|---|
| Affine fold record, including shared | Raw record | Same raw fields once | - |
| Base scalar pair | Raw pair | `New(base-scalars,V)` on the pair | - |
| Base vector and carry | Raw vector and scalar | `New(base-vector,V)` on the vector including its carry | - |
| Closing round | Raw record | Same raw fields | - |
| Entry coefficients, fold pair or closing challenge | - | - | F per requested scalar |
| Joint weights or padding point | - | - | F per coordinate, no bytes for an empty point |
| Mask claim | Raw scalar | `New(level-mask,V)` on that scalar | - |
| Nonce, positive difficulty only | W | Same W | Eight check bytes |
| Packing challenges | - | - | F per scalar |
| Packing messages | Raw fields | `New(pack-u,V)` on U, `New(pack-a,V)` on A at their respective sites | - |
| Path hints | Leaf payloads and sibling hashes | - | - |
| Position batch | - | - | `ceil(4Q/16)` whole F challenges. Keep the first `4Q` bytes and discard the tail. |
| Public targets | - | `Tag(opening)` once and raw F per target including derived values and zeros | - |
| Restricted base pair | - | - | F per entry of each complete candidate |
| Root, overflow or answers | Applicable commitment table | Same table | - |
| Sample points or matrix | - | - | F per point or matrix entry, including each rejected matrix |
| Terminal overflow | Raw fields | Same raw fields | - |

The public targets follow `Tag(opening)` as one message of raw fields in list
order, which absorbs the same bytes as one absorb per target.

For a rejected candidate consume the entire prescribed window group without
another grind or intervening absorb. Abort at S3's limit. This covers sample
matrices, restricted entry coefficients and base pairs (P2 and P6,
unreviewed outside analysis). Keep S3's point draws on a matrix retry.

**Positions.** Clear and ZK routes use the same rule. For Q sampled positions,
`crates/binary-jolt-verifier/src/whir/challenge.rs::draw_positions` checks
the product `4Q` and fills that many bytes through
`crates/binary-jolt-verifier/src/commitment.rs::squeeze_bytes`. The helper
draws `ceil(4Q/16)` whole 16-byte challenges, copies the first `4Q` bytes
and discards the unused tail of the last challenge. Read the buffer as Q
little-endian 32-bit words and apply the projection in `draw_positions`.
The next draw starts at a fresh challenge. An exhaustive public source
takes no window.

**Path hints.** Write the raw lane fields at each distinct position in
ascending order, followed by the raw 32-byte sibling digests in
`crates/binary-jolt-verifier/src/whir/merkle.rs::sibling_indices` order.
The plan and positions determine both counts. Send no positions, counts,
indices, reconstructed final mask evaluation or alignment. Reject missing
or surplus data. Never absorb any hint. Use
[S3, Bytes, replay and grinding](zk-whir.md#bytes-replay-and-grinding)
for expected path lengths, ceilings and verifier work.

Check every typed equation locally against the plan, including its
sources, ranges, terms and target. Absorb the derived target vector
without transmitting it. Only S3's finalizer may draw the joint weights,
once per list. Require its completion token before acceptance.

For a scheduled proof sum the aligned header length, each inline C, the
widths of distinct stage sends, each transition frame, the other opening
messages and paths, and every positive nonce site. Exclude overflow and
answers already counted in a frame. Count shared rounds once. Use S3's
expected closing price for S5 comparisons and its maximum for admission. For a package add its
envelope, directories, chunks and cut records including their equality bodies.
Check the resulting bounds against the row before reading variable data.

#### Seed streams and grinding

**Seed streams.** Take a fresh secret 32-byte uniform seed by value per proving
invocation. A flat invocation covers its package. Never put this seed on the wire.
For output of length l bytes take the first l bytes of SHAKE256 on

`Tag(seed) || seed || R || W(role,index,side,object,lane,level,event,slot) || Tag(stream)`.

Main implements these streams as `crates/binary-jolt-zk-prover/src/seed.rs::Streams`.
Use the session role code above, zero-based chunk index or positive cut
index, and the side and object codes under Root spacing and private leaves.
Use zero for inapplicable indices. Count from zero within each session.

- A **send** uses its expanded event ordinal e. Count each event on
  the merged stage tape once, including skips and local boundary events. The slot is the vector element index. A label,
  frame, grind or retry inside an event adds no ordinal. Set lane, level,
  side and object to zero except for the equality rule below.
- A **tree** uses commitment ordinal c in the event word. Count only new
  roots in the creating session, including transition roots. A replayed
  identity adds no root to this counter. Never substitute e for c. Use the
  creating session's role and index, the tree's side and object, and the
  level of the scheduled root. Number standalone levels from zero and
  advance one level per transition, including a synchronized join.
- The stream suffix separates the two ordinal spaces. Allocate each
  tuple once. Replaying an identity reuses its original bytes. Use
  [S3, Public layout and one offset function](zk-whir.md#public-layout-and-one-offset-function)
  for placement and [Lane geometry and encoding](zk-whir.md#lane-geometry-and-encoding)
  for the exact ranges. Never replace a carried value with a new draw.

| Suffix | Output |
|---|---|
| `proof-nonce` | Fresh public 16 bytes per execution, cut equality proof and independent private commitment. Use the corresponding session role. |
| `binary-send`, `intermediate` | One F per stage or intermediate lane |
| `binary-mask`, `cover-a`, `cover-b`, `target-pad` | One F per S2 cell in its local order |
| `integer-pad` | S5 width rounded up to bytes, low bits first. Discard unused high bits. |
| `state-salt` | Secret salt for the hash variant of one cut, shared by its two sides |
| `bridge` | One F per random packing cell. Use the trace or certificate tree, lane zero, slot 0 through 127 only. |
| `opening-mask` | One F per ordinary mask cell. Lane is the source lane, slot is the row within its mask block. |
| `boundary-mask-cut` | One F per second boundary mask cell, with the same lane and relative row convention. |
| `sample-mask` | One F per sample pad. Use lane zero and the pad's index across the entire level as slot. |
| `lane-seed` | One F per seed cell, including rounding. Use its lane and relative row in the seed block. |
| `base-mask` | One F per coefficient of S3's independent last-tree vector `m_star`. Use lane zero and coefficient index as slot. |

For `binary-mask`, `cover-a`, `cover-b` and `target-pad` use the execution
role and index with only the relative slot varying. The slot restarts at
zero in each of these four streams. For `bridge` use
[S3, Checked equations and packing](zk-whir.md#checked-equations-and-packing).
Slots 0 through 126 supply the independent t values and slot 127 supplies
`r_b`. S3 derives cell 129 as `b_b = r_b²`. Assign no slot to this cell
or to the implicit `t_0`. Reject a request for bridge slot 128.

Use [S3, Leaves, commitments and sessions](zk-whir.md#leaves-commitments-and-sessions)
for the base mask extent, including on a one-level tree (P2 and P9,
unreviewed outside analysis). For tree role r, index i, side s, object j, last
level h and commitment c, use `W(r,i,s,j,0,h,c,t)` with `base-mask`
for coefficient t. The extra mask lane is separate from every ordinary
lane's mask and seed rows.

For [S3, Flat continuations and a later root, Two permits](zk-whir.md#flat-continuations-and-a-later-root)
create both blocks at the original boundary commitment. In that session
use `W(7,i,s,j,u,0,0,t)` for lane u and relative row t. Its standalone
root is commitment zero. Use `opening-mask` for the local block and
`boundary-mask-cut` for the second. The adjacent chunk consumes the first
under its own role, and cut equality (role 9, index i) consumes the second.
Neither opening creates a replacement block. Later trees use the session
that creates each new root. Joint coverage still requires P2, P7 and P9.

For a proof or commitment nonce set lane, level, event and slot to zero.
Set side and object to zero except for boundary commitment sessions, which use
their side and object. For the shared state salt use `W(7,i,0,2,0,0,0,0)`.
For equality pads use `binary-send` with role 9, cut index i, side, object,
the zero-based S6 equality send ordinal as event and all other indices zero.
The execution, commitment and certificate nonces start their instances before
any squeeze. No nonce is a seed. Replaying a supplied seed is
a test operation only. P6 must justify this derivation and the fresh nonce rule
(unreviewed outside analysis).

**Grinding.** Keep the clear least-nonce rule (P6, unreviewed outside analysis).
A zero difficulty has no bytes or check squeeze. For positive g, CPU and every
accelerator return the least successful candidate from zero below
`crates/binary-jolt-keccak/src/nonce.rs::GrindBits::nonce_bound`.
Write and absorb its W, then squeeze eight bytes. The low g bits of that
little-endian word must vanish. Continue squeezing for the guarded draw. The
verifier checks the submitted branch, including the bound, without repeating
the search. Apply S5's projection retry exception only there. Abort on exhaustion.

#### Reserved package and last-node formats

All entries here are disabled in V1. These rules encode
[S6, Part A](zk-continuations.md#part-a-flat-private-continuations),
[Opening schedule and cut certificate](zk-continuations.md#opening-schedule-and-cut-certificate)
and [Part B](zk-continuations.md#part-b-zk-at-the-last-recursion-step).
Use `Q = W(halt_policy) || [W(address)] || W(1)`. Code 0 selects the
panic-selected halt alone and omits the address. Code 1 requires the exact
checked public guest PC. The last word means required nonempty private advice
with no caller pin. Reject any other policy, surplus address or prior identity.
Derive Q from the caller. The package and root public input must match it.

**Package.** The envelope and certificate have distinct magic values outside
the BJPF namespace. Neither can be passed to an execution entry. Let `header0`
be the kind-8 header bytes from R through the last reservation, excluding magic,
epoch, kind and nonce. Use this exact concatenation with no additional alignment.

`BJZP || LE32(1) || header0 || K || Q || LE32(N) || LE32(n_max) ||
E || LE64(A) || I(advice) || chunks_directory || cuts_directory || bodies`.

Require N at least two. Here A is the advice capacity. Each directory entry is `LE32(index) || W(offset,length)`.
Use N chunk entries from 0 followed by N−1 cut entries from 1. Offsets start at
the beginning of bodies. Use the same order for the concatenated slices. The
first offset is zero, every next offset equals the previous end, and the last
end equals the exact body length. Check counts and all products and sums against
machine limits, available bytes, caller cap and certified per-role and aggregate
bounds before slicing or allocating. Reject zero lengths, omissions and duplicates.
Preflight all headers and cut records before any execution body. Require identical
header0, horizon, E, capacity and advice identity in each complete kind-8 chunk.
The cut records are the sole wire copies of the boundary data. Both neighbours
use those same bytes. Verify chunks in index order and check each cut immediately
after the successor. Require exact consumption of all slices and withhold success
until all cuts and chunks pass. Reject an empty last chunk as specified in S6.

**Cut i.** Set variant v to 1 for the hash profile or 2 for the state-table
profile. Use side 1 outgoing and 2 incoming, and object 1 RAM and 2 state.
Set `a = log_ram`. Define `T_i = W(i,a,v) || [state_digest]` and
`P_i = J(outRAM) || [J(outState)] || J(inRAM) || [J(inState)]`.
Include only the digest for v=1 and only the two state identities for v=2.
The wire record is

`BJZC || LE32(1) || R || T_i || wire_pair || certificate_nonce ||
I(cut-commit) || equality_body`.

Create commitments in the written order of `P_i`. In `wire_pair` use I in place
of each J in that expression. Check the trusted directory index,
extent and variant. For the state hash, use
`Keccak-256(Tag(state) || E || W(i) || salt || W(pc,x0,...,x31))` under either
suite. Price the same fresh secret 32-byte salt in both adjacent proofs first.
S6 must measure this candidate before selection. Hiding both uses of a boundary
commitment is part of [S6, P7](zk-continuations.md#p7-proof-owed-for-flat-private-continuations). This is a state commitment salt,
independent of the unsalted leaf construction. The salt and state stay private.

- Boundary instance = `commitment_nonce || R || K || E || T_i ||
  W(side,object,logical_words,bit_coordinates,row_coordinates)`. Use the
  dimensions of S6's logical tables: `2^a` words, `a+6` bit and `a−2` row
  coordinates for RAM, and 64 words, 12 bit and 4 row coordinates for state. Append that object's commitment, including
  all sample exchanges, before using its identity. Keep its original nonce
  for both openings. Use the two precommitted blocks from
  [Seed streams and grinding](#seed-streams-and-grinding). Never add a
  first-level mask commitment in either opening. Create fresh streams
  for the later trees in each consuming session.
- In chunk j, `cuts = W(j,N) || E || concat(T_i || P_i)` for its adjacent
  cuts, input before output. First has only output and Last only input.
  Include the whole pair on each side. Process local requests per S6. The
  export `Req(j,side)` is `W(j,side) || row_point || last_column_coordinate ||
  padded_columns`, all three arrays of F in S6 order and exact dimensions.
  Derive the raw seal using `crates/binary-jolt-verifier/src/continuation.rs::seal`
  after final verification. Never read exports or seals from the package.
- Let `X = R || K || E || T_i || P_i || Req(i−1,1) || Req(i,2) ||
  predecessor_seal || successor_seal`. The independent certificate commitment
  session starts with `commitment_nonce || X` and completes its own C and
  sample exchanges. The equality instance is `certificate_nonce || X ||
  J(cut-commit)`. Require the precommitted boundary masks of
  [S3, Flat continuations and a later root](zk-whir.md#flat-continuations-and-a-later-root).
  Use S6's equality draw schedule.
  Encode S6's point draws and masked evaluations as F, with no transmitted
  points or optional direct evaluation path. Use one independent certificate
  codeword. Never reopen a chunk's pad region.

**Last node.** Use an ordinary kind-8 advised header under set 131. In this
wrapper B denotes S6's public chunk bound. Let
`Base = L || P(inputs) || P(outputs) || W(panic) || Q` use the base guest
layout and caps. Its public input is

`Tag(root-input) || W(4) || root_profile_digest || base_key_digest ||
base_registration || node_key_digest || node_registration || Base ||
W(B,root_advice_capacity)`.

Use the approved digest from Policy and certification with horizon B. The
verifier reconstructs these bytes from the caller and approved keys and
separately pins the last-node key and R.
Require exactly `W(NODE_SUCCESS)` from
`crates/binary-jolt-verifier/src/join/union/output.rs::NODE_SUCCESS` as output
and a false outer panic flag. The base panic is independent. Expose no receipt.

Only the later root uses convention 3. Apply [S4, Shape columns and check order](zk-hidden-shape.md#shape-columns-and-check-order)
for its advice host and [S4, Private halt and advice](zk-hidden-shape.md#private-halt-and-advice)
for the guest's checks. The first word counts base chunks. Let
`N_child` be the private base chunk count, independent of the outer Single.
Use `W(N_child) || P(child_context) || W(branch) || P(active_list)` followed by zeros
to exactly the profile's advice capacity. Branch 1 means Base and 2 Recursive.
Length words exclude all wrapper fill. Check `2 ≤ N_child ≤ B` and every S6 bound.
Use the advised child context from
`crates/binary-jolt-verifier/src/join/group/context.rs::canonical_context`
at horizon B and the ordinary node list codec consumed by
`crates/binary-jolt-keccak/rv-census/aggregator.rs::read_children` and
`crates/binary-jolt-keccak/rv-census/aggregator.rs::verify_framed` inside the
two bounded slices. Require every child to match the branch, and check internal
lengths, ordering, canonical fill and complete consumption. Keep wrapper lengths
private. The root consumes a single proof nonce. Clear children retain their own
formats and do not acquire ZK sessions.

#### Root spacing and private leaves

Enforce the sliding-window bound from [S6, Root spacing](zk-continuations.md#root-spacing).
Let r be its root limit and B its window in bytes. Track zero-based byte
offsets in the current absorb phase, beginning with the session ID.
Count all actual absorbs including prefixes, frames, nonces, instance
bytes, prior fill and every occurrence of a root, even when J repeats it.
Do not count the ASCII session preimage or wire-only fields.

Immediately before a root, let e be its last byte offset without new fill.
If at least r roots have ended in this phase, let h be the r-th most recent
actual root end. Absorb exactly `max(0,h+B−e)` zero bytes, otherwise none.
Absorb the root and record its resulting last offset. Send no fill. Charge
the extra permutations in every session. Reset offsets and history only
on a nonempty squeeze, including a grind check. Separate calls, an empty
squeeze and a full rate block leave the history intact. Check every sliding
window and reject a violating schedule.

For every private tree use the scheduled component hash on
`Tag(leaf) || nonce || W(role,side,object,c,level,position) || leaf_bytes`.
Use the creating session's nonce and the commitment ordinal c above.
Retain the original inputs on replay. Side and object for RAM and state
follow the cut registry. Other object codes are 3 trace, 4 advice,
5 auxiliary, 6 certificate, 7 join and 8 opening mask. A joined tail uses
7, an ordinary successor keeps its predecessor's object. Use side zero
where inapplicable. Position counts from zero in encoded order.
Concatenate the F encodings of the tuple in
[S3, Leaves, commitments and sessions](zk-whir.md#leaves-commitments-and-sessions)
without a count, including the reconstructed component in the final hash
(P2 and P9, unreviewed outside analysis). Use no leaf salts.
The leaf policy depends on P9 (unreviewed outside analysis).

#### Independent codec vectors

These are synthetic codec inputs, not admitted keys, schedules or proofs.
The following lengths, hashes and draws are computed from the encodings above
using the independent [Python duplex](../crates/binary-jolt-verifier/tests/vectors/generate_session_vectors.py).
Use hexadecimal for octets, decimal for word arguments and `xx^n` for n
copies of byte xx. Test fields separately before comparing the final hashes.

**Profile digest probes.** Use descriptor byte `aa` and artifact bytes
`01`, `02`, `03`, `04`, `05`, `SHA3-256(06)`, `07` in order, where
`06` is the single byte of the synthetic P6 record. Check the 216-byte
preimage from [Policy and certification](#policy-and-certification)
before hashing it. The example counts are test inputs only.

| Profile | Actual chunks | Declared horizon | `W(role,variant,horizon)` | SHA3-256 |
|---|---|---|---|---|
| Bare Single | 1 | Absent | `W(0,0,1)` | `b7e8675cca13a9e5386c77eaaad18626f3433250ea062fc80447dd2f9412557c` |
| Advised Single | 1 | 4 | `W(0,0,8)` | `7c8c0dac823f8e75b945f0738c175ba198a9ff5d0bb74ce8d94ab2830e2b9d7b` |
| Hash package | 3 | 6 | `W(10,1,8)` | `066ad82b5fbcdf7fcd6ffdae14d3649d4b84a841b13a186305231835c8576ef1` |
| Last node, B = 16 | 5 base chunks | 1 for outer guest | `W(4,0,16)` | `bb3e405a7d4e479d893dd87e0b84936908aa4dd5dba93db1c6803b4b60b36a1d` |

Changing either declaration of 4 or 6 to 8 preserves the corresponding
digest. Reject 9. Changing only the P6 record must invalidate the approval.

**Session probes.**

For each of the three active purposes use the preimage
`D(purpose) || LE32(1) || W(0,34,1,128)`. This is a committed SHA3-256
configuration with both integer extensions. The public RV64I control uses
`D(transcript) || LE32(1) || W(0,1,0,128)`. Its ID is
`b3a41f1e34851aa078740d4766282de6dbbdf157943174fc213c4f030f1be159`.

| Purpose | Session ID |
|---|---|
| `static-key` | `e4acc1fe299926ccf9d5c157c359b571e5932a30a09abca632718bd92fa22d2d` |
| `advice-commit` | `eeeef29d845b12eebce76578150ceded8ca3e3470d31f69b95f54ed14ea36435` |
| `transcript` | `8fa86f78ba1afa7649f0de5c61680f6745ff0d3ddc3c8bc393b4bd52bc696792` |

Set `R = 11^32`, `K = 22^32` and use K also as a synthetic program digest
in the isolated static test. The proof nonce Z runs from 00 through 0f.
Use the following instance bytes, before appending the new commitment.

- Static = `W(1) || R || W(1) || W(34,0,5,0,0,0,0,5) || K`.
- Advice = `44^16 || R || K || M` where `M = W(1,2,1,128,5,0,256,1)`.
  For reuse set `J = 44^16 || W(128) || 55^32 || 66^16 || 77^16`.
- Single = `Z || W(8,0) || S || W(1) || V || R || B || E || M || J`.
  Set `S = W(12,5,12,0,0) || L || W(0,0,0) || K`. Set the fifth word
  of L to 256 and every other word to zero. Compute E with empty Q and
  `N = n_max = 1`. Use placement rule 1, `U = V`, the indicated tag t
  and S5's provisional Xbigint cap. Record IDs 6 and 19 each reserve one
  record when present. For the mixed header the compact entries including
  the count are `0206010000001301000000`.

| t | V in hex |
|---|---|
| 0 | `0000000000000000` |
| 1 | `01000000000000000601000000000000` |
| 2 | `01000000000000001301000000000000` |
| 3 | `020000000000000006010000000000001301000000000000` |

For t = 3 the placement digest is
`924f820c65392315d53b413f82a9296353a6822d1179abe66fcb8f2e7c3c0c53`
and E is `c8c34c53c81ce957404b0a3a06fc4e89037b5ef63a43bbd701e09afa6d5868d6`.
Start each duplex with its ID. Absorb its instance followed by `W(128)` and
the new root. Use `88^32` for static, `55^32` for advice and `33^32` for
trace. Squeeze one F. The static squeeze is a test probe only. Trusted
static has no production sample. The check hash covers the instance alone.

| Case | Bytes | SHA-256 of instance | First F in squeeze order |
|---|---|---|---|
| Static | 144 | `98772b1e81a0a2b0a1ca7649f630fbd3fb669ae0a151befba35b5236f492fecc` | `1b3e3fbcf27f80d8286c501753421f8f` |
| Advice | 144 | `28ed072ab5b3e65de314d8c77a929466fd23dbec57fcfc51e587e78c7acd64bd` | `bac40bba0e2cfcd38a082bb935dd5eb1` |
| Single 0 | 632 | `9c1535ddee450c576636b6a46cc70ae3dcf151a562948696647afc5de17500e5` | `181090c6de8672d6955464eab55af72a` |
| Single 1 | 640 | `8eb054b6d371369a11887119a5e818eb2c1e8429184c8420a91a422369feefcf` | `5858cd6ed2d0f54736330f64317dab11` |
| Single 2 | 640 | `b1e492ca6fa5b881f626b861d6e80655596550deb2e9cc2ee916c16213742cfa` | `640874c866955a64f11397b2b0a8e203` |
| Single 3 | 648 | `8b33a0976ba9b60b7a3405501db4d168fdf016a508bb3f705e042f179ef3f041` | `0a7d8fb58b243a6e7a645e602a4a646f` |

For Single 3 squeeze again to get `04dcdfbf4846afbc46c2af9a236df7ba`.
For this isolated probe only, bypass the matrix draw and absorb synthetic
answers `99^16 || aa^16`. A test squeeze gives
`5a8a3b0c18d27f8c9da277374cc9b9a7`. Do not add that probe to production.
For the [S6 spacing bound](zk-continuations.md#root-spacing) start a
separate test with bytes 00 through 6f as ID and instance together.
Append roots `01^32`, `02^32`, `03^32` and `04^32`. Expect ends at
143, 175, 207 and 271 after inserting 32 zeros before the fourth root.
Squeeze one F, append `01^32` again and check its end at 31. Squeeze
another F. Expect `62ed8703d0270c686a73092c82d015f6` and
`cae20fc74a39ca06f5a5ba3a58e48b3b` respectively.

- With seed 00 through 1f, the same R, every selector zero and stream
  `proof-nonce`, expect `a2ecd0a0c91e5d21657d76dd61830cef`.
- Start a fresh duplex with synthetic ID 00 through 1f. Absorb `Tag(sparse)`
  and grind at difficulty 3. The least nonce is 5. Its check bytes are
  `b83590be3ba7d871` and the next F is `f6fc8fb64a3fbfe76474431ea7819981`.
  Script failing checks through the bound and require exhaustion.
- In an isolated restricted prime draw with test modulus 17, supply an all-ff
  window followed by all zeros. Expect rejection then 2. Replace the second
  window with all ff and expect `ChallengeExhausted`. For each covered binary
  draw supply F values 0, 1, 2 and expect 2. Supply only zeros through S2's
  limit and require exhaustion. Check consumption and no repeated grind.

**Keccak and shared tick.** Each independent probe below starts with
synthetic session ID 00 through 1f. Write `F(x)` for the raw field with
unsigned word x. Count the verifier's duplex permutations on the submitted
branch, including initialization. The inputs follow
`crates/binary-jolt-transcript/tests/schedule_protocols.rs::framed_round_matches_native_adapter`.

1. Apply the wrapper binding with nine `F(19)` coordinates and the native
   label. Apply F2 to `F(9)`, `F(12)` and 25 zero fields. Before grinding
   the 888 absorbed bytes after the ID have SHA-256
   `75094f368314041800b9b3e596fc0f0fb37f02157ff516e6f94e2c5b77d3b952`.
   At difficulty 4 the least nonce is 3 and the check bytes are
   `d0bb4b4492f938ad`. Squeeze six fields. The first is
   `9eb1cf844c2522e49a9fc9cab63204e1`. Expect eight permutations so far.
2. Continue this synthetic state directly with the first shared tick from
   [S2, Order of events, Separate fixtures](zk-pads-and-residual.md#order-of-events).
   Fill the round vectors with successive raw fields starting at 1 across
   the whole tick. After each vector grind at test difficulty 3 for width
   five or 2 for width three, then squeeze one F. Expect least nonces
   `10,0,18,21,1,3,3,5,3,5,7,2,1,1,2,1,0`. The first draw is
   `9b2d68493cb77cad49704babe57ac6eb` and the last is
   `c35aab0fc976b5b16c1e9280e9a95807`. Expect 25 cumulative permutations.
3. Restart with the same ID. For one ZK-only send of `F(1),F(2)` the
   `stage-send` frame gives next F `bd24012e13194cd9054be6383108789f`.

**Stage vector probes.** Restart with ID 00 through 1f for each row.
Isolate the send at ordinal zero, without earlier block tags or grinding.
Use consecutive small integers as transmitted values in the supplier's
order. Check one label, lane indices zero through width minus one and the next
raw squeeze before any reduction. These probes add no production draws.

| Step | Values | Next window |
|---|---|---|
| S2 binary residual endpoint | 1, 2, 3 | `41828d350d56f2f782d2d5ce34bc042e` |
| S4 advice host exit | 6, 7, 8 | `f93fe8b08b5204ac6e0b22b242200fff` |
| S5 prime residual endpoint | 4, 5 | `1ad7cf613b16248d83ef13908c105f8fa68133cb27f29993f133695391ccf26e44f4f6dbdc43c0af` |

Repeat with an empty exit before the send. Expect unchanged bytes and
draw. Reject a replay that inserts a label between lanes. In the full
fixtures compare each supplier's widths, ordinals and next scheduled draw.

**Opening probes.** Use that same synthetic ID afresh per case. Use zero
difficulty. These short tests isolate cursor movement. Do not add their
probe draws or artificial event adjacencies to S3's production tape.

- For Q = 3 keep `e4a3bd6a324c8e301755773b` from one challenge and
  discard `d40af806`. The next F is `ee98201832ebe4b0bcd84ff261d3ada9`.
  Reading path hints between calls changes neither the cursor nor the draw.
- Run one private sample draw group. In a test adapter advance the duplex
  normally but return an all-zero first matrix to the sampler. Accept the
  next matrix. The next F is `bed57b0e51cbf182ef2cd1f501bfbf10`. Repeat
  with every matrix zero and require exhaustion at S3's limit.
- For a source with one unused span of three cells, invoke its padding
  draw, then the public target codec with one zero target. Expect the
  next F `e709cb559fcde9203f2dc962c2a53d31`. Compare the zero target
  against a separate replay with the actual S3 padding and batching order.

For each transition probe initialize the same ID. Replay standalone trace
C with synthetic ID 128, root `33^32` and answers `F(1),F(2)`. Splice
in one transition using S3's event order. Use root `44^32`, answers
`F(9),F(10)` and consecutive overflow fields starting at `F(3)`. For
the two-level case use three overflow fields. For the joined case use
two private sources contributing three each and one trusted static
source. Use actual sample draws at both roots. Immediately after the
transition take a test position batch of size three. Discard the final
four bytes of its challenge before drawing the probe F.
Hash only the transition's wire bytes with SHA-256.

| Transition | Bytes | Wire hash | First sample point of new root | Position bytes | Next F |
|---|---|---|---|---|---|
| Ordinary | 112 | `e0a494bdf9836adc9779d68df0255d31541b4385512e94b088f1051ac21ab33c` | `88fc212925b991676d7662c42a4b88ac` | `a5eb0b233b94ceba55612d28` | `d1df16d00cc71f717cd1f1f315ceb9df` |
| Joined | 160 | `eb5a3e6f97a31acfaa6bad10a93aa5d463ccc7490bc4ef801db851a21bccb334` | `555765d356c7422c18a145214d9a4984` | `c2802336813b18a80cb05767` | `5c23c3eba398a6a31d0a6bf1607df770` |

**Seed replay.** Use seed 00 through 1f and `R = 11^32`. Concatenate
the 129 bridge cells in S3's packing order for `W(0,0,0,3,0,0,0,t)`,
where t ranges over the assigned slots. Compute the final cell separately
by polynomial squaring in the binary field of
`crates/binary-jolt-isa/src/binary_multiply.rs::gf128_product`. The
SHA-256 of this image is
`3843adb680a66dcc01a858438ef1a5b82ce8cc02eafe07de0821a6a539410ab6`.
Compare every cell with an independent encoder. Require exactly 128
stream calls and reject replacement of the derived square by a fresh cell.

| Use | Stream | Selector words | First field |
|---|---|---|---|
| One-level trace | `base-mask` | `0,0,0,3,0,0,0,0` | `32aaa67960e10410ca1d86589bf52e40` |
| Second and last level of a lone trace | `base-mask` | `0,0,0,3,0,1,1,0` | `1567664203c8e73d4752b696ab0931cc` |
| Outgoing RAM, local opening | `opening-mask` | `7,1,1,1,0,0,0,0` | `c977b3747b85b7ce0c4b147430e2a0d2` |
| Same RAM, certificate opening | `boundary-mask-cut` | `7,1,1,1,0,0,0,0` | `d821085f4746b0b5051e1354f0097153` |

Between the two trace roots replay the synthetic stage tape
`Skip, Send, Skip, Skip, Send` with width one for each send. For `binary-send`
use `W(0,0,0,0,0,0,e,0)`. Expect `deb709a9f8ee4a5beef88187d28b1f33`
at e = 1 and `f317b67e0b4594fb04a8de6c217fa3a0` at e = 4. Remove the
skips and repeat. The sends now use 0 and 1. In both runs compare the
full tree ranges, including seeds and masks, at commitment ordinals 0
and 1. The second base mask must still match the table.

Create the outgoing RAM root once at cut 1. Replay that same identity
in the first chunk and the cut equality session. Compare the nonce,
root and sample answers byte for byte. Require the two original mask
blocks above, no new draws for either block and no advance of either
consumer's commitment counter on reuse. Replay the full mask ranges
twice and require identical tuples and fields per use and disjoint
streams across uses.

#### Compatibility

The clear compatibility baseline is the byte gate. It measured 13 clear SHA3-256 set-`5` proofs from
11 fixtures. These exercise public and committed RV64I, committed advice, Zbc, Xgf128,
Zicclsm, Xkeccak, M, Xbigint, the node registration and a first, middle and last chunk.
The node fixture checks the registration with a small guest. It does not verify a tree.

Main already carries the baseline test
`crates/binary-jolt-prover/tests/proof_golden/compatibility.rs::registered_bytes` and its frozen
table `compatibility.golden` in the `proof_golden` target. The SHA-256 of the table is
`7abb29d860b35e111a5387cd5da9fd736a32c31dc3c513f12ed86761c0c355b4`.
The test regenerates each proof and key from the fixed inputs and compares digests with
the table, not archived bytes. It checks SHA-256 of the complete proof, serialized key
when present and canonical descriptor, plus the program or key binding and registration
digest. It also checks SHA-256 of the recorded transcript prefix through the last absorb
before the first nonempty squeeze, and of the first two recorded binary field challenges
in order as little-endian 16-byte values. Leave `UPDATE_REGISTERED_GOLDEN` unset. Never
update the expected table in the compatibility job.

The `wire` leg of `binary-proof-tests` in
[the PR workflow](../.github/workflows/rust-binary-jolt-pr.yml) already selects the test:
the `proof_golden` filter in [the suite manifest](../ci/proof-selections.json) includes
`test(=compatibility::registered_bytes)`. Before each shared-code change, check that this
filter still selects the test. Before it invokes nextest, CI checks the table hash, and it
requires a passing result for this test in the job output. A missing file, a mismatch,
zero selected tests or a skipped result fails the job. [Extended CI](../.github/workflows/rust.yml)
also runs the target through `test-binary-jolt-prover` from the archive and
`binary-jolt-arch` on native golden runs. The test prints the elapsed time of each fixture
but sets no tolerance. Measure timing variation separately, as under Performance.

Keep clear vectors and rendered artifacts byte-identical. Refresh only the
affected source hashes as specified under Catalogue and generators. Compare
with the pre-change checkout. Editing a generator and its expected output
together can conceal drift.

| Pinned objects | Required comparison |
|---|---|
| Proof and key bytes | Keep the original whole-proof and section digests, archived wire fixtures, key bytes, key digests and all baseline columns unchanged. |
| Descriptors | Compare canonical bytes and registration digests for all 449 vectors in [the registration fixture](../scripts/fixtures/registration_descriptor.json), counted from source. Keep `crates/binary-jolt-verifier/src/admission/descriptor/tests.rs::canonical_catalogue` green. |
| Sessions | Preserve the existing preimages, IDs, initial states and draws, including `crates/binary-jolt-verifier/src/transcript/session_tests.rs::identity_kats_cover_all_profiles_modes_parameter_sets_and_static_sessions`. |
| Planner | Compare the full clear manifest, all 320 trace slots including empty slots, all 5,376 committed records including source, forced join and tail, and both unkeyed tables (counts measured from the current generators). Keep the clear BitZ frontier fixed. |
| Lean | Compare all 55 existing outputs (count measured from the current generator), including registrations, WHIR schedules, protocol IDs and wire order. Run `crates/binary-jolt-lean-gen/tests/current.rs::committed_lean_matches_the_tables`. |

### Alternatives Considered

- **Cosmetic changes to clear objects.** A ZK flag in every descriptor would change
  registration digests and therefore keys and proofs. A uniform prefix for clear set
  `1` would invalidate existing commitments. Neither simplifies dispatch beyond the
  checked pair and fresh kind. Keep all clear encodings.
- **One catalogue or one epoch per mode.** A shared search can reselect a clear tail.
  An epoch bump would invalidate existing keys. Separate candidates and domains allow
  both protocols in a single build with one grammar per admitted combination.
- **Stage mask polynomials and covers.** A cover hides an evaluation by adding a random
  term to the polynomial. Applying that construction across stages requires special
  handling for short products, shared challenges and early exits. Use a fresh one-time
  pad per sent binary stage field and one binary residual check. Use S5's
  integer pads and separate prime residual for arithmetic. Commit pads and
  masks as private input coordinates of the trace codeword. A separate commitment
  requires an additional opening or join. Routine sheet doubling wastes space.
- **Plain private folds or wider BitZ terminals.** Keep the affine combiner because
  the current sampled-fold certificate depends on it. The planner has no certified price for
  sampled plain folding of an untrusted trace, and at `log_T = 22` the affine combiner adds
  42 field elements (672 bytes) to the opening (computed from source).
  Keep the one-column terminal and increase the ZK work budget. An exponent cutoff
  alone misses mixed capacity vectors at smaller sizes.
- **Recursion first.** Flat private continuations come first. A later recursive proof
  hides the final verification step and can use clear children as private inputs.
  Intermediate ZK nodes are unnecessary for this design.

### Open points

- **S3, schedules and openings.** Keep the release entry refusing before the proof
  body on every ZK row until the generator publishes its component map and the
  checked shape and resource fields of its records under
  [Catalogue and certification](zk-whir.md#catalogue-and-certification). The
  experimental entry reads and verifies the whole body meanwhile.
  Compare measured bytes, permutations, work and memory against the recorded
  ceilings. Reproduce the selected fit, physical lifts and private fractions
  with the actual capacity tapes. Require owner approval of limits and any
  one-sheet exceptions. Start with no exceptions. Require independent offset,
  transcript and final-state vectors. Review the affine, packing and leaf
  arguments under [S3, Proof obligations and inputs to S1](zk-whir.md#proof-obligations-and-inputs-to-s1).
  Reject phases missing reviewed P2 or P3 inputs. Require P9 before release.
- **S2, S4 and S5, full transcript fixtures.** The codec vectors
  fix the preamble and isolated draws. Full seeded vectors require the S3
  schedules and concrete capacity tapes. Freeze each event's action, offset,
  bytes, absorb and squeeze windows, selected nonce and final state. Include
  S2's shared rounds and intermediate block, S4's advised mixed execution
  and crossed guest conventions, and S5's fixed, sampled and retried primes.
  Pin each prime, post-selection state and first integer challenge, including
  the inner-first case. Exercise discarded trials, rejected draws and every
  exhaustion limit. Require independent encoder, prover and stream verifier
  agreement before accepting the corresponding route. These tests are pending.
- **S5, production pricing.** Reprice S5's
  [offline replay population](zk-bitz.md#offline-replay-population) with
  S3 closing costs and the actual permutation trace. Confirm or revise the
  provisional cap before allocation. Recompute the affected provisional
  vectors if it changes. Publish the covered domain and frontier together.
- **S6, later profiles.** Price both boundary variants
  and settle the state salt length with binding and hiding arguments. Require
  S3's independent certificate layout, joint treatment of both uses of each
  boundary and measured aggregate bounds. Freeze seeded byte and draw vectors
  through both seals and the first equality draw for each profile. Check
  both private root branches, caps and the approved guest before enabling
  the root. Keep Later cells closed in V1. A public or unadvised flat
  profile needs a separate program binding, role rules and fixtures.
- **S1, combined bound.** The calculation and approvals for each horizon
  under [S1, Combined hiding statement](zk-overview.md#combined-hiding-statement)
  remain pending. Require the review
  records under Policy and certification before release. The provisional inputs
  depend on P6 and P9 (unreviewed outside analysis).
- **Timing tolerance.** Run the paired unchanged-code benchmark on a quiet host
  and record its variation before setting a regression threshold.

## Documentation

Amend [Formats and epochs](../docs/book/src/08-formats.md) before introducing the new
envelope. Fold this spec's registration, kind, policy and compatibility rules into that
chapter when the implementation lands. Update [Transcript](../docs/book/src/01-transcript.md)
with the ZK session purposes, [Planners](../docs/book/src/implementation/planners.md)
with catalogue isolation and BitZ model selection, and
[Design rationale](../docs/book/src/decisions.md) with the reasons to keep the clear
encodings. Retain exact byte layouts and test vectors in code and rustdoc.

## Execution

1. Confirm that the clear compatibility test and its PR selection on main pass unchanged and
   that the table hash matches. Record clear generator outputs before refactoring. Pass explicit candidate lists through the legacy generators.
2. Add the downstream catalogue, global checks and generated projection together.
   Extend `crates/binary-jolt-verifier/src/format_tests.rs::registered_kinds_keep_their_numbers`
   with the new discriminant. Move the unknown-kind assertion for `8` in
   `crates/binary-jolt-verifier/src/format_tests.rs::unknown_kinds_are_rejected_before_the_body`
   to a disallowed-kind test and retain the other unknown cases.
3. Implement the checked ZK entry, sessions and bounds on the experimental public row.
   Add committed, advised and integer fixtures as their schedules become available.
   Require the compatibility gate on each change.
4. Generate separate ZK certificates and Lean outputs. Review the combined security
   argument and the full clear diff before enabling release. Keep continuations and
   recursion outside this promotion.

## References

- The book defines the [commitment](../docs/book/src/02-commitment.md),
  [BitZ](../docs/book/src/protocol/bitz.md),
  [continuation](../docs/book/src/06-continuations.md) and
  [soundness](../docs/book/src/07-soundness.md) contracts.
- Upstream Jolt describes the pad and residual interface in
  [`crates/jolt-zk/src/masking/mod.rs`](https://github.com/a16z/jolt/blob/853ab6046d25580d841d7cd7e934d0b0322ebd94/crates/jolt-zk/src/masking/mod.rs#L1-L8).
- See [S1, Components](zk-overview.md#components) for the project owner's format, folding, hiding, BitZ and continuation
  decisions of 2026-12-22.
- [S1, Shared interfaces](zk-overview.md#shared-interfaces) assigns the interfaces across these specs.
  Unreviewed outside analyses of the hiding error and of affine folding supply unverified inputs to P2,
  P6 and P9.
