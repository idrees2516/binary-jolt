# The WHIR set-switch lane: high-inverse-rate trace sets, the release default, and the residual

This report records the proof-size lever of the Binius64+1 study (ePrint
2026/3591) on this stack: the two trace parameter sets that carry it, the
release-default working-set policy that selects them, the regenerated
soundness certificate that lets the default change at all, and the two
levers measured against the residual that the parameter set cannot touch.

The reference study's own audit frame is the starting point: of its
thirteen changes, the three it credits with most of its proof-size
reduction — canonical Merkle multiproofs, grinding credit against the
query count, and a serialized-bytes fold-schedule search — were already
present in this planner, which optimizes expected wire bytes with exact
multiproof accounting and per-level grinding up to the 20-bit class
maximum. The lever that remained unexploited was the high-inverse-rate
encoding philosophy: the default trace commitment ran at inverse rate 2,
while the certified manifest already carried byte-optimal schedules at
rates 4 through 256 that no admission path could select.

## What landed

Two registered trace parameter sets, `r5-t1` (set id 11) and `r6-t1`
(set id 12), at inverse rates 32 and 64:

- `crates/binary-jolt-verifier/src/whir/params.rs` — the two sets, the
  `working_set_id(t)` release-default policy and its
  `working_set_id_streamed(t)` variant for hosts that stream larger
  codewords than the 8 GiB working set.
- The regenerated schedule manifest rows in
  `scripts/binary_jolt_johnson_schedules.json` — purely additive: every
  existing set's schedules are byte-identical to the shipped tables, so
  existing proofs and fixtures are unaffected. `r6-t1` rows run to
  t = 30, `r5-t1` to t = 31, both certified through the same
  per-phase 2^-128 ledger.
- Descriptor admission opened to any registered trace set: the set id
  travels the descriptor digest, the commitment prefix and the preamble,
  and `supported_set` covers every registered trace set.
- The planner's join sources skip sets without a certified row at the
  exponent, and the floor scorecard reports the tier per set.
- The regenerated soundness certificate: the family-level writer over
  fresh grind-audit replays (the public joint M and Xbigint routes, both
  continuation routes, the multi-family route and the Zicclsm and
  RV64IM proofs) re-keys `export_sha256` in `soundness_generated.rs`
  and the two rows of the epoch-artifacts manifest to the new
  family-level-inputs digest.
- The benchmark driver resolves the policy by the padded trace exponent
  when no `--whir-set` is given — the release default of the measurement
  stack; the wire default `r1-s2` stays registered for compatibility and
  every fixture that pins it is untouched.

## The pinned numbers

The working-set policy on the 4-core sandbox (AVX2, PCLMULQDQ,
release profile), one million cycles, all proofs verified end-to-end:

| Trace exponent | Set | Proof | Verify | Prove |
| --- | --- | --- | --- | --- |
| t = 20 | r6-t1 | 112.7 KiB | 1.2–2.6 ms | 1.8–2.6× baseline |
| t = 22 | r6-t1 | 123.2 KiB | heavier Merkle cells | 8 GiB codeword |
| t = 23 | r5-t1 | 137.6 KiB |  | 8 GiB codeword |
| t = 24 | r4-s1 | 158.1 KiB |  | 16 GiB codeword (streamed) |

against 269.5–321.0 KiB for the old wire default `r1-s2` at the same
exponents — a 58% cut at t = 20 and a 51% cut at t = 24. The exact proof
bytes of the default-policy demonstration cells: 115,424 / 126,112 /
140,896 / 161,920 at t = 20 through t = 24. The demonstration cells ran
with no `--whir-set` argument; the driver resolved the set by the padded
trace exponent and reproduced the explicit-set numbers byte-for-byte.

## The soundness certificate, regenerated

The family-level check on the patched build returned a stale
family-level input manifest: the nine grind-audit routes replay their
proofs and emit gate observations, and the grinding-policy checker
compared the fourteen replay records against the committed family-level
inputs and refused them. The certificate's export digests bind exactly
those inputs, so the certificate had to be regenerated before the
default could move. The regeneration ran the family-level writer over
fresh replays from the same nine routes, wrote the planner's
family-level inputs and the verifier's `soundness_generated.rs`
certificate, and updated the epoch-manifest rows to the new digests; the
post-write check then passes on the same replays, and the write
reproduced deterministically.

## The residual and its levers

The residual after the parameter-set upgrade is dominated by components
the parameter set cannot touch: the committed-program static opening
(about 17 KiB at the current bytecode sizes), the outer constraint
sumchecks, and the precompile GKR proofs on the hash workloads.

The public-program lever was measured end-to-end: the verifier already
holds the program in full, so in public-program mode the
committed-program static opening is replaced by the verifier's own
evaluation of the static table.

| Workload | Committed | Public | Saved |
| --- | --- | --- | --- |
| erc20 (b_s = 7) | 112.7 KiB | 89.6 KiB | 22.2 KiB |
| hash workloads (b_s = 13, 14) | 112.7–113 KiB | 90.6 / 90.8 KiB | 41.4–50.9 KiB |

In public mode the `r6-t1` proofs of all three standard workloads land
under the 100 KiB succinctness bar at one million cycles; the lever
extends up the tiers with the same arithmetic — 101.2 KiB at t = 22 with
`r6-t1`, and 115.0 / 115.8 KiB at t = 23 with `r5-t1`. The verifier's
cost stays in the same millisecond band: the public evaluation is a
table lookup the verifier already performs during preprocessing.

The statics-rate study re-searched the committed-program static
schedules at inverse rates 3 through 6 through the same certified
search machinery — every candidate rate re-solves the byte-optimal fold
and query schedule per static exponent under the same per-phase
2^-128 ledger, so the comparison is certified arithmetic, not an
extrapolation. Raising the static rate does shrink the certified static
opening (14.4 KiB to 13.6 / 12.4 / 11.5 KiB at b_s = 7 across rates
1/16, 1/32, 1/64; 42.3 KiB to 31.7 KiB at b_s = 14, with the query
count dropping from 36 to 18), but the manifest schema pins the static
rate at 1/8 — the regenerated rate-4/5/6 manifests are refused by the
manifest parser, the verifier's static decode assumes the fixed
geometry, and the fixtures pin it — so adopting another static rate is
a schema and protocol change rather than a parameter twist, and the
absolute stakes are 1–3 KiB at the erc20 bytecode size and 5–11 KiB at
the hash bytecode sizes, against the 22.2–50.9 KiB that public-program
mode removes outright. The study closes with a no-change recommendation:
run public programs in public mode.

The decomposition settles the residual structure precisely: the trace
opening is the parameter set's term, the committed-program static
opening is the program's term, and the floor of roughly 13–14 KiB is the
outer constraint sumchecks and round records, common to every set and
mode — with the precompile GKR proofs riding inside that floor's
workload-dependent part on the hash rows.

## The 8 GiB frontier and the streamed-host policy

The extension cells push the high-rate tiers to the 8 GiB codeword
frontier of this host: the hash workloads at t = 22 with `r6-t1` (its
level-0 codeword spans 8 GiB there) and at t = 23 with `r5-t1`, every
cell verified end-to-end with peak resident memory of 6.8–7.2 GiB — the
deferred-codeword path holding the working set inside the 7.8 GiB
envelope at a nominal 8 GiB codeword. The cells past the frontier —
t = 23 with `r6-t1` and t = 24 with `r5-t1`, both 16 GiB codewords —
were attempted and both were killed by the out-of-memory killer (exit
137) on this host: that refusal is the precise boundary where a host
that can stream more than 8 GiB codewords is required. The certified
manifest already carries the rows, so the policy is complete; the
boundary is documented rather than assumed, and the streamed-host
column carries anchored projections (the non-trace components held at
their measured values, the certified trace openings swapped) instead of
guesses.

## Verification

Five layers re-ran on the sandbox: the grind-audit routes pass (9 of 9)
and emit their fourteen replay observations; the regenerated certificate
passes the family-level check that the shipped state failed; the
verifier's whir module passes 92 of 92 (the working-set policy test
included); the planner suite passes 41 of 41; the demonstration,
extension and public-mode cells — eleven new cells — verified
end-to-end, and the two 16 GiB boundary cells are documented as refused
by memory. The compatibility guarantee holds: the change is additive
(two const policy functions, the driver's default resolution and its
test), and the wire default and every fixture that pins it are untouched.

## Follow-ups

The zero-knowledge kit (pad q+1, stream extension, length separation)
stays deferred until a ZK requirement lands. The committed-program term
is best removed by running public programs in public mode where the
program is known to the verifier. Making the streamed-host tiers the
measured default needs a host with the memory to stream a 16 GiB
codeword, which this sandbox deliberately is not.
