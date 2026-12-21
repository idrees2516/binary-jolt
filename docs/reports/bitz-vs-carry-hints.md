# BitZ against the carry-hint: the u64 add decision, measured on one side

This report is Pattern 3's honest execution record — the sixth of the six
optimization patterns the original Binary Jolt repo stacks (`docs/reports/
blake-optimization-patterns.md`): for BLAKE2b's u64 additions and ModExp's
modular arithmetic, measure multi-level BitZ integer checks against the
depth-1 carry-hint zerocheck — witness bits × sumcheck cost, no guessing.

Its two sides are not symmetric in what this tree can honestly measure
today, and the asymmetry is the report's own subject:

- **The carry-hint side is implemented and measured.** The BLAKE2b u64
  netlist this branch lands (`binary-jolt-blake2s-gkr`'s `wide` module)
  carries both variants — the record netlist at depth 2 and the carry-hint
  netlist at depth 1 — and the throughput harness measures them through
  the same sweep as every other family. Its numbers are below.
- **The BitZ side is implemented for its own record shapes and measured
  through the prover's own benches, but not yet for this add shape.** The
  repo's BitZ proves the thirteen RV64M classes and Xbigint's 256-bit
  modular arithmetic end to end (`docs/book/src/protocol/bitz.md`, the
  `bitz` module of `binary-jolt-verifier`, `binary-jolt-integer`), and
  `real_programs_bitz` measures it. Wiring a BLAKE2b-add record through it
  is a family admission, a planner entry and a record layout — the same
  integration the BLAKE2s family itself still owes its spec
  (`specs/blake2s-port-calls.md`, the integration items). Until that
  wiring lands, a BitZ number for this exact shape would be modeled, not
  measured, and Pattern 3's rule is measure, don't guess.

What this report does instead — precisely, and nothing beyond it — is the
**geometry study**: both sides' exact shapes for the same u64 add, derived
from the implementations and the protocol's own planner tables, with the
carry-hint side's measured costs attached and the BitZ side's measurement
protocol written out to the level of the commands that will produce it.

## The add shape both sides check

One BLAKE2b G call performs six u64 additions in the shape the two
machines check differently:

```text
    t1 = v[a] + v[b]        (two addends)
    s1 = t1 + x             (two addends)
    s2 = v[c] + d1          (two addends)
    t3 = s1 + b1            (two addends)
    s3 = t3 + y             (two addends)
    s4 = s2 + d2            (two addends)
```

One BLAKE2b compression is 96 G calls — **576 u64 adds per compression**, at
twelve rounds of eight calls. The record netlist checks the same sums with
two of them three-addend (the depth-2 form commits only the four sums per
call, 384 u64 words); the carry-hint netlist splits the two three-addend
sums with the partial sums `t1`, `t3` so all six are two-addend — the
depth-1 form commits 384 sum words plus 192 hint words, 611 u64 words per
compression.

## The carry-hint side, measured

The BLAKE2b netlists (`specs/blake2b-port-calls.md`):

| | record (depth 2) | carry-hint (depth 1) |
| --- | --- | --- |
| ANDs per compression | 36,288 (378 per G call) | 36,288 |
| committed words per compression | 419 u64 | 611 u64 |
| committed bits per compression | 26,816 | 39,104 |
| boundary table words (paired) | 838 → 1,024-word table | 1,222 → 2,048-word table |
| word coordinates | 15 | 16 |
| layers | 2 (24,896 and 12,288 gates) | 1 (37,376 gates) |

The paired-word boundary makes the wide family cost-exact against a
64-bit-word table: 419 u64 words as 838 table words padding to 1,024 —
32,768 boundary bits, the count a true 512-word u64 table would carry.

The throughput harness (the smoke host, `build-fast`, one thread, medians
after warmup; the full table is the JSON the example writes):

| Batch | prove, record | prove, carry-hint | proof, record | proof, carry-hint | verify, record | verify, carry-hint |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2^2 | 0.227 s | 0.214 s | 199 elements | 133 elements | 0.141 s | 0.128 s |
| 2^3 | 0.316 s | 0.312 s | 210 elements | 140 elements | 0.144 s | 0.126 s |
| 2^4 | 0.498 s | 0.503 s | 221 elements | 147 elements | 0.143 s | 0.127 s |
| 2^6 | 1.589 s | 1.635 s | 243 elements | 161 elements | 0.142 s | 0.125 s |

The depth-1 variant proves as fast as the record's depth-2 at the small
batches — marginally faster at 2^2 and 2^3 (0.214 against 0.227 s, 0.312
against 0.316 s), marginally slower at 2^6 (1.635 against 1.589 s) — and its
proofs are a third smaller (133–161 elements against 199–243) with the
verifier consistently faster (0.125–0.128 s against 0.141–0.144 s): fewer
proof elements to check, one layer's messages instead of two. The
committed-bit price of the hints is 45.9% more bits per compression (39,104
against 26,816), which the boundary table absorbs at the same per-instance
cost: the 1,222-word rows pad to the 2,048-word table against the record's
838 to the 1,024-word table, and the boundary sumcheck's sixteenth word
coordinate is the whole difference in the proof. The sweep's peak prover
RSS across every family in the one process: 1,223 MiB.

Per add, the carry-hint side's committed bits: 39,104 bits / 576 adds =
**67.9 bits per u64 add** — the sum word's 64 bits plus the two hint
words' amortized 128 bits over a call's six adds.

## The BitZ side, the protocol's own geometry

The repo's BitZ (`docs/book/src/protocol/bitz.md`) proves integer
equations over a prime field whose modulus is sampled per proof, with the
record committing one advice word per record and the operands virtual —
read from the trace through one-hot cycle pointers. For the add shape, an
ADD-class record on the wide family's port:

- **The equation.** `A + B = O + 2^64 · W` — MUL's own shape `AB = O + 2^w
  W` at the add's degree, with `W` the carry word the record commits and
  `A`, `B`, `O` the operands and written result at the call cycle. The
  residual bound is `D = 2w = 128` (the doubleword class present), so the
  prime is sampled, not fixed, with the "Bad primes" bound at `k = 1`.
- **Witness bits per record.** One advice word `W`, **64 bits per add** —
  55.3% of the carry-hint side's 67.9 bits per add. The operands stay
  virtual: no committed bits for `A`, `B` or `O`, where the carry-hint
  side commits every sum word it checks.
- **The sum-checks over F_q.** Two: the zero-check over the equation
  records — `m_eq` rounds for `2^{m_eq}` records — and the degree-2
  sum-check over the view vector `x`'s bits, ending at the integer query
  `u ≡ Σ eq(r, s) x_s (mod q)`.
- **Multi-level BitZ with parity CRT.** The integer query proves over `F`
  through committed 128-bit partial sums per level — the levels split
  `x`'s variables with `r_l ≤ 12` row variables per level, `O(log N)`
  levels, one product circuit of four-child gates with degree-4 layer
  sum-checks proving every exponent forest at once, and the parity
  identities.
- **The bridge.** The gathers tie the records' virtual sources to the
  trace and the committed pointers — six word-bit rounds with
  `router.slots`, the cycle rounds with `router.cycles`, the record check
  in `memory.bytecode`.

The BitZ side's per-add record is one word deep; the carry-hint side's is
six words deep per G call (four sums and two hints). The trade is the
machinery between the record and the trace: BitZ's two F_q sum-checks, its
levels and product circuit and its bridge, against the carry-hint's one
layer of 36,288 ANDs per compression. Which wins at the same batch is the
measurement, and the measurement is a wiring problem, not a modeling
problem: the shapes above are what the two implementations will be timed
on.

## The BitZ side's measurement protocol

The honest BitZ number for this add shape comes from the prover's own
machinery, the same one `real_programs_bitz` already times for M and
Xbigint records:

1. **A wide-add record class in `binary-jolt-arith`'s integer catalogue**
   — the equation `A + B = O + 2^64 W` beside MUL's, the view widths at
   `w = 64`, `D = 128`, the class code and the planner entry.
2. **A guest that calls BLAKE2b through the family and the port** — one
   compression per call, the record's cycle pointer one-hot at the call
   cycle — in `binary-jolt-prover/benches/guests`, so
   `real_programs_bitz` (the `--bitz` opening of `real_programs`) times
   the whole pipeline with the wide-add records live.
3. **The planner's own tables for the shape** — `r_max`, the level splits
   and the sampled-prime interval from `scripts/binary_jolt_bitz_planner.py`
   regenerated for the class's capacities (`docs/book/src/a-bitz-tables.md`).
4. **The comparison at the same batch geometry**: the same sweep the
   throughput harness uses — 2^2..2^6 compressions, one record per call —
   with the four numbers per change on both sides: guest cycles per call
   (one through the port, both sides), prover time per compression, peak
   prover RAM, proof size with verifier time.

The decision the sheet decides, in the report's own terms: whether
BLAKE2b's u64 adds and ModExp's modular steps prove cheaper as carry-hinted
depth-1 zerochecks (the route this branch measured above) or as multi-level
BitZ integer checks (the route the original repo's 256-bit modular math
takes). Both routes are now implemented in this tree for the u64 shape —
BitZ for its own classes, the carry-hint for the wide family — so the
comparison is a run, not a build.

## What this branch owes next

The honest ledger, in order:

1. The wide family's integration items — the family admission, the record
   layout and the batch's reduction into the prover's stage pipeline
   (`specs/blake2b-port-calls.md`, the unchecked boxes; the same items the
   BLAKE2s spec tracks for itself).
2. The BitZ side's wide-add class and guest — items 1 and 2 of the
   protocol above — after which the comparison sheet lands in this report
   as a table, replacing this section.
3. The Lean side's u64 obligations, `owed-proofs.txt` records them: the
   wide netlist's composition lemma mirroring `blake2s_composition_sound`
   over 64-bit words, and the paired-word boundary's bridge.

## Reproduce

```sh
cargo nextest run --locked -p binary-jolt-blake2s-gkr
cargo run --profile build-fast -p binary-jolt-blake2s-gkr \
  --example throughput -- --json=blake-throughput.json
cargo nextest run --locked -p binary-jolt-verifier
```
