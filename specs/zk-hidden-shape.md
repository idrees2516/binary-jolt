# Spec: Hidden execution shape in zero-knowledge proofs

| Field | Value |
|---|---|
| Author(s) | An engineering reviewer |
| Created | 2026-12-22 |
| Status | proposed |
| PR | [#12](https://github.com/a16z/binary-jolt/pull/12) |

## Summary

A Binary Jolt zero-knowledge (ZK) proof of a single execution reveals the public statement and the
capacities reserved for that execution. Today the verifier also learns live record counts, the final
program counter (PC) and the exact length of untrusted advice. Removing those fields alone would leave
the verifier using private values to select checks and opening weights. This specification (S4) makes
those choices public and requires the prover to justify the use of each slot without revealing its
activity. It also fixes the private columns and reads for each chunk of a flat continuation.

## Intent

### Goal

Prove that the program reached the claimed exit within the declared capacities while hiding the
execution's use of those capacities.

An **advised proof** binds untrusted private input to the initial RAM through an advice commitment. For
binary stages over `F = GF(2^128)`, the prover adds an independent uniform field element (a **one-time
pad**) to each sent field element. One **residual zero-check** proves that the remaining binary
product equations hold on the hidden values. BitZ checks integer arithmetic over a separate prime
field. It uses its own pads and residual.

An **admitted row** is a registration descriptor that the verifier accepts under its policy. A **class**
is the set of operations that share a global record type ID. A slot's **rank** is its index within that
reservation. A **live** record represents an executed instruction. A **neutral** record fills an unused
reserved slot, satisfies the family equations and has no execution effect. A **shape** consists of the
public dimensions and choices that determine the verifier's work. It includes the class capacities, even
for classes with no calls.

### Invariants

| Invariant | Enforcement and checks |
|---|---|
| The prover and verifier derive the same shape before the first challenge. | A checked public shape type excludes witness data. Admission rejects invalid declarations, unsupported plans and arithmetic overflow with typed errors before body decoding. The header matrix and the shape comparison below check both program modes. |
| Every call has exactly one live record of the right kind. No padding slot changes the execution. | The verifier checks committed activity, membership, ordering, coverage and neutral values. The dummy vectors and the rejection tests below cover these constraints. |
| A terminal endpoint is the program's actual exit. A nonterminal endpoint is the outgoing successor. Every advice byte outside the private prefix is zero. | The verifier checks the successor, halt and initial RAM relations before accepting. The endpoint fixtures and the advice tests below cover the boundary cases. |
| The layout reserves a distinct one-time pad for each binary stage field the prover sends. | Both sides replay the same schedule. The verifier rejects missing or surplus fields, unresolved claims and unused scheduled slots. The wire test below accounts for each encoded byte independently. |

### Non-Goals

S4 defines the shape of single proofs and flat chunks. It gives no program privacy guarantee. It
does not conceal information implied by the statement or by the caller's choice of capacities, failures
before a proof exists, or the prover's runtime and memory access patterns. The continuations
specification (S6) defines the cut relation, package checks, interval receipts and completion port. Flat private
continuations come first. Later, recursion uses ZK at the last step over non-ZK children.

## Evaluation

### Acceptance Criteria

- [ ] **(a)** Prove and verify pairs with identical program binding, inputs, outputs, panic bit,
      advice convention and capacities. On advised rows vary private bytes, path, halt address,
      prefix length, operations and counts. Use fresh randomness for each proof. Independently recompute
      each proof's commitments, advice identity, execution digest and challenges from its own
      randomness, proof nonce and transcript. Compare only
      deterministic metadata, placement, plans, event order, widths, offsets, geometry and bounds.
      Repeat an unadvised proof in each program mode with fresh randomness. In a separate test replay
      freeze **all** draws, including prime selection, batching coefficients, points, folds and query
      positions. Require equal public weights and exact lengths there.
- [ ] **(d)** Decode each route independently. Match S7's advised offsets, reservation preimages and
      first draws for empty, singleton and multiple entries, and its advised mixed M and Xbigint
      preamble. Exercise each legal reservation case in S7's model table, including empty placement.
      Reconcile every byte, alignment gap, nonce, absorption, alias and pad slot with the counting
      replay. Include shared rounds, prefix exits and S5's complete binary opening inventory.
- [ ] **(d)** Pin each shape exit's vector width, expanded event ordinal, lane order, label
      count and next draw in a continuing transcript. Include a multi-lane exit, a singleton
      record and a public lookup with no private exit. Check that splitting a vector changes
      the transcript and that an empty exit contributes no label or event.
- [ ] **(c)** For each class compare the constrained records with direct execution and the neutral
      vectors below. Include absent, singleton, partial, full, non-power-of-two, cross-tile and padded
      domains and both Keccak partitions. Freeze all draws as above. Include a live cycle-zero call
      and an inactive pointer to zero. Compare the raw capacity sum with direct evaluation over
      **all** reserved ranks and the corrected gather with direct evaluation over **live** ranks.
- [ ] **(c)** Independently enumerate each shape host's sources, draw indices, degrees, round widths,
      terminal order and linear weights. Match both counting and proving to this list, including
      shifted reads across tiles and the singleton exit. Check the folded polynomial against direct
      evaluation on small domains. Reject a missing terminal or a shift that wraps.
- [ ] **(c)** Replay the port terminal with zero and nonzero intermediate states. Require identical
      product and slot sequences and agreement with an explicit sum over carry paths. Use the shared
      Xbigint fixture below and a zero-round member. Check each digit, mirror and padding read separately and compare
      the reconstructed terminal with direct evaluation.
- [ ] **(e)** Reject declarations that omit required types, repeat IDs, use disabled types, break
      ordering or exceed limits. Reject a spurious live count or endpoint word, wrong proof mode,
      invalid alignment, truncation, trailing data and a layout short by one cell. Check that the prover
      fails locally on a witness that exceeds a reservation and leaves the profile unchanged.
- [ ] **(e)** Reject a gap in activity, a non-bit, multiple operation flags, a duplicate or out-of-order
      cycle, a missing call, wrong instruction or offset, an inactive nonzero pointer, a changed dummy
      value or increment, and a changed mirror or padding read. Exercise the relation with recomputed
      commitments as well as byte tampering.
- [ ] **(e)** Verify the M5-9 fixture only through the experimental test entry, with the final PC
      only in the endpoint lanes. Reject a release row without the M6-7 private halt.
- [ ] **(e)** In each program mode reject an unhalted prefix, an unrelated valid halt, a wrong panic
      bit, a bad text index, a state change after halt or a return to execution after a stall. Accept a
      single proof at entry halt and at the cycle bound. Check S6's package fixtures for entry halt
      and for a halt exactly at a cut. Reject an empty final chunk in a multi-chunk package.
- [ ] **(e)** Reject an empty prefix under the current required-advice rule, an advice prefix beyond
      capacity, a nonzero suffix including high bytes of a partial word, a different initial RAM image
      and a substituted advice identity. Check that the verifier never returns a length.
- [ ] **(a)** Use identical all-zero advice RAM with room for at least nine bytes. Try boundaries
      eight and nine. Accept both under the raw convention. Under the framed convention accept only
      eight. Changing the payload count to one must reverse the framed result. Reject a convention
      mismatch, truncated frame and overflowing count.
- [ ] **(e)** In isolated later-root fixtures accept valid Base and Recursive wrappers at full
      capacity. Include a recursive list whose frame count differs from the base chunk count.
      Reject a cleared prefix bit even in zero fill, an invalid internal length, nonzero fill
      and replay under the framed-byte convention. Reject convention 3 on any other guest.
      Require production admission to reject the disabled root profile.
- [ ] **(d)** Exercise logical `log_T` values 11, 12, 15 and 16, below and at S3's version 1 cutoff, and both
      sides of the small advice and auxiliary thresholds. Match physical capacities to S3,
      Sizing and schedule selection. Compare independent seeded encoders and verifiers on bytes,
      challenges, offsets and query ranges. Require unchanged logical capacities,
      zero extension and a strict subset of leaves at every private level. Reject an unsupported fit.
      Check the least winning nonce on CPU and each enabled accelerator.
- [ ] **(c)** For Single, First, Middle and Last compare `W`, source maps, terminal reads,
      degrees and pad counts with an independent enumeration. For each flat variant include
      distinct states on the two sides of Middle. Compare the cut selector and successor with
      direct execution at the first possible cut, a short cut and a full chunk. Check Last with
      and without stalls. Require identical schedules at fixed role and capacities across lengths.
- [ ] **(e)** Reject a gap in `d`, a wrapped shift, a false edge, a short cut without PAD,
      `d ≠ p` on Last, swapped Middle sides, a nonzero unused register, a substituted PC or
      hash input and a second genesis opening. Exercise single and multiple Keccak segments.
      Reject an extra or missing middle read.
- [ ] **(d)** Replay both cut-fixture depths from S6 at the same instance count. Match the
      inherited wrapper frames, observed depth, message and nonce counts and first following
      draw on each path. Reject a mismatched depth or replay schedule from the other fixture.
- [ ] **(d)** Replay S5's restricted prime draws with rejection at the third and fourth
      residual coordinates. Match retries, exhaustion and the next event to S5's fixtures.

### Testing Strategy

Compare full proofs, offsets and openings against the independent seeded vectors required by
[S3, Acceptance Criteria](zk-whir.md#acceptance-criteria) when those vectors are available.
Run the relation and logical event tests separately.

The letters above are the primary keep classes for new tests. Prefix each test with
`// keep: (x) <reason>` using its class. Use **(a)** for public behavior, **(c)** for independent
relation checks, **(d)** for wire compatibility and **(e)** for rejection. For deterministic shape tests
without private inputs, compare the verifier replay with independently constructed record tables. Do not
require distinct executions of a deterministic guest on identical inputs.

Keep the clear `e2e`, `proof_golden`, `tamper` and `port_batch` targets passing. In particular, retain
`crates/binary-jolt-prover/tests/e2e/count_header.rs::count_header_matrix_matches_selected_wire`,
`crates/binary-jolt-arith/src/integer/tests.rs::dummies_are_the_spec_padding_records` and
`crates/binary-jolt-prover/tests/configured/endpoint.rs::canonical_halt_encodings_for_single_and_last`.
Run the affected crates with `cargo nextest run --locked --cargo-quiet` and their test features.

ZK proof bytes and transcript inputs change. Generate separate wire fixtures. S4 requires no change to
existing clear keys or descriptors. The formats specification (S7) lists any small changes to existing proofs,
keys or descriptors that simplify integration, and regenerates affected fixtures, registration digests
and Lean tables. [S7, Compatibility](zk-formats.md#compatibility) defines the clear compatibility baseline. Start with CPU proofs. When CUDA
supports the route, add **(d)** fixed-seed CPU/device parity for bytes, roots and challenges, and
**(e)** mock-device rejection of unsupported shapes.

### Performance

For paired clear and ZK runs use the same machine, program, capacities and workload. Report proof bytes
by section, prover and verifier time, pad cells relative to trace cells, and the number of trace sheets
before and after adding masks. Include public RV64I, committed production and all-family runs. At
`log_T = 22` the estimated planning limits for the whole proof are 10% more bytes, 10% more prover time
and 20% more verifier time ([S1, Performance](zk-overview.md#performance)). These are targets. The clear compatibility baseline fixes bytes only and supplies no
paired ZK timing. Measure empty and full reservations separately. For each flat role price
the boundary hash and WHIR state variants separately, including both Middle sides, the cut
certificate and the incremental trace bits, binary sends and opening work.

## Design

### Architecture

The caller fixes a common profile for the executions whose shapes should be indistinguishable. Let
`T = 2^log_T` be the cycle capacity, `K = 2^log_K_ram` the RAM capacity in words, `B_c` the capacity of
class `c` and `A` the untrusted advice capacity in bytes. A kind-8 row admits `A` up to the 4 KiB
cap that its advised trace rows price (`crates/binary-jolt-verifier/src/whir/lanes.rs::PRICED_ADVICE_BYTES`).
The prover checks that the execution fits
before emitting a proof. An omitted class has zero capacity. In particular, the prover cannot drop an
unused reservation, choose the smallest RAM after observing the highest access, or round the actual
count independently for each proof without disclosing that choice. See
`crates/binary-jolt-trace/src/adapt.rs::seal` and
`crates/binary-jolt-arith/src/family/capacity.rs::ladder_k`.

```text
admitted row + program binding + public statement + declared capacities
    -> checked shape -> placement, plans, checks, pad ranges and byte bounds
private execution -> padded trace, advice and records -> hiding commitments
    -> padded stage messages -> recorded equations -> residual checks and joint opening
```

The proposed verifier in `binary-jolt-zk-verifier` checks the header against trusted preprocessing. The
proposed `binary-jolt-zk-common` crate derives the layout from public dimensions for both the verifier
and `binary-jolt-zk-prover`. The prover and verifier use the same counting pass.
[S2, Order of events](zk-pads-and-residual.md#order-of-events)
governs binary sends and one binary residual. [S5, Integer pads](zk-bitz.md#integer-pads) and
[S5, The prime-field residual](zk-bitz.md#the-prime-field-residual) govern integer pads reduced
modulo the selected prime, their bit reduction and a separate residual. Never add a second pad to a
scaled endpoint. [S3, Affine opening at a private level](zk-whir.md#affine-opening-at-a-private-level)
defines the hiding opening with the affine combiner.

#### Leak table

The table covers the public inputs to verification as well as fields on the wire. **Public** includes
values that the verifier derives. **Hidden** means the verifier receives no clear value or deterministic
digest of that private value. A randomized proof message is visible, but its underlying field value
remains hidden. The inventory comes from a survey of the current stages, commitments and wire format, computed from source. It includes the values
bound by the current encoders. The proposed disclosure rules for the final PC, advice length and
operations implement S1's [public and private values](zk-overview.md#public-and-private-values).

| Current field or derived value | ZK visibility | Reason and rule |
|---|---|---|
| Public program, bytecode, image and digest, or registered key and key digest | Public binding | The caller chooses the program. In committed mode the verifier uses the key and static commitment. |
| Key magic `BJKY`, epoch, kind, registration and program digests, profile, PC base, extent, entry PC, lowest address, bytecode and image exponents, image start, family count and each kind and maximum exponent, optional padding index | Public | These fix the instruction grid, static geometry and applicable families. |
| Descriptor schema, epoch, hash suite, backend, parameter set, configuration, program mode, placement rule and registration digest | Public | They select the protocol and bind the admitted row. |
| Trace, RAM, bytecode, image, static and committed row masks, record domain count and keys, permitted sizes, absence rules, record limits, digit and sheet limits, tile, coefficient and pointer budgets | Public | Admission bounds work before the verifier reads private claims. |
| Snapshot, chunk, public I/O and advice caps, continuation scope and advice policy | Public | These limit the allowed statements and routes. |
| `Statement.device` program size, maximum trusted and untrusted advice sizes, maximum input and output sizes, start and end of each advice and I/O range, stack size and end, heap size and end, I/O end | Public | These determine the canonical memory layout. Both device advice vectors stay empty. |
| Inputs, outputs, their lengths and padding, panic flag | Public | The caller claims these exact values and selects the required halt. |
| Proof magic `BJPF`, epoch and kind, native, integer or bigint route, advised envelope presence, alignment zeros | Public | The verifier checks the route against the row. The caller fixes advice presence before proving. |
| Guest advice convention | Public | Trusted preprocessing fixes the prefix relation for the program. |
| Advised `n_max`, execution digest, identity version, role, packing, parameter set, start word, `capacity_bytes` and `log_words` | Public | The horizon bounds the chunk count and can exceed it even for a single proof. Recompute the digest from capacity metadata and a fresh commitment at genesis. Reuse the identity and digest in subsequent chunks. Derive the word exponent from capacity. |
| Advice `byte_length`, partial-word width, contents and last used word | Hidden | The advice relation proves a private prefix and zero suffix. No length enters the identity, session, header or verifier result. |
| Execution registration digest, `log_T`, `log_K_ram`, derived `log_K_bytecode`, family exponents and placement digest | Public | These fix all table domains. The verifier derives family exponents from reservations. |
| `RecordEntries` length, increasing global type IDs, each positive capacity, omitted IDs, family totals of capacities | Public | The list describes reservations. The length counts entries, including unused reservations. |
| Each encoded live count for M, Xbigint, Xgf128, Zbc, crossing loads and crossing stores, dense count arrays, family totals and tile populations | Hidden | Activity replaces the count in the proof. No live count enters the transcript or a plan cache. |
| Keccak Short and Sponge capacities | Public | They determine distinct port layouts and the common permutation domain. |
| Keccak partition occupancy and, for every family, operation flags, per-operation counts and the selected operation at each used slot | Hidden | Keccak already omits the count. The proof checks the private selectors for every reserved slot. A singleton class discloses its only possible operation. |
| Coverage evaluations for M, Xbigint classes, Zbc, Xgf128 and ports (`count_M`, `count_c`, `count_Cl`, `count_Gf`, `count_P`), straddle counts and trace and port gathers | Hidden | These field evaluations depend on which cycles issued calls, even without integer counts. |
| Real cycle count, stall boundary, `final_pc`, trace, register and RAM contents, highest address accessed | Hidden | The proof checks state transitions and a private halt lookup within the public bounds. |
| BitZ plan, equation and slot counts, exponent levels, auxiliary table presence, rate and size, Keccak batches and shared rounds | Public | The planner uses the whole capacity vector. It cannot select a cheaper plan for a sparse witness. |
| Commitment parameter prefixes, roots, sample counts, stage and opening dimensions, proof length and byte bounds | Public | Geometry fixes the schedule. Private roots use fresh hiding randomness. Query positions can affect the serialized multiproof length. |
| Stage coefficients, input and output claims, intermediate products, integer partials, private commitment samples, fold and overflow values, final coefficients and leaf data | Hidden underlying values | S2, S3 and S5 protect the transmitted representations. A raw integer partial cannot bypass them. |
| Fresh proof nonce, transcript challenges, sampled prime, grinding sites and nonces, query indices, encoded leaves and sibling hashes | Public proof data | Their joint distribution must be simulatable. Only the prescribed transcript and opening rules can vary their values and path lengths. |
| `Statement.continuation`, role, chunk count and index, cut length, boundary PCs and registers, snapshot dimensions, roots and samples | Public role, index, count and profile | Single rejects a continuation block. For flat chunks hide cut lengths, PCs and registers. Only the caller's exact halt policy can disclose a required exit address. S6 specifies the public boundary identities and optional state digest. |

The statement sources are `crates/binary-jolt-verifier/src/statement.rs::Statement`,
`crates/binary-jolt-verifier/src/transcript.rs::statement_instance`,
`crates/binary-jolt-verifier/src/transcript.rs::memory_layout_words`,
`crates/binary-jolt-verifier/src/key.rs::ProgramMetadata` and
`crates/binary-jolt-verifier/src/admission/descriptor/mod.rs::DescriptorFields`.
The proof sources are `crates/binary-jolt-verifier/src/proof/execution_header/stream.rs::write_header`,
`crates/binary-jolt-verifier/src/format.rs::RecordBlock` and
`crates/binary-jolt-verifier/src/whir/wire.rs::WhirOpeningProof`.

#### Admission and header

Add ZK kinds and parameter sets within epoch 1 (owner decision, current epoch in
`crates/binary-jolt-verifier/src/format.rs::FORMAT_EPOCH`). [S7, Identifiers and
ownership](zk-formats.md#identifiers-and-ownership) is the sole registry. A reserved identifier
does not enable a schedule. Keep
`crates/binary-jolt-verifier/src/admission/descriptor/admission.rs::Admission::admit` as the
boundary. Check the kind, row digest, profile, mode, parameters and role before using the body.

Use [S7, Epoch rule and decoding order](zk-formats.md#epoch-rule-and-decoding-order) for the
registration-first ZK header and its alignment. Preserve the clear advised layout. Reject clear
kinds on ZK routes. Require the trace and RAM exponents and the reservation list. Omit `final_pc`
and all live counts. Require the horizon, execution digest, advice capacity and advice
identity on advised proofs. Commit afresh at genesis. Middle and Last reuse that identity.
Take the widths and the advised offset fixture from S7. Use
[S3, Leaves, commitments and sessions](zk-whir.md#leaves-commitments-and-sessions) for the
component and sample count before locating the body. For flat chunks bind the role and both
identities of each incident cut under
[S7, Reserved package and last-node formats](zk-formats.md#reserved-package-and-last-node-formats).
These roles remain disabled in version 1.

The clear staged native header carries the non-integer declarations and final PC. Its checked
context supplies the integer declarations. The clear arithmetic half uses the context prefix and
has no record block. The ZK reservation list covers every reserved class on either route.

Use [S7, Sessions and transcript domains](zk-formats.md#sessions-and-transcript-domains) for
the sole reservation encoding and ordered preamble. Bind the checked statement, program, row,
capacities, advice convention and optional identity, placement and model before the trace root.
Complete trace binding before any stage uses its private inputs. Exclude live counts, the private
endpoint and advice length from all public metadata digests. Require S7 vectors for the reservation
preimages and first draws and an advised mixed-route transcript through the trace commitment.

Use a capacity-only type instead of constructing clear entries with fabricated counts. Reject duplicate
IDs, absent required types, listed entries with zero capacity, disabled classes, and violations of
domain, family, resource or joint placement limits. Check `Σ_c B_c ≤ T` with checked arithmetic as in
`crates/binary-jolt-arith/src/family/capacity.rs::capacity_charge`. Allow an empty list when the row
permits all types to be absent.

For the integer part of the shape, use the capacity key of
`crates/binary-jolt-verifier/src/statement/bigint/shapes.rs::ShapeCounts`. Do not rebind the plans to
live counts after lookup. Use the four reservation cases in
[S7, BitZ execution model](zk-formats.md#bitz-execution-model) for each legal configuration.
Bind the configuration's model even without arithmetic. Use S7's placement digest, including its
empty case, and its transcript tag. Only public reservations determine arithmetic presence.
Exclude the legacy non-port Xbigint layout whose domain still depends on live counts in
`crates/binary-jolt-verifier/src/hosting.rs::bigint_record_bits`. Include the row, public dimensions,
route, placement and model in the cache key. Require a schedule for each admitted vector under the
one-column terminal and raised budget of [S5, Planner and admission](zk-bitz.md#planner-and-admission)
(owner decision).

#### Activity and coverage

Use the class keys in `crates/binary-jolt-arith/src/family/capacity/entries.rs::RecordType`. M, Xgf128
and Zbc reserve by instruction, Xbigint by modulus and operation, straddles by load or store kind and
byte offset, and Keccak by partition. The verifier learns eligibility. To conceal which of several
singleton classes ran, reserve space in each of them.

For each class, assign local ranks in increasing cycle order. For shared tables, decompose each capacity
into descending powers of two. Sort these blocks (tiles) by decreasing size, preserving catalogue order
on ties. Place them consecutively from zero, retaining their local offsets. Use
`crates/binary-jolt-arith/src/family/dyadic_tiles.rs::DyadicTiledTable::from_counts` with capacities. Do
not use the live tiles from
`crates/binary-jolt-arith/src/family/capacity/entries.rs::RecordEntries::class_tiles`. Round the shared
domain up to a power of two. Only the tail outside the total reservation is public padding. Keep the
book's implicit padding values there.

For each local rank `i` use an activity bit `a_i` and a cycle pointer `σ_i` in `[0,T)`.
For Keccak use the existing private operation flags `s_i,f`. For every other class the single
selector is `a_i`. The new record host checks activity, flags and order across tile boundaries
in local rank order.

- Require Boolean activity and `a_(i+1)(1 − a_i) = 0`. Allow the empty and full prefixes. The
  private count is the number of ones as an integer. A binary field sum would give only its parity.
- Require Boolean Keccak flags, pairwise products zero and `Σ_f s_i,f = a_i`. Derive each port
  enable as the sum of the selectors that use it. Keep the book's one-hot check on every pointer
  digit. An inactive pointer encodes cycle zero, including the explicit or reconstructed zero digit.
- Compare adjacent pointers by binary subtraction, low bit first. Write `x_h` and `y_h` for bit
  `h` of the current and next pointer. Start with `b_0 = 0`. For `h = 0,...,log_T−1` require a
  Boolean borrow `b_(h+1) = (1 − x_h)y_h + (1 + x_h + y_h)b_h`. Require
  `a_(i+1)(1 − b_log_T) = 0`. Thus adjacent live ranks have strictly increasing cycles. Beyond
  the class use zero for the next activity and pointer. The recurrence still runs at the last rank.
  The crossing classes share one host (Records below): there only the next activity is zero at
  a class's last rank, and the next pointer is the first pointer of the following class, or zero
  after the last class.

The existing trace and family hosts check the following links over the entire reservation.

- For every live rank prove that its pointer selects a real cycle with the selected operation. Match the
  call bit `Advice` and instruction code `Imm`, or the crossing access kind, address and offset for a
  straddle. Require all applicable operands, results and port bases to agree. Distinct classes must have
  disjoint matching predicates. A cycle has only one decoded instruction.
- For each cycle `j`, the sum of `a_i [σ_i = j]` over call records must equal `Advice(j)`. The separate
  sum for crossing loads and stores must equal the crossing selector. Check these identities at the
  cycle challenge with the same pointers and selectors as the record checks. An absent family
  contributes zero. Keep the full call sum in
  `crates/binary-jolt-verifier/src/stages/router/cycles/ports/coverage.rs::check_port_advice_coverage`,
  including the binary contributions removed before the last equality.

S4 requires injectivity in addition to the book's parity check. Two active records with the same cycle pointer would cancel
modulo 2 in the binary coverage sum (finding of an **unverified outside security review**). A prefix constraint alone
leaves the pointer order unrestricted.

#### Neutral records

Apply the following rules at every inactive rank **inside** the reservation. For each stored field `X`
with neutral value `D`, enforce `(1 − a_i)(X_i − D) = 0`. For a virtual field, use
`a_i X_trace(σ_i) + (1 − a_i)D` in the family relation. Use the corresponding port enable for optional
accesses. Gate the trace agreement, address, bounds, read, write and protection terms by their enable.
Force disabled bases and increments to zero. Never impose a dummy operand on the actual contents of
register or memory address zero.

| Family | Neutral record and checks that still run |
|---|---|
| M | Use the instruction's encoding of zero operands from `crates/binary-jolt-arith/src/integer/rv64m.rs::MOpcode::dummy`. Multiplication gives zero. Division by zero sets the zero-divisor flag and returns all ones. Remainder by zero sets that flag and returns zero. Unsigned remainder needs an all-ones advice word at the instruction width. Use the encoded flags, advice and extended result in every BitZ view. |
| Xbigint | Use `crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::dummy`. For modulus `p`, multiplication has zero inputs and result. Inversion has input and result one. Both have quotient zero and slack `p − 1 − result`. Check the arithmetic and canonical range guard. The logical result causes no RAM write. |
| Zbc | Set both operands, destination result and complementary word `H` to zero. Apply the reserved class's packing to the zero product. |
| Xgf128 | Set both source pairs, old and new destination pairs and high increment `IncHi` to zero. The multiply, accumulate and Horner identities all hold. Include the reflected register increment check. |
| Zicclsm crossing load | Use zero base, zero old words and zero virtual result. Apply the reserved extraction and extension rule, including a discarded result. No read contributes to RAM access. |
| Zicclsm crossing store | Use zero base, old words and source, with both XOR increments zero. Check both increment words even where the reduction reads all ranks. |
| Xkeccak Short and Sponge | Clear all flags, inputs, initialization terms and RAM increments. Run the permutation proof on the zero initial state. Use its actual midpoint and output, which need not be zero. Remove the inactive output from the RAM target as in `crates/binary-jolt-verifier/src/stages/link/keccak/ram.rs::RamGatherPoint::output`. |

For BitZ, authenticate the filled logical rows across the whole reservation, including dummy flags and
comparison inputs. A public dummy suffix can start only beyond capacity. The BitZ bridge must bind these
logical bits to the same binary witness as the record checks. In
`crates/binary-jolt-verifier/src/bitz/bigint/reads.rs::advice_claims_with_plan` read all reserved spans.
An empty public span can require a hidden zero equality but never a branch on the decoded endpoint. For
Keccak keep the public packing, partition offsets and minimum batch padding even when every flag is
zero.

#### Public weights and hidden products

For fixed public inputs and challenges, capacities alone determine the public weights. They cannot depend
on a live count, decoded private value or padded representation of that value. A **pushed weight** is a
prover claim about a gather from the trace. Treat it as a hidden value. Use only public coefficients to
authenticate it.

For a record point `u`, let `eq(u,i)` be the multilinear equality polynomial at the bit vector of rank
`i`. Use `P_B(u) = Σ_{i<B} eq(u,i)` and `P_B(v,u) = Σ_{i<B} eq(v,i) eq(u,i)` for ordinary and weighted
prefixes. Restrict the same sums to capacity tiles for class weights. The public tail factor is
`1 − P_B(u)`. Use the capacity of the relevant table, or the class capacity in local coordinates. See
`crates/binary-jolt-verifier/src/bitz/bridge/weights.rs::prefix_mass`.

A capacity prefix alone would count dummy pointers as calls at cycle zero. For any public rank weight
`w_i`, write `Φ_i(r) = eq(r,σ_i)`. Over the binary field, use the following identity for a pointer-only
gather inside a reservation.

```text
Σ_{i<B} w_i a_i Φ_i(r)
  = Σ_{i<B} w_i Φ_i(r) + eq(r,0) Σ_{i<B} w_i (1 − a_i).
```

The existing family host proves the raw sum and adds the correction **inside the same sum-check**. Extend
`w_i` by zero outside the reservation. Write `w(u)` and `a(u)` for the multilinear extensions of
the weights and activity on that host's ranks. Add `eq(r,0) w(u) (1 − a(u))` to the raw integrand.
This term is separate from the public tail and has individual degree at most two. Open `a(u)`
against the trace, mapping shared ranks back to the local activity columns. Use one such read per
distinct reservation set and host point, in first-use order after the member's usual reads. Reuse
only identical source maps at the same symbolic point. Keep the member's window and raise its degree
to the maximum of its old degree and the added terms' degrees. S2 counts the resulting host once.

For a dummy value `D`, add `D w(u) (1 − a(u))` to the corrected operand integrand when
constructing the logical operand with that default. For operation-dependent gathers or products with variable data, keep
the selector as a factor **inside** the sum-check. At the terminal, send the required reads under pads,
record their products in S2 and open each underlying column with public coefficients. Multiplying two
multilinear evaluations generally does not evaluate the multilinear extension of their pointwise
product.

Apply this rule at all of the following sites.

- Replace the live prefix in
  `crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs::RecordReduction::weight`. Use capacities for
  BitZ equation blocks, sparse endpoints, leaf and query weights, comparison tables, tile counts and
  resource charges. Do not decompose a private count into a variable number of terms.
- In `crates/binary-jolt-verifier/src/stages/link/binary/gf.rs::packed_claim` build every reserved Zbc
  tile even for an all-neutral table. Keep the full Xgf128 increment read. Derive presence of every
  family, gather, column reduction and port member from public geometry.
- In `crates/binary-jolt-verifier/src/stages/reduce/ports/check.rs::MemberEnds::column_values` use
  capacity tiles for ordinary and joint masses. Keep lane masks public. Keep the enabled flag and pushed
  trace values private.
- At the two straddle family hosts use the crossing activity `a(u)` as the selector factor in place
  of the capacity tile, in the RAM members and in the link weights and table, whose class term is
  the public code `K_T` of each tile times `a(u)`. Send `a(u)` after the endpoint fields and open it
  as runs of the records host's activity column, one per tile.

**Port traversal.** In
`crates/binary-jolt-verifier/src/stages/reduce/ports/builder/terminal.rs::MemberPlan::evaluate_in` start the
carry state at `(1,0)`. For each matrix in order form `next[j] = Σ_i state[i] M[i,j]` over all
structurally present entries. Remove the `input.is_zero()` skip for hidden states. Only absent entries
and the public initial state permit simplification. Use the same traversal for counting, proving and
recording. Resolve aliases by public column identity, never by equality of values.

**Xbigint terminal.** Use [S2, Intermediate products](zk-pads-and-residual.md#intermediate-products)
and [S5, Committed quotient and binary opening](zk-bitz.md#committed-quotient-and-binary-opening)
for the split reads and their products. The combined clear claim in
`crates/binary-jolt-verifier/src/bitz/bridge/bigint_record/terminal.rs::PointerCertificate::bigint_claims_with`
uses each digit as a mirror coefficient, so only a domain with public digits may build it. Require separate public
linear weights for each direct digit `D_j`, required reflected digit `M_j` and padding read `G`,
including vanishing multipliers.
Move each public affine constant to the target as in
`crates/binary-jolt-verifier/src/bitz/bridge/certificate.rs::PointerCertificate::claims_with`.

For the digit product in
`crates/binary-jolt-verifier/src/bitz/bridge/bigint_record/terminal.rs::PointerCertificate::bigint_terminal`
use the following weights. Here `c` is the coverage coefficient, `v_t` the membership point of
tensor `t` and `m_t` its public membership factor at the bit challenge.

```text
w(u) = c P_B(u) + Σ_t m_t P_B(v_t,u)
dead(u) = 1 − P_B(u)
```

`dead` multiplies `G` and denotes only the **public tail**. Keep the equality factor, constant and
mirror terms of `crates/binary-jolt-verifier/src/stages/link/pointer.rs::MirrorCertificate::residual`.
Add the separate activity correction above for the pointer gathers. Neither the padding check nor
the mirror check replaces it. Update the later reduction and its claim count together.

Use one fixture across S2, S4 and S5. Take the capacity 13, live 9 case and points from
`crates/binary-jolt-verifier/src/bitz/bridge/bigint_record/terminal.rs::bigint_digit_and_combined_claims_open_reserved_spans`.
Use that fixture's cycle and record points, membership tensors, bit point, mirror draws and
coverage coefficient. Replace its live prefix in the weights with the capacity prefix. Repeat
with an empty live prefix at identical draws. A hand trace computed from source shows that at `log_T = 25`
the 8 digits and 8 mirrors give 17 reads in place of 9, **8 extra**, excluding activity and
intermediates. Match every read to direct evaluation and check the same weights in both runs.

Rulings for the split reads:

- A stage domain declares public digits with `crates/binary-jolt-verifier/src/domain.rs::StageDomain::PUBLIC_DIGIT`,
  which reads its value as a field element. Only such a domain, the clear domain among them, keeps the
  combined read: the direct digits and one combined read, 9 sends at the fixture. Every other domain,
  whatever its value type, sends and opens the split reads. That one capability fixes the sent width,
  the terminal, the claims and the later reduction's plan, and no caller picks a form.
- A hiding proof sends the split reads in the certificate's read order: the direct digits, the
  reflected digits in digit order, then `G`. Their claims follow the same order.
- Each split claim opens its read's own stored weights. The multipliers `β_j D_j` and `dead` enter
  only the terminal. So a vanishing multiplier drops neither a send nor a claim.
- The terminal takes `w·Π_j D_j` first and then the `OneHot_P` terms of
  `crates/binary-jolt-verifier/src/stages/link/pointer.rs::mirror_terms`. Each pair `(D_j, β_j e M_j)`
  for the equality factor `e` stays pending. The constant and the `G` terms join the affine target.
- The later cycle reduction plans the split count, followed by the Xbigint port claims (sent or
  deferred), as the Xbigint suffix of a domain without public digits.
- Until the capacity prefix lands, `P_B` and `w` use the live prefix, and the activity correction
  is absent.

#### Private halt and advice

**Release gate.** No admitted ZK proof carries a public `final_pc`. The verifier reads the final
PC only in the endpoint lanes. `memory.bytecode` checks it as the last successor, and the
endpoint lookup below checks its index, PC and halt.
Under [S7, Policy and certification](zk-formats.md#policy-and-certification), the first
integrated proof (M5-9) runs only under the experimental policy, and release requires the
private halt below (M6-7).

**Halt.** For Single and Last let `f` be the final PC bits and `h` the private bytecode index
bits. Keep the entry and every successor equation. Replace the public `FinalPc` term in
`crates/binary-jolt-verifier/src/stages/memory/bytecode/bytecode_read.rs::BytecodeReadAddress::new`
by the same word lift applied to `f`, times `eq(r_3,T−1)` at the cycle challenge `r_3`. Thus the
last successor equals the private endpoint even with no stalls. Move the committed route's
`EqFinal` halt term and the public test in
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::check_public_halt` into the
same private lookup below. Do not reveal the index to the static opening. On such a row the
address claim has no `κ` summand on either route, and the batch still draws `κ`.

For bytecode index `k` define `V(k)` to be one if the checked PC from
`crates/binary-jolt-arith/src/bytecode/grid.rs::Grid::pc_at` passes
`crates/binary-jolt-verifier/src/statement.rs::check_final_pc` and maps back to `k`, zero otherwise.
Let `W(k)` be that PC packed in the low field bits, zero on invalid indices. This checks the base,
stride, range and odd tail. Let `H(k)` be the packed linear combination in
`crates/binary-jolt-verifier/src/public/bytecode/halt.rs::HaltSuccessor`. The value one requires
`SUCCESS` for normal completion or `EBREAK` for panic, a zero low immediate and equal source
register names. A self-loop alone cannot satisfy this test. Use the multilinear extensions of
these tables and `E(h,k) = ∏_l (1 + h_l + k_l)`. The halt host checks

```text
Σ_k E(h,k) [λ V(k) + μ W(k) + ν H(k)] = λ + μ pack(f) + ν.
```

For First and Middle, `f` is the outgoing PC before padding and `h` its text index. Run the
same endpoint lookup with `H` replaced by the sum of the valid instruction variant selectors
excluding `SUCCESS` and `EBREAK`. Require a text row even when the physical suffix uses PAD.
For Last with an exact public halt policy, also equate `pack(f)` to the caller's checked PC.

At cycle `j` let `x(j)` denote the fetched bytecode index bits and `p_j` the stall bit. On Single
and Last require
`p_j = E(h,x(j))`, a suffix of stalls and zero increment on a stall. On Single the endpoint
vector sends `p(r_3)` after `f` and `h`, and the address batch of `memory.bytecode` checks
`p = E(h,x)` by adding `ω p(r_3)` to its input claim and `ω E(h,r)` at its address point `r` to
the router fold of `reduce.cycles`. For a committed program the endpoint lookup obliges the
private `H(r_lookup)`, the halt table's linear form in the bytecode face at the lookup's final point
`r_lookup`, to the joint opening before the stall host's exit. This point is not the address batch's
point `r`. `p(r_3)` is read at the router cycle point, and no separate
bit check is sent for `p` outside the stall host. After the endpoint lookup the stall host runs
`log_T` rounds of `Σ_u eq(τ,u)[a p(1+p) + b p(1+p⁺) + c p Inc] = 0`, with `p_T = 1` in `p⁺`, and
obliges its exit `p(ρ)`, `p⁺(ρ)` and `Inc(ρ)` to the trace opening. The normal fetch, transition,
register and RAM checks still run. Each stall executes the claimed halt, preserves state and points
to itself. Since both halt instructions are self-loops, any earlier halt must already be the
endpoint. If the entry is a halt, all rows stall. This case applies only to a single proof.
Under [S6, Part A. Flat private continuations](zk-continuations.md#part-a-flat-private-continuations)
the assembler ends a multi-chunk run in the chunk whose successor reaches the halt, even exactly at
a cut. It must never append an empty last chunk.

**Advice.** Use `crates/binary-jolt-verifier/src/advice/mod.rs::scoped_row_for_entry` for the
committed key, admitted row, metadata and statement caps. For region geometry apply
`crates/binary-jolt-verifier/src/advice/mod.rs::AdviceRegion::new` with
`A = max_untrusted_advice_size` in place of the length. Keep the alignment, power-of-two,
word rounding and exponent bounds. Bind capacity throughout the advice session and
`crates/binary-jolt-verifier/src/advice/execution.rs::common_payload`. Commit afresh even for
repeated bytes. Only genesis proves the advice relation. Later chunks bind the same identity
without another opening.

Let `z_i` be the private prefix bit for byte `i`. Require a nonempty prefix on advised rows.
Zero every inactive byte and every extra packing word. Pack words little-endian. Map exactly
the capacity words to initial RAM and use zero weight outside the region. Use capacity in
`crates/binary-jolt-verifier/src/advice/reduction.rs::full_weight`. The region's size is then `A`,
a power of two of at least eight bytes, so
`crates/binary-jolt-verifier/src/advice/reduction.rs::finish` never takes its partial-word
branch, which clear rows keep. Over the stage domain it checks the terminal as one zero check of
the terminal plus the columns under the public word, full and partial weights, and the claim it
compresses reaches the advice opening only as a clear claim until the opening runs privately.
Return only successful
verification, never the length returned by
`crates/binary-jolt-verifier/src/verifier/entry.rs::RequiredSingle`.

The verifier looks up the guest interface by the admitted registration digest and program key
digest in trusted preprocessing. Require [S7, Sessions and transcript domains](zk-formats.md#sessions-and-transcript-domains)
to bind its convention with the program before any challenge. Reject conflicting declarations.
Never infer the convention from the advice or from guest instructions.

- **Raw bytes** apply to existing guests with no declared length interface. The length is existential.
  Any nonempty prefix within capacity with a zero suffix suffices. Trailing zeros need no unique
  boundary. No out-of-band guest length may be inferred from this relation.
- **Framed bytes, version 1** require explicit opt-in by the registered guest interface. The guest
  reads a little-endian unsigned 64-bit payload count at `untrusted_advice_start`. It counts bytes
  after the first eight bytes. The private prefix includes those eight bytes. Require `A ≥ 8`,
  `z_7 = 1` and a count at most `A − 8`. A zero payload is valid. Reject unknown versions or a
  guest that requires a length without a matching admitted convention. Keep this route disabled
  until the crossed-convention fixture passes for the same registration and key.
- **Convention 3, later root only.** Use the advised Single shape for the last recursion guest.
  Keep its admission cells disabled. The entire wrapper occupies `A` bytes, including zero
  fill. Require `z_i = 1` for every `0 ≤ i < A`. The first word counts base chunks and
  never determines a byte boundary. Use [S7, Reserved package and last-node formats](zk-formats.md#reserved-package-and-last-node-formats)
  for the wrapper codec. The guest checks the count and branch under
  [S6, Part B. ZK at the last recursion step](zk-continuations.md#part-b-zk-at-the-last-recursion-step).
  It bounds the private context, list and item lengths, consumes each slice exactly, checks
  canonical alignment and requires every padding byte and every unused wrapper byte to be
  zero. Neither branch changes the outer prefix, host schedule or opening weights.

The following linear equation applies only to version 1 framed bytes. Enforce it across
the trace and advice commitments with `z_A = 0`. `pack` places bit `l` in binary field basis
position `l`. The prover never sends the frame separately.

```text
pack(first advice word) = Σ_{i=7}^{A−1} (z_i − z_(i+1)) pack(i+1−8).
```

Exactly one difference is set for a valid prefix. Compute each public offset as a checked integer
before packing. This equality enforces the bound without modular length arithmetic.

#### Shape columns and check order

A **host** here runs one sum-check or a scalar check with no rounds. Let `t = log_T` and
`n = log_K_bytecode`. Derive the following flags from the admitted role. Genesis initializes
RAM and registers. Only a terminal role checks public output. An **input** or **output** side
refers to a cut, distinct from public input or output.

| Role | Genesis | Terminal | Cut sides in local order | Cycle columns in order | Endpoint `f,h` |
|---|---|---|---|---|---|
| Single | Yes | Yes | None | `p` | Halt |
| First | Yes | No | Output | `d,e` | Outgoing text successor |
| Middle | No | No | Input, output | `d,e` | Outgoing text successor |
| Last | No | Yes | Input | `p,d,e` | Halt |

`p_j` marks a halt stall. In every multi-chunk role commit a Boolean `d_j` marking rows
after the last active row and a Boolean `e_j` marking that last row (`cut_edge`). Use the
private cut relation in [S6, Part A. Flat private continuations](zk-continuations.md#part-a-flat-private-continuations).
First and Middle use the program's PAD instruction on the suffix. Last uses stalls and checks
`d = p`. Reserve `b` for record borrows. No column or event depends on whether a suffix is empty.

**Relative witness positions.** Concatenate the following bit ranges without gaps. Each range
starts at the sum of the preceding lengths. Use increasing row order within a column and low
bit first within a word. An absent range has length zero.

| Range in order | Length in bits | Source order |
|---|---:|---|
| Endpoint | `64 + n` | `f` then `h`, one bit per scalar column |
| Cycles | `T` per listed column | Role table above |
| Classes | `(1+t) A_t` | Columns `a,b_1,...,b_t` of `A_t` bits each, each holding the records in increasing global ID in its first `Σ_c B_c` bits and zero after them |
| Advice | `A` only for advised genesis | `z` in byte order |
| Hash witnesses | `U` per present side in the hash variant only | Local side order, with `U` defined below |

For `q_cyc` cycle columns, `g` the advised genesis flag and `v` present hash sides, supply
`W = 64 + n + q_cyc T + (1+t) A_t + g A + v U` bits. Compute the last term as zero
outside the hash variant. The Classes range has the fixed length `(1+t) A_t` for the
allowance `A_t = max(2^(t−4), 64)` of [S3, Public layout and one offset function](zk-whir.md#public-layout-and-one-offset-function),
so `W` does not depend on the reservations. Class `c` occupies ranks `S_c` through
`S_c + B_c − 1` of each column, with `S_c = Σ_(c' < c) B_(c')` over the classes before it in
ID order. The entry refuses `Σ_c B_c > A_t`. Until Xgf128 and Zbc classes join the records
host, `Σ_c B_c` and the Classes range cover the reserved Keccak, Zicclsm crossing and Xbigint
classes only, and the record host's activity and order checks run over those classes; Xgf128 and Zbc classes stay
outside them at full capacity ([S3, Public layout and one offset function](zk-whir.md#public-layout-and-one-offset-function)). Charge `W` separately from pads and masks. Reuse existing pointer,
payload and Keccak flag cells. WHIR boundary tables and certificate inputs are separate sources
under [S3, Flat continuations and a later root](zk-whir.md#flat-continuations-and-a-later-root).
Use [S3, Public layout and one offset function](zk-whir.md#public-layout-and-one-offset-function)
for absolute positions. Each column denotes its multilinear extension on the host domain.
Scalar bits are constant across other domains.

**Boundary reads.** Follow [S6, Opening schedule and cut certificate](zk-continuations.md#opening-schedule-and-cut-certificate)
for RAM requests and logical state coordinates. In the WHIR variant read state bits from that
side's state commitment. In the hash variant read them from that side's trace witness. Use one
source throughout the register, PC and hash checks. Keep the two sides of Middle distinct.

1. Immediately after the local RAM requests and before `memory.value` send one vector of
   register evaluations, one field per present side in local order. Omit an empty vector.
   Use the existing register point `a_reg` and bit point `r_bit` from
   `crates/binary-jolt-verifier/src/stages/memory/value/val_evaluation.rs::RegistersValEvaluation`.
   Weight bit `l` of register `i` by `eq(a_reg,i) eq(r_bit,l)`. Use the input value for
   initial registers and the output value for final registers. Genesis uses public zero.
   Terminal roles omit the final register claim. Neither this vector nor the endpoint draws
   a challenge. For each side register the evaluation first, then append S3 zero-target
   equations for `x0` and the unused stored words in increasing word order, one packed word
   per equation. Finish that side before the next. Treat absent register slots as constant zero.
2. Immediately before `crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::from_upstream`
   prepares `memory.bytecode` inputs, send the endpoint vector in the table below. Read PC
   bits by unit weights. Use the incoming PC in the entry word lift when present and the
   trusted entry otherwise. After registering all endpoint lanes, append one S3 equation
   with target zero for packed trace `f` minus the packed output PC when that side exists.
   Reuse the endpoint handles for subsequent checks.
3. First and Middle also send `e(r_3)` in that vector, with weights `eq(r_3,j)` on `e_j`.
   For a key with PAD use the following `FinalPc` term in place of the public cut correction
   in `crates/binary-jolt-verifier/src/stages/memory/bytecode/bytecode_read.rs::with_cut`.
   Here `L` is the bytecode word lift at `r_bit` and `P` is the public PAD PC.

   ```text
   eq(r_3,T−1) L(P) + e(r_3) (L(f) + L(P))
   ```

   Keep the ordinary next-fetch contribution for `j < T−1`. The displayed term corrects it
   at a short cut and supplies the last successor. Record the hidden product in S2. Use this
   expression even for a full chunk. Without PAD require a full chunk and use `eq(r_3,T−1) L(f)`. Keep the scheduled edge read and check it
   against `eq(r_3,T−1)`. Last uses the ordinary halt term.

**Host order.** Keep the existing binary hosts through the last column reduction. Then run the
lookup, cycles, records, advice and boundary hash checks in table order before S2's intermediate
block. On a route without a column reduction the lookup follows the sheet fold's column draw.
Defer openings to S3. Each new host runs alone. Vector lanes run low to high. Omit only the
entries that the public role, variant or capacities exclude.

Each host with private exit lanes sends **one vector** in the listed lane order. Its width
counts binary field elements. An empty exit has no send, label or event ordinal. Use
[S7, Events, randomness and grinding](zk-formats.md#events-randomness-and-grinding) for framing.
Write `[condition]` for its public indicator. For a record class let `F_c` count its Keccak
flag lanes (zero for other families) and `G_c` its packed payload groups below.

| Host and window | Individual degree | Exit width | Ordered terminal reads and opening sources |
|---|---|---|---|
| Registers, before `memory.value` | No rounds | Number of present sides | Boundary reads above |
| Endpoint, before `memory.bytecode` | No rounds | `64 [input] + 64 + n + [output]` | Incoming PC bits if present, `f,h` from the trace, then `e(r_3)` if outgoing |
| Endpoint lookup, `n` rounds | 2 | `[committed program]` | The role's static `H` at the final point. In public mode derive it locally. Reuse `h,f`. |
| Cycles, `t` rounds | `max(3,n+1)` | `2 [p present] + 2 [d present] + [e present] + n + 1` | In role column order read each current column followed by its shift for `p,d` only. Then read `x` from trace bytecode indicators and the packed trace increment. Reuse `h`. |
| Records, one host over every positive `B_c` in ID order, `log₂ A_t` rounds for the crossing classes | 3 | `2 + F_c + 3t + G_c` | `a,a⁺`, flags in flavour order, current pointer bits, next pointer bits, `b_1,...,b_t`, then stored payload groups. Activity and borrows use the new bits. Flags, pointers and payloads use the original record cells. |
| Advice, only for advised genesis, `log₂ A` rounds | 3 | 3 | `z,z⁺` from the new trace bits, then the packed byte from the advice commitment |
| Hash variant, one Keccak batch per present side in local order | S2 Keccak schedule for the admitted depth | 0 additional exit lanes | Hash reads below. The linear links add no rounds. |

Single replaces the endpoint and cycles rows with the rows below and keeps the other rows.

| Host and window | Individual degree | Exit width | Ordered terminal reads and opening sources |
|---|---|---|---|
| Endpoint, before `memory.bytecode` | No rounds | `64 + n + 1` | `f,h` from the trace, then `p(r_3)` from the shape cells at the router cycle point |
| Stall, after the endpoint lookup, `t` rounds | 3 | 3 | `p,p⁺` from the shape cells, then the packed trace increment. It reads no `x`. |

Apply these rules to produce the same events in the counter, prover and verifier.

1. Send the register and endpoint vectors once at the sites above. Check `v(v−1)=0` on each
   endpoint bit in vector order. Exclude the field evaluation `e(r_3)` from bit checks, and on
   Single exclude `p(r_3)`, which follows `h`.
   Then record in S2 as affine rows the exact halt PC check and the no-PAD edge check,
   in that order when applicable.
   At the endpoint lookup the verifier draws `λ,μ,ν` in that order and uses the displayed sum and
   target. Evaluate `E` by left multiplication in increasing bit order, then multiply by the
   bracket. Use the static linear combination for `H`, even if the result is zero.
   The group `λ,μ,ν` has loss one, so its schedule difficulty is zero and it carries no nonce.
   The Single stall group `τ, a, b, c` has loss `t + 1`, so its schedule difficulty, which
   comes before `τ`, is positive for every `t ≥ 1` and it carries one nonce.
2. For each cycle, record and advice host draw a point `τ` of the window dimension from
   low variable to high,
   then one independent coefficient per equation below in list order, including the first.
   Sum-check `eq(τ,u)` times the linear combination of left sides minus right sides over Boolean
   `u` against zero. Use independent full binary field draws without rejection for these
   hosts and the endpoint lookup, including round challenges. Use
   [S7, Events, randomness and grinding](zk-formats.md#events-randomness-and-grinding)
   for draw sites and [S7, Seed streams and grinding](zk-formats.md#seed-streams-and-grinding)
   for the nonce search. The hash batch uses the Keccak draw rules below.
3. For the lookup, cycles, records and advice bind the low variable first. Use S2's
   compressed Boolean round without factoring out equality,
   with the table degree as fixed width. Draw the round challenge after absorbing that round.
   Pad each private lane independently and send the whole exit as one event. Exclude public
   evaluations and explicit reuses. A singleton record host still draws its equation
   coefficients and sends its full vector. An absent class consumes no events.
4. Bind every private lane to its named source through S3's joint opening in host and lane order.
   For a terminal point `r`, weight row `i` by `eq(r,i)`. A superscript `⁺` reads row `i+1`
   with that same weight. Never wrap. Substitute zero past the logical end except `p_T = d_T = 1` for present columns.
   Move public constants to the target. Give a structurally zero shifted read a padded zero
   lane and an equation with empty source support. Keep products of hidden lanes in S2.

The following lists fix the equation and source order. A bit check on `v` means `v(v−1)=0`.

- **Cycles.** For Last check the bit `p`, `p(1−p⁺)=0`, `p−E(h,x)=0` and
  `p Inc=0` in that order. For roles with `d` append the bit check on `d`,
  `eq(u,0)d=0`, `d(1−d⁺)=0`, the bit check on `e` and `e−(1−d)d⁺=0`. For Last append
  `d−p=0`. For First and Middle append `d−E(pad_index,x)=0` when PAD exists or `d=0`
  otherwise, then `d Inc=0`. Keep the normal instruction and state checks throughout.
  On Single the stall host checks the bit `p`, `p(1−p⁺)=0` and `p Inc=0` with the coefficients
  `a,b,c` in that order, and it has no `p−E(h,x)` term. The address batch of `memory.bytecode`
  checks `p=E(h,x)` instead: it draws `ω` after its optional straddle draw, adds `ω p(r_3)` to
  its input claim and adds `ω E(h,r)` at its address point `r` to the router fold.
  Form `E` in the lookup's order. Decode `x` by indicator parity as in
  `crates/binary-jolt-arith/src/layout.rs::Layout::bytecode_index` and pack the increment bits
  of `crates/binary-jolt-arith/src/layout.rs::Layout::inc`. These are linear reads.
  Until the cycles host exists, a First or Middle chunk runs the cut host after the stall host,
  `t` rounds of degree three whatever `n` is. It checks the five equations for roles with `d`, then `d Inc=0`, with the coefficients `c₀,…,c₅`,
  and it has no `d−E(pad_index,x)` term. Its initial group `τ, c₀, …, c₅` has loss `log_T + 1`,
  and its exit is one vector send of `d, d⁺, e, Inc`.
- **Records.** Check the bit `a`, the prefix, then for Keccak the flag bits, flag pairs in
  lexicographic order and their sum against `a`. Use
  `crates/binary-jolt-arith/src/keccak.rs::KeccakPartition::flavours`. For each pointer bit
  in turn check `(1−a)x_h=0`, the next borrow bit and its recurrence. Check the final borrow
  gate, then one neutral equality per payload group. Decode each pointer bit by summing the
  digit indicators whose value has that bit set. The family host still proves one-hotness.
  The Keccak, Zicclsm crossing and Xbigint classes are its callers so far. One host proves
  all their reserved classes, in ID order, over the global rank `j < A_t` of the Classes
  columns, where class `c` holds ranks `S_c` through `S_c + B_c − 1`, and the entry refuses
  `Σ_c B_c > A_t`. It runs after the stall host when at least one such class is reserved, and its events carry member 0. Its `log₂ A_t` rounds depend on `t` alone, so
  they do not reveal `Σ_c B_c`. Without a Keccak class its initial group `τ, c₀, …, c_(2+3t)` has loss
  `log₂ A_t + 1`, like the advice host's, and its exit sends `a, a⁺`, the pointer bits `x_h`,
  the next pointer bits `x_h⁺` and the borrows `b_1..b_t` in that order, with `b_0 = 0` and
  `b_(h+1)` the borrow out of pointer bit `h` of `x − x⁺`. With a Keccak class the group adds
  four coefficients, `c₀, …, c_(6+3t)`, and the exit adds the flags `s_0, s_1` after `a⁺`.
  The Keccak classes have the lowest IDs, so their ranks come first, and the sum
  check reads `K (s_0 + s_1 + a) = 0` for the public indicator `K` of those ranks, which the
  verifier evaluates at the final point. Flag `f` is pointer bit `t + f` of the record's
  flag cell, and other ranks have no flag cells. Every lane is zero from rank
  `Σ_c B_c` on. The shift `a⁺(j) = a(j+1)` stays inside a class: it is zero at the last rank
  `S_c + B_c − 1` of every class, so the prefix check makes each class's activity a prefix and
  the final gate never compares two classes. The next pointer `x⁺(j) = x(j+1)` crosses class
  boundaries, and there the borrows compare the last pointer of one class with the first of the
  next, which the gate ignores. So the final gate makes each class's active pointers strictly
  increase. The lanes `a`, `a⁺` and `b_h` read the Classes columns at the final point: `a⁺`
  is the shifted read of `a` minus, for each class boundary `S_c > 0`, the bit `a(S_c)` at
  weight `eq(ρ, S_c − 1)`. The lanes `x_h` and `x_h⁺` read the trace's pointer indicators of
  rank `j` through the class that holds `j`, at its local rank `j − S_c`, as below. A `k`-bit digit's blocks of `2^l` indicators, from `l = k − 1` down to 0, hold the values
  `2^k − 2^(l+1) + 1` through `2^k − 2^l` in order, as in the clear pointer decoding, and value 0
  sets no indicator. Value 9 of a four-bit digit is indicator 0 of the second block. For both current and shifted reads map the **resulting local rank** through the capacity
  tiles before addressing a shared table. For class-local tables use
  `crates/binary-jolt-arith/src/family/capacity/table.rs::RecordTable::pieces`.
  Extend all local columns by zero beyond `B_c`. Use `D P_B(u)` for a constant dummy group
  `D` in the neutral equality, so the public extension satisfies it.
- **Payload groups.** Enumerate the remaining stored bits of one record in increasing logical
  segment order then column offset before physical placement. Exclude pointer indicators and
  operation flags. Pack consecutive bits low first into groups of at most 128, starting a new
  group at each segment or change of enable. Never split a group at a dyadic tile boundary.
  Use the class activity for unconditional groups and the port enable for optional groups. Zero-fill the high bits of the last group. The family host checks virtual
  operands and permutation outputs. They add no stored group.
  In the crossing families, as built, the pointer indicators are not a stored group. Both
  families check the decoded base with one `η` after the ports'
  (`crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs::PortFamily::parameters`):
  `PortBounds` checks it as `η_B E_g (1 − a) Base` at `τ`. Only stores have the 128-bit `Δ`
  segment, which two more `η` check. Its increment words `Δ₀, Δ₁` are lane-scoped reads that
  the endpoint evaluates at `r_bit`, so `LinkWeights`, the family's member with lanes, checks
  them as `E_u (1 − a)(η_0 [ℓ < 1] + η_1) W(ℓ)` at the link point `u`: `η_0` weighs the masked
  sum and `η_1` the whole-lane sum. So `Δ₀` has weight `η_0 + η_1` and `Δ₁` weight `η_1`, and
  equal words cannot cancel. Both reads already open at the family's endpoint.
- **Advice.** For every convention check the bit `z`, `z⁺(1−z)=0`, `eq(u,0)(1−z)=0`
  and `(1−z) byte=0` in order. Use byte offset `i` in the committed little-endian advice
  words. Raw bytes require no further equation. For framed bytes, version 1, append
  `eq(u,7)(1−z)=0` and register the first-word equation after the terminal equations
  without a draw or send. For convention 3 append `1−z=0` instead. Give it the next
  equation coefficient and omit both framed-byte checks. Keep the ordinary shifted read
  with `z_A = 0` and the same exit vector. Physical padding outside `A` never participates.
  Until the cycles host exists, the advice host runs after the stall host and the records host
  on Single, and after the cut host and the records host on First. Its
  initial group `τ, c₀, …, c₃` has loss `log₂ A + 1`, and its schedule difficulty comes before
  `τ`. Its exit is one vector send of `z, z⁺, byte` in that order. For raw bytes its terminal is
  the single final pair `(1−z) · eq(τ,r) [c₀z + c₁z⁺ + c₂eq(r,0) + c₃byte]` with the public
  `eq(r,0) = Π(1−r_i)`, so it adds no intermediate product. For raw bytes the prover sets
  `z_i = 1` exactly below the byte length of its advice region. Any valid prefix would also
  satisfy the equations.

**Hash reads.** In the hash variant use [S6, Boundary PC and register choices](zk-continuations.md#boundary-pc-and-register-choices)
and the preimage in [S7, Reserved package and last-node formats](zk-formats.md#reserved-package-and-last-node-formats).
Let `m` be the number of permutation calls for that padded preimage, `s` the number of round
segments at the admitted depth and `L_state` the bit length of a Keccak permutation state.
For each side reserve the following `U` bits in the trace. Use S6's candidate state salt
for pricing (**unverified outside security review**, P7). It is separate from the leaf policy.

- Store the secret salt and the canonical PC and register bits in the order and widths of
  those sections. Use their combined bit length as the first part of `U`.
- Append `m s L_state` bits. For each real permutation in sponge order store the state after
  each segment in increasing segment order, including the output. Within a state use increasing
  Keccak lane and then bit index. Omit virtual slots from `U`.

Use the smallest supported instance count covering `m` in
`crates/binary-jolt-keccak-gkr/src/shape.rs::Shape`. The segment-zero input is the padded
message block, extended by zeros over the capacity lanes, XOR the preceding output.
Start with the zero state. Map message bits directly to
public constants or the salt and state bits above. For later segments read the preceding
segment output. Fill unused instances with the public permutation of a zero input, including
its actual intermediate states. Set unused lane and segment slots to zero.

For each cut fixture use the depth admitted by
[S6, Boundary PC and register choices](zk-continuations.md#boundary-pc-and-register-choices).
In the ZK adapter replace the clear wrapper's fixed-depth checks at these sites.

- `crates/binary-jolt-keccak/src/wrapper.rs::PermutationStatement::new` checks the admitted
  depth and the full instance point length.
- `crates/binary-jolt-keccak/src/wrapper.rs::gkr_schedule_with_ticks` and
  `crates/binary-jolt-keccak/src/schedule.rs::EventSchedule::new` validate that same depth
  for proving and replay. Keep the tick check. Include depth in the cache key of
  `crates/binary-jolt-keccak/src/schedule.rs::EventSchedule::shared`.
- `crates/binary-jolt-keccak/src/wrapper.rs::Adapter::observe` checks the native depth
  observation against the admitted shape. Derive message counts and nonce sites from that
  shape. Preserve the inherited frames at both depths under
  [S2, Order of events](zk-pads-and-residual.md#order-of-events). Leave clear admission unchanged.

Run one standalone batch for each side even if the guest makes no Keccak calls. Draw a fresh
full-field instance point low coordinate first, one coordinate per instance index bit.
Send the packed output words as one vector in lane order, weighting instance `i` by `eq(point,i)`.
Its width is the lane count of `crates/binary-jolt-keccak-gkr/src/lib.rs::OutputClaim`.
Use [S2, Order of events](zk-pads-and-residual.md#order-of-events) and
[Challenges and grinding](zk-pads-and-residual.md#challenges-and-grinding) for Keccak, with the
unshared phases of `crates/binary-jolt-keccak-gkr/src/schedule.rs::gkr_phases` and the
round forms of `crates/binary-jolt-keccak-gkr/src/schedule.rs::gkr_schedule_with_ticks`
with no shared ticks.
Reuse the lane handles at the wrapper observation. Finish one side before starting the next.

At each batch exit register the middle read when present, then input and output reads from
`crates/binary-jolt-keccak-gkr/src/claims.rs::Claims`. Use `eq(point,index)` at each returned
point in its logical bit order. Substitute the input map above before forming linear weights.
Move public terms to the target. Append one S3 packed equality per digest word in order, selecting
the corresponding word of the last real output against the public digest. These linear links
add no sends. A single segment has no middle read. Never export a local state read or pad to
the certificate.

#### Pad region sizing

For each candidate geometry of an admitted shape run the counting verifier before any challenge.
Use symbolic values. Identify an event by stage, member, occurrence, field, encoding, width and
action. Count after compression, zero filling and alias removal. For each new ordinary sum-check
count its window length times its degree plus its transmitted terminal lanes. Count only the
scheduled vectors for the register and endpoint checks. Include earlier activity reads, changes
to shared degrees and each present boundary batch. Never prune a term on a sampled value.

Use [S2, Send inventory](zk-pads-and-residual.md#send-inventory) for binary events and
[S2, Public layout and private coordinates](zk-pads-and-residual.md#public-layout-and-private-coordinates)
for their ordered subtotal in field cells. Require one action for each send in
[S5, Committed quotient and binary opening](zk-bitz.md#committed-quotient-and-binary-opening),
including all common root evaluations, sparse endpoints and the hosted auxiliary reduction.
Count joint rounds once. Take integer storage in bits from [S5, Integer pads](zk-bitz.md#integer-pads)
(the `b + 136`-bit pad width comes from an **unverified outside analysis**, P4 and P6).
The 31 to 111 prime-field sends that the clear wire census computed from source for full clear profiles do not enter
the binary subtotal.

Supply those ranges and the role's `W` bits to
[S3, Public layout and one offset function](zk-whir.md#public-layout-and-one-offset-function).
Use [S3, Sizing and schedule selection](zk-whir.md#sizing-and-schedule-selection) for candidate
ranking, alignment costs, the private fraction and the one-sheet policy. Reject overflow,
unsupported degrees or no fit before allocation. Cache by complete public shape, including
role, state variant, geometry and protocol version. Check exact consumption. Bind the pads and
masks as private trace-codeword inputs before the first stage challenge.

Pass the ordered equations from [S2, Opening contract](zk-pads-and-residual.md#opening-contract)
to [S3, Checked equations and packing](zk-whir.md#checked-equations-and-packing) for one joint
opening. Require zero extension, including unused advice words. Use S3's
[Opening event order](zk-whir.md#opening-event-order) for opening events and
[S7, Root spacing and private leaves](zk-formats.md#root-spacing-and-private-leaves) for
transcript spacing. No private summand gets a separate clear opening.

**Physical padding and hiding requirements.**

- Apply the owner's version 1 trace floor from S3, Sizing and schedule selection, and the
  admission checks in [S7, Catalogue and generators](zk-formats.md#catalogue-and-generators).
  Zero-extend the physical trace prefix. Keep logical `T`, sheet indices, `A`, workload
  limits and all role columns unchanged. Give extension positions zero logical weight.
  Apply S3's sampled-capacity rule to small advice and [S5, Planner and admission](zk-bitz.md#planner-and-admission)
  to the auxiliary input. Reject exhaustive private levels, including joins. The small-input
  observations come from an **unverified outside analysis** (P6 and P9).
- Require the rounded lane seed allocation in [S3, Lane geometry and encoding](zk-whir.md#lane-geometry-and-encoding)
  at every private level (**unverified outside analysis**, P2 and P9). For repeated boundary uses
  apply [S3, Flat continuations and a later root](zk-whir.md#flat-continuations-and-a-later-root).
  Keep the two-use allowance provisional until joint review. Apply the unsalted leaf policy
  of [S3, Leaves, commitments and sessions](zk-whir.md#leaves-commitments-and-sessions)
  (**unverified outside analysis**, P9). Require its sample protection (**unverified outside analyses**,
  P2 and P6).
- Use [S7, Seed streams and grinding](zk-formats.md#seed-streams-and-grinding)
  for proof randomness and least-nonce grinding, including accelerators. Apply the binary
  cover restrictions in [S2, One residual zero-check](zk-pads-and-residual.md#one-residual-zero-check).
  For every prime residual coordinate import the support, retries and exhaustion rule from
  [S5, Prime-field events](zk-bitz.md#prime-field-events). Include its retry costs in P6.
  The hiding assumptions for grinding, nonces and covers come from an **unverified outside
  analysis** (P1, P4, P6 and P9).

The following **binary stage pad counts are computed from source** by the census of the clear wire format in
[S2, Send inventory](zk-pads-and-residual.md#send-inventory), which gives its fixtures and method, for the current
stage sends. Each row is a separate projection. The full configuration uses a committed program with
advice and selected classes of every family.

| Census profile | `log_T` | Capacity per present type | Each encoded clear live count | Binary sends |
|---|---:|---:|---:|---:|
| Public RV64I without advice | 22 | Absent | Absent | 759 |
| Public RV64I without advice | 26 | Absent | Absent | 831 |
| Full configuration | 22 | 1 | 1 | 3,523 |
| Full configuration | 26 | 1 | 1 | 3,635 |
| Full, one record per 64 cycles | 22 | 65,536 | 65,536 | 4,381 |
| Full, one record per 64 cycles | 26 | 1,048,576 | 1,048,576 | 4,760 |

Keccak encodes no live count. ZK sizing never takes an actual live count as input.

The census **measured** 3,317 and 3,250 binary sends on full clear proofs at `log_T = 4` and `12`
respectively. Placement can remove a column reduction as the trace grows. Do not interpolate or use the
projections as ZK bounds. The census used an **assumed allowance** of 70 residual cells for planning, not a count. The scaled full cases
already exceed 4,096 cells and fit 8,192 with that allowance (computed from source by the census, before
intermediates and alignment). Recount the actual ZK events, intermediates, residual and alignment for
every shape before selecting a region.

#### Proof obligation P5

Fix the public program or key, guest interface, statement, admitted row and capacity profile.
For a flat run also fix the role, cut indices and state variant. For every valid execution
that fits, the padded relation must admit a witness. Conversely, removing neutral records, PAD
rows and stalls from a satisfying witness must give a valid execution with exactly the required
calls. Require the prescribed initial memory at genesis and the public result and claimed halt
at termination. Each chunk must respect its authenticated boundaries. S6's P7 covers composition.

For any two such executions, the verifier must derive identical deterministic metadata, placement,
message schedule, pad layout and resource bounds. At fixed public draws it must derive identical public
weights, query geometry and encoded lengths. In the composed protocol a simulator given only the public
inputs above must reproduce the verifier's view, including randomized headers, commitments, challenges,
nonces, query-dependent lengths and openings, within the adaptive non-interactive ZK hiding error of
`2^-128` (owner decision). The shape must require no additional witness-dependent input to the
simulator. This is the statement to prove. Equal lengths in tests alone cannot establish it.

S4 owes zero additional hiding error for deterministic shape choices conditional on the same public
inputs and draws. It permits no witness-dependent retry, fallback or abort on a fitting execution.
Supply [S1, Combined hiding statement](zk-overview.md#combined-hiding-statement) with the
leak table, deterministic derivation of the shape, event counts by field, draw supports,
commitment and opening observations, query and byte bounds, and public failure conditions
for each admitted profile. The P6 calculation and approvals remain pending for each supported
horizon. The bound must cover the **published proof**.
Require independent review of the starting account, which comes from an **unverified outside analysis**.

#### Continuation boundary

S6 covers these recursive root disclosures, which an **unverified outside security review** listed.

- The group context exposes `genesis_log_T`, `genesis_log_ram` and `chunk_count`.
- `IntervalReceipt` exposes `start` and `end`, including the final count.
- The completion port `Port::Completion` exposes `final_pc`.
- `AdviceIdentity` exposes the advice commitment and exact byte length.

### Alternatives Considered

- **Only omit the live counts.** Live tiles, presence tests and partial-word weights would still require
  them. Capacity tiles and neutral records let the verifier construct its weights without the witness.
- **Substitute a private prefix evaluation in each weight.** Products of that evaluation with private
  reads would make opening coefficients private. S4 keeps the selector in the proved relation and
  authenticates each factor separately.
- **Mask polynomials and covers at every stage.** A cover adds a random term to a polynomial evaluation.
  Small tables can have no record variables, and different stage encodings would need different masking
  rules. One-time pads on every binary stage send and a single binary residual cover these cases.
  BitZ handles prime-field sends separately.
- **A separate mask commitment or routine sheet doubling.** A separate tree needs another opening or a
  join. Planner experiments computed from source that the cheapest tested joins cost more than independent
  openings and that their cheapest tails open every leaf. Private trace-codeword inputs
  avoid a second tree and preserve a small region on ordinary rows.

### Open points

- **Guest registration.** Run S7's crossed-convention fixture with the same registration and
  key before enabling framed guests.
- **Counts and costs.** Reconcile S2's recorded sends, products, intermediates and residuals
  with the symbolic count, S5 ledger and actual bytes per candidate. Measure paired costs and
  certify host degrees and work. Compare both state variants under S6, including independent
  Middle inputs and outputs, all Keccak segments and both uses of each boundary commitment.
- **Layout evidence.** Generate the records in [S3, Catalogue and certification](zk-whir.md#catalogue-and-certification)
  with the actual counter. Sweep small domains and placement transitions. Compare independent
  offsets, equations, weights, bytes, challenges and final states at fixed draws. Publish ranks,
  failures, physical lifts and private fractions under S3's sizing rule. The owner must approve
  numeric policy ceilings and any measured sheet exceptions. The exception list starts empty.
- **Proof review.** Review P5 against the guest, capacity and role checks. Require
  [S3, Proof obligations and inputs to S1](zk-whir.md#proof-obligations-and-inputs-to-s1)
  for packing, samples and the P2 and P9 review of rounded seeds and unopened leaves, both from
  **unverified outside analyses**. Review both boundary uses jointly
  with S6's P7, including the digest links. Require S1's reviewed P6 account at every supported
  horizon before release, including S5's prime draw supports, retries and exhaustion.

## Documentation

Fold the single-proof disclosure table and header into
[Formats and epochs](../docs/book/src/08-formats.md). Update
[Execution](../docs/book/src/03-execution.md) for the private halt and advice prefix,
[Precompile families](../docs/book/src/04-families.md) for neutral records and injectivity, and
[Layout and stage order](../docs/book/src/05-layout.md) for capacity tiles and the pad region. Record P5
in [Soundness proofs](../docs/book/src/security/proofs.md) and the design choices in
[Appendix C](../docs/book/src/decisions.md).

## Execution

Start with CPU, public RV64I and no advice. Check the private endpoint before adding families. Add
capacity plans and neutral vectors per family, then committed programs and advice. Integrate the integer
families with S5. At each step compare the counting pass with actual sends and
`crates/binary-jolt-verifier/src/proof/resources.rs::frontend_wire_bound` for the corresponding clear
sections. Recompute ZK bounds separately. Keep unsupported shapes out of release admission.

## References

- [Binary Jolt transcript](../docs/book/src/01-transcript.md),
  [commitment](../docs/book/src/02-commitment.md) and
  [BitZ integer arithmetic](../docs/book/src/protocol/bitz.md) define the underlying checks.
- Upstream Jolt's
  [auxiliary slot counter](https://github.com/a16z/jolt/blob/853ab6046d25580d841d7cd7e934d0b0322ebd94/crates/jolt-zk/src/masking/lowering.rs#L80-L130)
  and
  [verifier slot checks](https://github.com/a16z/jolt/blob/853ab6046d25580d841d7cd7e934d0b0322ebd94/crates/jolt-zk/src/masking/lowering.rs#L264-L344)
  give the counting and consumption interfaces.
- [S1, Components](zk-overview.md#components) records the protocol choices of 2026-12-22.
- The [P6 and P9 requirements](zk-overview.md#proof-obligations) start from an initial
  hiding-error account, an **unverified outside analysis**. [S3](zk-whir.md#lane-geometry-and-encoding)
  owns the rounded seed rule, which also comes from an **unverified outside analysis**.
