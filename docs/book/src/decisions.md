# Appendix C: Design rationale

This appendix collects the design choices that shape Binary Jolt. Each entry gives the choice, the
reason for it and what it rules out. The chapters explain how each choice works.

## Field and cryptography

**One binary field.** Every challenge and every claim lies in
\\(\mathbb F = \mathbb F_2[x]/(x^{128} + x^7 + x^2 + x + 1)\\), and BitZ adds a prime field
\\(\mathbb F_q\\) for two sum-checks only. In characteristic 2, XOR is addition and AND is
multiplication, so bitwise instructions become simple relations on bits, and a commitment packs 128
bits into each element. A sum-check round of degree \\(d\\) errs with probability \\(d/2^{128}\\)
without an extension field. The modulus is primitive, so \\(x\\) has order \\(2^{128} - 1\\), which
BitZ needs. This rules out small prime fields, over which standard hashes are expensive to
prove, and a tower of subfields.

**Hash-based commitment with provable parameters.** The prover commits with WHIR, and every
schedule satisfies the Johnson-regime bounds of mutual correlated agreement in exact arithmetic.
Release proofs use initial rate \\(1/2\\) and shrink 2, so each level's domain is four times smaller
than the one before. This rules out the proximity-gap conjectures that shorten many hash-based
proofs, and any pairing or lattice assumption. See [Commitment](02-commitment.md).

**Keccak as the only primitive.** The transcript is a duplex sponge over Keccak-f[1600], and the
Merkle trees hash with SHA3-256 or Keccak-256. These are standard, heavily analyzed hashes, and
their bitwise rounds are cheap to prove over \\(\mathbb F\\), so a recursive verifier proves the
same hash that it checks. This rules out algebraic hashes such as Poseidon2.

## Proving an execution

**Commit only what nothing else determines.** Binary Jolt follows Jolt's rule: a value that other
committed data determine stays virtual, and a sum-check reduces claims about it to claims about
those data. Each committed bit costs the prover a commitment and an opening, while a virtual value
costs only sum-check work. A cycle therefore commits its increment, a few control bits and two
addresses, 231 bits at \\(2^{20}\\) RAM words and bytecode rows. Operands, results, carries and
register values are all virtual.

**Twist and Shout instead of a bus.** Memory checking and lookups use one-hot addresses, split into
short chunks, and one degree-2 identity, the mirror test, shows that each chunk is one-hot. The
soundness error grows with the logarithms of the trace length and the memory size. A multiset bus
between tables would lose about 24 bits at \\(2^{24}\\) interactions, and Binary Jolt has none.

**One cycle per instruction.** Every instruction, including RV64M, misaligned accesses,
register-pair field arithmetic and precompile calls, executes in one cycle at its text row. Each
cycle is then one step of the configured ISA, so the constraint system needs no expansion rows and
no hidden state, and a continuation may cut before any text row. Sixty-four constraint rows per
cycle hold one product each and pack four further conditions by powers of \\(\theta\\). This rules
out instruction sequences over virtual registers.

**Thirty-two registers.** The register file is exactly \\(\texttt{x0}\\) to \\(\texttt{x31}\\).
Each extra address bit would add a round to register read checking in every proof. Because no
instruction expands into several cycles, no hidden scratch register is needed. This rules out a
register file of 64 entries with hidden scratch registers in its upper half.

**Misaligned accesses through a two-word port.** Under Zicclsm, an access that crosses a word
boundary reads both words through a two-word port in the cycle of its access, recorded in a
straddle record. Only straddling accesses pay for records. This rules out a slow path of 5 to 20
cycles through scratch registers, and a second RAM port on every cycle, which would add a 64-bit
increment to every cycle.

**Register pairs for field arithmetic.** Xgf128 keeps elements of \\(\mathbb F\\) in even register
pairs. The high register is the low one with address bit 0 flipped, so register read checking
evaluates the reflected address under a one-bit bytecode gate. The high increment is a linear form
in the record and adds no trace column. The gate raises one sum-check's cycle rounds from degree 3
to 4. This rules out a second increment column on every cycle, fixed pair registers that would
constrain the guest ABI, and two rows per instruction.

## Precompiles

**Records in the committed table.** A precompile call takes one cycle, and its record holds only
what the trace and RAM lack. Each record points to its cycle with a one-hot pointer.
*Agreement* checks the record against that cycle, and *coverage* checks that every call has an odd
number of records. Both are sum-checks, so their error grows logarithmically. All records live in
the trace's committed table, so one opening covers them. This rules out a bus.

**Vectorized memory ports.** A port reads or writes a block of consecutive words at any start
address in the cycle of its call. Carry matrices track the carry between address chunks, so the
block costs Twist more terms but no more rounds and no trace column. This removes the
aligned-window restriction of Hotwire.

**GKR for Keccak.** A Keccak-f call reads its state through a port, and the record commits only
the XOR increments \\(\Delta\\) and the state after round 12. A GKR proof checks both 12-round
halves, and the other 22 round states stay virtual. This rules out committing every round state
and running the permutation as thousands of base instructions.

**Multi-level BitZ for integers.** After the commitment, the verifier fixes a prime
\\(q < 2^{128 - r_{\max}}\\). Two sum-checks over \\(\mathbb F_q\\) reduce every integer equation
to one linear claim, which a product circuit proves in the exponent of \\(\theta\\). The prover
commits group sums level by level, and a parity check resolves the ambiguity modulo
\\(2^{128} - 1\\). Proofs grow polylogarithmically, the prime does not shrink as the witness grows,
and every round reaches 128-bit security inside \\(\mathbb F\\). When only word classes are
present, a fixed prime adds no error at all. This rules out single-level BitZ, whose proofs grow as
\\(\sqrt N\\). See [BitZ integer arithmetic](protocol/bitz.md).

## Format, admission and security

**Capacities declared up front.** The prover declares a capacity for every record type and a live
count for every type except the two Keccak partitions, and the verifier derives the placement from
the capacities alone.
Every record costs one cycle, so the capacities sum to at most \\(T\\). Placement splits a capacity
into aligned power-of-two spans, so no table pads to a power of two. This rules out records indexed
by cycle, which would cost \\(T\\) rows per table, and one shared pool, where every slot costs the
widest class. Capacities are public. The proposed [zero-knowledge mode](future/zero-knowledge.md)
keeps capacities public and hides live counts.

**One format per build.** A verifier build reads exactly one proof format, and within a format a
code change must keep every proof and key byte. The verifier then has one decoding path per object,
and a release review covers one format. A format change invalidates older proofs and program keys.
This rules out readers of older formats behind version gates and per-component version numbers. See
[Formats and epochs](08-formats.md).

**Admission by certificate.** Admission accepts a registration descriptor only if it lies inside an
offline soundness certificate, as a function of the descriptor's fields. It refuses an
unsupported descriptor before reading any statement, keeps the planner's search out of the
verifier, and states in the descriptor's own terms what was certified. This rules out checking
each declaration at statement time and lists of approved digests.

**One size law for every row.** Every shipped registration row except the recursion node's admits
traces of up to \\(2^{28}\\) cycles and RAM of up to \\(2^{31}\\) words, and each record class holds
at most one record per cycle. For a fixed configuration and hash suite, the non-node rows differ
only in program mode and continuation scope, so a new workload within these bounds needs no new row
and no new certificate cell. A \\(2^{31}\\) trace bound, which the format
allows, would leave the record segments of a full trace one doubling below the committed-row
ceiling, where \\(2^{28}\\) leaves four. This rules out rows per program that lift limits one
workload at a time. See [Configurations and proof profiles](guide/configurations.md).

**Grinding to \\(2^{-128}\\) per query.** Before each challenge of error \\(\varepsilon_j\\), the
prover grinds \\(g_j\\) bits so that \\(2^{-g_j}\varepsilon_j \le 2^{-128}\\). One rule prices every
phase: its loss is the largest, over its relations, of the summed losses of the groups that enter
the relation. Each hash query then adds at most \\(2^{-128}\\), which is 127.13 bits by the stricter
count of Kudinov, Wagner and Wambsgans. This rules out pricing sites by hand and plain sums of
losses, which can cross a power of two and cost a bit. See [Soundness parameters](07-soundness.md).

## Verifier structure

**One declaration per sum-check batch.** Before, the prover, the verifier and the CUDA backend each
spelled out which cells a batch sends, which members families add and what it hands to later
batches. The copies drifted in ways that left the clear proof bytes unchanged, and the golden proofs
therefore could not catch them. One declaration per batch, which every side follows, gives each
formula and each state transition one owner
([Batch declarations](05-layout.md#batch-declarations)). This rules out a second spelling of a
batch's order on either side, a field-only copy of the shared driver beside its domain-generic one,
and slot orders restated in the device backend.

**Declarations in the verifier crate.** A separate protocol crate would add no dependency edge that
the verifier crate lacks. Moving the relations, claims and declarations would also break the Lean
citation of every moved item, because the citations resolve by file and item name.

**Goal: one verifier for clear and zero-knowledge proofs.** The engine and the declarations are
generic in the value domain, and a zero-knowledge domain could then reuse them instead of a second
copy of every batch. Record terminals and the claims between batches still hold field elements.
Converting them, the zero-knowledge domain and the zero-knowledge verifier are proposals and not
built ([Zero knowledge](future/zero-knowledge.md)). Upstream Jolt's zero-knowledge verifier does
not fit: at the pinned revision it rejects the zero extension that Binary Jolt's batches use, it is
unimplemented in characteristic 2, and it uses a different masking scheme.

**Reads and events as two lists, with actions and widths only.** Nesting reads in events, or events
in reads, would change a truncation offset or an event identity
([The plan](05-layout.md#the-plan)). Nothing at run time needs a reused cell's source, because the
output hook already holds that cell. A test compares the reused values field by field instead.

**Hosted members as one ordered list.** The engine takes the hosted members as one list in member
order, which the batch builds from its shape, and the shape is the single owner of the group order.
The list costs a constant number of dynamic calls per hosted member and none per field. The field
loop therefore neither dispatches nor allocates. This rules out a typed struct with one parameter
per group and a second derive macro for hosted groups, which would add machinery for an order that
the engine only iterates. Prefix gathers are not hosted members with placeholder terminals, which
would need a coefficient per gather and change the draws of the first round.

**The stage finishes after the engine.** The later draws, registrations and hand-offs differ per
stage, and a finish hook in the declaration would only forward them
([The verifier's engine](05-layout.md#the-verifiers-engine)).

**Identity functions for the bindings between batches.** A plan restarts its positions in each
message and frames claims one field at a time. The bindings between batches need other framings and
ordinals. A snapshot's ordinal follows its side, the column partials form one event, and phase draws
separate the sends of successive straddle families
([Bindings between batches](05-layout.md#bindings-between-batches)). One identity function per
binding keeps each framing at its site.

**The device backend takes only the clear sink, by type.** The proving backend's sink is part of
its type. Code that would run a padding sink on the device therefore does not compile. Probing the
sink at run time would consume an event, and the host cannot apply a sink to values that the device
computes only during its run. A sink held behind a run-time borrow would hide which sink a proof
uses, and a sink type parameter on the backend trait would make every concrete CPU call ambiguous.

## Long executions

**Continuations with snapshots and seals.** Adjacent chunks share only the PC, the register file
and a committed RAM snapshot. One two-request certificate per cut proves both chunks' claims on the
snapshot. Each chunk transcript ends with a grinding site and a seal that the certificate absorbs,
so the verifier's completion term is the largest over the chunks, not their sum. Up to \\(2^{20}\\)
chunks keep the level of a single proof, where a union bound would lose about 18 bits. See
[Continuations and recursion](06-continuations.md).

**Recursion with one heuristic step.** A node program verifies child proofs inside the zkVM and
outputs a receipt for an interval of chunks. Its proof shows that concrete Keccak-f computations
accepted, so the analysis assumes that knowledge soundness survives instantiating the random
oracle with that permutation. Flat verification needs no such assumption.

**Committed programs.** In committed mode the verifier holds a constant-size program key instead
of the bytecode and image, and the prover opens a static program table alongside the trace.
Otherwise the verifier's work grows linearly with the program. The production block rows and the
recursion node use committed programs.
