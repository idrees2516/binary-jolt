# Layout and stage order

Binary Jolt commits one table of bits per proof, `Bits`, and proves the execution, the memory
checks and every precompile family against that one commitment. The verifier computes where every
record lives from the statement alone, before it reads the proof body, and then runs a fixed
sequence of batched sum-checks that ends in a single opening of `Bits`. The layout and the order
are part of the proof format: the prover and the verifier derive both from the statement, and the
transcript depends on both.

## Committed layout

`Bits` is split into **sheets** of 256 columns, and each sheet has one 256-bit row per cycle. The
cell at column `y` of sheet `p` and cycle `j` has index \\(y + 2^8 (j + T p)\\). Points are
least-significant bit first: the eight low coordinates of a point select the column, the next
\\(\log T\\) select the cycle and the top coordinates select the sheet.

The trace uses \\(P_T\\) sheets, one or two. The committed table has \\(P_C \ge P_T\\) sheets, both
powers of two. The sheets beyond the trace are **growth sheets** and hold only records, and
\\(P_C = P_T\\) when every record fits in the spare columns of the trace sheets.

A trace row begins with 81 fixed columns: the 64 bits of `Inc`, `ShouldBranch`, `JalrLowBit`, the
two 3-bit chunks of `Pos` and `KeysDiffer` ([Execution](03-execution.md)). The RAM read address and
then the bytecode read address follow as one-hot chunks, and the rest of the sheet is spare.

A chunk of width `k` stores \\(2^k - 1\\) indicators \\(e(1), \dots, e(2^k - 1)\\), one per nonzero
digit. Digit zero has no column, and its indicator is affine in the stored ones:

\\[ e(0) = 1 + \sum_{v=1}^{2^k - 1} e(v). \\]

The commitment does not force a chunk to be one-hot. The reduction batch proves it for every chunk
of two or more bits with Hotwire's one-hot identity, as the paper's lemma "Mirror test over cycles"
states. A one-bit chunk needs no test, because its digit pair \\((1 + b, b)\\) is one-hot for either
value of `b`. An address of `b` bits split into `d` chunks uses balanced widths of
\\(\lfloor b/d \rfloor\\) or \\(\lceil b/d \rceil\\) bits. Chunk width is a cost choice: the mirror
test is sound at any width, and the layout trades indicator columns against the degree of the chunk
products.

## Records and capacities

Each precompile family stores its records in `Bits`, outside the columns the trace uses ([Precompile
families](04-families.md)). The prover declares a **capacity** `B` for every record type in the
proof header, and the verifier derives the placement from the capacities, never from the live
counts. Because every reserved record costs one cycle, the capacities must sum to at most `T`.

Capacities, not counts, fix the layout for three reasons:

- A proof cannot steer where its records live, because the verifier knows every rectangle before it
  reads the proof body.
- A continuation chunk with new live counts under the same capacities keeps the same layout and
  schedule. The honest prover rounds each count up to a capacity with at most three set bits, less
  than 25% above the count. One capacity profile then covers many runs.
- The recursion node program runs the same placement instead of storing a layout per statement.

The alternatives cost more. On a corpus of continuation runs, rounding each class to a power of two
added about half again to the integer records. Indexing records by cycle removes the pointer but
costs `T` rows of the record's width. A shared pool with a committed class selector makes every
record as wide as the widest class. Capacities are public. The proposed
[zero-knowledge mode](future/zero-knowledge.md) keeps capacities public and hides live counts.

**Span rule.** A capacity splits at its set bits into aligned power-of-two spans, largest first: a
table of 13 records occupies spans of 8, 4 and 1. Nothing is padded to a power of two. The table's
sum-check still runs over \\(2^{\lceil \log_2 B \rceil}\\) records. The records beyond `B` form a
virtual suffix with no committed cells: each column takes a public dead value there, and the
verifier adds their contribution itself. When several classes share one table, as the thirteen RV64M
classes do, each class's records split the same way into dyadic tiles. Every tile is aligned both in
its class and in the shared table, which keeps carries from unaligned offsets out of every
multilinear evaluation.

## Placement

Every piece of the layout has a power-of-two size and starts at a multiple of its size. A record
rectangle is therefore a subcube of `Bits`, and its multilinear extension is the extension of
`Bits` with some coordinates fixed to the bits of its offset.

A deterministic buddy allocator places the rectangles largest first. It starts from the spare
columns of the trace sheets, split into aligned power-of-two strips `T` rows tall. Each rectangle
takes a free rectangle that holds it, chosen by a fixed public rule, and the remainder returns to
the free list as aligned pieces. When no free rectangle holds the next piece, the table doubles its
sheets, and the new sheets form one free rectangle.

Since every remainder is at least as large as the piece just placed, the allocator has no external
fragmentation. The paper's proposition "Exact offline buddy packing" turns placement into one area
inequality. With the trace in columns \\([0, \mathsf{used})\\) of the base sheet and rectangles of
areas \\(2^{s_1} \ge \dots \ge 2^{s_r}\\), largest-first allocation fits all of them in \\(2^g\\)
sheets if and only if

\\[ \sum_{i=1}^{r} 2^{s_i} \le (256 \cdot 2^g - \mathsf{used}) \cdot 2^t. \\]

The committed sheet count therefore follows from the total area alone.

## Layout selection

The verifier selects the layout deterministically from the trace exponent, the admitted native
layout and the declared capacities. The prover sends no layout data, because the selector reads only
the statement. It first places the records of Zbc, Xgf128, Xkeccak and Zicclsm. Among the candidate
address chunk counts and record pointer chunk counts, it keeps the layout with the fewest committed
sheets and breaks ties by the address chunk counts, the indicator columns and the pointer chunk
count, in a fixed order. It then places the M and Xbigint records after those rectangles, choosing
the native chunk widths and the integer pointer jointly at the least committed sheet count.

## Isolation

Each owner's relations read only its own region: the trace relations read the fixed and chunk
columns, and a family's weights vanish outside its rectangles. The final reduction and the opening
read whole columns, but there every cell is a true evaluation of the one committed table and enters
no relation of another owner.

Soundness does not depend on the rectangles being disjoint. Every claim is a claim about the one
committed table, and the opening proves all of them. Disjointness is a completeness property: an
honest prover could not satisfy two owners that shared a bit. In the trace's column reduction a
spare column has weight zero. Record contents therefore change no trace claim.

## Stage order

The verifier checks a proof in one fixed order and skips the steps that do not apply:

1. Admit the header, and bind the statement, the placement and any advice.
2. Absorb the commitment to `Bits` ([Commitment](02-commitment.md)).
3. With M or Xbigint, fix the prime, run the sum-checks over \\(\mathbb F_q\\) and absorb the
   auxiliary commitment ([BitZ integer arithmetic](protocol/bitz.md)).
4. Run the BitZ product circuit and the Keccak GKR, when present. Their layers are aligned at the
   end. When both run, the longer chain first runs its extra layers alone, and then each step proves
   one layer of each chain in one sum-check of two members.
5. Run the eight core batches below.
6. Close the table: fold the trace sheets, or run `open.columns` when growth sheets exist.
7. Check the main opening of `Bits`, then the auxiliary opening and any advice opening, and seal a
   continuation chunk ([Continuations](06-continuations.md)).

| Batch | Native rounds | Proves | Hosted groups | Native endpoint |
| --- | --- | --- | --- | --- |
| `spartan.outer` | \\(6 + \log T\\) | The per-cycle constraints | BitZ comparisons and decoding, the auxiliary reduction, Xgf128 and Zbc products | \\(\rho_1, r_1\\) |
| `router.slots` | 17 | Routes the constraint claims to five routers | None; in prefix mode the gathers of M, Xgf128, Zbc, Xbigint, Keccak and straddles share its word-bit rounds | `x`, with \\(r_{\mathrm{bit}}\\) its first six coordinates |
| `router.cycles` | \\(\log T\\) | The router folds match the trace | Keccak and Xbigint port links, the joined cycle gather, load and store straddle links | \\(r_3\\) |
| `memory.read` | \\(\log K + \log T\\) | Register and RAM read checking with the port reads and Xgf128 pair reads, and the RAM output | None | \\(a_{\mathrm{ram}}, r_4\\) |
| `memory.image` | \\(\log\\) of the image size | The initial RAM is the committed program image | None | Image point |
| `memory.value` | \\(\log T\\) | Register and RAM value evaluation with the port writes and the Xgf128 high increment | None | \\(r_5\\) |
| `memory.bytecode` | \\(\log K_{\mathrm{bc}}\\) | The fetched row and PC of every cycle | Record sides of Keccak, M, Xgf128 and Zbc, Xbigint and the port families | \\(a_{\mathrm{bc}}\\) |
| `reduce.cycles` | \\(\log T\\) | One-hot chunks, and all column claims reduce to one row | One family reduction member, when records are live | \\(r_6\\) |

`memory.image` runs only for a committed program in a chunk without an input snapshot. Read
checking has degree 3, or 4 when Xgf128 adds the reflected pair reads, and value evaluation has
degree 4. A hosted member can have more rounds than the native block: a straddle port, for example,
can make `memory.bytecode` longer than its native rounds.

## Batching and hosting

A batch is one sum-check whose members share its rounds
([Batching](protocol/piop.md#batching)). Its native members are the relations of
the core protocol ([PIOP relations](protocol/piop.md)), and their rounds form the *native block*. A
family adds hosted members to a core batch. Each has per-round degrees, an input claim and a
terminal claim, and the batch checks them without knowing their relations. Hosted members of one
kind form a *group*.

In an execution proof no family runs a batch of its own. A family's members join core batches, and
each batch widens its rounds to cover them. Each round takes the largest degree of the members
active in it. Every family therefore shares the points
\\(r_{\mathrm{bit}}\\), \\(r_3\\), \\(a_{\mathrm{ram}}\\), \\(r_4\\), \\(r_5\\) and \\(r_6\\), and a
new family adds members, not stages.

Each host batch lists its groups in the fixed order of the table above. The batch's *shape* decides
which groups are present and how many members, of which widths, each holds. The shape comes from the
admitted descriptor and the checked statement only. A configuration can empty a group, but it cannot
move a member to another batch. The member order fixes the order of the coefficient draws. The draws
cannot repair a permutation inside a group, and the prover therefore checks its members against the
shape's listing before the batch writes anything.

A batch has as many rounds as the longer of its native block and its longest hosted member. The
native block takes the last rounds as a unit, and each native member keeps its window inside it.
The short final-RAM member of read checking therefore still uses the first address coordinates of
the native point. Each hosted member also takes the last rounds, and its point is the matching
suffix of the batch point.

The verifier draws one coefficient per member, native members first and then the hosted members in
member order. A member's weight is its coefficient times its output scale at the batch point. The
output scale already includes the factor \\(1 + r_j\\) of every round outside the member's window.
The verifier checks one weighted sum of the members' terminal claims against the final claim and
never divides by a coefficient or a scale. A member that defers its terminal claim is the one
exception ([Closure](#closure)).

A batch runs in one of two modes. In the ordinary mode every member takes part in the rounds it
covers. `router.slots` runs in the prefix mode when any gather is present. The verifier draws the
native coefficient and then one batching coefficient \\(\alpha\\) for all gathers. The gathers share
the six word-bit rounds with the native member and leave the batch at one sent exit message. The
native member then runs its remaining rounds alone. The exit carries the native claim and, when a
memory port or a straddle is present, the memory claim and one post-state increment claim (a delta)
per ported Xbigint class or Keccak partition.

Gathers have no terminal claim. Their residual, the running claim at the exit minus the native exit
claim, is not sent. It continues into `router.cycles` in the *trace share*: the gathers' residual
plus the memory claim and every delta, when present. Only the trace share
enters the joined cycle gather, which exists when an M, Xgf128 or Zbc product, Xbigint or straddle
scalar source is present. With only Keccak gathers there is no joined gather, and the share must be
zero.

Some challenge groups sit behind proof-of-work grinding. Each such site with a positive difficulty
carries one nonce, which the verifier reads just before the draw.
[Soundness parameters](07-soundness.md) gives the grinding of every site.

## Batch declarations

Each batch has one declaration in the verifier crate. The declaration gives the native members'
degrees and windows, the hosted members that the batch builds from its shape, the mode, the plan,
and hooks that read, validate and evaluate the batch's claims. The verifier's engine runs the
declaration. The prover's stage drivers and recorder and the CUDA backend follow the same plan.

Members share the batch's fields instead of owning them. The input hook makes the checked inputs
available before the rounds, and the output hook makes the checked outputs available after them.
Hosted members can use claims prepared earlier and share fields from the batch's checked inputs and
outputs. A member that needs columns outside the trace defers its terminal check. In a Keccak
partition, for example, one link check sends the outputs that all the partition's link checks use
at one shared point.

### The plan

A *cell* is one logical field position of a message. The plan describes the batch's input and
output messages twice: as the widths of the reads from the proof, in proof order, and as the
transcript events, in transcript order. Each event has one of three actions:

- **Send.** The prover writes the fields to the proof, and both sides bind them into the
  transcript.
- **Absorb.** Both sides bind the fields, and the proof does not carry them. Only a standalone
  check absorbs, for its supplied input claims.
- **Skip.** Neither side reads, writes or binds the cells. Each side derives the value from public
  data or earlier claims, which can be private, such as the memory target, an advice evaluation or a
  snapshot evaluation. Otherwise the cell reuses a cell sent elsewhere in the batch. The public
  shape, not the value, decides that a cell is skipped.

Reads and events are two lists because neither nests inside the other: one read can supply two
events, and one event can take fields from several reads. Before the first read, the verifier checks
that every read and event is nonempty and that the sent events cover the read fields exactly. The
sends then take the read fields in order. The plan also fixes the round widths and, in the prefix
mode, the exit. It depends on public data only.

An event's identity names its batch, its message (input, round, exit or output), its position, its
occurrence, its encoding and its width. The position of a claims event counts the cells before it in
its message, skipped cells included. A round's occurrence is its round number, which continues
across the exit. Two rounds of equal width therefore have distinct identities.

The native inputs form one event. Adjacent hosted inputs with one action form one event, and so do
the prefix gathers, but neither run merges with the native inputs, even when both are skipped. The
output message, native and hosted cells together, splits into maximal runs of one action, except
that each memory port vector keeps an event of its own. A standalone check absorbs each member's
input as its own event and sends each nonempty output as its own event.

### The verifier's engine

The verifier runs every batch through one engine, in this order:

1. Admit the round evidence. For a decoded proof, which tests and the CUDA self-checks build, the
   verifier checks the rounds against the batch's degree schedule before it binds any input. A
   caller may admit them earlier, before the stage's own draws, and the engine then skips this
   step. The proof stream has no separate admission: it is read lazily, round by round.
2. Read and validate the whole input message, then bind its sent fields and, in a standalone
   check, the supplied input claims.
3. Take the hosted members' input claims from the checked inputs, and draw the coefficients.
4. Run the rounds, or in the prefix mode the head rounds, the exit and the tail rounds.
5. Derive the opening points from the native rounds' challenges, then read and validate the whole
   output message.
6. Check the weighted sum of the terminal claims against the final claim, or, for a deferring
   member, derive its residual.
7. Bind the output fields. A decoded proof then rejects any rounds or fields that the batch left
   unused. The proof stream has no such check per batch.

The stage makes its own draws before the engine runs. After the engine returns, the stage makes its
later draws, registers its opening claims and hands values to later batches. Each batch's hooks read
and validate the batch's fields in plan order, and the engine decides when each read, bind and draw
happens. Every batch therefore follows one order. On the proof stream, a truncated proof fails at
the read that runs out, with that read's absolute start offset.

The engine and the batch declarations are generic in a *value domain*, which decides what a
received field means. On the proof stream, the domain receives each sent event's identity before
the event's first field and turns each field into a value. A decoded proof reduces its rounds
without the domain's round operations. In the clear domain, the only production domain, the value is
the field element itself. The verifier computes with the values and binds the raw fields it read. The
record terminals and the claims that the stages hand to later batches still hold field elements.
For well-formed proofs of one public shape, the verifier makes the same sequence of domain
operations whatever the witness. A rejected proof may stop early.

A zero-knowledge domain is proposed and not built ([Zero knowledge](future/zero-knowledge.md)). It
would treat each sent value as the received value minus an unknown pad and record the checks instead
of evaluating them. Making the record terminals and the claims between batches generic in the
domain is part of the same proposal. Only once that code is converted could a zero-knowledge
verifier run the same batch declarations without a second copy of the protocol.

### The prover's recorder

The prover's stage drivers run each batch's sum-check, and a recorder walks the batch's plan. A
*supplier*, the prover routine that produces a message's values, passes one value per cell, reused
and derived cells included. For each send, the CPU recorder passes the vector to a *sink*, writes
the fields that the sink returns and binds them once. The prover's own arithmetic keeps the original
values. Absorb and skip events reach the sink by identity only, and the recorder binds the absorbed
values itself. The clear sink returns every vector unchanged. A padding sink for zero knowledge is
proposed. This describes the proof stream. For a structured clear proof, the stage driver assembles
the claim values from the clear claims without writing them, and its rounds bypass the sink. A
device route accepts only the clear sink, and its replay may write sent fields directly
([CUDA backend](implementation/cuda.md)).

### Bindings between batches

A few transcript bindings sit between batches:

- the straddle values before `router.slots`;
- the binary-product and M coverage counts after `router.cycles`, when present;
- the Keccak partition addresses before `memory.bytecode`;
- the column partials of `open.columns`;
- the evaluation and the columns of the advice reduction;
- the continuation snapshots.

No plan covers them. Their framing varies: a snapshot binds one vector message, and the column
partials bind field by field. Phase draws also fall between their sends. Each binding has one
identity function of the public shape and a fixed public ordinal, which both sides call at the
binding. The ordinal is not a count of the events emitted so far. A store-only straddle value and an
output-only snapshot keep the ordinal of their side. An absent binding makes no call. The advice
rounds keep their own round numbering. At each binding both sides treat the sent vector as a batch
does: the prover passes it through the sink, and the verifier's domain receives the identity and
decodes the fields.

The Keccak GKR, the BitZ prime-field checks and the WHIR opening keep their own framing. The aligned
BitZ product and Keccak GKR layers have a recorder of their own, outside the engine.

### Standalone checks

Tests and prover self-checks can check hosted members without a native member. Such a check
validates the round schedule first. The verifier requires the members' exact degrees, and the prover
accepts an upper bound. The check then binds every supplied input claim in member order, without
reading it from the proof, before the first coefficient.

## Virtual operands and memory ports

To gather virtual operands, the prover fixes all claims before the six word-bit rounds of
`router.slots`. The verifier draws one independent coefficient \\(\lambda_c\\) per claim, separate
from the batching coefficient \\(\alpha\\) that mixes the gathers into the batch.
For source \\(S\\), record \\(g\\) and bit \\(b\\), it combines the weights as

\\[
\omega_S(g,b) = \sum_c \lambda_c\\,\omega_{c,S}(g,b).
\\]

All sources of one claim use the same coefficient. Two claims on one source still use
independent coefficients. The cycle pointers map these weights to the trace. The verifier checks
both the trace evaluations and the [pushed weights](04-families.md#record-check-for-virtual-operands).
A mixed claim splits into a gathered trace contribution and committed linear terms for
`reduce.cycles`. The verifier checks their sum against the claim. The
[family relations](04-families.md) determine which terms use a live mask.

The verifier draws an independent zero-check test point for each of Xgf128 and Zbc.
The product sum-checks end in the last round of the outer batch. Each endpoint therefore
uses the last \\(m\\) outer challenges for its table, and the two endpoints share a suffix.
When both families execute, the prover adds the weights that their pointers assign to
each shared trace source before evaluating the cycle sum.
Each table proves its own pushed weights and coverage count in the bytecode batch.

The word-bit rounds reduce the RAM contributions of Keccak, Xbigint and straddling
accesses to one target. A virtual read claim \\(c\\) assigns a public weight to each
port lane and claims the weighted sum \\(z_c\\) of the pre-call words. Read checking
combines these claims with the native read at the common bit point \\(b\\). Its read
terms satisfy

\\[
\mathrm{RamRead}(b,r_3) + \sum_c \gamma_c z_c =
\sum_{k,j} \left(\mathrm{eq}(r_3,j)\\,\mathrm{RamRa}[k,j] +
\sum_P \mathrm{RA}\_P[k,j]\right) M_j(k,b).
\\]

Here \\(M_j(k)\\) is word \\(k\\) before cycle \\(j\\). Each \\(\mathrm{RA}\_P[k,j]\\) sums the
weights of all lanes of family \\(P\\) that read that word in that cycle, using the same
coefficients \\(\gamma_c\\) as the target. The record check reconstructs
\\(\mathrm{RA}\_P(a_{\mathrm{ram}},r_4)\\) from the cycle pointers and shifted base
addresses. A load needs this check even when it discards its result.

For each family with writing ports, the verifier combines the write claims in one identity.
Let \\(W\\) be the increment, \\(H\\) the address indicator, \\(\Phi_r\\) the cycle indicator,
and \\(u\\) the public weights of an accumulating write claim \\(c_\Delta\\). At the common
address and bit points the verifier checks

\\[
\mathrm{WA}(r_5)+\mu\\,\mathrm{WA}(r_4)+\mu' c_\Delta =
\sum_{g,\pi,\ell} W\big[(\Phi_{r_5}+\mu\Phi_{r_4})H+\mu' u\big].
\\]

The sum ranges over records, ports and offsets. The verifier draws fresh coefficients for the
applicable terms. It omits the \\(r_4\\) term without memory protection and the \\(c_\Delta\\)
term without accumulation. Under protection the read check also weights each protected
word by equality at a fresh address point. Two equal increments at distinct protected
addresses would cancel in an unweighted sum over the binary field. Their address
weights separate them.

## Closure

`reduce.cycles` ends at \\(r_6\\), where every native claim is a function of the trace column vector

\\[ C[y] = \widetilde{\mathrm{Bits}}(r_6, y), \qquad y < 256 \cdot P_T, \\]

which the prover sends. All family claims join the batch as one member of degree 2, with weights
lifted to `Bits` through the selectors of their rectangle offsets.

- **Without growth sheets**, `C` covers every rectangle, because every rectangle lies in a trace
  sheet. The verifier evaluates the family member from `C`, folds the trace sheets and draws the
  column coordinates.
- **With growth sheets**, `C` does not cover the records in them, and the family member \\(d\\)
  defers its terminal claim. The batch equation is then not checked at once. With final claim
  \\(c\\), and weight \\(w_j\\) and terminal claim \\(t_j\\) of member \\(j\\), the verifier derives the
  residual \\(u = c - \sum_{j \ne d} w_j t_j\\) without a division, also when a weight is zero. At
  most one member defers, and it keeps its point and weight even when \\(u = 0\\). After binding
  `C`, the verifier draws fresh challenges \\(\delta_y\\) and \\(b\\) and takes
  \\(b\\,(u + \sum_y \delta_y C[y])\\) as the input claim of `open.columns`. Neither \\(u\\) nor this
  input is sent. `open.columns` is a sum-check of \\(8 + \log P_C\\) rounds of degree 2 over the
  committed columns. It ends in partial evaluations of the columns, which the verifier binds before
  it checks them, with the weight \\(w_d\\), against the final claim. The paper's lemma "Column
  continuation" bounds its error.

Either way the opening receives one claim on `Bits`.

## Size limits

The format admits traces of up to \\(2^{31}\\) cycles and committed tables of up to \\(2^{32}\\) rows of
256 bits, which is the paper's \\(t + w_C \le 40\\). The shipped rows admit traces of up to
\\(2^{28}\\) cycles and committed tables up to the format ceiling, because the record segments of a
full trace can double the committed sheets more than once. A trace bound of \\(2^{31}\\) would leave
the record segments of a full trace one doubling below the committed ceiling, where \\(2^{28}\\)
leaves four, and the target workloads need \\(2^{28}\\). A static table uses one extra
coordinate to select the bytecode or image face. The largest scheduled static table has
\\(2^{29}\\) rows, which allows up to \\(2^{28}\\) bytecode rows.

The M opcodes share a budget of \\(2^{27}\\) reserved records. A remainder record takes 320
logical bits, and a full trace of them would exceed the BitZ limit of \\(2^{36}\\) bits. The
budget bounds the sum over all M opcodes because separate limits per opcode would still admit
mixtures that exceed it. When the configuration enables Xbigint, the verifier checks the joint
integer record law of [BitZ integer arithmetic](protocol/bitz.md) before accepting the header.

## Proof references

The paper's section "The RV64I PIOP" proves the native batches and the mirror test, the subsection
"Unified committed layout and buddy packing" proves placement, and "Column reduction on the
committed table" proves the closure. [PIOP relations](protocol/piop.md) states the native relations.

## In the code

`binary-jolt-arith` holds the committed layout, `binary_jolt_arith::Layout`, together with the
capacity spans and the buddy allocator. `binary-jolt-verifier` selects the layout from the
statement and runs the batches in its `stages` module: `stages::wire` holds the plan,
`stages::engine` holds the `Batch` and `Hosted` traits and the engine's `verify`, and
`binary_jolt_verifier::hosting` projects the hosted members for admission. The prover's
`recorder` module walks the plan.
