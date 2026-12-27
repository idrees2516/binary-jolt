# Zero knowledge

Binary Jolt proofs are not zero knowledge (ZK): sum-check messages, claimed evaluations, opened
Merkle leaves and several header fields are functions of the execution and the untrusted advice.
This chapter states the proposed ZK mode. The components that it shares with clear proving have
landed, but no end-to-end ZK mode exists and no ZK row is certified.

## What ZK mode guarantees

A ZK proof establishes the same public result as a clear proof: the program ran from its initial
state to the claimed output and halt within the public bounds. The target is adaptive
non-interactive zero knowledge with hiding error at most \\(2^{-128}\\) in the book's ideal model
([Soundness parameters](../07-soundness.md#threat-model)), next to the existing 128-bit soundness
target. One simulator must cover the whole published proof, including aborts and repeated proofs up
to a certified horizon. The headline reading of this target, per query or at a fixed query budget,
and its query range remain open.

The proof reveals the program or its key, the statement (inputs, outputs, their lengths and the
panic flag), the registration, \\(\log T\\), the RAM and family sizes, every record capacity, the
presence and capacity of advice, and the proof length. It hides the trace, registers and RAM, the
real cycle count, the final program counter selected by the witness, the live count of every record
class (including Keccak calls), and the bytes and actual length of the advice. Capacities stay
public, so two runs look alike only if the prover declares the same capacities. For flat or
recursive runs, a caller may instead require an exact halt address, which then becomes public. Program code and guest input gain no
privacy.

## Mechanisms

**One-time pads and a residual zero-check.** The prover adds a fresh, precommitted one-time pad to
every binary-field element that it sends in the stages, including the Keccak GKR, and both parties
derive challenges from the padded messages. Padding preserves the clear arithmetic: the kernels
still compute clear messages. The verifier treats each sent value as the received value minus an
unknown pad and records the checks it would run in the clear. It batches the affine checks into
linear claims on the committed pads. The prover then proves the remaining products of hidden
binary-field values with one masked sum-check, the residual zero-check, and the verifier checks it.
Only this sum-check uses the mask polynomial of Chiesa, Fenzi and Weissenberg ([ePrint
2026/391](https://eprint.iacr.org/2026/391)) and covers, random terms that vanish on the Boolean
cube.

**A hiding opening.** The pads, masks and opening randomness are extra private coordinates of the
trace codeword, so the trace pads need no separate pad tree. The hiding WHIR opening proves all
linear claims in one joint equation without revealing the contribution of each claim. Every private
level keeps Binary Jolt's affine fold, folds at least three variables, adds fresh randomness and
samples fewer positions than it has leaves. Evaluations move to a coset where the random seed terms
do not vanish, the prover masks the final message, and leaves are tagged and unsalted. A packing
proof in the style of Frigo and shelat ([ePrint 2026/2770](https://eprint.iacr.org/2026/2770))
connects claims on bit columns to claims on packed field elements without the bit transpose. ZK
schedules form a separate catalogue, and the first version pads every trace to at least \\(2^{16}\\)
rows without changing the statement.

**Hidden shape.** The prover declares a capacity for each record class, and each slot carries a
private activity bit. An inactive slot holds a neutral record with no effect on the execution. The
verifier derives every plan, placement and weight from public data and challenges. It checks
coverage and ordering of the active records, which stops two equal calls from cancelling, the
private halt, and that the advice initializes RAM with a zero suffix.

**BitZ.** Before the verifier draws the prime, the prover commits uniform integer pads with the
trace, each 136 bits wider than the bound on the prime. Their residues pad the prime-field messages,
and the prover proves a separate prime-field residual. A bounded quotient, committed in an auxiliary
commitment, replaces the last column sum, and one exponent circuit reduces the integer query and the
pad checks to claims on committed bits. The verifier admits only capacity vectors that this circuit
fits with one terminal column.

**Continuations and recursion.** Flat private continuations come first. The verifier checks each
chunk and an equality certificate at each cut, which has its own codeword. Together the chunk proofs
and certificates show that both sides of a cut hold the same RAM, registers and program counter
without revealing them. A flat proof reveals the chunk count and a common size declaration. A later
mode keeps the tree of ordinary recursive proofs private and makes only the last recursion step ZK.
It reveals a bound on the chunk count and needs its own recursive soundness argument.

## Costs and status

The targets at \\(\log T = 22\\), relative to a clear proof of the same program, are at most 10%
more proof bytes (aiming for 6.5%), 10% more proving time and 20% more verification time. No paired
end-to-end ZK measurement exists at that size. ZK mode adds a commitment backend, a proof kind,
parameter sets and transcript domains in the current format epoch. The admitted registration selects
the mode, and clear bytes stay fixed. The proofs that the design needs are open: joint simulation of
the opening, the packing proof, the integer pads, equivalence of padded and real shapes, the
hand-off between chunks, the last recursion step and one adaptive bound over the whole published
view. Each profile needs only the obligations that apply to it. Release admission of a ZK row
requires reviewed approval of those obligations for its profile. Before that, an experimental policy
may admit single executions for testing.

## In the code

The crates `binary-jolt-zk-common`, `binary-jolt-zk-verifier` and `binary-jolt-zk-prover` hold the
shared pieces that have landed so far. The specifications under `specs/`, starting with
`specs/zk-overview.md`, give the design, its proof obligations and the milestones.
