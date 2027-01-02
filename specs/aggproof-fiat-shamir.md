# The aggregate lane's Fiat–Shamir and QROM analysis program

Status: `proposed` (the statement of what is claimed, what is proved, and
what remains — the lemmas are the work items, not the claim).

Date: 2027-01-02. Scope: the composed transcript of the aggregate lane
(`binary-jolt-aggproof`) and the two walks it drives (`binary-jolt-twist`),
the surfaces the fork's other lanes share with it.

## 1. The composed transcript

The lane's challenges all draw from one challenger, the `LaneChallenger`
over `binary-jolt-transcript`'s `LaneKeccak` duplex (`challenger.rs`), the
first lane in the fork whose challenges bind to the real transcript instead
of a caller-side test sponge. The binding order is canonical and both
sides absorb it identically:

1. the challenger's session id — the stacked commitment's 32-byte digest —
   rides as the duplex's init, before the domain label;
2. the domain label `binary-jolt-aggproof/v2` (`AGGPROOF_DOMAIN`);
3. the member-binding absorb under `binary-jolt-aggproof/members/v2`
   (`MEMBERS_LABEL`): the member count, the profile's three dimensions,
   then every member's evaluation points and values, member-major;
4. the shout's own head, then the shout's challenges;
5. the twist's own head, then the twist's challenges;
6. in the complete succinct mode, the WHIR binding's own domain
   (`binary-jolt-aggproof/whir/v2`) and its draws.

The statement digest (`AggregateStatement::digest`, mirrored by
`evm/src/StatementDigest.sol`) is not itself a challenge input today; the
session id is the stacked commitment's digest. Bringing the statement
digest in as the session id is the one design change the QROM program
recommends below.

## 2. What is claimed today

- The composed protocol is a public-coin interactive argument as analyzed:
  the duplex binds every challenge to the statement in a fixed order,
  and the lane's tests pin that every mode's acceptance is a function of
  the statement alone (the determinism and tamper batteries).
- The commitment layer is standard unstructured MSIS over flat
  seed-expanded matrices — transparent, no trusted setup (the kestrel
  lane's own soundness notes carry its assumptions).
- The walk layers' soundness is owned by the twist lane (`binary-jolt-twist`).

## 3. What is not claimed, and the work items

The lane defers exactly three things, and this spec is their program.

### 3.1 The Fiat–Shamir transform of the composed transcript

**Work item FS-1 (soundness under the transform).** State the
non-interactive form: every verifier draw is the duplex's output over the
statement-digest-seeded session. Prove the standard forking lemma shape:
an accepted non-interactive proof either extracts a witness for the
statement or yields a two-transcript fork at one of the walks' rounds.
The two walks are degree-2 sum-checks, so the fork point set is small and
quantified — the lemma's bound is `rounds · max-degree` transcripts for
the standard rewinding, plus the duplex's own absorb scheduling.

**Work item FS-2 (the statement digest as the session id).** The
QROM-clean shape is one absorb: the *statement digest* (the Merkle root
over the members' claims, already mirrored on-chain) seeds the session,
not the stacked commitment's digest. Then the non-interactive statement
is the digest root, the proof binds to it, and the on-chain verifier
checks the same root `StatementDigest.sol` computes. This is a
wire-visible change (the challenger's init), so it lands behind a
versioned domain label (`/v3`), not by editing `/v2` in place.

### 3.2 The QROM statement for the duplex

**Work item QROM-1 (indifferentiability class).** The `LaneKeccak`
duplex is a Keccak-f[1600] sponge with a 128-byte rate and no padding —
the fork's own primitive, not a standard SHA-3 instance, so the standard
sponge-indifferentiability results do not apply verbatim. The work item
is the reduction of the duplex to the indifferentiable ideal-permutation
model under the fork's own domain separation, or the explicit list of
padding-level properties the no-padding duplex must instead carry (the
`LaneKeccak` tests' 33-step scripts and length-cap discipline are the
empirical side of this).

**Work item QROM-2 (adaptive inputs).** The members' public claims are
adversary-chosen before the session id is fixed (the statement precedes
the proof), so the rewinding analysis must handle adaptive input choice —
the standard `3(Q + V)η` shape the stack's other lanes defer. The
program: restate the extractor's query bound over the duplex's own
challenge schedule, with `η` the per-draw exceptional density the walks'
soundness statements already carry.

### 3.3 The owed-proofs bookkeeping

The `owed-proofs.txt` manifest is cleared on this branch (2027-01-02):
every listed entry named a declaration absent from the tree. The QROM
program above is where *this* lane's future Lean obligations land —
FS-1's forking lemma is the first candidate for a Lean statement in
`BinaryJoltQed/PqSig/Aggproof/` when the proof work begins.

## 4. The acceptance boxes

- [ ] FS-1: the forking lemma for the two degree-2 walks, stated and
      proved (Lean) over the duplex's challenge schedule.
- [ ] FS-2: the session-id switch to the statement digest behind the
      `/v3` domain label, with the `/v2` acceptance batteries re-run.
- [ ] QROM-1: the duplex's indifferentiability (or padding-property)
      reduction, written down and reviewed.
- [ ] QROM-2: the adaptive-input rewinding bound, written down and
      reviewed.
- [ ] The lane's security chapter (`docs/book/src/security/`) updated
      from "not claimed" to the proved statement when the boxes close.
