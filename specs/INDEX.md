# Binary Jolt Specifications Index

This index lists every active specification directly under `specs/`. A spec proposes a major change before it is implemented. When the change lands, its design and rationale move into the [Binary Jolt book](../docs/book/src/00-scope.md), and the spec and its row here are deleted.

## Status Values

Every specification directly under `specs/` uses a closed status vocabulary:

- `current` describes an implemented feature or a rule that governs the current codebase.
- `proposed` describes an accepted or draft design awaiting implementation.
- `superseded-by: <path>` points to the replacement, which records a matching `Supersedes` entry.
- `retired` marks a specification without a direct replacement.

## Supersession Grammar

`scripts/check_specs_index.py` parses every `Supersedes` and `Superseded by` metadata row and the `Supersession` column below as a sequence of complete clauses separated by `,` or sentence-ending `. `. Semicolons in prose outside opaque Markdown link spans (destinations, titles, and link labels) and unconsumed trailing qualifications (such as `; §2 remains in force`) fail the check.

- **Empty entry**: leave the cell blank or write `—`.
- **Spec reference (`<ref>`)**: write a relative Markdown link (`[label](path.md)` or `[label](path.md#heading)`) or a repo-root path (`` `specs/...md` `` or `` `docs/...md` ``, optionally without backticks). Local fragment links (`#heading`) must target a rendered Markdown heading or a plain top-level HTML anchor (such as `<a id="...">` or `<a name="...">`) outside raw `<select>`, `<template>`, `<svg>`, and `<math>` HTML tree-construction nesting; `scripts/check_specs_index.py` enforces this narrowed fragment grammar rather than full WHATWG HTML5 parsing.
- **Whole-spec replacement**: write `[Supersedes [and] | and] <ref>`, optionally followed by `(whole spec)`, `(whole draft)`, or a dated note such as `(Nov 30)` or `(2026-11-30, <fields>)` whose comma-separated metadata fields use only `status <current|proposed|draft|retired|frozen>`, `design frozen`, or `written against [the] <baseline>` and contain no scope or exception terms. Whole-spec replacements must form an acyclic graph (no self-replacements or cycles) and require reciprocal `superseded-by: <path>` status and matching `Supersedes` and `specs/INDEX.md` entries.
- **Partial amendment**: write `Amends <ref>`, `the <parts> of|in <ref>` (without whole-scope words), `<ref> §<num>[–§<num>] ["Title"]`, `<ref> (lines ...)` / `(sections ...)`, or a `<ref>` with a `#heading` fragment. Partial clauses may include a descriptive parenthetical without scope-exception words, comma-separated `its ...` sub-part continuations after `Amends`, a leading `No earlier <...> draft.` sentence, and (when the cell has no whole-spec replacement) a trailing `Its <...> stay as they are.` or `remain unchanged.` sentence.
- **Non-spec citations**: write `[and] [the] paper §<num>[...]` (optionally followed by `where ...` without scope terms) or an external `http://` / `https://` Markdown link.

## Active Specifications (`specs/`)

| Spec | Status | Scope | Supersession |
|---|---|---|---|
| [Zero knowledge for Binary Jolt](zk-overview.md) | `proposed` | Entry point for ZK mode, public statement, combined hiding requirement, proof obligations and release gates | |
| [Zero-knowledge formats and admission in epoch 1](zk-formats.md) | `proposed` | ZK proof and parameter identifiers, admission, sessions, BitZ planning and clear proof compatibility | — |
| [One-time pads and a residual zero-check for Binary Jolt](zk-pads-and-residual.md) | `proposed` | Stage sends, recorded verifier checks and the linear opening for zero knowledge | — |
| [Hidden execution shape in zero-knowledge proofs](zk-hidden-shape.md) | `proposed` | Public capacities, private activity, neutral records, halt and advice checks, and pad sizing for a single execution | — |
| [Zero knowledge for BitZ integer arithmetic](zk-bitz.md) | `proposed` | Integer pads, residual zero-check, committed quotient, exponent circuit and capacity-based admission | — |
| [Private continuations and a zero-knowledge recursion root](zk-continuations.md) | `proposed` | Flat ZK hand-offs, certified profiles and a later ZK root over private non-ZK children | — |
| [Hiding commitments and joint openings with ZkWhir](zk-whir.md) | `proposed` | Private trace coordinates, affine WHIR, packing, joint openings and ZK schedule certification | — |
| [SHA-256 family on the Keccak port-call ABI](sha-256-port-calls.md) | `proposed` | The SHA-256 precompile families: family kinds, instruction encodings, the record with the committed sums in place of Keccak's checkpoint state, the GKR batch and the transcript order | |
| [BLAKE2s family on the Keccak port-call ABI](blake2s-port-calls.md) | `proposed` | The BLAKE2s precompile families: family kinds, instruction encodings, the record with the G-call sums in place of Keccak's checkpoint state, the 512-word boundary table's GKR batch and the transcript order | |
| [The BLAKE2b/BLAKE2F family on the port-call ABI](blake2b-port-calls.md) | `current` | The BLAKE family's u64 arm: BLAKE2b and EIP-152's BLAKE2F, the paired-word boundary table, the record and carry-hint netlists over 64-bit words, the 213-byte precompile ABI, the one-cycle port and the 128-byte-block chain | |
| [The carry-hint zerocheck for the hash netlists](carry-hint-zerocheck.md) | `current` | The depth-1 carry-hint netlists of the SHA-256 and BLAKE2s families: the partial-sum hints, the boundary tables, the Lean bridge and the measured trade | |
| [Chained multi-block port calls](multi-block-port-calls.md) | `proposed` | One port call covering K consecutive BLAKE2s compressions: the linked table rows under the 512-word bound, the interior chaining values staying in the table | |
| [The BLAKE3 chunk family on the BLAKE template](blake3-chunk-family.md) | `current` | The family parameterization — rounds, IV, fold words and modes, feedforward — with BLAKE3's chunk compression as the second instance, its netlists and single-chunk digest | |
| [Ethereum precompile coverage](ethereum-precompile-coverage.md) | `proposed` | The roadmap for ModExp (EIP-198), KZG point evaluation (EIP-4844) and RIPEMD-160 (EIP-152) on the port-call ABI | |
| [BEEP fold rounds on the binary tower](beep-fold-rounds.md) | `proposed` | The fold rounds' BEEP modification: `m` DEEP samples before every fold challenge, the list-decoding soundness without mutual correlated agreement, the round's ABI, budget and grinding thresholds | |
| [The signature zoo on the Binary Jolt guests and netlists](signature-zoo.md) | `proposed` | The coverage map of the signature schemes: Ed25519 on the commonware guest, ECDSA-secp256k1 on the ecrecover guest and the modular precompiles, Falcon-512 on the GKR netlist, the tiny-field lane for the lattice primitives | |
| [QUASI beyond 187 parties](quasi-beyond-187.md) | `current` | The multi-cohort profiles at 374 and 561 parties with the codeword and qShare shapes fixed, Construction 3's ternary-tree assignment at 243 parties with two parity bytes and `d = 12`, leanQOTS at `d ≥ 3`, and the qAttest folding path through the BEEP ladder | |
| [Commonware signature and consensus guests](commonware-guests.md) | `proposed` | The Ed25519 verifier with the ZIP-215/216 semantics, the `union_unique` framing and the Simplex finalization certificate as pq-sig guest statements, with the fixtures the real commonware implementation signs | |
| [Magnetar's dual SIMD R1CS and Virtual Spartan on the fixed netlists](magnetar-virtual-spartan.md) | `proposed` | The dual SIMD R1CS over the shared bit-value witness, the lockstep outer sum-checks sharing the instance challenges, the single inner sum-check over the flat witness table, and the crate that models them | |
| [Flock zero-check kernels on the SHA-256 throughput targets](flock-zerocheck.md) | `proposed` | The zero-check kernel over vanishing residual tables, the five per-layer checks on the flat table, and the final batching sum-check that leaves one opening | |
| [The BinaryRouter's sparse routing tensors and routing checks](router-binary.md) | `proposed` | The sparse shift-extension and sub-word-store routing tensors, the routing check's zero-check and source fold, and the increment check of the store timeline | |
| [The SHRINCS/SHA-256 signature-aggregation benchmark](shrincs-signature-aggregation.md) | `proposed` | The hash-based one-time signature layer over the one-compression SHA-256, and the quasi-aggregation of the verification work through one compression proof and one routing proof | |
| [The streaming aggregate lane](aggproof-streaming-aggregation.md) | `proposed` | The member model and reducer seam, the stacked kestrel commitment, the shout and twist walks over one Keccak lane transcript in revealed and succinct modes, the walk-free complete mode over paired WHIR rows under the Keccak-256 suite, and the streaming frontier on the Guan scheduler | |
| [The aggregate lane's Fiat–Shamir and QROM program](aggproof-fiat-shamir.md) | `proposed` | The composed transcript's binding order, the claimed/not-claimed boundary, and the four work items: the forking lemma for the two degree-2 walks, the statement digest as the session id behind a versioned domain label, the duplex's indifferentiability class, and the adaptive-input rewinding bound | |
| [Verifying aggregate proofs on Ethereum](aggproof-ethereum-verification.md) | `proposed` | The on-chain verifier for the aggregate lane: the EVM field, Keccak-f and duplex against the fork's fixtures, the measured gas that rules the WHIR query phase and the Keccak-f transcript out of a block, and the settlement binding and statement digest that replace them | — |
