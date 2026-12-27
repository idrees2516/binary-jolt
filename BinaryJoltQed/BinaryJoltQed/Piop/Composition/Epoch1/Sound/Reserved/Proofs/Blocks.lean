import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Obligations
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Front.Block
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Reading
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Join
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.ReaderJoin

/-!
# The integer certificates of the reserved reader

Each theorem here proves one obligation of `Sound/Reserved/Obligations.lean` for the public
verifier. Each is a round-by-round certificate. The reader rejects a false claim unless a bad
challenge occurs. The conditional error of each challenge is at most its row of `reservedRate`.

The certificates hold at the public defaults: the zero record pointer and the zero crossing
route of `PublicVerifier.defaultRun`. Each proof first passes from the public wire to the run of
the selected reader on the packed sheets, by `public_reserved_checked`. The tests then concern
the packed records. They pass to every reading that reads the same bits.

## Main results

* `reading_nonempty` gives a reading that agrees with the reader. It needs no challenge.
* `arithmetic_block` and `sparse_block` test the integer equations and the sparse relations.
  They assume one-hot chunks, one-hot pointer digits and class membership.
* `pointer_block` and `parity_block` test one-hot pointer digits and the parity of the records.
* `membership_block` tests class membership, assuming one-hot chunks.
-/

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction

open Spec.Epoch1 (Shape Instance)

variable {s : Shape} (on : s.placement.integer ≠ none) (cursor : Integer.LaneCursor)

-- CHECK: crates/binary-jolt-verifier/src/bitz/prepared.rs::PreparedInteger::prepare
-- fixes the bridge, pointer layout and arithmetic layout before the first draw.
/-- **The reader's bridge reads the sheets.** For every lane cursor, instance, pointer policy
and sheets, some reading agrees with the reserved reader.

The structural equations, including the pointer spans and digit widths, come from the fields
of the reader's host: `digits`, `rectangles`, `commitment` and `cells`. The datum restricts to
the packed sheets. The arithmetic witness takes the reader's layout, sparse shape and advice
words. No challenge is involved. -/
theorem reading_nonempty (π : ℕ → ℕ) (i : Instance s) (sheets : s.Sheets) :
    Nonempty (ReaderReading on cursor π i sheets) := by
  exact exists_reader_reading on cursor π i sheets

-- CHECK: crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic_stream
-- runs the BitZ front before the sparse prologue, with a fixed or sampled prime.
/-- **The BitZ front tests the integer equations.** Assume one-hot chunks, and one-hot pointer
digits and class membership on every reading that agrees with the reader. Then the reader
rejects unless every such reading satisfies the integer equations, or a bad challenge occurs.

The proof is `FrontBlock.arithmetic_checked`. If a premise fails, the pointer or membership
certificate already covers the claim. Otherwise `FrontChecked.front_checked` applies. The
selected front rejects false packed integer equations unless its output claims fail. Rust's
sampler draws a sampled prime at the work meter of the lane cursor. The errors of the front are
at most the ledger prices of its phases, and the reserved ledger charges each phase that price.
After the exponent split, `SparseBlock.sparse_report` rejects false output claims of the
front.

The three premises make the record bits of every reading equal the packed bits, by
`SparseEndpoints.record_bits_of`. Then `arithmetic_of_packed` gives the integer equations of
every reading. The premise `primeCount` bounds the probability of a bad sampled prime.
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic_stream` -/
theorem arithmetic_block (primeCount : Integer.PublishedPrimeCountBound) :
    ArithmeticBlock on cursor (fun _ => 0) UnreservedVerifier.zeroRoute := by
  intro i d
  exact FrontBlock.arithmetic_checked primeCount on cursor (fun _ => 0)
    UnreservedVerifier.zeroRoute i d

-- CHECK: crates/binary-jolt-verifier/src/bitz/sparse.rs::SparsePrologue::draw
-- draws the decoder and auxiliary coefficients after the front fixes its split.
/-- **The sparse prologue tests the sparse relations.** Assume one-hot chunks, and one-hot
pointer digits and class membership on every reading that agrees with the reader. Then the
reader rejects unless every such reading satisfies the sparse relations, or a bad challenge
occurs.

The proof is `SparseBlock.sparse_checked`. If a premise fails, the pointer or membership
certificate already covers the claim. Otherwise the sparse draw tests the sparse relations of
the packed records. It is a Schwartz–Zippel test, by `DrawProof.relations` and `DrawProof.sound`.
Its error is the prologue loss over `2 ^ 128`, which `SparsePrice.sparse_price` fits under the
reserved rows. The joint outer batch then tests the member sums, by `SparseHost.sums_checked`.
The suffix after the outer report fixes the member outputs and the sign-extension claims, by
`PostReport.afterReport_checked`.

The three premises transfer the packed record checks to every reading, by
`SparseEndpoints.record_bits_of` and `sparse_of_packed`.
`crates/binary-jolt-verifier/src/bitz/sparse.rs::SparsePrologue::draw` -/
theorem sparse_block : SparseBlock on cursor (fun _ => 0) UnreservedVerifier.zeroRoute := by
  intro i d
  exact SparseBlock.sparse_checked on cursor (fun _ => 0) UnreservedVerifier.zeroRoute i d

-- CHECK: crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs::RegisteredCoverage::prepare
-- checks the pointer certificate together with the record claim in one shared draw.
/-- **Record preparation tests the pointer digits.** The reader rejects unless every agreeing
reading has one-hot pointer digits. A bad challenge is the only exception.

The proof is `pointer_parity_checked`, which tests one-hot pointer digits and parity together.
If either fails, a fixed nonzero polynomial identity in the cycle variables fails. The key batch
draws its link coefficients and cycle point after that polynomial is fixed. Its cycle rounds
leave two residuals at the cycle point, by `batch_identities` and `cycle_residuals_checked`.
Shared record preparation then checks these residuals, by
`Ledger.shared_records_round_by_round_sound`. Both tests read only the original cells. So every
agreeing reading passes them, by `reading_inherits_tests`.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs::RegisteredCoverage::prepare` -/
theorem pointer_block : PointerBlock on cursor (fun _ => 0) UnreservedVerifier.zeroRoute := by
  intro i d
  exact (pointer_parity_checked on cursor (fun _ => 0) UnreservedVerifier.zeroRoute i d).weaken
    (fun h r => (h r).1) (fun _ _ ok => ok)

-- CHECK: crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles
-- checks the M count against the other counts and the Advice flag at the cycle point.
/-- **The advice coverage check tests the parity of the records.** The reader rejects unless
every agreeing reading has advice coverage. A bad challenge is the only exception.

The proof is the certificate `pointer_parity_checked` of `pointer_block`. With one-hot pointer
digits, false parity makes the sum of the two count tables differ from the Advice table.
This difference is multilinear: it has degree at most one in each cycle variable. The cycle rounds
and shared record preparation then reject it as in `pointer_block`.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles` -/
theorem parity_block : ParityBlock on cursor (fun _ => 0) UnreservedVerifier.zeroRoute := by
  intro i d
  exact (pointer_parity_checked on cursor (fun _ => 0) UnreservedVerifier.zeroRoute i d).weaken
    (fun h r => (h r).2) (fun _ _ ok => ok)

-- CHECK: crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs::RegisteredCoverage::register
-- registers the coverage endpoints and draws the membership point and gather coefficients.
/-- **Coverage registration tests class membership.** Given one-hot chunks, the reader rejects
unless every agreeing reading has class membership. A bad challenge is the only exception.

Class membership asks that the virtual Advice bit is one and the virtual immediate is the class
code. The proof is `membership_checked`. Registration draws the membership point and the gather
coefficients. A false membership then makes the summed residual of the M gathers nonzero, at
the reported gather values. This step is `coverage_checked`, by
`Integer.Bridge.coverageSum_round_by_round_sound`. Every branch of the grouped slot exchange
tests that summed residual. `PostReport.afterReport_checked` collects this test with the other
facts after the outer report. It needs one-hot chunks so that the later batches read the trace
correctly. The same suffix tests one-hot pointer digits, which select the pointer for the
residual. Every agreeing reading then has membership, by `reading_inherits_tests`.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs::RegisteredCoverage::register` -/
theorem membership_block :
    MembershipBlock on cursor (fun _ => 0) UnreservedVerifier.zeroRoute := by
  intro i d
  exact membership_checked on cursor (fun _ => 0) UnreservedVerifier.zeroRoute i d

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction
