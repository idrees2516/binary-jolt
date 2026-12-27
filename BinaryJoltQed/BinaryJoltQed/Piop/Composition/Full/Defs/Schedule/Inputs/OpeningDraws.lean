import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Inputs.AdviceOpening
import BinaryJoltQed.Verifier.Commitment.Whir.Defs.Schedule

/-!
# The WHIR opening's draws against the verifier's grind sites

The ledger charges a WHIR opening as `Schedule.ledgerDraws`: one draw per transcript squeeze,
with the grind bits before it. Lean's WHIR verifier checks nonces at `Schedule.grindSites`. The
two lists differ in three ways. This file records which form Rust has, and states the agreement
the ledger needs. `Schedule.grindBitsAgree_of_valid` proves it for every valid schedule.

## Zero-bit draws and out-of-domain samples

`ledgerDraws` keeps them. `grindSites` drops every site of zero bits and has no samples.

* Rust's transcript draws at every site. A zero-bit site sends no nonce but still draws
  (`crates/binary-jolt-verifier/src/whir/verify.rs::check_site`).
* Rust's site list keeps zero-bit sites and the samples
  (`crates/binary-jolt-verifier/src/whir/params.rs::Schedule::grind_sites`).
* Rust's coverage table prices both, a zero-bit site at zero bits
  (`crates/binary-jolt-verifier/src/grinding/coverage/bitz.rs:457`, `auxiliary_rows`).

## Batching draws

`ledgerDraws` keeps each batching draw as its own draw, after the previous level's queries.
`grindSites` lists it first in its level. Both orders put it at the same transcript point.

* Rust's transcript draws it separately (`Schedule::grind_sites`, `WhirPhase::Batch`).
* Rust's coverage table merges a batching draw with no grind bits into the preceding queries
  row (`crates/binary-jolt-verifier/src/grinding/coverage/bitz.rs:499`). Lean's auxiliary
  coverage does the same (`Piop.Ledger.Epoch1.mergeBatches`).

## Commit samples

`ledgerDraws` leaves out the commitment's out-of-domain samples. Only the bridge draw's width
counts them.

* Rust's transcript draws them when it reads the commitment, before the opening
  (`crates/binary-jolt-verifier/src/whir/verify.rs::draw_samples`).
* Rust's coverage table prices the auxiliary root's samples as their own row
  (`crates/binary-jolt-verifier/src/grinding/coverage/bitz.rs:333`) and skips them in the
  opening's rows.

## The advice opening is not in Rust's coverage table

Rust's coverage rows are Keccak rows and BitZ rows only
(`crates/binary-jolt-verifier/src/grinding/coverage.rs::RowSite`). No row prices the advice
opening or its commit samples. The ledger charges the opening's draws by Lean's own WHIR
analysis (`AdviceShape.openingEvents`). It has no event for the advice commitment's samples:
only the bridge draw's width counts them, as for every opening.

## Main definitions

* `Verifier.Whir.Schedule.ledgerGrindBits`: the positive grind bits the ledger charges.
* `Verifier.Whir.Schedule.GrindBitsAgree`: they are the bits of the verifier's grind sites,
  proved for every valid schedule in `Proofs/Schedule/Inputs/OpeningDraws.lean`.
-/

namespace BinaryJoltQed.Verifier.Whir

open Piop.Ledger.Epoch1 (WhirDraw)

/-- **The positive grind bits of an opening's ledger draws**, in transcript order. A draw of
zero bits has no nonce, so it is left out.

`crates/binary-jolt-verifier/src/whir/verify.rs::check_site` -/
def Schedule.ledgerGrindBits (schedule : Schedule) : List ℕ :=
  (schedule.ledgerDraws.map WhirDraw.bits).filter (· ≠ 0)

/-- **The ledger charges the nonces that the verifier checks.** The positive grind bits of the
ledger's draws are, in order, the difficulties of the verifier's grind sites.

The two lists are built in different ways. `ledgerDraws` adds a queries draw only when the
level draws positions. `grindSites` adds a positions site whenever its bits are positive. The
fact holds when every level with position bits also draws positions, which every valid schedule
does (`Schedule.grindBitsAgree_of_valid`).

`crates/binary-jolt-verifier/src/whir/params.rs::Schedule::grind_sites` -/
def Schedule.GrindBitsAgree (schedule : Schedule) : Prop :=
  schedule.ledgerGrindBits = schedule.grindSites.map Prod.snd

end BinaryJoltQed.Verifier.Whir
