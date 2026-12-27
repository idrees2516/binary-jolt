import BinaryJoltQed.Piop.Ledger.Defs.Epoch1.Front
import BinaryJoltQed.Verifier.Commitment.Whir.Defs.Lookup
import BinaryJoltQed.Spec.Full.Epoch1.Shape

/-!
# The draws of the advice opening, from the shape

The full ledger charges the advice WHIR opening one draw at a time. Each draw has a site, a
number of field elements and the grind bits before it. This file computes that list from the
shape, as the Rust verifier fixes the advice schedule.

Rust opens the advice table with the public trace schedule. The parameter set is 3, the rate one
eighth. The row exponent is the advice word exponent minus 2, since a row holds four words. The
trace opening reads its schedule through the same lookup `Verifier.Whir.publicTrace`.

## The draws of a schedule

The list follows Rust's `Schedule::grind_sites` with the bridge draw, in transcript order.

* The bridge draw takes one element, and one more when the commitment sends samples.
* Each level takes its fold rounds, one element each at an exact level and two at a Johnson level.
* After its folds a level takes its out-of-domain samples, when the next level has them.
* A Johnson level then takes its query positions, four positions to one element.
* A level other than the last then takes the batching draw of the next level. It is as wide as
  that level's fold rounds.
* The closing rounds take one element each.

A draw of zero elements is left out. Rust rejects zero query counts, so a valid schedule has none.

## Main definitions

* `Verifier.Whir.Level.foldWidth`: the elements of one fold round.
* `Verifier.Whir.Schedule.ledgerDraws`: the draws of an opening.
* `adviceParameterSet`, `logRowWords`: the advice schedule's constants.
* `Shape.adviceSchedule`, `Shape.adviceOpening`: the advice schedule and its draws.
-/

namespace BinaryJoltQed.Verifier.Whir

open Piop.Ledger.Epoch1 (WhirDraw WhirSite)

/-- **The field elements of one fold round of a level**: one at an exact level, which folds with
scalar rounds, and two at a Johnson level, which folds with affine rounds.

`crates/binary-jolt-verifier/src/grinding/coverage/bitz.rs::auxiliary_rows` -/
def Level.foldWidth (level : Level) : ℕ+ :=
  if level.isJohnson then 2 else 1

/-- **A draw of `count` elements at `site`, when `count` is positive.** A draw of no element is
left out. Read `whirDraw site count bits` as the list of at most one draw. -/
def whirDraw (site : WhirSite) (count bits : ℕ) : List WhirDraw :=
  if h : 0 < count then [⟨site, ⟨count, h⟩, bits⟩] else []

/-- **The draws of level `i`**, after the batching draw that starts it.

* Its fold rounds, each of `Level.foldWidth` elements.
* The out-of-domain samples of the next level's root, which carry no grind bits.
* The query positions of a Johnson level, `Level.wordDraws` elements.
* The batching draw of the next level, as wide as that level's fold rounds.

`crates/binary-jolt-verifier/src/whir/params.rs::Schedule::grind_sites`,
`crates/binary-jolt-verifier/src/grinding/coverage/bitz.rs::auxiliary_rows` -/
def Schedule.levelDraws (schedule : Schedule) (level : Level) (i : ℕ) : List WhirDraw :=
  level.foldBits.toList.zipIdx.map (fun (bits, round) => ⟨.fold i round, level.foldWidth, bits⟩) ++
    whirDraw (.samples i) (schedule.samplesBefore (i + 1)) 0 ++
    whirDraw (.queries i) level.wordDraws level.positionBits ++
    match schedule.levels[i + 1]? with
    | some next => [⟨.batch i, next.foldWidth, level.nextBatchBits⟩]
    | none => []

/-- **The draws of a WHIR opening in transcript order**: the bridge draw, the draws of each
level, then one draw per closing round. The bridge takes a second element when the commitment
sent out-of-domain samples.

Read `schedule.ledgerDraws`. The ledger charges each draw after its grind bits, zero for none.

`crates/binary-jolt-verifier/src/whir/params.rs::Schedule::grind_sites`,
`crates/binary-jolt-verifier/src/grinding/coverage/bitz.rs::auxiliary_rows` -/
def Schedule.ledgerDraws (schedule : Schedule) : List WhirDraw :=
  ⟨.bridge, ⟨1 + if schedule.commitSamples ≠ 0 then 1 else 0, by omega⟩, schedule.bridgeBits⟩ ::
    schedule.levels.toList.zipIdx.flatMap (fun (level, i) => schedule.levelDraws level i) ++
    schedule.closingBits.toList.zipIdx.map fun (bits, round) => ⟨.closing round, 1, bits⟩

end BinaryJoltQed.Verifier.Whir

namespace BinaryJoltQed.Spec.Full.Epoch1

open Verifier.Whir (Schedule publicTrace)
open Piop.Ledger.Epoch1 (WhirDraw)

/-- **The parameter set of the advice commitment**: set 3, the rate one eighth. Every advice
region uses it.

`crates/binary-jolt-verifier/src/advice/mod.rs::RATE_ONE_EIGHTH`,
`crates/binary-jolt-verifier/src/advice/mod.rs::AdviceRegion::parameters` -/
def adviceParameterSet : UInt8 := 3

/-- **The base-2 logarithm of the words in one table row**: 2, since a row of 256 bits holds
four 64-bit words.

`crates/binary-jolt-arith/src/layout.rs::LOG_ROW_WORDS` -/
def logRowWords : ℕ := 2

/-- **The WHIR schedule of the advice opening**, present when the shape has advice. It is the
public trace schedule of set 3 at the advice table's row exponent. The row exponent is the word
exponent minus `logRowWords`.

Read `s.adviceSchedule`. It is `none` without advice. With advice it is present
(`Shape.adviceSchedule_isSome`): the word exponent lies in 5 through 22, so the row exponent
lies in the table's range.

`crates/binary-jolt-verifier/src/advice/mod.rs::AdviceRegion::geometry`,
`crates/binary-jolt-verifier/src/advice/mod.rs::AdviceRegion::schedule`,
`crates/binary-jolt-verifier/src/whir/params.rs::TraceContext::for_opening` -/
def Shape.adviceSchedule (s : Shape) : Option Schedule :=
  s.advice.bind fun advice => publicTrace adviceParameterSet ⟨advice.logWords - logRowWords⟩

/-- **The draws of the advice opening**, those of the advice schedule, and none without one.

Read `s.adviceOpening`. The ledger reads it only when the shape has advice.

`crates/binary-jolt-verifier/src/verifier/openings.rs::verify_stream`,
`crates/binary-jolt-verifier/src/advice/mod.rs::AdviceRegion::schedule` -/
def Shape.adviceOpening (s : Shape) : List WhirDraw :=
  (s.adviceSchedule.map Schedule.ledgerDraws).getD []

end BinaryJoltQed.Spec.Full.Epoch1
