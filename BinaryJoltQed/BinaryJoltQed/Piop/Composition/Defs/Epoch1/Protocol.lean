import BinaryJoltQed.Piop.Composition.Defs.Epoch1.PublicVerifier

/-!
# The epoch-1 PIOP with ideal commitment oracles

The prover sends every sheet as the first message. The verifier then reads the sheets
through an oracle and runs the remaining batches in the order of the Rust verifier.

* The sheet message (`SheetExtraction.withSheets`) gives oracle access to the sheets.
* Without an integer reservation, the verifier runs the outer sum-check, registration, the
  routers, memory, cycle reduction and the opening (`UnreservedVerifier.remaining`).
* With an integer reservation, the verifier first runs the BitZ front, then the same
  batches with the integer records (`PublicVerifier.reservedRemaining`).

The shape of the instance selects the branch before any interaction. One verifier serves
every configuration in scope: RV64I, RV64IM, RV64I_Zicclsm and RV64IM_Zicclsm.

## Main definitions

* `binaryJoltProtocolSpec` specifies the messages and challenges for a shape.
* `binaryJolt` is the verifier: the sheet message, then the batches of the selected branch.
  It takes the transcript's lane cursor when the prime phase starts, which sets the work meter
  of Rust's prime sampler; the messages and challenges do not depend on it.
* `honestPointer` and `honestRoute` read the cycles of the records from the sheets.
* `binaryJoltProver` is the honest prover. It runs the same script with those cycles.
* `binaryJoltReduction` pairs `binaryJoltProver` with the oracle verifier of `binaryJolt`.
* `binaryJoltDraw` samples each challenge uniformly from its set of values.

`Composition/Epoch1/Statements.lean` and `Composition/Configured/Epoch1/Statements.lean`
state completeness and knowledge soundness of `binaryJoltReduction`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1

open Interactive Interaction
open Spec.Epoch1 (Shape Instance)

/-- The messages and challenges of the protocol for one shape: the sheet message, then the
public wire of the branch that the placement selects. All instances of the shape use it.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
abbrev binaryJoltProtocolSpec (s : Shape) : OracleProtocolSpec := PublicVerifier.spec s

/-- **The epoch-1 verifier.** The prover sends the sheets as the first message. The verifier
then runs the batches of the branch that the placement selects.

Read `PublicVerifier.defaultRun` as the oracle script of the verifier. Its input is an
admitted instance of the shape. The prover's witness is the sheets, and the output is
`Unit`. The M record pointer is the constant zero and the crossing route is
`UnreservedVerifier.zeroRoute`. These public defaults carry no assertion about the
record pointers. The honest prover does not use them (`binaryJoltProver`).

`cursor` is the transcript's lane cursor when the prime phase starts. A sampled prime is drawn by
Rust's sampler, whose work meter depends on that cursor (`sampledWork`).
`crates/binary-jolt-verifier/src/verifier.rs::verify_body`,
`crates/binary-jolt-verifier/src/bitz/prime/mod.rs::verify_branch` -/
def binaryJolt (s : Shape) (cursor : Integer.LaneCursor) :
    Choreo.OracleScript (Instance s) .empty Unit .empty (binaryJoltProtocolSpec s) s.Sheets Unit :=
  PublicVerifier.defaultRun cursor

/-- **The M pointers of the sheets.** Entry `g` is the cycle of the M record at rank `g`,
read from its pointer digits. Every rank past the last record gives cycle zero.

The ranks follow the shared rank order of the M tiles, as in `PlacedHeader.decodeInteger`.
Without an M reservation the list is empty and every entry is zero.
`crates/binary-jolt-prover/src/bitz/bridge/committed.rs::unified_pointers` -/
def honestPointer {s : Shape} (i : Instance s) (w : s.Sheets) : ℕ → ℕ :=
  fun g => (((i.frame.decodeInteger w)[g]?).map (·.cycle)).getD 0

/-- **The crossing route of the sheets.** Fix a crossing family and a rank. The route gives the
cycle of the row that the sheets place at that rank. A blank rank gives cycle zero.
`crates/binary-jolt-prover/src/bitz/bridge/straddle.rs::Run::cycles` -/
def honestRoute {s : Shape} (i : Instance s) (w : s.Sheets) : UnreservedVerifier.Route :=
  CrossingRegistration.RunSlots.routeAt i w

/-- **The honest prover.** It reads the M pointers and the crossing route from the sheets.
It then follows the honest strategy of `PublicVerifier.run` at those values.

Read `i`, `d` and `w` as the instance, the empty input oracle data and the sheets. The
prover fixes both values before its first message. Rust pushes each record weight to the
cycle that the record names. A record away from cycle zero therefore needs the decoded pointer.
`crates/binary-jolt-prover/src/bitz/bridge/committed.rs::unified_pointers`,
`crates/binary-jolt-prover/src/bitz/bridge/straddle.rs::Run::cycles` -/
def binaryJoltProver (s : Shape) (cursor : Integer.LaneCursor) :
    OracleProver (binaryJoltProtocolSpec s) (Instance s) .empty s.Sheets Unit .empty Unit :=
  fun i d w =>
    Choreo.oracleProver (PublicVerifier.run cursor (honestPointer i w) (honestRoute i w)) i d w

/-- **The epoch-1 oracle reduction.** It pairs the honest prover `binaryJoltProver s cursor` with
the oracle verifier of `binaryJolt s cursor`, for the lane cursor `cursor` of the prime phase. Its
messages and challenges, `binaryJoltProtocolSpec s`, do not depend on the cursor.

The verifier sees no witness. It runs at the public defaults, whatever pointers the prover
reads from its sheets.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
def binaryJoltReduction (s : Shape) (cursor : Integer.LaneCursor) :
    OracleReduction (binaryJoltProtocolSpec s) (Instance s) .empty s.Sheets Unit .empty Unit where
  prover := binaryJoltProver s cursor
  verifier := Choreo.oracleVerifier (Epoch1.binaryJolt s cursor)

/-- The verifier of the reduction is the oracle verifier of `binaryJolt s cursor`. -/
theorem binaryJoltReduction_verifier (s : Shape) (cursor : Integer.LaneCursor) :
    (binaryJoltReduction s cursor).verifier =
      Choreo.oracleVerifier (Epoch1.binaryJolt s cursor) := rfl

/-- The verifier samples each challenge uniformly from the values at its node. When the
protocol samples a prime, it draws the raw 128-bit values of Rust's sampler uniformly and runs
Rust's candidate loop on them; the loop may abort. A challenge with one possible value always
returns that value.
`crates/binary-jolt-transcript/src/lane.rs::LaneKeccak::squeeze`,
`crates/binary-jolt-verifier/src/bitz/prime/sampler.rs::sample`,
`crates/binary-jolt-verifier/src/bitz/prime/mod.rs::verify_branch` -/
def binaryJoltDraw (s : Shape) :
    QueryImpl (challengeSpec oracleRoles (binaryJoltProtocolSpec s)) ProbComp :=
  ⟨Choreo.uniformDraw (binaryJoltProtocolSpec s)⟩

end BinaryJoltQed.Piop.Composition.Epoch1
