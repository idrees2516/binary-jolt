import BinaryJoltQed.Piop.Integer.Defs.Version
import BinaryJoltQed.Piop.Ledger.Defs.Epoch1.Front

/-!
# The BitZ front under Xbigint

With Xbigint configured and registered, Rust runs the Xbigint version of the integer argument.
Its front covers the M blocks and the occupied Xbigint classes together. Two of its quantities
then differ from the M front of `Piop/Ledger/Defs/Epoch1/Front.lean`:

* the defect bound $D$, which fixes the prime sampler's residual bound and the projection grind;
* the number $E$ of equation slots, which fixes the joint draw $\tau \| \eta$ and the $3E$
  coefficients $\lambda$.

This file reads both from `Piop/Integer/Defs/Version.lean` at the Xbigint version. The
auxiliary commitment, the exponent forest, the sparse prologue and the auxiliary opening read
only the plan, so they are the events of the M front.

Each event matches a row of Rust's coverage table for the front
(`crates/binary-jolt-verifier/src/grinding/coverage/bitz.rs::arithmetic_rows`):

| Row | Rust | Lean |
|---|---|---|
| `PrimeProjection` | `projection_requirement(plan.defect_bits)` | `projectionGrindBitsAt defectBits` |
| `FqJoint` | $m + E - 1$ elements at loss `outer_draw_loss` | `jointGroups`, `jointDrawCount`, `jointDrawDegree` |
| `FqOuter` | $m$ rounds of degree 2 | the outer Sum-check of the plan |
| `FqLambda` | $3E$ elements at loss 1 | `lambdaCount` |
| `FqInner` | $n$ rounds of degree 2 | the inner Sum-check of the plan |

`Piop/Ledger/Proofs/Full/Arithmetic.lean` proves that the joint draw has the version's size and
loss, and that the front is the M front when no Xbigint class is occupied.

## Main definitions

* `ArithmeticFront`: the inputs of the M front and the occupied kinds of Xbigint class.
* `ArithmeticFront.classes`: the classes that the front covers.
* `ArithmeticFront.equations`, `ArithmeticFront.defectBits`: $E$ and $D$ of the Xbigint version.
* `ArithmeticFront.primeEvents`, `ArithmeticFront.arithmeticEvents`: the events that read them.
* `ArithmeticFront.openingEvents`, `ArithmeticFront.events`: the front before the forest, and
  the whole front.
-/

namespace BinaryJoltQed.Piop.Ledger.Full

open BinaryJoltQed.Piop.Ledger.Epoch1 (FrontShape Event fieldDraw sumcheck)
open BinaryJoltQed.Piop.Integer (BitzVersion FrontClasses)

/-- **The public inputs of the BitZ front under Xbigint.** `front` holds the plan, the M
capacities, the sampler run and the auxiliary WHIR schedule, as for M alone. The two flags say
whether some `MULMOD` and some `INVMOD` class is occupied. They change the front's dimensions.
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs::IntegerLayout::from_bigint_plan` -/
structure ArithmeticFront where
  /-- The inputs that the M front also reads. -/
  front : FrontShape
  /-- Some Xbigint `MULMOD` class is occupied. -/
  mulmod : Bool
  /-- Some Xbigint `INVMOD` class is occupied. -/
  invmod : Bool

namespace ArithmeticFront

variable (arithmetic : ArithmeticFront)

/-- **The classes that the front covers**: the most equations and the defect bound of the
M blocks, and the two occupation flags.
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_present_with` -/
def classes : FrontClasses :=
  ⟨(arithmetic.front.layout.blocks.map fun block =>
      block.opcode.integerClass.equations.length).foldr max 0,
    arithmetic.front.layout.logBound, arithmetic.mulmod, arithmetic.invmod⟩

/-- **The number $E$ of equation slots** of the Xbigint version.
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs::IntegerLayout::equation_slots` -/
def equations : ℕ := BitzVersion.xbigint.frontEquations arithmetic.classes

/-- **The defect bound $D$** of the Xbigint version, in bits.
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_present_with` (`defect_bits`) -/
def defectBits : ℕ := BitzVersion.xbigint.frontDefectBits arithmetic.classes

/-- **The prime phase**: the work-reservation check, then for a sampled prime the projection
nonce and the sampler's draws. Both read the defect bound $D$ of the Xbigint version.
`crates/binary-jolt-verifier/src/bitz/prime/mod.rs::verify_stream`,
`crates/binary-jolt-verifier/src/grinding/coverage/bitz.rs::arithmetic_rows` -/
def primeEvents : List Event :=
  [.check .workReservation] ++
    match arithmetic.front.plan.prime with
    | .sampled choice =>
      [.squeeze ⟨.primeSampler, .sampler arithmetic.front.plan.rank choice arithmetic.defectBits,
        .projection
          (Integer.projectionGrindBitsAt arithmetic.defectBits arithmetic.front.plan.rank choice),
        [group (.linear arithmetic.front.primeDraws) 0], []⟩]
    | .fixed => []

/-- **The groups of the joint draw** $\tau \| \eta$: $m$ point coordinates and $E - 1$ guard
coefficients, all in one relation.
`crates/binary-jolt-verifier/src/bitz/piop/verify.rs::run` -/
def jointGroups : List ChallengeGroup :=
  group (.point arithmetic.front.plan.logSlots) 0 ++ group (.linear (arithmetic.equations - 1)) 0

/-- **The integer argument over $\mathbb{F}_q$** at the Xbigint version's $E$: the joint draw,
$m$ quadratic outer rounds, the terminal claims and their check, the coefficients $\lambda$,
$n$ quadratic inner rounds, and the value $u$ with the inner check.
`crates/binary-jolt-verifier/src/bitz/piop/verify.rs::run` -/
def arithmeticEvents : List Event :=
  let field := arithmetic.front.field
  fieldDraw .fqJoint field (.phase 1) [arithmetic.jointGroups] ++
    sumcheck ⟨.fqOuter, field, arithmetic.front.plan.logSlots, 2, [], [], []⟩ ++
    [.absorb .fqClaims, .check .fqResidual] ++
    fieldDraw .fqLambda field (.phase 1)
      [group (.linear (BitzVersion.xbigint.lambdaCount arithmetic.classes)) 0] ++
    sumcheck ⟨.fqInner, field, arithmetic.front.plan.logBits, 2, [], [], []⟩ ++
    [.absorb .fqValue, .check .fqInner]

/-- **The front before the exponent forest**: the prime phase, the integer argument and the
auxiliary commitment. A shared tick runs the forest with the Keccak GKR after these events.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` (the Xbigint
branch), `crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic_stream` -/
def openingEvents : List Event :=
  arithmetic.primeEvents ++ arithmetic.arithmeticEvents ++ arithmetic.front.auxiliaryCommitEvents

/-- **The BitZ front under Xbigint**, in verifier order.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` (the Xbigint
branch), `crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic_stream` -/
def events : List Event :=
  arithmetic.openingEvents ++ arithmetic.front.exponentEvents

end ArithmeticFront

end BinaryJoltQed.Piop.Ledger.Full
