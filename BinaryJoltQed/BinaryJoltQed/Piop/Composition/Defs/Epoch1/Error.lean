import BinaryJoltQed.Piop.Composition.Defs.Epoch1.Protocol
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.PublicLedger
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.RowBlocks

/-!
# The error expressions of the epoch-1 PIOP

This module defines the ledger of a shape, an ordered table of challenge errors. It also
defines the error of each challenge of `binaryJoltReduction s` and the total error that
bounds every path. The Rust verifier does not read this ledger. It sets the grinding bits of
each squeeze phase from its own loss rule, in `PlanEntry::priced`. There `loss` takes the
largest sum of group losses over the relations of the phase
(`crates/binary-jolt-verifier/src/grinding/phase.rs::loss`). Then `price` turns that loss into
grinding bits (`crates/binary-jolt-verifier/src/grinding/phase.rs::price`,
`crates/binary-jolt-verifier/src/grinding.rs::PlanEntry::priced`). No theorem in this
development relates that rule to the ledger.

## Main definitions

* `Ledger.Epoch1.ReplayShape.ofShape` is the ledger shape of a protocol shape.
* `familyCoefficientRow` marks the ledger rows of the family coefficients of cycle reduction.
* `reservedNodes` is the compressed ledger of a shape with an integer reservation.
* `compressedNodes` is the compressed ledger of a shape on either branch.
* `binaryJoltNodeError` gives the error of each challenge node of the protocol.
* `binaryJoltError` is the total of the ledger of the shape.
* `primeAbortAt` is the abort probability of the prime sampler on one instance.
* `binaryJoltAbortError` is the completeness error of the protocol: the sampler's abort
  probability, zero when no prime is sampled.

The node error reads the compressed ledger by position. A challenge with one possible value
has error zero and takes no position. Cycle reduction draws its native challenges and all
family coefficients as one joint challenge. The ledger lists the native row and then one
row per family group. The native row prices the joint challenge. The compressed ledger drops
the family rows, which stay in the ledger total. Without an integer reservation at most one
family row exists (`RowBlocks.Cut.compressed`). With one, the integer row comes first, then
the optional straddle row. The ledger is built from proof modules that define the admitted
replay. This module therefore imports them.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Ledger.Epoch1.ReplayShape

open Spec.Epoch1 (Shape Instance)

open Classical in
/-- **The ledger shape of a protocol shape.** Every admitted instance of the shape gives the
same ordered ledger nodes (`Configured.publicNodes_eq`). The shape thus fixes the ledger.

Read the definition as the replay of an arbitrary admitted instance at zero auxiliary
inputs. These inputs are the run of the prime sampler and the sample and opening draws of
the auxiliary commitment. They change no ledger node. Zero serves only as an index.
A shape with no admitted instance has no challenge after the sheet message. It gets the
ledger of the base shape at its dimensions.
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
def ofShape (s : Shape) : Ledger.Epoch1.ReplayShape :=
  if h : Nonempty (Instance s) then
    Composition.Epoch1.CrossingRegistration.AdmittedShape.replay (Classical.choice h)
      ⟨⟨0, 0⟩, 0, []⟩
  else Ledger.Epoch1.baseShape s.logT s.logKRam.toNat s.logKBytecode s.widths

end BinaryJoltQed.Piop.Ledger.Epoch1.ReplayShape

namespace BinaryJoltQed.Piop.Composition.Epoch1

open scoped ENNReal
open Interactive Interaction
open Spec.Epoch1 (Shape Instance)

/-- **The abort probability of the prime sampler on one instance.** For an instance `i` of a
shape with an M reservation and the lane cursor `cursor` at which the prime phase starts, this
is the probability that one run of Rust's sampler on uniformly random raw draws aborts. The
sampler is that of the instance's selected plan, metered by `sampledWork` at `cursor`; a plan
with the fixed prime gives zero.
`crates/binary-jolt-verifier/src/bitz/prime/sampler.rs::sample`,
`crates/binary-jolt-verifier/src/bitz/prime/mod.rs::verify_branch` -/
def primeAbortAt {s : Shape} (on : s.placement.integer ≠ none) (i : Instance s)
    (cursor : Integer.LaneCursor) : ℝ≥0∞ :=
  let k := PublicVerifier.input on i cursor
  Integer.primeAbortProbability
    (sampledSource k.a.plan (k.u.front k.v k.a).stage.plan.system cursor)

open Classical in
/-- **The completeness error of the protocol.** Without an M reservation no prime is sampled
and the error is zero. With one, it is the largest abort probability of Rust's prime sampler,
`primeAbortAt`, over the instances of the shape at the lane cursor `cursor` of the prime phase;
that probability is zero when the plan fixes its prime, and the error is zero when the shape has
no instance.
The plan, and with it the sampled interval, is fixed by the shape; the meter reads the plan,
the defect bound of the instance's integer system and the cursor. The value is a single
attempt's abort probability: no bound on the work allowance is assumed, and the Rust prover's
retries of an aborted attempt are outside the interactive model.
`crates/binary-jolt-verifier/src/bitz/prime/sampler.rs::sample`,
`crates/binary-jolt-verifier/src/bitz/prime/retry.rs::prove_planned_with_search` -/
def binaryJoltAbortError (s : Shape) (cursor : Integer.LaneCursor) : ℝ≥0∞ :=
  if on : s.placement.integer = none then 0 else ⨆ i : Instance s, primeAbortAt on i cursor

-- CHECK: crates/binary-jolt-verifier/src/stages/reduce/cycles/family/hosted.rs::FamilyMember::draw_admitted
/-- **Whether a ledger row holds the coefficients of one family group.** Cycle reduction lists
one such row per family group, after its native row.

Read the definition as a match on the row identifier. Only draws at the site
`familyGammas` qualify. No other event of the schedule uses this site.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/hosted.rs::FamilyMember::draw_admitted` -/
def familyCoefficientRow (node : Ledger.Epoch1.Node) : Bool :=
  match node.id with
  | .draw (.familyGammas _) _ => true
  | _ => false

-- CHECK: crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::verify_stream
/-- **The compressed ledger of a shape with an integer reservation.** These are the public
ledger nodes without the family coefficient rows of cycle reduction.

The verifier draws the native challenges of cycle reduction and every family coefficient in
one joint challenge. The ledger lists the native row and then the integer row, followed by
the straddle row when a crossing is reserved. The native row prices the joint challenge at
the error of one linear draw. The filter drops both family rows. They stay in the ledger
total. Every other row keeps its order. Each later challenge thus reads the row of its site.
In particular, the first round of the cycle-reduction sumcheck reads the row of that round. That
row prices the round at its degree over the field size, with or without a reserved crossing.
Keeping a family row would shift this round onto the price of one linear draw.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::verify_stream`,
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/hosted.rs::FamilyMember::draw_admitted` -/
def reservedNodes (s : Shape) : List Ledger.Epoch1.Node :=
  (Configured.publicNodes s).filter fun node => !familyCoefficientRow node

open Classical in
-- CHECK: crates/binary-jolt-verifier/src/grinding/phase.rs::loss
/-- **The compressed ledger of a shape.** The `k`-th challenge after the sheet message with
more than one possible value reads row `k` of this list.

Read the definition by the placement of the integer argument. Without a reservation the list
is `(RowBlocks.selected s).compressed`, the public ledger cut at the native row of cycle
reduction. With a reservation it is `reservedNodes s`. Both lists drop every family
coefficient row of cycle reduction and keep all other rows in order.
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
def compressedNodes (s : Shape) : List Ledger.Epoch1.Node :=
  if s.placement.integer = none then (RowBlocks.selected s).compressed else reservedNodes s

-- CHECK: crates/binary-jolt-verifier/src/grinding/phase.rs::loss
/-- **The error of each challenge of the protocol.** The sheet message has no challenge.
The `k`-th challenge after it with more than one possible value has the error of row `k`
of the compressed ledger. A challenge with one possible value has error zero.

Read `PathBudget.atNode` as this lookup by position along the public wire
`PublicVerifier.rest s`, with its uniform draws. A missing row has error `⊤`. The ledger is
`compressedNodes s`. On an admitted shape it lists the nodes of `ReplayShape.ofShape s`
without the family coefficient rows of cycle reduction. The joint coefficient challenge of
cycle reduction reads the native row.
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss` -/
def binaryJoltNodeError (s : Shape) :
    ChallengeNode oracleRoles (binaryJoltProtocolSpec s) → ℝ≥0∞ :=
  SheetExtraction.withSheetsError s
    (PathBudget.atNode (PublicVerifier.restUniform s).uniform (compressedNodes s))

-- CHECK: crates/binary-jolt-verifier/src/grinding/phase.rs::loss
/-- **The total error of the ledger of a shape.** This is the sum of the errors of all
ledger nodes of `ReplayShape.ofShape s`. `BinaryJoltPathErrorLe` bounds the challenge errors
of every path by this total. The Rust verifier does not compute this total. It sets the
grinding bits of each squeeze phase from its own loss rule, with `loss` and `price`. No theorem
in this development relates that rule to this total.
`crates/binary-jolt-verifier/src/grinding/phase.rs::loss`,
`crates/binary-jolt-verifier/src/grinding/phase.rs::price` -/
def binaryJoltError (s : Shape) : ℝ≥0∞ :=
  (Ledger.Epoch1.ReplayShape.ofShape s).ledgerError

end BinaryJoltQed.Piop.Composition.Epoch1
