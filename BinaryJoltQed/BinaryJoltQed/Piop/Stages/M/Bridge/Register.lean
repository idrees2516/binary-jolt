import BinaryJoltQed.Piop.Integer.Bridge.Defs.Coverage
import BinaryJoltQed.Piop.Stages.Seq
import BinaryJoltQed.Piop.Stages.SheetFold

/-!
# M registration after Spartan's outer stage

After `spartan.outer`, the integer argument has left weighted claims on virtual record sources,
its *endpoints*, and the front has derived its arithmetic claims. With reserved M ranks the
verifier registers them in two draws
(`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:320-375`,
`register_integer`; `crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs:86-134`,
`RegisteredCoverage::register`):
1. it draws the membership point $\tau \in \mathbb{F}^m$ with $m = \log$ of the reserved ranks
   and computes the `Advice` and `Imm` membership claims at $\tau$
   (`crates/binary-jolt-verifier/src/bitz/bridge/classes.rs:21-30`, `draw_membership`, and
   lines 32-42, `membership_at`);
2. it draws one gather coefficient per endpoint and per membership claim and sums the weighted
   claims of each source into one gather per source
   (`crates/binary-jolt-verifier/src/bitz/bridge/verify.rs:69-90`, `combine_gathers`).
The arithmetic claims (`crates/binary-jolt-verifier/src/bitz/front.rs:100`, `advice_claims`)
are computed from the front's leaves before either draw and pass through both unchanged.

The stages read the registration through `RegisterView`, which holds only the public shape of the
registration and the virtual sources. It does not carry `Verifier.Admitted`, whose row encoding
is that of RV64I and rejects the `ADVICE` rows of an RV64IM program; `RegisterView.ofBridge`
reads a view from the bridge's `BridgeView`.

## Main definitions

* `RegisterView`: the registration's public shape and virtual sources.
* `RegisterView.EndpointsHold`, `RegisterView.MembershipHolds`: the true inputs.
* `RegisterView.ClaimsHold`: every registered claim, endpoints and both membership claims, holds
  at a membership point.
* `RegisterView.GathersHold`: every gather value is its gather's weighted claim.
* `RegisterView.GatherSumHolds`: the sum of the gather values is the sum of their weighted
  claims, the claim that `router.slots` in prefix mode checks.
* `membershipDrawStage`, `gatherCombineStage`, `registerIntegerStage`: the stages.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages.M

open Interactive
open Verifier.Transcript (F128)
open Integer.Bridge (Registration wordBits rawField virtualClaim registeredSource registeredWeight
  registeredValue gatherWeight gatherValue bitPacking CoverageOutput BridgeView)
open scoped ENNReal

/-- **The public shape of M registration** and the virtual record sources it reads: the record
table has $2^m$ slots of which the first `live` hold records, the registration fixes the
endpoints, their sources and weights and the record placement, and `virtualSource j d i b` is
bit `b` of source `j` at record slot `i` of the committed data `d`.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs:71-75` (`RegisteredCoverage`) -/
structure RegisterView (O : OracleBundle) where
  /-- The logarithm $m$ of the number of record slots. -/
  logRecords : ℕ
  /-- The number of distinct sources, including the two membership sources. -/
  sourceCount : ℕ
  /-- The endpoints and placement that determine the gathers. -/
  registration : Registration logRecords sourceCount
  /-- The number of live records. -/
  live : ℕ
  /-- All live records fit in the record table. -/
  live_le : live ≤ 2 ^ logRecords
  /-- The virtual source tables over the record slots. -/
  virtualSource : Fin sourceCount → O.Data → Fin (2 ^ logRecords) → Fin (2 ^ wordBits) → F128

variable {O : OracleBundle} {A : Type}

/-- The registration view of the bridge's view. -/
def RegisterView.ofBridge (view : BridgeView O) : RegisterView O :=
  ⟨view.logRecords, view.sourceCount, view.registration, view.live, view.live_le,
    view.virtualSource⟩

/-- The number of native endpoints. -/
abbrev RegisterView.endpointCount (view : RegisterView O) : ℕ :=
  view.registration.endpointCount

/-- **The endpoint values are true**: each is its weighted claim on the virtual source it
names. -/
def RegisterView.EndpointsHold (view : RegisterView O) (values : Fin view.endpointCount → F128)
    (data : O.Data) : Prop :=
  ∀ endpoint, values endpoint =
    virtualClaim (view.registration.endpointWeight endpoint)
      (view.virtualSource (view.registration.endpointSource endpoint) data)

/-- **Class membership holds on every live record**: the virtual advice bit is one and the packed
virtual immediate is the record's class code. -/
def RegisterView.MembershipHolds (view : RegisterView O) (data : O.Data) : Prop :=
  ∀ record : Fin (2 ^ view.logRecords), (record : ℕ) < view.live →
    view.virtualSource view.registration.adviceSource data record ⟨0, Nat.two_pow_pos _⟩ = 1 ∧
      ∑ bit, bitPacking bit * view.virtualSource view.registration.immSource data record bit =
        rawField (view.registration.recordCode record)

/-- **Every registered claim holds at the membership point $\tau$**: the endpoints, then the
`Advice` and `Imm` membership claims at $\tau$, are each their weighted claim on their source. -/
def RegisterView.ClaimsHold (view : RegisterView O) (data : O.Data)
    (values : Fin view.endpointCount → F128) (point : Fin view.logRecords → F128) : Prop :=
  ∀ claim, registeredValue view.registration view.live point values claim =
    virtualClaim (registeredWeight view.registration view.live point claim)
      (view.virtualSource (registeredSource view.registration claim) data)

/-- **Every gather is true**: each gather value is its gather's weighted claim on its source. -/
def RegisterView.GathersHold (view : RegisterView O)
    (output : CoverageOutput view.logRecords view.sourceCount view.endpointCount)
    (data : O.Data) : Prop :=
  ∀ source, output.gatherValues source =
    virtualClaim
      (gatherWeight view.registration view.live output.membershipPoint output.coefficients source)
      (view.virtualSource source data)

/-- **The summed gather claim is true**: the sum of the gather values is the sum, over the
sources, of each gather's weighted claim on its source. This is the output claim of M
registration and the gather claim of `router.slots` in prefix mode, which adds every gather
under one coefficient `α` and so checks only their sum
(`crates/binary-jolt-verifier/src/stages/engine/prefix.rs:107-110`, `reduce`). -/
def RegisterView.GatherSumHolds (view : RegisterView O)
    (output : CoverageOutput view.logRecords view.sourceCount view.endpointCount)
    (data : O.Data) : Prop :=
  ∑ source, output.gatherValues source = ∑ source,
    virtualClaim
      (gatherWeight view.registration view.live output.membershipPoint output.coefficients source)
      (view.virtualSource source data)

/-- The input of M registration: the endpoint values and the arithmetic claims. -/
structure RegisterInput (n : ℕ) (A : Type) where
  /-- The claimed endpoint values, in registration order. -/
  endpoints : Fin n → F128
  /-- The front's arithmetic claims, passed through. -/
  arithmetic : A

/-- The output of M registration: the membership point, the gather coefficients and the gather
values, and the arithmetic claims passed through. -/
structure RegisterOutput (logRecords sourceCount n : ℕ) (A : Type) where
  /-- The membership point, the coefficients and one gather value per source. -/
  coverage : CoverageOutput logRecords sourceCount n
  /-- The front's arithmetic claims, unchanged. -/
  arithmetic : A

/-- **The membership draw.** The verifier draws $\tau \in \mathbb{F}^m$; the `Advice` and `Imm`
claims at $\tau$ are public functions of $\tau$ (`registeredValue`). From true endpoints, class
membership and true arithmetic claims, every registered claim holds at $\tau$; a failed
membership survives only at a root of the nonzero membership error, with probability at most
$m/q$ over $\tau$.
`crates/binary-jolt-verifier/src/bitz/bridge/classes.rs:21-30` (`draw_membership`),
`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs:39-43` (`membership_groups`) -/
def membershipDrawStage (view : RegisterView O) (Arith : A → O.Data → Prop) :
    Stage O (RegisterInput view.endpointCount A)
      (WithValue (RegisterInput view.endpointCount A) (Fin view.logRecords → F128)) :=
  drawStage (Fin view.logRecords → F128)
    (fun x d => view.EndpointsHold x.endpoints d ∧ view.MembershipHolds d ∧ Arith x.arithmetic d)
    (fun y d => view.ClaimsHold d y.claims.endpoints y.value ∧ Arith y.claims.arithmetic d)
    ((view.logRecords : ℝ≥0∞) / (Fintype.card F128 : ℝ≥0∞))

/-- The gathers of the registered claims at the point `y.value` with the coefficients `c`. -/
def gatherNext (view : RegisterView O)
    (y : WithValue (RegisterInput view.endpointCount A) (Fin view.logRecords → F128))
    (c : Fin (view.endpointCount + 2) → F128) :
    RegisterOutput view.logRecords view.sourceCount view.endpointCount A :=
  ⟨⟨y.value, c, gatherValue view.registration view.live y.value c y.claims.endpoints⟩,
    y.claims.arithmetic⟩

/-- **The gather draw.** The verifier draws one coefficient per endpoint and per membership claim,
endpoints first, with no message between them, and sums each source's weighted claims into its
gather (`gatherNext`). Its output claim is the summed gather claim (`GatherSumHolds`), which
`router.slots` reads next. True registered claims give true gathers, hence a true sum. Each claim
belongs to one source, so the discrepancy of the sum is the combination, with the coefficients,
of the claims' discrepancies: a false claim makes it a nonzero linear form in the uniform
coefficients, which vanishes with probability at most $1/q$. The arithmetic claims pass through.
`crates/binary-jolt-verifier/src/bitz/bridge/verify.rs:69-90` (`combine_gathers`), and
`crates/binary-jolt-verifier/src/bitz/bridge/mod.rs:60-65` (`draw`, one challenge per claim) -/
def gatherCombineStage (view : RegisterView O) (Arith : A → O.Data → Prop) :
    Stage O (WithValue (RegisterInput view.endpointCount A) (Fin view.logRecords → F128))
      (RegisterOutput view.logRecords view.sourceCount view.endpointCount A) :=
  drawMapStage (Fin (view.endpointCount + 2) → F128) (gatherNext view)
    (fun y d => view.ClaimsHold d y.claims.endpoints y.value ∧ Arith y.claims.arithmetic d)
    (fun z d => view.GatherSumHolds z.coverage d ∧ Arith z.arithmetic d)
    (Fintype.card F128 : ℝ≥0∞)⁻¹

/-- **M registration with reserved M ranks**: the membership draw, then the gather draw. From
true endpoints, class membership and true arithmetic claims it outputs one gather per source
with a true summed claim, and the arithmetic claims; its error is $m/q + 1/q$. Rust keeps the
gathers whenever M has reserved ranks, even with zero live records: it tests the record pointer
(`FamilyDescriptor::has_integer_records`,
`crates/binary-jolt-verifier/src/statement/integer.rs:21-26`), which the placement keeps when
the live counts drop to zero (`RecordPlacement::pointer`,
`crates/binary-jolt-arith/src/integer/placement.rs:368-371`). Without reserved ranks it draws
nothing, rejects any endpoint (`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs:124-128`)
and drops the gathers (`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:368-374`).
Rust also checks public shape conditions that do not depend on the proof: the term budgets
before the draws (`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs:94-111`) and the
gather sources against the composition after them
(`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:359-367`).
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:320-375` (`register_integer`) -/
def registerIntegerStage (view : RegisterView O) (Arith : A → O.Data → Prop) :
    Stage O (RegisterInput view.endpointCount A)
      (RegisterOutput view.logRecords view.sourceCount view.endpointCount A) :=
  (membershipDrawStage view Arith).seq (gatherCombineStage view Arith) id

end BinaryJoltQed.Piop.Stages.M
