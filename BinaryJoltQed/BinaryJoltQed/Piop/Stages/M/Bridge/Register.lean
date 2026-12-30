import BinaryJoltQed.Piop.Integer.Bridge.Defs.Coverage
import BinaryJoltQed.Piop.Stages.Seq
import BinaryJoltQed.Piop.Stages.SheetFold

/-!
# M registration after Spartan's outer stage

After `spartan.outer`, the integer argument has left weighted claims on virtual record sources,
its *endpoints*, and the front has derived its arithmetic claims. With reserved M ranks the
verifier registers them in two draws
(`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:330-385`,
`register_integer`; `crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs:86-134`,
`RegisteredCoverage::register`):
1. it draws the membership point $\tau \in \mathbb{F}^m$ with $m = \log$ of the reserved ranks
   and computes the `Advice` and `Imm` membership claims at $\tau$
   (`crates/binary-jolt-verifier/src/bitz/bridge/classes.rs:21-30`, `draw_membership`, and
   lines 32-42, `membership_at`);
2. it draws one gather coefficient per endpoint and per membership claim and sums the weighted
   claims of each source into one gather per source
   (`crates/binary-jolt-verifier/src/bitz/bridge/verify.rs:69-90`, `combine_gathers`).
The arithmetic claims (`crates/binary-jolt-verifier/src/bitz/front.rs:98`, `advice_claims`)
are computed from the front's leaves before either draw, so `registerIntegerStage` does not read
them; a caller passes them in its input, which registration outputs unchanged. Rust reads each
endpoint's weight from the claim it registers (`endpoint.claim.omega`), so `registerIntegerStage`
takes the endpoint claims, each with its weight, as input.

The stages read the registration through `RegisterView`, which holds only the public shape of the
registration and the virtual sources. It does not carry `Verifier.Admitted`, whose row encoding
is that of RV64I and rejects the `ADVICE` rows of an RV64IM program; `RegisterView.ofBridge`
reads a view from the bridge's `BridgeView`.

## Main definitions

* `RegisterView`: the registration's public shape and virtual sources.
* `RegisteredClaim`, `RegisterView.withClaims`: an endpoint claim, its weight and value, and the
  registration that reads each endpoint's weight from its claim.
* `RegisterView.ClaimsTrue`: the endpoint claims are true at their own weights.
* `RegisterView.EndpointsHold`, `RegisterView.MembershipHolds`: the true inputs.
* `RegisterView.ClaimsHold`: every registered claim, endpoints and both membership claims, holds
  at a membership point.
* `RegisterView.GathersHold`: every gather value is its gather's weighted claim.
* `RegisterView.GatherSumHolds`: the sum of the gather values is the sum of their weighted
  claims, the claim that `router.slots` in prefix mode checks.
* `membershipDrawStage`: the membership draw, from an input holding the endpoint claims to that
  input with the membership point (`WithValue I (Fin view.logRecords → F128)`).
* `gatherCombineStage`: the gather draw, from the input with the membership point to
  `Registered`, the input with `CoverageOutput`.
* `registerIntegerStage`: the two draws in sequence, from the input to `Registered`.
* `RegisterInput`: endpoint values with other claims beside them.

## Main statements

* `RegisterView.withClaims_endpointWeight`: the weight of a registered endpoint is read from its
  claim at the record slots of its opcode, and is zero elsewhere.
* `RegisterView.withClaims_membershipHolds`: class membership does not depend on the claims.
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

variable {O : OracleBundle}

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

/-- **A registered endpoint claim**: the weight it puts on bit `b` of the `i`-th record of its
opcode, and its claimed value. Rust's `VirtualBitClaim` carries the weight as the tensor `omega`,
which the front and the endpoint compiler build from the points the verifier drew before
registration; registration reads that tensor from the claim
(`crates/binary-jolt-verifier/src/bitz/bridge/claims.rs:411-415`, `VirtualBitClaim`;
`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs:93-101`, which charges
`endpoint.claim.omega`). The opcode and the source of each endpoint are public: registration
checks the gathers' sources against the program's composition
(`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:369-377`). -/
structure RegisteredClaim where
  /-- The weight of bit `b` of the `i`-th record of the endpoint's opcode. -/
  weight : ℕ → Fin (2 ^ wordBits) → F128
  /-- The claimed value. -/
  value : F128

/-- The values of the registered claims. -/
def claimValues {n : ℕ} (claims : Fin n → RegisteredClaim) : Fin n → F128 :=
  fun i => (claims i).value

/-- **The registration of the claims `claims`**: the view's opcodes, sources and placement, with
the weight and value of endpoint `i` read from `claims i`. -/
def RegisterView.withClaims (view : RegisterView O)
    (claims : Fin view.endpointCount → RegisteredClaim) : RegisterView O :=
  { view with
    registration := { view.registration with
      endpoint := fun i => { view.registration.endpoint i with
        weight := (claims i).weight, value := (claims i).value } } }

/-- **The weight of a registered endpoint is read from its claim**: at a record slot of the
endpoint's opcode it is the claim's weight at the slot's index within the opcode, and zero
elsewhere (`crates/binary-jolt-verifier/src/bitz/bridge/weights.rs::Omega::on_tiles`). -/
theorem RegisterView.withClaims_endpointWeight (view : RegisterView O)
    (claims : Fin view.endpointCount → RegisteredClaim) (i : Fin view.endpointCount)
    (slot : Fin (2 ^ view.logRecords)) (bit : Fin (2 ^ wordBits)) :
    (view.withClaims claims).registration.endpointWeight i slot bit =
      match view.registration.placement.recordAt slot with
      | some (opcode, localIndex) =>
        if opcode = (view.registration.endpoint i).opcode then (claims i).weight localIndex bit
        else 0
      | none => 0 :=
  rfl

/-- Class membership reads only the placement and the two membership sources, which the
claims do not change. -/
theorem RegisterView.withClaims_membershipHolds (view : RegisterView O)
    (claims : Fin view.endpointCount → RegisteredClaim) (data : O.Data) :
    (view.withClaims claims).MembershipHolds data ↔ view.MembershipHolds data :=
  Iff.rfl

/-- **The registered claims are true**: each claim's value is its weighted claim, at the weight
read from the claim, on the virtual source of its endpoint. -/
def RegisterView.ClaimsTrue (view : RegisterView O)
    (claims : Fin view.endpointCount → RegisteredClaim) (data : O.Data) : Prop :=
  (view.withClaims claims).EndpointsHold (claimValues claims) data

/-- The output of M registration: the input it read, which holds the registered claims, and the
membership point, the gather coefficients and one gather value per source. -/
structure Registered (I : Type) (logRecords sourceCount n : ℕ) where
  /-- The input of registration, passed on. -/
  input : I
  /-- The membership point, the coefficients and one gather value per source. -/
  coverage : CoverageOutput logRecords sourceCount n

variable {I : Type}

/-- **The membership draw.** The verifier draws $\tau \in \mathbb{F}^m$; the `Advice` and `Imm`
claims at $\tau$ are public functions of $\tau$ (`registeredValue`), so it sends and checks
nothing, and outputs its input with $\tau$. The endpoint claims `claimsOf x` and their weights
are fixed before the draw. From true endpoint claims and class membership, every registered claim
holds at $\tau$; a failed membership survives only at a root of the nonzero membership error, with
probability at most $m/q$ over $\tau$.
`crates/binary-jolt-verifier/src/bitz/bridge/classes.rs:21-30` (`draw_membership`),
`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs:39-43` (`membership_groups`) -/
def membershipDrawStage (view : RegisterView O) (claimsOf : I → Fin view.endpointCount →
    RegisteredClaim) : Stage O I (WithValue I (Fin view.logRecords → F128)) :=
  drawStage (Fin view.logRecords → F128)
    (fun x d => view.ClaimsTrue (claimsOf x) d ∧ view.MembershipHolds d)
    (fun y d => (view.withClaims (claimsOf y.claims)).ClaimsHold d (claimValues (claimsOf y.claims))
      y.value)
    ((view.logRecords : ℝ≥0∞) / (Fintype.card F128 : ℝ≥0∞))

/-- **The gathers** of the endpoint claims `claims` and the membership claims at the point
$\tau$, with the coefficients `c`: gather `j` is $\sum_{e \to j} c_e v_e$ over the registered
claims `e` of source `j` (`gatherValue`).
`crates/binary-jolt-verifier/src/bitz/bridge/verify.rs:69-90` (`combine_gathers`) -/
def gatherOutput (view : RegisterView O) (claims : Fin view.endpointCount → RegisteredClaim)
    (τ : Fin view.logRecords → F128) (c : Fin (view.endpointCount + 2) → F128) :
    CoverageOutput view.logRecords view.sourceCount view.endpointCount :=
  ⟨τ, c, gatherValue (view.withClaims claims).registration view.live τ c (claimValues claims)⟩

/-- **The gather draw.** The verifier draws one coefficient per endpoint and per membership claim,
endpoints first, with no message between them, and sums each source's weighted claims into its
gather (`gatherOutput`). Its output claim is the summed gather claim at the weights read from the
claims (`GatherSumHolds`), which `router.slots` reads next. True registered claims give true
gathers, hence a true sum. Each claim belongs to one source, so the discrepancy of the sum is the
combination, with the coefficients, of the claims' discrepancies: a false claim makes it a nonzero
linear form in the uniform coefficients, which vanishes with probability at most $1/q$.
`crates/binary-jolt-verifier/src/bitz/bridge/verify.rs:69-90` (`combine_gathers`), and
`crates/binary-jolt-verifier/src/bitz/bridge/mod.rs:60-65` (`draw`, one challenge per claim) -/
def gatherCombineStage (view : RegisterView O)
    (claimsOf : I → Fin view.endpointCount → RegisteredClaim) :
    Stage O (WithValue I (Fin view.logRecords → F128))
      (Registered I view.logRecords view.sourceCount view.endpointCount) :=
  drawMapStage (Fin (view.endpointCount + 2) → F128)
    (fun y c => ⟨y.claims, gatherOutput view (claimsOf y.claims) y.value c⟩)
    (fun y d => (view.withClaims (claimsOf y.claims)).ClaimsHold d (claimValues (claimsOf y.claims))
      y.value)
    (fun z d => (view.withClaims (claimsOf z.input)).GatherSumHolds z.coverage d)
    (Fintype.card F128 : ℝ≥0∞)⁻¹

/-- **M registration with reserved M ranks** (`m.register`): on an input `x` holding the endpoint
claims `claimsOf x`, each with its weight and value, the verifier draws the membership point
$\tau \in \mathbb{F}^m$ (`membershipDrawStage`), then one gather coefficient per registered claim
(`gatherCombineStage`), and outputs `x`, $\tau$, the coefficients and one gather value per source
(`Registered`). The weight of each endpoint is read from its claim (`RegisterView.withClaims`), as
Rust reads `endpoint.claim.omega`; the claims, and so their weights, are fixed before either draw
(`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs:93`). It sends nothing to the prover and
checks nothing that depends on the proof. Its input claims are true endpoint claims and class
membership on the live records; its output claim is the summed gather claim at the claims'
weights (`RegisterView.GatherSumHolds`); its error is $m/q + 1/q$.

Rust keeps the gathers whenever M has reserved ranks, even with zero live records: it tests the
record pointer (`FamilyDescriptor::has_integer_records`,
`crates/binary-jolt-verifier/src/statement/integer.rs:23-28`), which the placement keeps when
the live counts drop to zero (`RecordPlacement::pointer`,
`crates/binary-jolt-arith/src/integer/placement.rs:368-371`). Without reserved ranks it draws
nothing, rejects any endpoint (`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs:124-128`)
and drops the gathers (`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:378-384`).
Rust also checks public shape conditions that do not depend on the proof: the term budgets
before the draws (`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs:94-111`) and the
gather sources against the composition after them
(`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:369-377`). The front's
arithmetic claims (`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:358-360`,
`front::advice_claims`) are computed before the draws; a caller passes them in `x`.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:330-385` (`register_integer`),
`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs:86-134` (`RegisteredCoverage::register`)
-/
def registerIntegerStage (view : RegisterView O)
    (claimsOf : I → Fin view.endpointCount → RegisteredClaim) :
    Stage O I (Registered I view.logRecords view.sourceCount view.endpointCount) :=
  (membershipDrawStage view claimsOf).seq (gatherCombineStage view claimsOf) id

/-- **The transcript of M registration**: the membership point $\tau$, then the gather
coefficients `c`. -/
def registerIntegerTranscript (view : RegisterView O)
    (claimsOf : I → Fin view.endpointCount → RegisteredClaim) (τ : Fin view.logRecords → F128)
    (c : Fin (view.endpointCount + 2) → F128) :
    OracleTranscript (registerIntegerStage view claimsOf).spec :=
  (membershipDrawStage view claimsOf).seqTranscript (gatherCombineStage view claimsOf) ⟨τ, ⟨⟩⟩
    ⟨c, ⟨⟩⟩

/-- The input of M registration on a bridge view with other claims beside it: the endpoint
values and the claims passed through. -/
structure RegisterInput (n : ℕ) (A : Type) where
  /-- The claimed endpoint values, in registration order. -/
  endpoints : Fin n → F128
  /-- The claims passed through. -/
  arithmetic : A

end BinaryJoltQed.Piop.Stages.M
