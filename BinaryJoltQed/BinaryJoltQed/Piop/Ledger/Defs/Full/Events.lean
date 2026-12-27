import BinaryJoltQed.Piop.Ledger.Defs.Epoch1.Prices

/-!
# Events of the full epoch-1 transcript

The epoch-1 schedule in `Piop/Ledger/Defs/Epoch1/Schedule.lean` covers M, Zicclsm, the two binary
products and committed programs. This file adds the transcript entries of the other add-ons. The
Keccak entries are its GKR, its routing, its records and its RAM gathers. The Xbigint entries are
its registration and record phases. Advice adds its reduction and its opening. An
entry of the epoch-1 schedule appears unchanged as `Event.base`.

Most new draws follow the epoch-1 grinding law: a phase costs the `phaseLoss` of its groups. The
Keccak GKR is the exception. Its verifier prices each draw by a fixed row of the Keccak crate. Its
product point also comes from a smaller challenge set. `Row` records such a draw with its own loss
and challenge set, and `Charge` prices it.

The file ends with the event blocks of the Keccak GKR. It runs alone, or shares ticks with the
exponent forest of the BitZ front. `Piop/Ledger/Defs/Full/Schedule.lean` places these blocks.

## Main definitions

* `Site`, `Stage`, `Absorb`, `Check`: the new draw sites, batches, absorbs and checks.
* `Squeeze`, `Row`, `Window`, `Event`: a grouped draw, a Keccak row, a round window, an entry.
* `Charge`, `Node`, `Event.nodes`: the price of one ledger node and the nodes of an entry.
* `Event.nonces`: the grinding nonces of an entry.
* `KeccakShape.nativeEvents`: the Keccak GKR with its routing, when no tick is shared.
* `sharedExponentEvents`: the exponent forest with the Keccak GKR in shared ticks.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Ledger.Full

open scoped ENNReal

open BinaryJoltQed.Piop.Ledger.Epoch1 (FrontShape)

/-! ### Sites and stages -/

/-- The two Keccak partitions, in key order: the short calls, then the sponge calls.
`crates/binary-jolt-arith/src/keccak.rs::KeccakNative::from_local_logs` -/
inductive Partition
  /-- The short partition. -/
  | short
  /-- The sponge partition. -/
  | sponge
  deriving DecidableEq, Repr

/-- The port families that join the cycle reduction's family groups: Keccak (kind 2) and
Xbigint (kind 6).
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/claims.rs::FamilyClaims::split_ordered` -/
inductive PortKind
  /-- The Keccak family. -/
  | keccak
  /-- The Xbigint family. -/
  | bigint
  deriving DecidableEq, Repr

/-- The batches with rounds that the add-ons bring. -/
inductive Stage
  /-- The pack, segment and position rounds of a Keccak layer that runs alone. -/
  | keccakLayer (layer : ℕ)
  /-- The shared rounds of a tick: BitZ layer `layer` and a Keccak layer in one batch.
  `crates/binary-jolt-verifier/src/chains.rs::Tick::shared_degrees` -/
  | tick (layer : ℕ)
  /-- The middle-state slot rounds of the Keccak tail. -/
  | keccakMiddle
  /-- The input pack and slot rounds of the Keccak tail. -/
  | keccakInputs
  /-- The advice reduction over the advice words.
  `crates/binary-jolt-verifier/src/advice/reduction.rs::verify_stream` -/
  | advice
  deriving DecidableEq, Repr

/-- The site of a draw that the add-ons bring. The docstring of each site gives its price. -/
inductive Site
  /-- The Xbigint registration phase: one record point per class, each in its own relation. The
  ledger charges the phase loss.
  `crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::registration_groups` -/
  | bigintRegistration
  /-- The Xbigint gather coefficients: one per native endpoint, two per class. They are plain
  draws, charged at loss 1 as one linear group.
  `crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register` -/
  | bigintGathers
  /-- The `KeccakLow` phase: the low instance coordinates, a double point. The ledger charges the
  phase loss, twice the coordinate count.
  `crates/binary-jolt-verifier/src/stages/link/keccak.rs::Routing::native_phases` -/
  | keccakLow
  /-- The `KeccakTop` phase: the partition coordinate when both partitions are occupied. The
  ledger charges loss 2.
  `crates/binary-jolt-verifier/src/stages/link/keccak.rs::Routing::native_statement` -/
  | keccakTop
  /-- The Keccak initial vector: the segment and lane coordinates, six in all, at loss 16.
  `crates/binary-jolt-keccak/src/schedule.rs::challenge_policy` -/
  | keccakInitial
  /-- The product point of Keccak layer `layer`, at loss 46 over the challenge set
  $\mathbb{F}_{2^{128}} \setminus \mathbb{F}_{2^{64}}$. Under a shared tick it also draws the two
  batch coefficients, and Rust's coverage table charges loss 47 (see `keccakProductEvents`).
  `crates/binary-jolt-keccak/src/schedule.rs::challenge_policy`,
  `crates/binary-jolt-verifier/src/grinding/coverage.rs::keccak_rows`,
  `crates/binary-jolt-keccak-gkr/src/transcript.rs::product_point` -/
  | keccakProduct (layer : ℕ)
  /-- The coefficient $\beta$ that closes Keccak layer `layer`, at loss 2.
  `crates/binary-jolt-keccak-gkr/src/verify.rs::layer_draw` -/
  | keccakBeta (layer : ℕ)
  /-- The slice vector of the Keccak input opening, six coordinates at loss 6.
  `crates/binary-jolt-keccak-gkr/src/claims.rs::slice_claim` -/
  | keccakSlices
  /-- The Keccak RAM gather coefficients: one per RAM endpoint, two plus one per partition. They
  are plain draws, charged at loss 1 as one linear group.
  `crates/binary-jolt-verifier/src/bitz/bridge/ports.rs::register_port_gathers` -/
  | keccakRam
  /-- The `KeccakRecords` phase of one partition at the bytecode stage. The ledger charges the
  phase loss.
  `crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::KeccakPortShape::record_phase` -/
  | keccakRecords (partition : Partition)
  /-- The `BigintRecord` phase after the cycle stage. The ledger charges the phase loss.
  `crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::record_phase` -/
  | bigintRecord
  /-- The column-read coefficient of the Xbigint increment, a plain draw at loss 1.
  `crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::increment_claim` -/
  | bigintIncrement
  /-- The coefficients of one port family group in the cycle reduction, plain at loss 1.
  `crates/binary-jolt-verifier/src/stages/reduce/cycles/family/hosted.rs::FamilyMember::draw_admitted` -/
  | familyGammas (kind : PortKind)
  /-- The eight column coordinates of the advice reduction, a plain draw at loss 1.
  `crates/binary-jolt-verifier/src/advice/reduction.rs::finish` -/
  | adviceColumns
  /-- A draw of the advice WHIR opening, after the auxiliary opening. The WHIR analysis prices it.
  `crates/binary-jolt-verifier/src/verifier/openings.rs::verify_stream` -/
  | adviceOpening (site : Epoch1.WhirSite)
  deriving DecidableEq, Repr

/-! ### Absorbs and checks -/

/-- A transcript item that the verifier absorbs between two draws. -/
inductive Absorb
  /-- The 25 output lanes and two flags of each Keccak partition.
  `crates/binary-jolt-verifier/src/stages/link/keccak.rs::Routing::native_statement` -/
  | keccakOutputs
  /-- The Keccak GKR label, its native shape and its combined output lanes.
  `crates/binary-jolt-keccak-gkr/src/schedule.rs::gkr_phases_with_ticks` -/
  | keccakHead
  /-- The first scalar, which binds the committed middle state. -/
  | keccakFirstScalar
  /-- The 47 product scalars of Keccak layer `layer`. -/
  | keccakProduct (layer : ℕ)
  /-- The three terminal values of Keccak layer `layer`. -/
  | keccakTerminals (layer : ℕ)
  /-- The middle word of the Keccak tail. -/
  | keccakMiddleWord
  /-- The 64 input slices of the Keccak tail. -/
  | keccakSlices
  /-- The boundary split values of the Keccak routing.
  `crates/binary-jolt-verifier/src/stages/link/keccak.rs::Routing::finish` -/
  | keccakSplits
  /-- The address value of one partition after its record phase.
  `crates/binary-jolt-verifier/src/stages/link/keccak/framework.rs::KeccakChain::draw_records` -/
  | keccakAddress (partition : Partition)
  /-- The claimed advice evaluation.
  `crates/binary-jolt-verifier/src/advice/reduction.rs::verify_stream` -/
  | adviceEvaluation
  /-- The 256 advice columns after the terminal check.
  `crates/binary-jolt-verifier/src/advice/reduction.rs::finish` -/
  | adviceColumns
  deriving DecidableEq, Repr

/-- A verifier check that can reject between two draws. -/
inductive Check
  /-- The product scalars of Keccak layer `layer` match its claim.
  `crates/binary-jolt-keccak-gkr/src/verify.rs::layer_prologue` -/
  | keccakProduct (layer : ℕ)
  /-- The terminal values of a lone Keccak layer match its last round. -/
  | keccakLayer (layer : ℕ)
  /-- The shared rounds of the tick of BitZ layer `layer` end at both terminal terms.
  `crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::Tick::verify` -/
  | tickProduct (layer : ℕ)
  /-- The middle word matches the middle slot rounds. -/
  | keccakMiddle
  /-- The input slices match the input rounds. -/
  | keccakInput
  /-- The two boundary splits of the Keccak routing hold. -/
  | keccakBoundary
  /-- The advice reduction's terminal value matches its columns.
  `crates/binary-jolt-verifier/src/advice/reduction.rs::finish` -/
  | adviceTerminal
  deriving DecidableEq, Repr

/-! ### Draws and windows -/

/-- The challenge set of a Keccak row: all of $\mathbb{F}_{2^{128}}$, or the elements outside the
subfield $\mathbb{F}_{2^{64}}$.
`crates/binary-jolt-keccak/src/schedule.rs::PRODUCT_CHALLENGE_SET` -/
inductive Domain
  /-- All of $\mathbb{F}_{2^{128}}$. -/
  | field
  /-- The $2^{128} - 2^{64}$ elements outside $\mathbb{F}_{2^{64}}$. -/
  | subfieldFree
  deriving DecidableEq, Repr

/-- A draw of the add-ons that follows the epoch-1 grinding law: its site, its guard and its
challenge groups. All draws of a squeeze are one physical draw. -/
structure Squeeze where
  /-- The site. -/
  site : Site
  /-- The guard, which fixes the nonce before the draw. -/
  guard : Epoch1.Guard
  /-- The challenge groups. -/
  groups : List ChallengeGroup

/-- A draw of the Keccak GKR, priced by its own row. It draws `coordinates` field elements after a
nonce, and the ledger charges `loss` over `domain`. Later coordinates of a vector share the row of
the first.
`crates/binary-jolt-keccak/src/schedule.rs::Event::challenge_row` -/
structure Row where
  /-- The site. -/
  site : Site
  /-- The number of field elements drawn. -/
  coordinates : ℕ
  /-- The loss of the row. -/
  loss : ℕ
  /-- The challenge set. -/
  domain : Domain

/-- A window of rounds of the add-ons: its batch and its per-round degrees. -/
structure Window where
  /-- The batch. -/
  stage : Stage
  /-- The degree of each round, in order. -/
  degrees : List ℕ

/-- **One entry of the full schedule.** An epoch-1 entry appears as `base`. -/
inductive Event
  /-- An entry of the epoch-1 schedule. -/
  | base (event : Epoch1.Event)
  /-- An absorb between two draws. -/
  | absorb (item : Absorb)
  /-- A check between two draws. -/
  | check (check : Check)
  /-- A draw under the epoch-1 grinding law. -/
  | squeeze (squeeze : Squeeze)
  /-- A draw of the Keccak GKR, priced by its row. -/
  | row (row : Row)
  /-- A window of rounds. -/
  | rounds (window : Window)

/-- The epoch-1 entries `events`, each as a full entry. -/
def lift (events : List Epoch1.Event) : List Event := events.map Event.base

/-- Lifting no entries gives no entries. -/
@[simp] theorem lift_nil : lift [] = [] := rfl

/-- Lifting commutes with concatenation. -/
@[simp] theorem lift_append (first second : List Epoch1.Event) :
    lift (first ++ second) = lift first ++ lift second := by
  simp [lift]

/-- The draw at `site` under `guard`, left out when it draws no field element.
`crates/binary-jolt-verifier/src/grinding/phase.rs::PhaseGroups::push` -/
def draw (site : Site) (guard : Epoch1.Guard) (groups : List ChallengeGroup) : List Event :=
  if Epoch1.coordinates groups = 0 then [] else [.squeeze ⟨site, guard, groups⟩]

/-- A plain draw of `count` coefficients, charged at loss 1 as one linear group. -/
def plainLinear (site : Site) (count : ℕ) : List Event :=
  draw site .plain (group (.linear count) 0)

/-- A window of rounds, left out when it has no round. -/
def sumcheck (window : Window) : List Event :=
  if window.degrees.isEmpty then [] else [.rounds window]

/-! ### Prices -/

/-- The price of one node: an epoch-1 price, or a loss over the challenge set outside
$\mathbb{F}_{2^{64}}$. -/
inductive Charge
  /-- An epoch-1 price. -/
  | base (price : Price)
  /-- A loss over the $2^{128} - 2^{64}$ elements outside $\mathbb{F}_{2^{64}}$. -/
  | subfieldFree (loss : ℕ)

/-- **The error of a node.** The second case is the Schwartz–Zippel bound over the smaller set.
The verifier redraws a product point that lands in $\mathbb{F}_{2^{64}}$, up to three times, and
rejects after four such draws. Conditioned on acceptance, the point is uniform outside the
subfield, so the bound is $\mathrm{loss}/(2^{128} - 2^{64})$.
`crates/binary-jolt-keccak/src/schedule.rs::ChallengeRow`,
`crates/binary-jolt-keccak-gkr/src/transcript.rs::PRODUCT_REDRAWS` -/
def Charge.error : Charge → ℝ≥0∞
  | .base price => price.error
  | .subfieldFree loss => loss / (fieldSize - 2 ^ 64)

/-- The identifier of a ledger node: an epoch-1 node, a new draw, or a round of a new batch. -/
inductive NodeId
  /-- An epoch-1 node. -/
  | base (id : Epoch1.NodeId)
  /-- A new draw. -/
  | draw (site : Site)
  /-- Round `index` of a new batch. -/
  | round (stage : Stage) (index : ℕ)
  deriving DecidableEq, Repr

/-- One ledger node: its identifier and its price. -/
structure Node where
  /-- The identifier. -/
  id : NodeId
  /-- The price. -/
  charge : Charge

/-- An epoch-1 node as a full node. -/
def Node.ofBase (node : Epoch1.Node) : Node := ⟨.base node.id, .base node.price⟩

/-- The node of a squeeze: one binary node at the loss of its groups, none when the guard is
unpriced. -/
def Squeeze.nodes (squeeze : Squeeze) : List Node :=
  if squeeze.guard.priced then
    [⟨.draw squeeze.site, .base (.binary (phaseLoss squeeze.groups))⟩]
  else []

/-- The charge of a row: its loss over its challenge set. -/
def Row.charge (row : Row) : Charge :=
  match row.domain with
  | .field => .base (.binary row.loss)
  | .subfieldFree => .subfieldFree row.loss

/-- The node of a row. -/
def Row.nodes (row : Row) : List Node := [⟨.draw row.site, row.charge⟩]

/-- **The loss that round `index` of `window` carries beyond its degree.** It is 1 on the last
round of each Keccak slot window, and 0 elsewhere.

That round draws the segment selector $s$ of a boundary opening: coordinate 5 of the slot point.
The split check fixes the opening's input target only when $s \ne 1$. The event $s = 1$ has
probability $1/|\mathbb{F}|$ over the round's uniform challenge. One more unit of loss charges it.

The nonce stays at the round's degree. Rust's grinding table prices these rounds at degree 2.
`crates/binary-jolt-keccak/src/schedule.rs::challenge_policy` -/
def Window.selectorLoss (window : Window) (index : ℕ) : ℕ :=
  match window.stage with
  | .keccakMiddle | .keccakInputs => if index + 1 = window.degrees.length then 1 else 0
  | _ => 0

/-- The nodes of a window, one per round. A round is priced at its degree plus its selector loss
(`Window.selectorLoss`). -/
def Window.nodes (window : Window) : List Node :=
  window.degrees.zipIdx.map fun (degree, index) =>
    ⟨.round window.stage index, .base (.binary (degree + window.selectorLoss index))⟩

/-- **The ledger nodes of one entry.** An epoch-1 entry keeps its own nodes. -/
def Event.nodes : Event → List Node
  | .base event => event.nodes.map Node.ofBase
  | .absorb _ | .check _ => []
  | .squeeze grouped => grouped.nodes
  | .row keccakRow => keccakRow.nodes
  | .rounds window => window.nodes

/-! ### Nonces -/

/-- The nonce bits of a Keccak row: the least $g$ with $2^g \cdot |S| \ge 2^{128} \cdot
\mathrm{loss}$ for the challenge set $S$. Over the whole field this is `nonceBits`. Loss 46 and
loss 47 over the smaller set both need 6 bits.
`crates/binary-jolt-keccak/src/schedule.rs::difficulty` -/
def Domain.bits : Domain → ℕ → ℕ
  | .field, loss => Epoch1.nonceBits loss
  | .subfieldFree, loss =>
    Nat.clog 2 ((2 ^ 128 * loss + (2 ^ 128 - 2 ^ 64) - 1) / (2 ^ 128 - 2 ^ 64))

/-- A binary nonce of `bits` bits, none at zero. -/
def binaryNonce (bits : ℕ) : List Epoch1.Nonce := if bits = 0 then [] else [.binary bits]

/-- The nonce before a squeeze: a phase nonce at its loss, or the WHIR grind bits. -/
def Squeeze.nonces (squeeze : Squeeze) : List Epoch1.Nonce :=
  match squeeze.guard with
  | .phase minimum => binaryNonce (Epoch1.nonceBits (max (phaseLoss squeeze.groups) minimum))
  | .whir bits => binaryNonce bits
  | .plain | .projection _ | .opening | .covered => []

/-- **The nonces of one entry**, in order: an epoch-1 entry keeps its own, a row grinds at its
loss, and each round grinds at its degree.
`crates/binary-jolt-verifier/src/grinding.rs::phase_bits` -/
def Event.nonces : Event → List Epoch1.Nonce
  | .base event => event.nonces
  | .absorb _ | .check _ => []
  | .squeeze grouped => grouped.nonces
  | .row keccakRow => binaryNonce (keccakRow.domain.bits keccakRow.loss)
  | .rounds window =>
    window.degrees.flatMap fun degree => binaryNonce (Epoch1.nonceBits (max degree 1))

/-! ### Keccak inputs -/

/-- **The public dimensions of one RAM port family** other than a crossing family: a Keccak
partition or an Xbigint class. This structure stands in for the port plan's family.
`crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs::PortFamily::parameters` -/
structure PortFamily where
  /-- The coefficients of its link in the cycle stage's link phase: the ports plus three for a
  Keccak partition, the registers plus one for an Xbigint class.
  `crates/binary-jolt-verifier/src/stages/router/cycles/ports.rs::PortLinks::push_groups` -/
  linkCoefficients : ℕ
  /-- The record dimension of its link point. -/
  recordBits : ℕ
  /-- Its five port parameter groups, before empty ones are dropped.
  `crates/binary-jolt-verifier/src/stages/reduce/ports/batch/draws.rs::family_parameter_groups` -/
  parameters : List GroupKind
  /-- Its bytecode members, each a list of per-round degrees. -/
  members : List (List ℕ)
  /-- Whether it writes RAM. -/
  writes : Bool
  /-- Whether it reads RAM through a virtual view.
  `crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamPortFamily::reads_virtually` -/
  readsVirtually : Bool

/-- The link groups of a port family in relation `relation`. A Keccak partition (`flag`) draws
its coefficients before its point, and an Xbigint class draws its point first.
`crates/binary-jolt-verifier/src/stages/router/cycles/ports.rs::PortLinks::push_groups` -/
def PortFamily.linkGroups (family : PortFamily) (flag : Bool) (relation : ℕ) :
    List ChallengeGroup :=
  if flag then
    group (.linear family.linkCoefficients) relation ++ group (.point family.recordBits) relation
  else group (.point family.recordBits) relation ++ group (.linear family.linkCoefficients) relation

/-- **One occupied Keccak partition.** -/
structure KeccakPartition where
  /-- The local record exponent: the bit width of the capacity minus one.
  `crates/binary-jolt-arith/src/keccak.rs::KeccakNative::new` -/
  localLog : ℕ
  /-- The mirror coefficients of its cycle pointer, the last group of its record phase.
  `crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::KeccakPortShape::record_phase` -/
  recordMirrors : ℕ
  /-- Its early bytecode members. -/
  earlyMembers : List (List ℕ)
  /-- Its RAM port family. -/
  port : PortFamily

/-- **The occupied Keccak partitions** and the Keccak claims of the cycle reduction. -/
structure KeccakShape where
  /-- The short partition, when occupied. -/
  short : Option KeccakPartition
  /-- The sponge partition, when occupied. -/
  sponge : Option KeccakPartition
  /-- The tensor and deferred claims of the Keccak family group. -/
  familyClaims : ℕ

/-! ### The Keccak GKR -/

/-- The number of GKR layers, 12 for depth-12 Keccak.
`crates/binary-jolt-verifier/src/stages/link/binary/descriptor/keccak.rs::KeccakRecordShape::GKR_DEPTH` -/
def keccakDepth : ℕ := 12

/-- The slot coordinates of the tail: 64 slots for two segments of 32 states.
`crates/binary-jolt-keccak-gkr/src/shape.rs::Shape::slot_log` -/
def keccakSlotLog : ℕ := 6

/-- The GKR head: the absorbed shape and lanes, the six-coordinate initial vector at loss 16, and
the first scalar. Depth 12 has two segments, so the first scalar is always sent.
`crates/binary-jolt-keccak-gkr/src/schedule.rs::gkr_phases_with_ticks` -/
def keccakHeadEvents : List Event :=
  [.absorb .keccakHead, .row ⟨.keccakInitial, 6, 16, .field⟩, .absorb .keccakFirstScalar]

/-- The product step of layer `layer`: the absorbed scalars, their check and the product point.

A layer alone draws one point. Its product polynomial has degree 46, so the row charges loss 46
over the subfield-free set.

A shared tick (`shared`) draws the point and then the two batch coefficients in the same row. The
coefficients come from the whole field and carry no nonce of their own. The union bound is
$46/(|\mathbb{F}| - 2^{64}) + 1/|\mathbb{F}|$, which a loss of 47 over the subfield-free set
covers. Rust charges the same: the Keccak crate's table lists degree 46, and the verifier's
coverage table adds one on a shared tick. The row grinds at the 6 bits that both losses need.
`crates/binary-jolt-keccak-gkr/src/verify.rs::layer_prologue`,
`crates/binary-jolt-keccak-gkr/src/schedule.rs::gkr_phases_with_ticks`,
`crates/binary-jolt-keccak/src/schedule.rs::challenge_policy`,
`crates/binary-jolt-verifier/src/grinding/coverage.rs::keccak_rows`,
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::Tick::verify` -/
def keccakProductEvents (layer : ℕ) (shared : Bool) : List Event :=
  [.absorb (.keccakProduct layer), .check (.keccakProduct layer),
    .row ⟨.keccakProduct layer, if shared then 3 else 1, if shared then 47 else 46,
      .subfieldFree⟩]

/-- The coefficient $\beta$ that closes layer `layer`, at loss 2. -/
def keccakBetaEvents (layer : ℕ) : List Event := [.row ⟨.keccakBeta layer, 1, 2, .field⟩]

/-- The GKR tail. The middle slot rounds end in the middle word and its check. The input pack and
slot rounds end in the slices and their check. The slice vector follows at loss 6. The last
round of each slot window also charges its segment selector (`Window.selectorLoss`).
`crates/binary-jolt-keccak-gkr/src/verify.rs::VerificationClaim::verify_tail` -/
def keccakTailEvents : List Event :=
  sumcheck ⟨.keccakMiddle, List.replicate keccakSlotLog 2⟩ ++
    [.absorb .keccakMiddleWord, .check .keccakMiddle] ++
    sumcheck ⟨.keccakInputs, List.replicate (4 + keccakSlotLog) 2⟩ ++
    [.absorb .keccakSlices, .check .keccakInput, .row ⟨.keccakSlices, 6, 6, .field⟩]

/-- The routing finish: the absorbed boundary splits and their checks.
`crates/binary-jolt-verifier/src/stages/link/keccak/stream.rs::NativeStatement::finish` -/
def keccakFinishEvents : List Event := [.absorb .keccakSplits, .check .keccakBoundary]

namespace KeccakShape

variable (keccak : KeccakShape)

/-- The occupied partitions, short first. -/
def partitions : List (Partition × KeccakPartition) :=
  (keccak.short.map (Partition.short, ·)).toList ++
    (keccak.sponge.map (Partition.sponge, ·)).toList

/-- Whether both partitions are occupied, so that a partition coordinate is drawn. -/
def top : Bool := keccak.short.isSome && keccak.sponge.isSome

/-- The instance exponent $n = \max(9, m + \ell)$ for $m$ partition coordinates and the largest
local exponent $\ell$.
`crates/binary-jolt-arith/src/keccak.rs::KeccakNative::from_local_logs` -/
def instanceLog : ℕ :=
  max 9 (keccak.top.toNat + (keccak.partitions.map (·.2.localLog)).foldr max 0)

/-- The low instance coordinates that `KeccakLow` draws: $n - m$. -/
def low : ℕ := keccak.instanceLog - keccak.top.toNat

/-- The rounds of one layer: $n - 3$ pack and segment rounds and 11 position rounds.
`crates/binary-jolt-keccak-gkr/src/shape.rs::Shape::layer_rounds` -/
def layerRounds : ℕ := keccak.instanceLog + 8

/-- The routing phase: the low instance coordinates as a double point.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs::Routing::joint` -/
def routingEvents : List Event :=
  draw .keccakLow (.phase 1) (group (.doublePoint keccak.low) 0)

/-- The statement: the absorbed outputs and flags, then the partition coordinate when both
partitions are occupied.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs::Routing::native_statement` -/
def statementEvents : List Event :=
  .absorb .keccakOutputs :: if keccak.top then draw .keccakTop (.phase 1) (group (.doublePoint 1) 0)
    else []

/-- A layer that runs alone: the product step, its cubic rounds, the absorbed terminals, the
layer check and $\beta$.
`crates/binary-jolt-keccak-gkr/src/verify.rs::layer_term` -/
def layerEvents (layer : ℕ) : List Event :=
  keccakProductEvents layer false ++
    sumcheck ⟨.keccakLayer layer, List.replicate keccak.layerRounds 3⟩ ++
    [.absorb (.keccakTerminals layer), .check (.keccakLayer layer)] ++ keccakBetaEvents layer

/-- **The Keccak GKR when no tick is shared**: routing, statement, head, the 12 layers alone, the
tail and the routing finish.
`crates/binary-jolt-verifier/src/stages/link/keccak/framework.rs::KeccakChain::verify_native_stream` -/
def nativeEvents : List Event :=
  keccak.routingEvents ++ keccak.statementEvents ++ keccakHeadEvents ++
    (List.range keccakDepth).flatMap keccak.layerEvents ++ keccakTailEvents ++ keccakFinishEvents

/-- The RAM gather coefficients: one per RAM endpoint, two plus one per partition.
`crates/binary-jolt-verifier/src/stages/link/keccak/framework.rs::KeccakChain::register_ram` -/
def ramEvents : List Event := plainLinear .keccakRam (2 + keccak.partitions.length)

/-- The record phases at the bytecode stage: per partition, two linear coefficients, one more and
its mirror coefficients in three relations, then the absorbed address.
`crates/binary-jolt-verifier/src/stages/link/keccak/framework.rs::KeccakChain::draw_records` -/
def recordEvents : List Event :=
  keccak.partitions.flatMap fun (partition, shape) =>
    draw (.keccakRecords partition) (.phase 1)
        (group (.linear 2) 0 ++ group (.linear 1) 1 ++ group (.linear shape.recordMirrors) 2) ++
      [.absorb (.keccakAddress partition)]

end KeccakShape

/-! ### The exponent forest with shared ticks -/

/-- The number of layers of a front's exponent forest, zero without a forest. -/
def forestLayers (front : FrontShape) : ℕ :=
  (front.plan.toExponentSchedule.map fun schedule => schedule.layerCount).getD 0

/-- A BitZ layer that runs alone, as in the epoch-1 forest.
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::verify_layer` -/
def loneLayerEvents {bits : ℕ} (schedule : Integer.ExponentSchedule bits) (layer : ℕ) :
    List Event :=
  lift (Epoch1.sumcheck
      ⟨.exponentLayer layer, .binary, schedule.parentVars layer, 4, [], [], []⟩ ++
    [.absorb (.exponentChildren layer), .check (.layerProduct layer)] ++
    Epoch1.draw (.exponentChild layer) (.phase 1) [group (.point 2) 0])

/-- The degrees of a tick's shared rounds: degree 5 while the BitZ layer runs, then 3.
`crates/binary-jolt-verifier/src/chains.rs::Tick::shared_degrees` -/
def sharedDegrees (bitzRounds keccakRounds : ℕ) : List ℕ :=
  (List.range (max bitzRounds keccakRounds)).map fun round => if round < bitzRounds then 5 else 3

/-- **One tick**: BitZ layer `bitz` and Keccak layer `keccak`, either possibly absent. A shared
tick draws the Keccak product point with the two batch coefficients. It runs the shared rounds and
absorbs both layers' outputs. It checks the combined claim and draws both next points.
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::Tick::verify` -/
def tickEvents {bits : ℕ} (schedule : Integer.ExponentSchedule bits) (shape : KeccakShape) :
    Option ℕ → Option ℕ → List Event
  | some bitz, some keccak =>
    keccakProductEvents keccak true ++
      sumcheck ⟨.tick bitz, sharedDegrees (schedule.parentVars bitz) shape.layerRounds⟩ ++
      [.base (.absorb (.exponentChildren bitz)), .absorb (.keccakTerminals keccak),
        .check (.tickProduct bitz)] ++
      lift (Epoch1.draw (.exponentChild bitz) (.phase 1) [group (.point 2) 0]) ++
      keccakBetaEvents keccak
  | some bitz, none => loneLayerEvents schedule bitz
  | none, some keccak => shape.layerEvents keccak
  | none, none => []

/-- The layer of a chain of `count` layers at tick `index` of `ticks`: the chains end together.
`crates/binary-jolt-verifier/src/chains.rs::Chains::ticks` -/
def alignedLayer (ticks count index : ℕ) : Option ℕ :=
  if ticks - count ≤ index then some (index - (ticks - count)) else none

/-- The ticks of a forest and the Keccak GKR: as many as the longer chain has layers. -/
def tickSchedule {bits : ℕ} (schedule : Integer.ExponentSchedule bits) (shape : KeccakShape) :
    List Event :=
  let ticks := max schedule.layerCount keccakDepth
  (List.range ticks).flatMap fun index =>
    tickEvents schedule shape (alignedLayer ticks schedule.layerCount index)
      (alignedLayer ticks keccakDepth index)

/-- **The exponent forest with the Keccak GKR in shared ticks.** The forest opens its root, then
Keccak routes and opens its head. The ticks follow, then the forest's leaves and combination, then
the Keccak tail and the routing finish.
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_exponent` -/
def sharedExponentEvents (front : FrontShape) (shape : KeccakShape) : List Event :=
  front.plan.toExponentSchedule.toList.flatMap fun schedule =>
    lift ([.check .exponentTarget, .absorb .exponentPartials] ++
        Epoch1.draw .exponentColumn (.phase 1) [group (.point schedule.maxColumnLog) 0] ++
        (if 0 < schedule.nonterminalCount then [.absorb .exponentRoots] else []) ++
        Epoch1.draw .exponentSlot (.phase 1) [group (.point schedule.slotLog) 0]) ++
      shape.routingEvents ++ shape.statementEvents ++ keccakHeadEvents ++
      tickSchedule schedule shape ++
      lift ([.absorb .leaves, .check .leafClaim, .check .combinationGrind] ++
        Epoch1.draw .combination (.phase 1)
          [group (.linear (3 * schedule.nonterminalCount + 2)) 0] ++
        [.absorb .splits, .check .splitSum]) ++
      keccakTailEvents ++ keccakFinishEvents

end BinaryJoltQed.Piop.Ledger.Full
