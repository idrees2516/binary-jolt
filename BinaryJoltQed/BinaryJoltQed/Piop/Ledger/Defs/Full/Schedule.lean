import BinaryJoltQed.Piop.Ledger.Defs.Full.Arithmetic
import BinaryJoltQed.Piop.Ledger.Defs.Full.BinaryRecords
import BinaryJoltQed.Piop.Ledger.Defs.Full.Events

/-!
# The full epoch-1 replay schedule

This file lists the epoch-1 verifier's transcript for one single-chunk execution. It covers every
configuration of the six add-ons M, Zbc, Xgf128, Zicclsm, Xkeccak and Xbigint. The program may be
public or committed, with or without advice. Each absorb, check, draw and window appears in
verifier order.

The schedule extends the one in `Piop/Ledger/Defs/Epoch1/Schedule.lean`. That schedule covers M,
Zicclsm, the binary products and committed programs. This one adds the Keccak GKR, the Xbigint
records and the advice reduction. It counts a binary product's record draw and outputs for its
stored pointer (`Piop/Ledger/Defs/Full/BinaryRecords.lean`). With Keccak, Xbigint, advice and the
binary products off, the two schedules agree (`FullShape.schedule_eq_of_plain`).

The add-ons change the epoch-1 sections in place. Keccak and Xbigint port families join the link,
RAM protection and port parameter phases. Their gathers join the slot stage. The bytecode batch
gains a Keccak record phase, and the cycle stage gains an Xbigint record phase. Under shared
ticks, the Keccak GKR runs inside the exponent forest.

Some inputs stand in for objects that other layers define, as `BridgePlan` does in epoch 1:

* `PortFamily` gives a port family's link, parameter groups, bytecode members and RAM access;
* `KeccakPartition` gives a partition's local exponent, record mirrors and early members;
* `BigintClass` gives an Xbigint class's record exponent, record certificate and members;
* `KeccakShape` and `BigintRecords` give their families' claim counts in the cycle reduction.

## Main definitions

* `FullShape`: the configuration and public dimensions of one execution.
* `FullShape.schedule`: the events of a full shape in verifier order.
* `FullShape.ledgerError`: the total error of its ledger.

## Main statements

* `FullShape.schedule_eq_of_plain`: without Keccak, Xbigint, advice and binary products, the
  full schedule is the epoch-1 schedule.
* `FullShape.ledgerError_eq_of_plain`, `FullShape.nonces_eq_of_plain`: the ledger and the nonces
  agree too.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Ledger.Full

open BinaryJoltQed.Piop.Ledger.Epoch1 (ReplayShape FrontShape WhirDraw)

/-! ### Relation offsets -/

/-- The groups `groups` with every relation tag raised by `offset`. A phase that draws other
families' groups first numbers its later relations after theirs.
`crates/binary-jolt-verifier/src/grinding/phase.rs::PhaseGroups::next_relation` -/
def shiftRelations (offset : ℕ) (groups : List ChallengeGroup) : List ChallengeGroup :=
  groups.map fun g => ⟨g.kind, g.relations.map (· + offset)⟩

/-- A zero offset changes no group. -/
@[simp] theorem shiftRelations_zero (groups : List ChallengeGroup) :
    shiftRelations 0 groups = groups := by
  simp [shiftRelations]

/-! ### Inputs -/

/-- One occupied Xbigint class. -/
structure BigintClass where
  /-- The base-2 logarithm of its capacity, rounded up: its registration point length.
  `crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::log_class_records` -/
  logRecords : ℕ
  /-- The pointer certificate groups of its record, after its one record coefficient.
  `crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::append_record_geometry` -/
  certificate : List GroupKind
  /-- Its record members at the bytecode stage. -/
  recordMembers : List (List ℕ)
  /-- Its RAM port family. -/
  port : PortFamily

/-- **The Xbigint records of an execution**, present when some class is occupied. -/
structure BigintRecords where
  /-- The occupied classes, in class order. -/
  classes : List BigintClass
  /-- The number of native Xbigint endpoints. -/
  endpoints : ℕ
  /-- The number of pushed weights that the record phase combines.
  `crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::record_phase` -/
  pushed : ℕ
  /-- The tensor and deferred claims of the Xbigint family group. -/
  familyClaims : ℕ

/-- The advice of a committed program: its word exponent and its WHIR opening draws. -/
structure AdviceShape where
  /-- The base-2 logarithm of the advice words, the number of reduction rounds. -/
  logWords : ℕ
  /-- The draws of the advice opening in transcript order, from the WHIR schedule. -/
  opening : List WhirDraw

/-- **The configuration and public dimensions of one execution.** `base` gives everything that
the epoch-1 schedule covers. `arithmetic` is the BitZ front under Xbigint, which covers the M and
Xbigint classes together and reads its dimensions from the Xbigint version
(`Piop/Ledger/Defs/Full/Arithmetic.lean`); without Xbigint the front is the one of `base`. -/
structure FullShape where
  /-- The M, product, crossing and program part. -/
  base : ReplayShape
  /-- Whether the configuration enables Xkeccak. -/
  xkeccak : Bool
  /-- Whether the configuration enables Xbigint. -/
  xbigint : Bool
  /-- The BitZ front under Xbigint, when some arithmetic class is occupied.
  `crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic_stream` -/
  arithmetic : Option ArithmeticFront
  /-- The occupied Keccak partitions. Occupation requires Xkeccak. -/
  keccak : Option KeccakShape
  /-- The occupied Xbigint classes. Occupation requires Xbigint. -/
  bigint : Option BigintRecords
  /-- The advice of a committed program. -/
  advice : Option AdviceShape

/-! ### Xbigint and advice -/

namespace BigintRecords

variable (records : BigintRecords)

/-- The registration: the `BigintRegistration` phase with one record point per class. The plain
gather coefficients follow, one per endpoint and two per class.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register` -/
def registrationEvents : List Event :=
  draw .bigintRegistration (.phase 1)
      (records.classes.zipIdx.flatMap fun (bigint, relation) =>
        group (.point bigint.logRecords) relation) ++
    plainLinear .bigintGathers (records.endpoints + 2 * records.classes.length)

/-- The `BigintRecord` groups: the pushed-weight coefficients in every class relation, then per
class its record coefficient and its certificate in its own relation.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::record_phase` -/
def recordGroups : List ChallengeGroup :=
  (if records.pushed = 0 then []
    else [⟨.linear records.pushed, List.range records.classes.length⟩]) ++
    records.classes.zipIdx.flatMap fun (bigint, relation) =>
      group (.linear 1) relation ++ bigint.certificate.flatMap (group · relation)

/-- After the cycle stage: the record phase, then the increment's column-read coefficient. The
cycle stage always sends the Xbigint increment, so the coefficient is always drawn.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles`,
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::BigintCycleValues::from_fields` -/
def recordEvents : List Event :=
  draw .bigintRecord (.phase 1) records.recordGroups ++ plainLinear .bigintIncrement 1

end BigintRecords

/-- The advice reduction: the absorbed evaluation, quadratic rounds over the words, the terminal
check, the absorbed columns and the plain eight-coordinate column point.
`crates/binary-jolt-verifier/src/advice/reduction.rs::verify_stream` -/
def AdviceShape.reductionEvents (advice : AdviceShape) : List Event :=
  .absorb .adviceEvaluation :: sumcheck ⟨.advice, List.replicate advice.logWords 2⟩ ++
    [.check .adviceTerminal, .absorb .adviceColumns] ++
    draw .adviceColumns .plain (group (.columnPoint 8) 0)

/-- The advice WHIR opening: each draw of the WHIR schedule after its grind bits.
`crates/binary-jolt-verifier/src/verifier/openings.rs::verify_stream` -/
def AdviceShape.openingEvents (advice : AdviceShape) : List Event :=
  advice.opening.flatMap fun whir =>
    draw (.adviceOpening whir.site) (.whir whir.bits) (group (.linear whir.coordinates.val) 0)

/-! ### Derived quantities -/

namespace FullShape

variable (full : FullShape)

/-- The BitZ front: the arithmetic front under Xbigint, else the M front.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
def front : Option FrontShape :=
  if full.xbigint then full.arithmetic.map (·.front) else full.base.front

/-- The occupied Keccak partitions. -/
def keccakPartitions : List (Partition × KeccakPartition) :=
  (full.keccak.map KeccakShape.partitions).getD []

/-- The occupied Xbigint classes. -/
def bigintClasses : List BigintClass := (full.bigint.map (·.classes)).getD []

/-- **The port families before the crossings**, in key order: the Keccak partitions, marked as
flag families, then the Xbigint classes.
`crates/binary-jolt-verifier/src/stages/router/cycles/ports.rs::PortLinks::new` -/
def ports : List (Bool × PortFamily) :=
  full.keccakPartitions.map (fun partition => (true, partition.2.port)) ++
    full.bigintClasses.map fun bigint => (false, bigint.port)

/-- Whether the exponent forest and the Keccak GKR share ticks: both exist and the forest has a
layer.
`crates/binary-jolt-verifier/src/chains.rs::Chains::has_shared_ticks` -/
def sharedTicks : Bool :=
  full.keccak.isSome && (full.front.map fun front => decide (0 < forestLayers front)).getD false

/-- Whether the slot stage has a gather prefix: some M, product, crossing, Xbigint or Keccak
gather.
`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream` -/
def slotPrefix : Bool := full.base.pending || full.bigint.isSome || full.keccak.isSome

/-- Whether the cycle stage hosts the pending claim: some M, product, crossing or Xbigint gather.
Keccak's gathers carry no residual.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::PrefixContinuation::claim` -/
def pendingHost : Bool := full.base.pending || full.bigint.isSome

/-- The link groups: each port family's link in its own relation, then the crossings' links. -/
def linkGroups : List ChallengeGroup :=
  full.ports.zipIdx.flatMap (fun ((flag, family), relation) => family.linkGroups flag relation) ++
    shiftRelations full.ports.length full.base.linkGroups

/-- The cycle members: one per port link, the pending claim and one per crossing.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::cycle_batch` -/
def cycleMembers : List (List ℕ) :=
  List.replicate (full.ports.length + full.pendingHost.toNat + full.base.crossings.length)
    (List.replicate full.base.logT 2)

/-- The `RamProtect` groups of all port families: the address when some family writes, $\gamma$,
and the virtual read fold when some family reads virtually. Both crossing families read
virtually.
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::RamProtection::groups` -/
def protectGroups : List ChallengeGroup :=
  ramProtectGroups (full.base.store.isSome || full.ports.any (·.2.writes)) full.base.logKRam
    (if full.ports.any (·.2.readsVirtually) || !full.base.crossings.isEmpty then 1 else 0)

/-- The port parameter groups: each port family's in its own relation, then the crossings'.
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/draws.rs::parameter_groups` -/
def portGroups : List ChallengeGroup :=
  full.ports.zipIdx.flatMap (fun ((_, family), relation) =>
      family.parameters.flatMap (group · relation)) ++
    shiftRelations full.ports.length full.base.portGroups

/-- **The bytecode members** in host order. The Keccak early members, the M record member and the
product members come first. The Xbigint record members and the port members follow.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
def bytecodeMembers : List (List ℕ) :=
  full.keccakPartitions.flatMap (·.2.earlyMembers) ++
    full.base.reserved.toList.map BridgePlan.degrees ++
    full.base.products.flatMap (·.2.bytecodeMembers) ++
    full.bigintClasses.flatMap (·.recordMembers) ++
    full.ports.flatMap (·.2.members) ++
    full.base.crossings.flatMap fun (family, records) =>
      Epoch1.crossingMembers full.base.cycleDigits full.base.baseDigits family records

/-- **The native challenges of the bytecode batch.** The batch always draws 17. The exit port adds
one under Xgf128 or a port call. The advice port adds one under M, Zbc, Xgf128 or a port call. GF
pair reads add five, and crossings add one. A port call is a Keccak or Xbigint call.
`crates/binary-jolt-verifier/src/claims/bytecode_read.rs::BytecodeConsumer::present`,
`crates/binary-jolt-arith/src/configuration/port.rs::Configuration::ap` -/
def bytecodeChallenges : ℕ :=
  17 + (full.base.xgf128 || (full.xkeccak || full.xbigint)).toNat +
    (full.base.mConfigured || full.base.zbc || full.base.xgf128 ||
      (full.xkeccak || full.xbigint)).toNat +
    5 * (full.base.xgf128 && full.base.pairReads).toNat + (!full.base.crossings.isEmpty).toNat

/-- **The native challenges of the cycle reduction.** Five bits coefficients come first. The
increment link adds one when the load or a port family owns it. The bridge adds one when the cycle
stage leaves column claims, as the Xbigint increment always does. Crossings add one. Two RAM product
coefficients and one mirror coefficient per certified chunk follow.
`crates/binary-jolt-verifier/src/stages/router/cycles/ports/values.rs::PortLinks::inc_owner`,
`crates/binary-jolt-verifier/src/stages/reduce/cycles/bits_reduction.rs::BitsReduction` -/
def reduceChallenges : ℕ :=
  5 + (full.base.load.isSome || !full.ports.isEmpty).toNat +
    (full.base.bridged || full.bigint.isSome).toNat +
    (!full.base.crossings.isEmpty).toNat + 2 + full.base.certifiedChunks

/-- Whether the cycle reduction hosts the family member: some family has records. -/
def familyReduction : Bool :=
  full.base.familyReduction || full.keccak.isSome || full.bigint.isSome

/-- Whether the records grow beyond the trace sheets, so that the column opening runs. -/
def grows : Bool :=
  full.familyReduction && decide (full.base.logSheets < full.base.logCommittedSheets)

/-- How the cycle reduction closes: deferred to the column opening under growth. -/
def closure : Epoch1.Closure := if full.grows then .deferred else .checked

/-- The members of Spartan's outer Sum-check: the front's members, then each product's. -/
def outerMembers : List (List ℕ) :=
  (full.front.map FrontShape.outerMembers).getD [] ++
    full.base.products.map fun (_, dims) => List.replicate dims.recordBits 3

/-- The family member of the cycle reduction, quadratic in each cycle variable. -/
def reductionMembers : List (List ℕ) :=
  if full.familyReduction then [List.replicate full.base.logT 2] else []

/-- The epoch-1 family groups of the cycle reduction with GF, of kind 1. -/
def gfGroups : List (Epoch1.FamilyGroup × ℕ × ℕ) :=
  full.base.gf.toList.map fun dims => (.gf, dims.storedOutputs .gf, 0)

/-- The epoch-1 family groups with M (kind 3) and CL (kind 4). -/
def integerCarrylessGroups : List (Epoch1.FamilyGroup × ℕ × ℕ) :=
  (if full.base.reserved.isSome then [(.integer, full.base.families.integer, 0)] else []) ++
    full.base.cl.toList.map fun dims => (.cl, dims.storedOutputs .cl, 0)

/-- The epoch-1 family group of the crossings, kind 9. -/
def straddleGroups : List (Epoch1.FamilyGroup × ℕ × ℕ) :=
  if full.base.crossings.isEmpty then [] else
    [(.straddle, full.base.store.isSome.toNat + full.base.families.straddleEndpoints,
      full.base.families.straddleDeferred)]

end FullShape

/-- The coefficient draws of epoch-1 family groups, one plain linear group each. -/
def gammaEvents (groups : List (Epoch1.FamilyGroup × ℕ × ℕ)) : List Epoch1.Event :=
  groups.flatMap fun (family, tensor, deferred) =>
    Epoch1.draw (.familyGammas family) .plain [group (.linear (tensor + deferred)) 0]

/-! ### The schedule -/

namespace FullShape

variable (full : FullShape)

/-- A front in verifier order, with the Keccak GKR in shared ticks when the forest has a layer.
`opening` lists the front's events before the exponent forest. It defaults to the M front's; the
front under Xbigint passes its own (`ArithmeticFront.openingEvents`). -/
def chainedFront (front : FrontShape)
    (opening : List Epoch1.Event :=
      front.primeEvents ++ front.arithmeticEvents ++ front.auxiliaryCommitEvents) :
    List Event :=
  match full.keccak with
  | some shape =>
    if 0 < forestLayers front then lift opening ++ sharedExponentEvents front shape
    else lift (opening ++ front.exponentEvents)
  | none => lift (opening ++ front.exponentEvents)

/-- **The front**: under Xbigint the arithmetic front, if any, with no empty-table check; else the
M front of the epoch-1 schedule.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
def frontEvents : List Event :=
  if full.xbigint then
    (full.arithmetic.map fun arithmetic =>
      full.chainedFront arithmetic.front arithmetic.openingEvents).getD []
  else
    match full.base.m with
    | .absent => []
    | .empty => [.base (.check .noPointer)]
    | .reserved _ front => full.chainedFront front

/-- The Xbigint registration, when some class is occupied. -/
def registrationEvents : List Event := (full.bigint.map BigintRecords.registrationEvents).getD []

/-- **The Keccak GKR before Spartan**, when not in shared ticks, then its RAM gather coefficients.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
def keccakEvents : List Event :=
  match full.keccak with
  | none => []
  | some shape => (if full.sharedTicks then [] else shape.nativeEvents) ++ shape.ramEvents

/-- Spartan's outer Sum-check, as in the epoch-1 schedule with the full front. -/
def outerEvents : List Event :=
  lift ((full.front.map FrontShape.sparseEvents).getD [] ++
    Epoch1.draw .f2 (.phase 1) [full.base.f2Groups] ++
    Epoch1.plainLinear (.batching .outer) (1 + full.outerMembers.length) ++
    Epoch1.sumcheck ⟨.outer, .binary, 6 + full.base.logT, 3, full.outerMembers, [], []⟩ ++
    full.base.exit .outer)

/-- **The slot stage.** The gathers are those of the epoch-1 schedule. Without a closing gather,
the plain mix draws a multiplier when M, Xbigint or Keccak gathers. Xbigint and Keccak gathers
add the gather prefix, and their providers add the memory exit.
`crates/binary-jolt-verifier/src/stages/engine/prefix.rs::reduce`,
`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream` -/
def slotEvents : List Event :=
  lift (full.base.reserved.toList.flatMap (fun bridge =>
        Epoch1.draw .membership (.phase 1) [group (.point bridge.logRecords) 0] ++
          Epoch1.plainLinear .gather (bridge.endpointCount + 2)) ++
      full.base.products.flatMap (fun (product, dims) =>
        Epoch1.draw (.binaryGather product) (.phase 2)
          (Epoch1.gatherParts (group (.point dims.recordBits) 0) 5
            (full.base.finalProduct = some product))) ++
      full.base.crossings.flatMap (fun (family, records) =>
        Epoch1.draw (.straddleValue family) (.phase 1)
            [group (.point (Epoch1.straddleValueWidth family records)) 0] ++
          [.check (.valueIdentity family), .absorb (.straddleTerms family)] ++
          Epoch1.draw (.straddleGather family) (.phase 1)
            (Epoch1.gatherParts [] 3 (full.base.finalCrossing = some family))) ++
      (if full.base.gathered then [] else
        Epoch1.plainLinear .slotLanes 2 ++
          Epoch1.plainLinear .slotMix
            (1 + (full.base.reserved.isSome || full.bigint.isSome || full.keccak.isSome).toNat)) ++
      Epoch1.sumcheck ⟨.slots, .binary, 17, 2, [],
        if full.slotPrefix then List.replicate 6 2 else [],
        if full.slotPrefix then
          [(6, .slotExit :: if full.keccak.isNone && full.bigint.isNone &&
            full.base.crossings.isEmpty then [] else [.slotMemory])]
        else []⟩ ++
      full.base.exit .slots)

/-- **The cycle stage.** The link phase draws the port links before the crossing links. The port
inputs are absorbed with the crossing inputs. The Xbigint record phase and increment follow the
crossing weights. The products and the M coverage of the epoch-1 schedule come last.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles` -/
def cycleEvents : List Event :=
  lift (Epoch1.draw .link (.phase 1) [full.linkGroups] ++
      (if full.ports.isEmpty && full.base.crossings.isEmpty then [] else [.absorb .cycleInputs]) ++
      Epoch1.plainLinear (.batching .cycles) (5 + full.cycleMembers.length) ++
      Epoch1.sumcheck ⟨.cycles, .binary, full.base.logT, 5, full.cycleMembers, [], []⟩ ++
      full.base.exit .cycles ++
      Epoch1.plainLinear .straddleWeights full.base.crossings.length) ++
    (full.bigint.map BigintRecords.recordEvents).getD [] ++
    lift (full.base.products.flatMap (fun (product, dims) =>
        [.absorb (.productCount product), .check (.productAdvice product)] ++
          Epoch1.plainLinear (.productReads product) dims.reads) ++
      [.check .coverage] ++
      full.base.reserved.toList.flatMap fun bridge =>
        .absorb .coverage :: Epoch1.draw .pointerCertificate (.phase 1) [bridge.sharedGroups]
          ((.recordCoefficients, bridge.sourceCount + 1) ::
            if bridge.readCount = 0 then [] else [(.columnReads, bridge.readCount)]))

/-- The memory-read batch. Any port family, not only a crossing, puts the protection coefficient
in the `RamProtect` phase.
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::finish_read` -/
def readEvents : List Event :=
  lift (Epoch1.draw .output (.phase 1)
      [group (.point full.base.logKRam) 0 ++
        group (.linear (3 + 3 * full.base.pairReads.toNat)) 1] ++
    (if full.ports.isEmpty && full.base.crossings.isEmpty then
      Epoch1.plainLinear .readProtection 1
    else Epoch1.draw .ramProtect (.phase 1) [full.protectGroups]) ++
    Epoch1.plainLinear (.batching .read) 3 ++
    Epoch1.sumcheck ⟨.read, .binary, full.base.logKRam + full.base.logT, 3, full.base.readMembers,
      [], []⟩ ++
    full.base.exit .read)

/-- The advice reduction between the image and value batches, when advice is bound.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
def adviceEvents : List Event := (full.advice.map AdviceShape.reductionEvents).getD []

/-- **The bytecode batch.** The Keccak record phases follow the native challenges. Any port
family draws its parameters in the `Ports` phase and makes the batching a phase.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/pipeline.rs::prepare_ports_stream` -/
def bytecodeEvents : List Event :=
  lift ((if full.base.committed then [] else [.check .publicHalt]) ++
      Epoch1.plainLinear (.challenges .bytecode) full.bytecodeChallenges) ++
    (full.keccak.map KeccakShape.recordEvents).getD [] ++
    lift (full.base.products.flatMap (fun (product, dims) =>
        Epoch1.draw (.binaryRecords product) (.phase 1) [dims.storedRecordGroups product]) ++
      Epoch1.draw .ports (.phase 1) [full.portGroups] ++
      Epoch1.draw (.batching .bytecode)
        (if full.ports.isEmpty && full.base.crossings.isEmpty then .plain else .phase 1)
        [group (.linear (1 + full.bytecodeMembers.length)) 0] ++
      Epoch1.sumcheck ⟨.bytecode, .binary, full.base.logKBytecode, 2, full.bytecodeMembers,
        [], []⟩ ++
      full.base.exit .bytecode ++
      (if full.base.committed then
        Epoch1.draw (.staticColumns .bytecode) (.phase 1) [group (.columnPoint 8) 0] else []))

/-- The family coefficients of the cycle reduction in kind order: GF (1), Keccak (2), M (3),
CL (4), Xbigint (6) and the crossings (9).
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/claims.rs::FamilyClaims::split_ordered` -/
def familyEvents : List Event :=
  if !full.familyReduction then [] else
    lift (gammaEvents full.gfGroups) ++
      (full.keccak.map fun shape =>
        plainLinear (.familyGammas .keccak) shape.familyClaims).getD [] ++
      lift (gammaEvents full.integerCarrylessGroups) ++
      (full.bigint.map fun records =>
        plainLinear (.familyGammas .bigint) records.familyClaims).getD [] ++
      lift (gammaEvents full.straddleGroups)

/-- The cycle reduction, as in the epoch-1 schedule with the full family groups and closure.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::verify_stream` -/
def reductionEvents : List Event :=
  lift (Epoch1.plainLinear (.challenges .reduction) full.reduceChallenges) ++ full.familyEvents ++
    lift (Epoch1.plainLinear (.batching .reduction) (4 + full.reductionMembers.length) ++
      Epoch1.sumcheck ⟨.reduction, .binary, full.base.logT, full.base.reduceDegree,
        full.reductionMembers, [], []⟩ ++
      Epoch1.exit .reduction full.closure)

/-- **The openings.** The trace opening of the epoch-1 schedule runs under the full growth. The
auxiliary opening of the front and the advice opening follow.
`crates/binary-jolt-verifier/src/verifier/openings.rs::verify_stream` -/
def openingEvents : List Event :=
  lift ((if full.grows then
      Epoch1.plainLinear (.challenges .columns) full.base.traceColumns ++
        Epoch1.plainLinear (.batching .columns) 1 ++
        Epoch1.sumcheck ⟨.columns, .binary, 8 + full.base.logCommittedSheets, 2, [], [], []⟩ ++
        [.absorb .columnPartials, .check .columnEndpoint]
    else
      Epoch1.draw .sheetFold .opening [group (.point full.base.logSheets) 0] ++
        Epoch1.draw .rho .opening [group (.point 8) 0]) ++
    (full.front.map FrontShape.openingEvents).getD []) ++
  (full.advice.map AdviceShape.openingEvents).getD []

/-- **The full schedule of a shape**, in verifier order.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`,
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`,
`crates/binary-jolt-verifier/src/verifier/openings.rs::verify_stream` -/
def schedule : List Event :=
  full.frontEvents ++ full.registrationEvents ++ full.keccakEvents ++ full.outerEvents ++
    full.slotEvents ++ full.cycleEvents ++ full.readEvents ++ lift full.base.imageEvents ++
    full.adviceEvents ++ lift full.base.valueEvents ++ full.bytecodeEvents ++
    full.reductionEvents ++ full.openingEvents

/-- **The full ledger of a shape**: the nodes of its events in order. -/
def nodes : List Node := full.schedule.flatMap Event.nodes

/-- The total error of the full ledger. -/
def ledgerError : ENNReal := (full.nodes.map (·.charge.error)).sum

/-- The grinding nonces of a full shape, in order. -/
def nonces : List Epoch1.Nonce := full.schedule.flatMap Event.nonces

/-! ### Reduction to the epoch-1 schedule -/

/-- **Keccak, Xbigint and advice are off, and no binary product is present.** The configuration
enables neither Keccak nor Xbigint. No Keccak partition, Xbigint class or advice is present.

Why the binary products are absent: the full ledger counts their mirrors for a stored pointer,
and the epoch-1 schedule uses the affine counts. The affine counts skip the mirror of a
one-bit digit, so the two can differ when some digit is one bit wide. They agree when every
digit is wider. Excluding the products is simpler than stating that width condition. -/
structure Plain : Prop where
  /-- Xkeccak is off. -/
  xkeccak : full.xkeccak = false
  /-- Xbigint is off. -/
  xbigint : full.xbigint = false
  /-- No Keccak partition is occupied. -/
  keccak : full.keccak = none
  /-- No Xbigint class is occupied. -/
  bigint : full.bigint = none
  /-- No advice is bound. -/
  advice : full.advice = none
  /-- No Xgf128 product is present. -/
  gf : full.base.gf = none
  /-- No Zbc product is present. -/
  cl : full.base.cl = none

variable {full}

/-- Without Keccak and Xbigint there is no port family before the crossings. -/
theorem ports_of_plain (plain : full.Plain) : full.ports = [] := by
  simp [ports, keccakPartitions, bigintClasses, plain.keccak, plain.bigint]

/-- Without Xbigint the front is the M front. -/
theorem front_of_plain (plain : full.Plain) : full.front = full.base.front := by
  simp [front, plain.xbigint]

/-- Without Keccak and Xbigint the family member is hosted as in epoch 1. -/
theorem familyReduction_of_plain (plain : full.Plain) :
    full.familyReduction = full.base.familyReduction := by
  simp [familyReduction, plain.keccak, plain.bigint]

/-- Without Keccak and Xbigint the records grow as in epoch 1. -/
theorem grows_of_plain (plain : full.Plain) : full.grows = full.base.grows := by
  simp [grows, ReplayShape.grows, familyReduction_of_plain plain]

/-- Without Keccak and Xbigint the cycle reduction closes as in epoch 1. -/
theorem closure_of_plain (plain : full.Plain) :
    full.closure = full.base.closure .reduction := by
  simp [closure, ReplayShape.closure, grows_of_plain plain]

/-- Without Keccak and Xbigint the front is the epoch-1 front. -/
theorem frontEvents_of_plain (plain : full.Plain) :
    full.frontEvents = lift full.base.frontEvents := by
  cases h : full.base.m <;>
    simp [frontEvents, chainedFront, ReplayShape.frontEvents, FrontShape.events, plain.xbigint,
      plain.keccak, h, lift]

/-- Without Keccak and Xbigint the outer batch is the epoch-1 one. -/
theorem outerEvents_of_plain (plain : full.Plain) :
    full.outerEvents = lift full.base.outerEvents := by
  simp [outerEvents, ReplayShape.outerEvents, outerMembers, ReplayShape.outerMembers,
    front_of_plain plain]

/-- Without Keccak and Xbigint the slot stage is the epoch-1 one. -/
theorem slotEvents_of_plain (plain : full.Plain) :
    full.slotEvents = lift full.base.slotEvents := by
  simp [slotEvents, ReplayShape.slotEvents, ReplayShape.slotInputEvents, slotPrefix, plain.keccak,
    plain.bigint]

/-- Without Keccak and Xbigint the cycle stage is the epoch-1 one. -/
theorem cycleEvents_of_plain (plain : full.Plain) :
    full.cycleEvents = lift full.base.cycleEvents := by
  simp [cycleEvents, ReplayShape.cycleEvents, linkGroups, ReplayShape.cycleMembers, cycleMembers,
    pendingHost, ports_of_plain plain, plain.bigint]

/-- Without Keccak and Xbigint the memory-read batch is the epoch-1 one. -/
theorem readEvents_of_plain (plain : full.Plain) :
    full.readEvents = lift full.base.readEvents := by
  by_cases crossings : full.base.crossings.isEmpty <;>
    simp [readEvents, ReplayShape.readEvents, protectGroups, ReplayShape.protectGroups,
      ports_of_plain plain, crossings]

/-- Without Keccak, Xbigint, advice and binary products (`Plain`), the bytecode batch is the
epoch-1 one. -/
theorem bytecodeEvents_of_plain (plain : full.Plain) :
    full.bytecodeEvents = lift full.base.bytecodeEvents := by
  simp [bytecodeEvents, ReplayShape.bytecodeEvents, bytecodeChallenges,
    ReplayShape.bytecodeChallenges, bytecodeMembers, ReplayShape.bytecodeMembers, portGroups,
    keccakPartitions, bigintClasses, ports_of_plain plain, plain.keccak, plain.bigint,
    plain.xkeccak, plain.xbigint, ReplayShape.products, plain.gf, plain.cl]

/-- Without Keccak, Xbigint, advice and binary products (`Plain`), the cycle reduction is the
epoch-1 one. -/
theorem reductionEvents_of_plain (plain : full.Plain) :
    full.reductionEvents = lift full.base.reductionEvents := by
  by_cases family : full.base.familyReduction <;>
    simp [reductionEvents, ReplayShape.reductionEvents, reduceChallenges,
      ReplayShape.reduceChallenges, familyEvents, ReplayShape.familyGroups, reductionMembers,
      gammaEvents, gfGroups, integerCarrylessGroups, straddleGroups, ReplayShape.exit,
      familyReduction_of_plain plain, closure_of_plain plain, ports_of_plain plain, plain.keccak,
      plain.bigint, plain.gf, plain.cl, family]

/-- Without Keccak, Xbigint and advice the openings are the epoch-1 ones. -/
theorem openingEvents_of_plain (plain : full.Plain) :
    full.openingEvents = lift (full.base.openingEvents ++
      (full.base.front.map FrontShape.openingEvents).getD []) := by
  simp [openingEvents, ReplayShape.openingEvents, grows_of_plain plain, front_of_plain plain,
    plain.advice]

/-- **The full schedule extends the epoch-1 schedule**: without Keccak, Xbigint, advice and
binary products, the full schedule is the epoch-1 schedule of `base`, entry by entry. -/
theorem schedule_eq_of_plain (plain : full.Plain) : full.schedule = lift full.base.schedule := by
  simp only [schedule, ReplayShape.schedule, frontEvents_of_plain plain, outerEvents_of_plain plain,
    slotEvents_of_plain plain, cycleEvents_of_plain plain, readEvents_of_plain plain,
    bytecodeEvents_of_plain plain, reductionEvents_of_plain plain, openingEvents_of_plain plain]
  simp [registrationEvents, keccakEvents, adviceEvents, plain.bigint, plain.keccak, plain.advice]

/-- The shape with Keccak, Xbigint and advice off around an epoch-1 shape. -/
def ofBase (base : ReplayShape) : FullShape :=
  ⟨base, false, false, none, none, none, none⟩

/-- The shape around an epoch-1 shape without binary products has Keccak, Xbigint and advice
off. -/
theorem plain_ofBase (base : ReplayShape) (gf : base.gf = none) (cl : base.cl = none) :
    (ofBase base).Plain :=
  ⟨rfl, rfl, rfl, rfl, rfl, gf, cl⟩

/-- **The full ledger extends the epoch-1 ledger**: without Keccak, Xbigint, advice and binary
products (`Plain`), both have the same nodes and the same total error. -/
theorem ledgerError_eq_of_plain (plain : full.Plain) :
    full.ledgerError = full.base.ledgerError := by
  simp [ledgerError, nodes, ReplayShape.ledgerError, ReplayShape.nodes, schedule_eq_of_plain plain,
    lift, List.flatMap_map, Event.nodes, List.map_flatMap, Function.comp_def, Node.ofBase,
    Charge.error]

/-- Without Keccak, Xbigint, advice and binary products (`Plain`), the nonces are the epoch-1
nonces. -/
theorem nonces_eq_of_plain (plain : full.Plain) : full.nonces = full.base.nonces := by
  simp [nonces, ReplayShape.nonces, schedule_eq_of_plain plain, lift, List.flatMap_map,
    Event.nonces]

end FullShape

end BinaryJoltQed.Piop.Ledger.Full
