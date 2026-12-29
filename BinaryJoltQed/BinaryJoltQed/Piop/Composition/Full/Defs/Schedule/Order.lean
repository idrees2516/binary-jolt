import BinaryJoltQed.Spec.Full.Epoch1.Shape

/-!
# The stages of the full verifier, in Rust's order

This file is the map of the whole epoch-1 verifier for every configuration. It lists every stage
that the Rust function `verify_body` runs, in order. For each stage it says four things.

* Where Rust runs it: `Stage.rust`, a file, item and line.
* When it runs: `Stage.condition`, read from the configuration, the records, the program mode and
  the advice.
* Which add-ons put members into it, and in which order: `Stage.members`.
* Which part of the verifier it belongs to: `Stage.group`.

The ledger of the same verifier lists the draws in thirteen sections. `Schedule/Ledger.lean`
checks a section-level result: read in Rust's order, the stages meet the sections in ledger order,
each section in one run. It does not compare the order of the stages inside one section. A
stage-by-stage comparison of each running stage's events with the ledger is still to do.

## The protocol in words

The prover first commits to the advice, then to the trace sheets. The verifier then runs four
parts in turn. These parts are for reading only. The schedule modules split the stages into five
groups (`StageGroup`): the second part below is the two groups `slots` and `cycles`.

1. **Front and outer batch.** The integer front of M runs, or Xbigint's version of it when Xbigint
   is on. Xbigint registers its classes. Keccak runs its GKR chain and registers its RAM
   gathers. Spartan's outer Sum-check then batches the lane constraint with the front's sparse
   prologue, the auxiliary member and the binary products.
2. **Slots and cycles.** M and the binary products register their gathers. Zicclsm draws its
   value points. `router.slots` checks every gather. `router.cycles` joins the gathers with the
   trace. The cycle stage then binds the crossing weights, prepares the Xbigint records, reads the
   product counts and checks the advice coverage. With M records it also draws the pointer
   certificate.
3. **Memory.** `memory.read` runs. A committed program adds the image batch. Advice adds its
   reduction. `memory.value` follows. Before `memory.bytecode` the verifier draws its native
   challenges, the Keccak record phase, the product preparation and the port parameters.
4. **Closing.** `reduce.cycles` reduces every family claim. The verifier then opens the trace,
   with the static columns of a committed program. The auxiliary and advice openings follow.

## Order of members inside a shared batch

Each shared batch fixes its own order of add-ons, as Rust does. The order of a list of add-ons
never matters. `Stage.members` gives the order of each batch.

* `spartan.outer`: the front's sparse prologue, the auxiliary member, the GF product, the CL
  product.
* `router.slots`: M, the GF product, the CL product, Xbigint, Keccak, the crossings.
* `memory.bytecode`: Keccak, M, the GF product, the CL product, Xbigint, the port families.
* `reduce.cycles`: GF, Keccak, M, CL, Xbigint, the crossings, by family code.

## Switches read by host stages

Three switches are not members. The schedule reads them from the configuration and the records.

* An occupied GF product family turns on the register pair. `memory.read` then reads the high
  halves of its three register reads, and `memory.value` adds the reflected write and the high
  increment. Rust tests occupancy, not the Xgf128 bit: with Xgf128 on and no GF records, the pair
  is off. `crates/binary-jolt-verifier/src/hosting.rs::Hosting::restore_family_phases` (the call of
  `with_pair_reads`),
  `crates/binary-jolt-verifier/src/proof/router_cycle.rs::LinkPresence::of_families`.
* `Configuration.ap` turns on the exit lane of the slot, cycle and bytecode batches.
* With Keccak records, the early link of `memory.bytecode` reads the Keccak cycle pointers.

## Shared ticks

With an occupied Keccak partition and a front whose exponent forest has a layer, the Keccak GKR
chain runs inside the front. The two chains of layer sum-checks share their last ticks
(`Piop.Chains.chains`). The stage `keccakNative` then draws nothing of its own. The condition
atom `sharedTicks` marks these configurations. The facts that decide it come from the statement.
They are listed in `DerivedFacts`.

## Main definitions

* `Addon`: the six add-ons, and `Addon.enabled`.
* `DerivedFacts`: facts about the statement that the schedule reads but that the shape does not
  list.
* `Condition`, `Condition.holds`: the condition under which a stage runs.
* `Contributor`: a source of members in a shared batch.
* `StageGroup`: the five groups of stages that the schedule modules use.
* `Stage`: every stage of the verifier, with `Stage.rust`, `Stage.condition`, `Stage.members`
  and `Stage.group`.
* `Stage.all`: every stage in Rust's order.

## Main results

* `Stage.mem_all`: the list `Stage.all` names every stage.
-/

namespace BinaryJoltQed.Piop.Composition.Full.Schedule

open Spec.Full.Epoch1 (Shape)

/-! ### Add-ons and conditions -/

/-- **An add-on of the instruction set**, as the configuration names it.
`crates/binary-jolt-arith/src/configuration.rs::Addon` -/
inductive Addon
  /-- Integer multiplication and division. -/
  | m
  /-- Loads and stores that cross an eight-byte word. -/
  | zicclsm
  /-- Carry-less multiplication. -/
  | zbc
  /-- Multiplication in the field with $2^{128}$ elements. -/
  | xgf128
  /-- The Keccak permutation. -/
  | xkeccak
  /-- Big-integer modular arithmetic. -/
  | xbigint
  deriving DecidableEq, Repr

/-- **Whether the configuration enables the add-on.**
`crates/binary-jolt-arith/src/configuration.rs::Configuration` -/
def Addon.enabled : Addon → Bytecode.Configuration → Bool
  | .m, c => c.m
  | .zicclsm, c => c.zicclsm
  | .zbc, c => c.zbc
  | .xgf128, c => c.xgf128
  | .xkeccak, c => c.xkeccak
  | .xbigint, c => c.xbigint

/-- **Facts about a statement that the schedule reads but the shape does not list.** Rust derives
each from the statement before the proof is read. `Shape.derivedFacts` computes them from the shape
(`Schedule/Derived.lean`). The schedule still takes the record as an argument.

* `xbigintArithmetic`: Xbigint has an arithmetic front. Rust reads `bigint_arithmetic`.
* `sharedTicks`: the Keccak chain and the exponent forest share ticks.
* `auxiliary`: the front has an auxiliary commitment, which adds an outer member and an opening.
* `portFamilies`: some RAM port family is placed, so the port parameters are drawn.
* `columnClosure`: `reduce.cycles` closes through the column opening, not the sheet fold.

`crates/binary-jolt-verifier/src/statement.rs::CheckedInputs::bigint_arithmetic`,
`crates/binary-jolt-verifier/src/chains.rs::Chains::has_shared_ticks`,
`crates/binary-jolt-verifier/src/bitz/auxiliary/reduce.rs::AuxDraw::new`,
`crates/binary-jolt-verifier/src/statement.rs::CheckedInputs::ports_present`,
`crates/binary-jolt-verifier/src/verifier/openings.rs:145` (the branch on the deferred result of
`reduce::verify_stream`) -/
structure DerivedFacts where
  /-- Xbigint has an arithmetic front. -/
  xbigintArithmetic : Bool
  /-- The Keccak chain and the exponent forest share ticks. -/
  sharedTicks : Bool
  /-- The front has an auxiliary commitment. -/
  auxiliary : Bool
  /-- Some RAM port family is placed. -/
  portFamilies : Bool
  /-- The cycle reduction closes through the column opening. -/
  columnClosure : Bool

/-- **Some record type of the family is in the header.** A valid entry has positive capacity,
so the family is occupied. Rust reads the same header entries.
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs:22` (`RecordEntries::family_capacity`) -/
def familyOccupied (s : Shape) (k : Full.FamilyKind) : Bool :=
  s.core.records.any fun entry => decide (entry.type.family = k)

/-- **The condition under which a stage runs.** The atoms read the shape or the derived facts.

* `always`: the stage always runs.
* `addon a`: the configuration enables `a`.
* `occupied k`: the header carries records of family `k`.
* `mRecords`: the M placement reserves records, so it has a cycle pointer.
* `committed`: the program is committed by key.
* `advice`: the statement binds an advice region.
* `fact`: one of the derived facts, chosen by a projection.
* `not`, `and`, `or`: the Boolean connectives.

`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
inductive Condition
  /-- The stage always runs. -/
  | always
  /-- The configuration enables the add-on. -/
  | addon (a : Addon)
  /-- The header carries records of the family. -/
  | occupied (k : Full.FamilyKind)
  /-- The M placement reserves records. -/
  | mRecords
  /-- The program is committed by key. -/
  | committed
  /-- The statement binds an advice region. -/
  | advice
  /-- A derived fact, chosen by its projection. -/
  | fact (read : DerivedFacts → Bool)
  /-- The negation of a condition. -/
  | not (c : Condition)
  /-- Both conditions hold. -/
  | and (c d : Condition)
  /-- At least one condition holds. -/
  | or (c d : Condition)

/-- **Whether the condition holds** at the shape `s`, with the derived facts `facts`.
`crates/binary-jolt-verifier/src/statement/integer.rs::FamilyDescriptor::has_integer_records`,
`crates/binary-jolt-verifier/src/statement/opening.rs::CheckedInputs::static_geometry` -/
def Condition.holds (facts : DerivedFacts) (s : Shape) : Condition → Bool
  | .always => true
  | .addon a => a.enabled s.configuration
  | .occupied k => familyOccupied s k
  | .mRecords => s.core.placement.integer.isSome
  | .committed => decide (s.program.mode = .committed)
  | .advice => s.advice.isSome
  | .fact read => read facts
  | .not c => !c.holds facts s
  | .and c d => c.holds facts s && d.holds facts s
  | .or c d => c.holds facts s || d.holds facts s

/-- **Some binary product is occupied**: the GF or the CL family has records.
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::rounds` -/
def anyProduct : Condition :=
  .or (.occupied .gfMultiply) (.occupied .carrylessMultiply)

/-- **Some crossing family is occupied**: the load or the store family has records.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`, `:228-233`
(`port_families`) -/
def anyCrossing : Condition :=
  .or (.occupied .straddleLoad) (.occupied .straddleStore)

/-! ### Members of shared batches -/

/-- **A source of members in a shared batch.** Most sources are add-ons. Four are shared parts.

* `sparsePrologue`: the sparse prologue of the integer front, of M or of Xbigint.
* `auxiliary`: the member of the front's auxiliary commitment.
* `gf`, `cl`: the binary products of Xgf128 and of Zbc.
* `m`, `xbigint`, `keccak`, `crossing`: the add-ons M, Xbigint, Xkeccak and Zicclsm.
* `portLinks`: the cycle links of the Keccak partitions and the ported Xbigint classes.
* `pending`: the one joint residual claim on the pending gathers. The pending weights are split
  by source in the order M, the products, Xbigint, Keccak and the scalar crossings
  (`crates/binary-jolt-verifier/src/verifier/lanes.rs::PrefixContinuation::new`). The Keccak weights
  serve the port prefix only. The joint residual is that of M, the products, Xbigint and the
  scalar crossings, without Keccak
  (`crates/binary-jolt-verifier/src/verifier/lanes.rs::PrefixContinuation::claim`).
* `ports`: the RAM port families of Keccak, Xbigint and the crossings, in key order.

`crates/binary-jolt-verifier/src/stages/engine.rs::Hosted` -/
inductive Contributor
  /-- The sparse prologue of the integer front. -/
  | sparsePrologue
  /-- The member of the auxiliary commitment. -/
  | auxiliary
  /-- The GF product of Xgf128. -/
  | gf
  /-- The CL product of Zbc. -/
  | cl
  /-- The add-on M. -/
  | m
  /-- The add-on Xbigint. -/
  | xbigint
  /-- The add-on Xkeccak. -/
  | keccak
  /-- The crossing families of Zicclsm. -/
  | crossing
  /-- The cycle links of the port families. -/
  | portLinks
  /-- The joint claim on the pending gathers. -/
  | pending
  /-- The RAM port families. -/
  | ports
  deriving DecidableEq, Repr

/-- **The four parts of the verifier.** Each part has one module under `Defs/Schedule/`.

* `front`: the commitments, the integer front, Xbigint's registration, Keccak and
  `spartan.outer`.
* `slots`: the gather registrations and `router.slots`.
* `cycles`: `router.cycles` and the cycle stage after it.
* `memory`: `memory.read`, the image, the advice, `memory.value` and `memory.bytecode`.
* `closing`: `reduce.cycles` and the openings.

`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
inductive StageGroup
  /-- The commitments, the front, Keccak and the outer batch. -/
  | front
  /-- The registrations and the slot batch. -/
  | slots
  /-- The cycle batch and the cycle stage. -/
  | cycles
  /-- The memory batches. -/
  | memory
  /-- The cycle reduction and the openings. -/
  | closing
  deriving DecidableEq, Repr

/-! ### The stages -/

/-- **A stage of the full verifier.** The constructors are in Rust's order. Each docstring says
what the stage does, when it runs and where Rust runs it.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
inductive Stage
  /-- The advice commitment, when there is advice, then the trace commitment. No challenge.
  Runs always. `crates/binary-jolt-verifier/src/verifier/commitments.rs::bind_trace` -/
  | commit
  /-- The integer front of M: the exponent forest and the arithmetic plan. Runs when M is on and
  Xbigint is off. Without M records it only checks that no pointer is placed.
  `crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`, `:142-148`
  (`verify_prepared_stream`) -/
  | mFront
  /-- Xbigint's version of the integer front, over the M and Xbigint classes. Runs when Xbigint
  is on and has an arithmetic front.
  `crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`, `:130-136`
  (`verify_arithmetic_stream`) -/
  | bigintFront
  /-- Xbigint's registration: one record point per class, then the gather coefficients. Runs
  when the header reserves an Xbigint class.
  `crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`, `:164-167`
  (`RegisteredBigint::register`) -/
  | bigintRegistration
  /-- The Keccak GKR chain, alone. Runs with Keccak records, unless the chain shares ticks with
  the front. `crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`, `:173-180`
  (`verify_native_stream`) -/
  | keccakNative
  /-- The coefficients of Keccak's two RAM gathers. Runs with Keccak records.
  `crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`, `:181`
  (`register_ram`) -/
  | keccakRam
  /-- Spartan's outer Sum-check. It batches the lane constraint with the front's sparse prologue,
  the auxiliary member and the binary products. Runs always.
  `crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::outer_stream` -/
  | spartanOuter
  /-- M's gather registration: the membership point and the gather coefficients. Runs when M is
  on. Without M records the ledger lists no draw for it.
  `crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::register_integer` -/
  | mRegistration
  /-- The registration of each occupied binary product, GF first.
  `crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`, `:210-217`
  (`RegisteredProduct::register`) -/
  | productRegistration
  /-- For each occupied crossing family: the value point, the values, the identity and the gather.
  `crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`, `:228-247`
  (`ValuePoint::draw`) -/
  | crossingValues
  /-- `router.slots`: the batch that checks every registered gather. Runs always.
  `crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`
  (the call of `slots::verify_stream`) -/
  | routerSlots
  /-- `router.cycles`: the link phase, then the batch that joins the gathers with the trace. Runs
  always. `crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::cycle_batch` -/
  | routerCycles
  /-- The crossing weights, drawn after the cycle batch. Runs with crossing records.
  `crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles`
  (`Straddles::bind`) -/
  | crossingWeights
  /-- Xbigint's record phase and its increment read. Runs when the header reserves an Xbigint
  class. `crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles`
  (`RegisteredBigint::prepare`) -/
  | bigintRecords
  /-- For each occupied product: the count, the advice check and the column reads.
  `crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles`
  (`RegisteredProduct::residual`) -/
  | productReads
  /-- The advice coverage equation at the cycle point. Without M records the M term is zero.
  Runs always. `crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles`
  (`read_coverage`, `check_port_advice_coverage`) -/
  | coverage
  /-- M's pointer certificate and its column reads. Runs with M records.
  `crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles` (`prepare`) -/
  | pointerCertificate
  /-- `memory.read`: the register and RAM read batch, with the port families' protection draws.
  Runs always. `crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`
  (`memory_read::verify::verify_stream`) -/
  | memoryRead
  /-- `memory.image`: the reduction of the committed image. Runs with a committed program. One
  execution has no input snapshot.
  `crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`
  (`memory_image::verify::verify_stream`) -/
  | memoryImage
  /-- The advice reduction over the advice words. Runs with advice.
  `crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`
  (`advice::reduction::verify_stream`) -/
  | adviceReduction
  /-- `memory.value`: the value batch, with the advice as genesis term. Runs always.
  `crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`
  (`memory_value::verify::verify_stream`) -/
  | memoryValue
  /-- The native challenges of `memory.bytecode`. Runs always.
  `crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (`draw_host_challenges`) -/
  | bytecodeChallenges
  /-- Keccak's early link and record phase. Runs with Keccak records.
  `crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (`draw_records`) -/
  | keccakRecords
  /-- The record preparation of each occupied product, GF first.
  `crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`
  (`RegisteredProduct::prepare`) -/
  | productPreparation
  /-- The parameters of the RAM port families. Runs when some port family is placed.
  `crates/binary-jolt-verifier/src/stages/reduce/ports/batch/draws.rs::draw_parameters` -/
  | portParameters
  /-- `memory.bytecode`: the bytecode batch with the hosted record and port members. Runs always.
  `crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (`prepare_ports_stream`) -/
  | memoryBytecode
  /-- Keccak's record checks at the cycle point. No challenge. Runs with Keccak records.
  `crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (`finish_records`) -/
  | keccakFinish
  /-- `reduce.cycles`: the reduction of every family claim to one point. Runs always.
  `crates/binary-jolt-verifier/src/verifier/openings.rs:119` (`reduce::verify_stream`) -/
  | reduceCycles
  /-- The column opening, when the records outgrow the trace sheets.
  `crates/binary-jolt-verifier/src/verifier/openings.rs:146` (`columns::verify_stream`) -/
  | columnOpening
  /-- The sheet fold and its column point, when the cycle reduction closes on its own.
  `crates/binary-jolt-verifier/src/verifier/openings.rs:156` (`SheetFold::fold`) -/
  | sheetFold
  /-- The trace opening. A committed program also opens its static columns here. Runs always.
  `crates/binary-jolt-verifier/src/verifier/openings.rs:263` (`verify_trace_stream`) -/
  | traceOpening
  /-- The opening of the front's auxiliary commitment, when it has one.
  `crates/binary-jolt-verifier/src/verifier/openings.rs:286` (`auxiliary::open_stream`) -/
  | auxiliaryOpening
  /-- The opening of the advice commitment. Runs with advice.
  `crates/binary-jolt-verifier/src/verifier/openings.rs:309` (`verify_opening_stream`) -/
  | adviceOpening
  /-- The end of the proof stream and the public output checks. No challenge. Runs always.
  `crates/binary-jolt-verifier/src/verifier/openings.rs::finish` -/
  | finish
  deriving DecidableEq, Repr

namespace Stage

/-- **Every stage, in Rust's order.**
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
def all : List Stage :=
  [commit, mFront, bigintFront, bigintRegistration, keccakNative, keccakRam, spartanOuter,
    mRegistration, productRegistration, crossingValues, routerSlots,
    routerCycles, crossingWeights, bigintRecords, productReads, coverage, pointerCertificate,
    memoryRead, memoryImage, adviceReduction, memoryValue, bytecodeChallenges, keccakRecords,
    productPreparation, portParameters, memoryBytecode, keccakFinish,
    reduceCycles, columnOpening, sheetFold, traceOpening, auxiliaryOpening, adviceOpening, finish]

/-- The list `Stage.all` names every stage. -/
theorem mem_all (st : Stage) : st ∈ all := by
  cases st <;> simp [all]

/-- The list `Stage.all` names each stage once. -/
theorem all_nodup : all.Nodup := by
  decide

/-- **Where Rust runs the stage**, as a file, the item that holds the line, and the line (one per
branch where the stage branches). The docstring of each constructor gives the called function's
name too. -/
def rust : Stage → String
  | commit => "crates/binary-jolt-verifier/src/verifier/commitments.rs::bind_trace, :92"
  | mFront => "crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body, :142"
  | bigintFront => "crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body, :130"
  | bigintRegistration =>
    "crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body, :166"
  | keccakNative =>
    "crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body, :174"
  | keccakRam => "crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body, :181"
  | spartanOuter =>
    "crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body, :186"
  | mRegistration =>
    "crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body, :205"
  | productRegistration =>
    "crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body, :218, :222"
  | crossingValues =>
    "crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body, :245"
  | routerSlots => "crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body, :261"
  | routerCycles =>
    "crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles, :707"
  | crossingWeights =>
    "crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles, :735"
  | bigintRecords =>
    "crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles, :743"
  | productReads =>
    "crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles, :757"
  | coverage =>
    "crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles, :769, :781"
  | pointerCertificate =>
    "crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles, :773"
  | memoryRead => "crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify, :45"
  | memoryImage => "crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify, :57"
  | adviceReduction => "crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify, :67"
  | memoryValue => "crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify, :87"
  | bytecodeChallenges => "crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify, :117"
  | keccakRecords => "crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify, :130"
  | productPreparation => "crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify, :150"
  | portParameters =>
    "crates/binary-jolt-verifier/src/stages/reduce/ports/batch/pipeline.rs::" ++
      "prepare_ports_stream, :205"
  | memoryBytecode => "crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify, :179"
  | keccakFinish => "crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify, :251"
  | reduceCycles => "crates/binary-jolt-verifier/src/verifier/openings.rs::finish_stages, :119"
  | columnOpening => "crates/binary-jolt-verifier/src/verifier/openings.rs::finish_stages, :146"
  | sheetFold => "crates/binary-jolt-verifier/src/verifier/openings.rs::finish_stages, :156"
  | traceOpening => "crates/binary-jolt-verifier/src/verifier/openings.rs::open, :263"
  | auxiliaryOpening => "crates/binary-jolt-verifier/src/verifier/openings.rs::open, :286"
  | adviceOpening => "crates/binary-jolt-verifier/src/verifier/openings.rs::open, :309"
  | finish => "crates/binary-jolt-verifier/src/verifier/openings.rs::open, :328"

/-- **When the stage runs.** Each case restates the condition of the constructor's docstring.
The Rust guard is the branch condition around the line `Stage.rust` names, and it can lie
several lines above that line. For some stages, such as `mRegistration` (`register_integer`),
the guard is a check inside the called function. -/
def condition : Stage → Condition
  | commit => .always
  | mFront => .and (.addon .m) (.not (.addon .xbigint))
  | bigintFront => .and (.addon .xbigint) (.fact (·.xbigintArithmetic))
  | bigintRegistration => .occupied .bigint
  | keccakNative => .and (.occupied .keccak) (.not (.fact (·.sharedTicks)))
  | keccakRam => .occupied .keccak
  | spartanOuter => .always
  | mRegistration => .addon .m
  | productRegistration => anyProduct
  | crossingValues => anyCrossing
  | routerSlots => .always
  | routerCycles => .always
  | crossingWeights => anyCrossing
  | bigintRecords => .occupied .bigint
  | productReads => anyProduct
  | coverage => .always
  | pointerCertificate => .mRecords
  | memoryRead => .always
  | memoryImage => .committed
  | adviceReduction => .advice
  | memoryValue => .always
  | bytecodeChallenges => .always
  | keccakRecords => .occupied .keccak
  | productPreparation => anyProduct
  | portParameters => .fact (·.portFamilies)
  | memoryBytecode => .always
  | keccakFinish => .occupied .keccak
  | reduceCycles => .always
  | columnOpening => .fact (·.columnClosure)
  | sheetFold => .not (.fact (·.columnClosure))
  | traceOpening => .always
  | auxiliaryOpening => .fact (·.auxiliary)
  | adviceOpening => .advice
  | finish => .always

/-- **The sources of members, in the order of the stage's batch.** A stage that hosts no member
of another source has the empty list. A source with no records adds no member.

* `spartanOuter`: `crates/binary-jolt-verifier/src/verifier/outer.rs::Outer::hosted`.
* `productRegistration`, `productReads`, `productPreparation`: GF before CL,
  `crates/binary-jolt-verifier/src/stages/hosted/gf.rs:19`.
* `routerSlots`: `crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`.
* `routerCycles`: `crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::cycle_batch`,
  `:661`.
* `coverage`: one term per source in a sum, so order does not matter,
  `crates/binary-jolt-verifier/src/stages/router/cycles/ports/coverage.rs:15`.
* `memoryRead`: the port families' protection draws, `Ledger.Full.FullShape.readEvents`.
* `memoryBytecode`: `crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`.
* `reduceCycles`: by family code,
  `stages/reduce/cycles/family/claims.rs::FamilyClaims::split_ordered`. -/
def members : Stage → List Contributor
  | spartanOuter => [.sparsePrologue, .auxiliary, .gf, .cl]
  | mRegistration => [.m]
  | productRegistration => [.gf, .cl]
  | crossingValues => [.crossing]
  | routerSlots => [.m, .gf, .cl, .xbigint, .keccak, .crossing]
  | routerCycles => [.portLinks, .pending, .crossing]
  | productReads => [.gf, .cl]
  | coverage => [.m, .xbigint, .cl, .gf, .ports]
  | memoryRead => [.ports]
  | productPreparation => [.gf, .cl]
  | portParameters => [.ports]
  | memoryBytecode => [.keccak, .m, .gf, .cl, .xbigint, .ports]
  | reduceCycles => [.gf, .keccak, .m, .cl, .xbigint, .crossing]
  | _ => []

/-- **The part of the verifier that runs the stage.** -/
def group : Stage → StageGroup
  | commit | mFront | bigintFront | bigintRegistration | keccakNative | keccakRam
  | spartanOuter => .front
  | mRegistration | productRegistration | crossingValues | routerSlots => .slots
  | routerCycles | crossingWeights | bigintRecords | productReads | coverage
  | pointerCertificate => .cycles
  | memoryRead | memoryImage | adviceReduction | memoryValue | bytecodeChallenges
  | keccakRecords | productPreparation | portParameters | memoryBytecode | keccakFinish => .memory
  | reduceCycles | columnOpening | sheetFold | traceOpening | auxiliaryOpening | adviceOpening
  | finish => .closing

/-- **Whether the stage runs** at the shape `s` with the derived facts `facts`. -/
def runs (facts : DerivedFacts) (s : Shape) (st : Stage) : Bool :=
  st.condition.holds facts s

end Stage

/-- **The stages that run at a shape**, in Rust's order. -/
def running (facts : DerivedFacts) (s : Shape) : List Stage :=
  Stage.all.filter (Stage.runs facts s)

end BinaryJoltQed.Piop.Composition.Full.Schedule
