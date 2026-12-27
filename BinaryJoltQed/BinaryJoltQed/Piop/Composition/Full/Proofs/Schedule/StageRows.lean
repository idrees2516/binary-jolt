import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.JoinRows

/-!
# The full ledger as one row list per stage

The full ledger (`Ledger.Full.FullShape.schedule`) lists its rows in sections: the front, the
registrations, Keccak, the outer batch, the slots, the cycles, memory, the bytecode batch, the
cycle reduction and the openings. The verifier runs stages (`Schedule.Stage`), and several
stages draw in one section. This file gives the rows of each stage and proves that the ledger
is the rows of the body stages in Rust's order. The final stage `finish` draws nothing.

## Which rows each stage draws

Each stage takes the rows that Rust draws at the line `Stage.rust` names.

* The front belongs to `bigint.front` under Xbigint and to `m.front` otherwise. When the exponent
  forest and the Keccak chain share ticks, the chain runs inside the front, and `keccak.native`
  draws nothing.
  `crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`,
  `:130-136`, `:142-148`.
* The slot section splits into the M registration, the product registrations, the crossing values
  and `router.slots` (`FullShape.slotEvents_eq`).
* The cycle section splits into `router.cycles`, the crossing weights, the Xbigint records, the
  product reads, the coverage check and M's pointer certificate (`FullShape.cycleEvents_eq`).
* The bytecode section splits at the calls of `memory::stream::verify`: the public halt check and
  the native challenges
  (`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::draw_host_challenges`),
  Keccak's record phase (`draw_records`), the product preparations, the port parameters
  (`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/draws.rs::draw_parameters`),
  then the batch itself with its exit and, for a committed program, the static column point
  (`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs:1116-1118`). Keccak's finish
  draws nothing.
* The opening section splits into the column opening or the sheet fold, the auxiliary opening
  and the advice opening. The ledger lists no row for the trace opening.

## Main definitions

* `FullShape.stageRows`: the ledger rows of each stage.
* `FullShape.streamAtRead`: the rows of each stage, with the memory stream's rows at
  `memory.read`.

## Main results

* `FullShape.schedule_eq_stageRows`: the ledger is the rows of the body stages in order.
* `FullShape.schedule_eq_segments`: segments whose rows are the stage rows, up to a suffix of
  stages left to the closing script, give the ledger in the form of the `ledger_eq` premise of
  `FullProtocolParts.fullPathErrorLe_of_segments`.
* `FullShape.schedule_eq_segments_of`: the same for segments that list any regrouping of the
  stage rows that keeps them in order.
* `FullShape.schedule_eq_streamSegments`: the same for a host that runs the memory stream as one
  step at `memory.read`, as Rust does (`Schedule.HostBatches.withJoinSteps`).
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Ledger (group)
open Ledger.Full (FullShape lift)
open Schedule (Stage)

namespace FullShape

variable (full : FullShape)

/-! ### The parts of the slot and cycle sections -/

/-- **M's gather registration**: the membership point and the gather coefficients.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::register_integer` -/
def mRegistrationRows : List Ledger.Epoch1.Event :=
  full.base.reserved.toList.flatMap fun bridge =>
    Ledger.Epoch1.draw .membership (.phase 1) [group (.point bridge.logRecords) 0] ++
      Ledger.Epoch1.plainLinear .gather (bridge.endpointCount + 2)

/-- **The registration of each occupied binary product**: its gather point and coefficients.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`, `:210-217`
(`RegisteredProduct::register`) -/
def productRegistrationRows : List Ledger.Epoch1.Event :=
  full.base.products.flatMap fun (product, dims) =>
    Ledger.Epoch1.draw (.binaryGather product) (.phase 2)
      (Ledger.Epoch1.gatherParts (group (.point dims.recordBits) 0) 5
        (full.base.finalProduct = some product))

/-- **The crossing values**: for each occupied crossing family, the value point, the identity
check, the absorbed terms and the gather.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`, `:228-247`
(`ValuePoint::draw`) -/
def crossingValuesRows : List Ledger.Epoch1.Event :=
  full.base.crossings.flatMap fun (family, records) =>
    Ledger.Epoch1.draw (.straddleValue family) (.phase 1)
        [group (.point (Ledger.Epoch1.straddleValueWidth family records)) 0] ++
      [.check (.valueIdentity family), .absorb (.straddleTerms family)] ++
      Ledger.Epoch1.draw (.straddleGather family) (.phase 1)
        (Ledger.Epoch1.gatherParts [] 3 (full.base.finalCrossing = some family))

/-- **M's pointer certificate**: for a reserved M table, the absorbed coverage, the record
coefficients and the column reads.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles`, `:773` (`prepare`)
-/
def pointerCertificateRows : List Ledger.Epoch1.Event :=
  full.base.reserved.toList.flatMap fun bridge =>
    .absorb .coverage :: Ledger.Epoch1.draw .pointerCertificate (.phase 1) [bridge.sharedGroups]
      ((.recordCoefficients, bridge.sourceCount + 1) ::
        if bridge.readCount = 0 then [] else [(.columnReads, bridge.readCount)])

/-! ### The parts of the bytecode and opening sections -/

/-- **The native challenges of `memory.bytecode`**, after the public halt check of a public
program.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::draw_host_challenges` -/
def bytecodeChallengesRows : List Ledger.Epoch1.Event :=
  (if full.base.committed then [] else [.check .publicHalt]) ++
    Ledger.Epoch1.plainLinear (.challenges .bytecode) full.bytecodeChallenges

/-- **The record preparation of each occupied product.**
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`
(`RegisteredProduct::prepare`) -/
def productPreparationRows : List Ledger.Epoch1.Event :=
  full.base.products.flatMap fun (product, dims) =>
    Ledger.Epoch1.draw (.binaryRecords product) (.phase 1) [dims.storedRecordGroups product]

/-- **The bytecode batch**: its batching, its Sum-check over the bytecode address, its exit and,
for a committed program, the static column point.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs:1116-1118` (`static_columns`) -/
def memoryBytecodeRows : List Ledger.Epoch1.Event :=
  Ledger.Epoch1.draw (.batching .bytecode)
      (if full.ports.isEmpty && full.base.crossings.isEmpty then .plain else .phase 1)
      [group (.linear (1 + full.bytecodeMembers.length)) 0] ++
    Ledger.Epoch1.sumcheck ⟨.bytecode, .binary, full.base.logKBytecode, 2, full.bytecodeMembers,
      [], []⟩ ++
    full.base.exit .bytecode ++
    (if full.base.committed then
      Ledger.Epoch1.draw (.staticColumns .bytecode) (.phase 1) [group (.columnPoint 8) 0] else [])

/-- **The column opening**, when the records outgrow the trace sheets.
`crates/binary-jolt-verifier/src/verifier/openings.rs:128` (`columns::verify_stream`) -/
def columnOpeningRows : List Ledger.Epoch1.Event :=
  if full.grows then
    Ledger.Epoch1.plainLinear (.challenges .columns) full.base.traceColumns ++
      Ledger.Epoch1.plainLinear (.batching .columns) 1 ++
      Ledger.Epoch1.sumcheck
        ⟨.columns, .binary, 8 + full.base.logCommittedSheets, 2, [], [], []⟩ ++
      [.absorb .columnPartials, .check .columnEndpoint]
  else []

/-- **The sheet fold and its column point**, when the cycle reduction closes on its own.
`crates/binary-jolt-verifier/src/verifier/openings.rs:138` (`SheetFold::fold`) -/
def sheetFoldOpeningRows : List Ledger.Epoch1.Event :=
  if full.grows then []
  else
    Ledger.Epoch1.draw .sheetFold .opening [group (.point full.base.logSheets) 0] ++
      Ledger.Epoch1.draw .rho .opening [group (.point 8) 0]

/-! ### The rows of each stage -/

/-- **The ledger rows that each stage draws**, in the order Rust draws them. A stage that does
not run at the shape has no rows, and neither do `commit`, `keccak.finish`, the trace opening and
`finish`. `crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
def stageRows : Stage → List Ledger.Full.Event
  | .commit => []
  | .mFront => if full.xbigint then [] else full.frontEvents
  | .bigintFront => if full.xbigint then full.frontEvents else []
  | .bigintRegistration => full.registrationEvents
  | .keccakNative =>
    (full.keccak.map fun shape => if full.sharedTicks then [] else shape.nativeEvents).getD []
  | .keccakRam => (full.keccak.map Ledger.Full.KeccakShape.ramEvents).getD []
  | .spartanOuter => full.outerEvents
  | .mRegistration => lift (mRegistrationRows full)
  | .productRegistration => lift (productRegistrationRows full)
  | .crossingValues => lift (crossingValuesRows full)
  | .routerSlots => routerSlotsRows full
  | .routerCycles => lift (routerCyclesRows full)
  | .crossingWeights =>
    lift (Ledger.Epoch1.plainLinear .straddleWeights full.base.crossings.length)
  | .bigintRecords => (full.bigint.map Ledger.Full.BigintRecords.recordEvents).getD []
  | .productReads =>
    full.base.products.flatMap fun (product, dims) => productReadsEvents product dims.reads
  | .coverage => lift [.check .coverage]
  | .pointerCertificate => lift (pointerCertificateRows full)
  | .memoryRead => full.readEvents
  | .memoryImage => lift full.base.imageEvents
  | .adviceReduction => full.adviceEvents
  | .memoryValue => memoryValueRows full
  | .bytecodeChallenges => lift (bytecodeChallengesRows full)
  | .keccakRecords => (full.keccak.map Ledger.Full.KeccakShape.recordEvents).getD []
  | .productPreparation => lift (productPreparationRows full)
  | .portParameters => lift (Ledger.Epoch1.draw .ports (.phase 1) [full.portGroups])
  | .memoryBytecode => lift (memoryBytecodeRows full)
  | .keccakFinish => []
  | .reduceCycles => full.reductionEvents
  | .columnOpening => lift (columnOpeningRows full)
  | .sheetFold => lift (sheetFoldOpeningRows full)
  | .traceOpening => []
  | .auxiliaryOpening => lift ((full.front.map Ledger.Epoch1.FrontShape.openingEvents).getD [])
  | .adviceOpening => (full.advice.map Ledger.Full.AdviceShape.openingEvents).getD []
  | .finish => []

/-- **`finish` draws no ledger row.** -/
theorem stageRows_finish : stageRows full .finish = [] :=
  rfl

/-! ### Each section is the rows of its stages -/

/-- The front is the rows of `m.front`, then those of `bigint.front`. -/
theorem frontEvents_eq_stageRows :
    full.frontEvents = stageRows full .mFront ++ stageRows full .bigintFront := by
  by_cases h : full.xbigint <;>
    simp only [stageRows, h, ↓reduceIte, Bool.false_eq_true, List.append_nil, List.nil_append]

/-- Keccak's section is the rows of `keccak.native`, then those of `keccak.ram`. -/
theorem keccakEvents_eq_stageRows :
    full.keccakEvents = stageRows full .keccakNative ++ stageRows full .keccakRam := by
  simp only [Ledger.Full.FullShape.keccakEvents, stageRows]
  cases full.keccak <;> rfl

/-- The slot section is the rows of its four stages. -/
theorem slotEvents_eq_stageRows :
    full.slotEvents = stageRows full .mRegistration ++ stageRows full .productRegistration ++
      stageRows full .crossingValues ++ stageRows full .routerSlots := by
  rw [slotEvents_eq]
  simp only [stageRows, slotRegistrationRows, mRegistrationRows, productRegistrationRows,
    crossingValuesRows, Ledger.Full.lift_append, List.append_assoc]

/-- The cycle section is the rows of its six stages. -/
theorem cycleEvents_eq_stageRows :
    full.cycleEvents = stageRows full .routerCycles ++ stageRows full .crossingWeights ++
      stageRows full .bigintRecords ++ stageRows full .productReads ++
      stageRows full .coverage ++ stageRows full .pointerCertificate := by
  rw [cycleEvents_eq, cycleHostRows_eq]
  simp only [stageRows, cycleCoverageRows, pointerCertificateRows, Ledger.Full.lift_append,
    List.append_assoc]

/-- The bytecode section is the rows of its six stages. -/
theorem bytecodeEvents_eq_stageRows :
    full.bytecodeEvents = stageRows full .bytecodeChallenges ++ stageRows full .keccakRecords ++
      stageRows full .productPreparation ++ stageRows full .portParameters ++
      stageRows full .memoryBytecode ++ stageRows full .keccakFinish := by
  simp only [Ledger.Full.FullShape.bytecodeEvents, stageRows, bytecodeChallengesRows,
    productPreparationRows, memoryBytecodeRows, Ledger.Full.lift_append, List.append_assoc,
    List.append_nil]

/-- The opening section is the rows of its five stages. -/
theorem openingEvents_eq_stageRows :
    full.openingEvents = stageRows full .columnOpening ++ stageRows full .sheetFold ++
      stageRows full .traceOpening ++ stageRows full .auxiliaryOpening ++
      stageRows full .adviceOpening := by
  by_cases h : full.grows <;>
    simp only [Ledger.Full.FullShape.openingEvents, stageRows, columnOpeningRows,
      sheetFoldOpeningRows, h, ↓reduceIte, Bool.false_eq_true, Ledger.Full.lift_nil,
      Ledger.Full.lift_append, List.append_nil, List.nil_append, List.append_assoc]

/-- **Every body stage in Rust's order**, written out. -/
theorem body_flatMap {β : Type*} (f : Stage → List β) :
    Stage.body.flatMap f =
      f .commit ++ f .mFront ++ f .bigintFront ++ f .bigintRegistration ++ f .keccakNative ++
        f .keccakRam ++ f .spartanOuter ++ f .mRegistration ++ f .productRegistration ++
        f .crossingValues ++ f .routerSlots ++ f .routerCycles ++ f .crossingWeights ++
        f .bigintRecords ++ f .productReads ++ f .coverage ++ f .pointerCertificate ++
        f .memoryRead ++ f .memoryImage ++ f .adviceReduction ++ f .memoryValue ++
        f .bytecodeChallenges ++ f .keccakRecords ++ f .productPreparation ++
        f .portParameters ++ f .memoryBytecode ++ f .keccakFinish ++ f .reduceCycles ++
        f .columnOpening ++ f .sheetFold ++ f .traceOpening ++ f .auxiliaryOpening ++
        f .adviceOpening := by
  have body : Stage.body = [.commit, .mFront, .bigintFront, .bigintRegistration, .keccakNative,
      .keccakRam, .spartanOuter, .mRegistration, .productRegistration, .crossingValues,
      .routerSlots, .routerCycles, .crossingWeights, .bigintRecords, .productReads, .coverage,
      .pointerCertificate, .memoryRead, .memoryImage, .adviceReduction, .memoryValue,
      .bytecodeChallenges, .keccakRecords, .productPreparation, .portParameters,
      .memoryBytecode, .keccakFinish, .reduceCycles, .columnOpening, .sheetFold,
      .traceOpening, .auxiliaryOpening, .adviceOpening] := rfl
  rw [body]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

/-! ### The ledger is the rows of the stages -/

/-- **The full ledger is the rows of the body stages, in Rust's order.** Each row of the ledger
belongs to exactly one stage, the one at which Rust draws it, and the stages draw in the order
`verify_body` runs them. `finish` draws nothing (`stageRows_finish`).
`crates/binary-jolt-verifier/src/verifier.rs::verify_body`,
`crates/binary-jolt-verifier/src/grinding.rs::PhaseTable::from_statement_schedule` -/
theorem schedule_eq_stageRows : full.schedule = Stage.body.flatMap (stageRows full) := by
  rw [body_flatMap, Ledger.Full.FullShape.schedule, frontEvents_eq_stageRows,
    keccakEvents_eq_stageRows, slotEvents_eq_stageRows, cycleEvents_eq_stageRows,
    bytecodeEvents_eq_stageRows, openingEvents_eq_stageRows]
  simp only [stageRows, memoryValueRows, List.nil_append, List.append_nil, List.append_assoc]

/-- Two `flatMap`s over a list agree when the functions agree on its members. -/
private theorem flatMap_congr_mem {α β : Type*} {l : List α} {f g : α → List β}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h x List.mem_cons_self,
      ih fun y hy => h y (List.mem_cons_of_mem x hy)]

/-- A list's `flatMap` is that of its first `k` members, then that of the rest. -/
private theorem flatMap_take_drop {α β : Type*} (k : ℕ) (l : List α) (f : α → List β) :
    l.flatMap f = (l.take k).flatMap f ++ (l.drop k).flatMap f := by
  rw [← List.flatMap_append, List.take_append_drop]

/-- **Segments that list a regrouping of the stage rows give the ledger, with a suffix left to
the close.**

`rowsOf` gives each body stage some rows, and over the body they list the same rows as the stage
rows (`same`). This is how a host that runs the work of several stages as one step writes its
rows: that step's stage takes all their rows, and the others take none. The first `k` body stages
have segments whose rows are `rowsOf` (`rows`); the remaining stages have segments with no rows
(`rest`), since the closing script runs their work. Then the ledger is the segments' rows in stage
order, followed by `rowsOf` of the remaining stages: the `ledger_eq` premise of
`FullProtocolParts.fullPathErrorLe_of_segments`. -/
theorem schedule_eq_segments_of {α : Type*} (rowsOf : Stage → List Ledger.Full.Event)
    (same : Stage.body.flatMap rowsOf = Stage.body.flatMap (stageRows full))
    (segs : Stage → List (List Ledger.Full.Event × α)) (k : ℕ)
    (rows : ∀ st ∈ Stage.body.take k, (segs st).flatMap Prod.fst = rowsOf st)
    (rest : ∀ st ∈ Stage.body.drop k, (segs st).flatMap Prod.fst = []) :
    full.schedule =
      (Stage.body.flatMap segs).flatMap Prod.fst ++ (Stage.body.drop k).flatMap rowsOf := by
  rw [schedule_eq_stageRows, ← same, List.flatMap_assoc, flatMap_take_drop k Stage.body rowsOf,
    flatMap_take_drop k Stage.body, flatMap_congr_mem rows, List.flatMap_eq_nil_iff.2 rest,
    List.append_nil]

/-- **Segments that list the stage rows give the ledger, with a suffix left to the close.**

The first `k` body stages each have segments whose rows are the stage's rows (`rows`); the
remaining stages have segments with no rows (`rest`), since the closing script runs their work.
Then the ledger is the segments' rows in stage order, followed by the rows of the remaining
stages. With `tail` the rows of those stages, this is the `ledger_eq` premise of
`FullProtocolParts.fullPathErrorLe_of_segments`. A host that runs every stage as its own step
takes `k` the number of body stages, and the tail is empty. A host that runs the memory stream as
one step at `memory.read` uses `schedule_eq_streamSegments` instead. -/
theorem schedule_eq_segments {α : Type*} (segs : Stage → List (List Ledger.Full.Event × α))
    (k : ℕ) (rows : ∀ st ∈ Stage.body.take k, (segs st).flatMap Prod.fst = stageRows full st)
    (rest : ∀ st ∈ Stage.body.drop k, (segs st).flatMap Prod.fst = []) :
    full.schedule =
      (Stage.body.flatMap segs).flatMap Prod.fst ++
        (Stage.body.drop k).flatMap (stageRows full) :=
  schedule_eq_segments_of full (stageRows full) rfl segs k rows rest

/-! ### The memory stream as one step at `memory.read` -/

/-- **The rows of each stage, with the memory stream's rows at `memory.read`.** Rust runs the
read batch, the image of a committed program, the advice reduction and `memory.value` as one call
under the stage mark `memory.read`. So `memory.read` takes the rows of all four, in that order,
and `memory.image`, the advice reduction and `memory.value` take none. Every other stage keeps
the rows of `rowsOf`.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` (the call of
`memory::stream::verify`) -/
def streamAtRead {α : Type*} (rowsOf : Stage → List α) (st : Stage) : List α :=
  if st = .memoryRead then
    rowsOf .memoryRead ++ rowsOf .memoryImage ++ rowsOf .adviceReduction ++ rowsOf .memoryValue
  else if st = .memoryImage ∨ st = .adviceReduction ∨ st = .memoryValue then []
  else rowsOf st

/-- Moving the memory stream's rows to `memory.read` keeps the rows of the body in order, since
the four stages are consecutive. -/
theorem body_flatMap_streamAtRead {α : Type*} (rowsOf : Stage → List α) :
    Stage.body.flatMap (streamAtRead rowsOf) = Stage.body.flatMap rowsOf := by
  rw [body_flatMap, body_flatMap]
  simp only [streamAtRead, reduceCtorEq, ↓reduceIte, or_self, or_false, or_true,
    List.append_nil, List.append_assoc]

/-- **At `memory.read` the moved stage rows are the memory stream's.** -/
theorem streamAtRead_stageRows_memoryRead :
    streamAtRead (stageRows full) .memoryRead = memoryStreamRows full := by
  simp only [streamAtRead, stageRows, memoryStreamRows, ↓reduceIte, List.append_assoc]

/-- **The image, the advice reduction and `memory.value` have no moved rows.** -/
theorem streamAtRead_of_mem {α : Type*} (rowsOf : Stage → List α) {st : Stage}
    (mem : st ∈ [Stage.memoryImage, .adviceReduction, .memoryValue]) :
    streamAtRead rowsOf st = [] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl <;>
    simp only [streamAtRead, reduceCtorEq, ↓reduceIte, or_self, or_false, or_true]

/-- **Every other stage keeps its rows.** -/
theorem streamAtRead_of_ne {α : Type*} (rowsOf : Stage → List α) {st : Stage}
    (read : st ≠ .memoryRead) (image : st ≠ .memoryImage) (advice : st ≠ .adviceReduction)
    (value : st ≠ .memoryValue) : streamAtRead rowsOf st = rowsOf st := by
  simp only [streamAtRead, read, image, advice, value, or_self, ↓reduceIte]

/-- **Segments of a host that runs the memory stream at `memory.read` give the ledger.** This is
`schedule_eq_segments` for such a host: the segments of `memory.read` list the rows of the whole
stream (`FullShape.memoryStreamRows`, by `streamAtRead_stageRows_memoryRead`), those of the
image, the advice reduction and `memory.value` list none (`streamAtRead_of_mem`), and every other
stage's segments list its stage rows (`streamAtRead_of_ne`). It gives the `ledger_eq` premise of
`FullProtocolParts.fullPathErrorLe_of_segments` for the host `Schedule.HostBatches.withJoinSteps`.
`crates/binary-jolt-verifier/src/verifier.rs:141` (the stage mark `memory.read`),
`crates/binary-jolt-verifier/src/verifier.rs:142` (the call of `memory::stream::verify`) -/
theorem schedule_eq_streamSegments {α : Type*}
    (segs : Stage → List (List Ledger.Full.Event × α)) (k : ℕ)
    (rows : ∀ st ∈ Stage.body.take k,
      (segs st).flatMap Prod.fst = streamAtRead (stageRows full) st)
    (rest : ∀ st ∈ Stage.body.drop k, (segs st).flatMap Prod.fst = []) :
    full.schedule =
      (Stage.body.flatMap segs).flatMap Prod.fst ++
        (Stage.body.drop k).flatMap (streamAtRead (stageRows full)) :=
  schedule_eq_segments_of full _ (body_flatMap_streamAtRead _) segs k rows rest

end FullShape

end BinaryJoltQed.Piop.Composition.Full
