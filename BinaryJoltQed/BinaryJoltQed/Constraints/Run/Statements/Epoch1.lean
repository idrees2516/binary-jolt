import BinaryJoltQed.Constraints.Run.Statements
import BinaryJoltQed.Constraints.Run.Defs.Routes.Epoch1

/-!
# Epoch-1 constraint equations on crossing rows

The honest execution lists crossing records in run order. The committed tables list
their projections in rank order. Reconstruction connects the entries to the semantic
records, and permutation invariance lets the verifier read the same entries in rank order.
-/

namespace BinaryJoltQed.Constraints.Run.Epoch1

open BinaryJoltQed.Rv64i
open BinaryJoltQed.Bytecode (Configuration)
open BinaryJoltQed.Protocol.Layout (ChunkWidths)
open BinaryJoltQed.Protocol.Tables (PublicRows logKRam logKBytecode)

/-- The crossing family whose table holds a semantic record: the store table for a store kind,
else the load table.
`crates/binary-jolt-arith/src/straddle.rs::Family::pairs` -/
def recordFamily (record : StraddleRecord) : Piop.Straddle.Family :=
  if record.kind.isStore then .store else .load

/-- **The crossing rows of semantic records**, in list order: each record's class with its
projection in the table of its family. A store row carries the record's increment, a load row
none. The honest prover commits these rows in rank order, a permutation of this list.
`crates/binary-jolt-prover/src/stages/link/ports/straddle.rs::straddle_record` -/
def honestRows (straddle : List StraddleRecord) : List CrossingRow :=
  straddle.map fun record => (record.pair, Piop.Straddle.project (recordFamily record) record)

/-- The ideal entries of a configured epoch-1 proof under configuration `cfg`, with committed
table `bits` over $T=2^{\mathit{logT}}$ cycles, live crossing rows `rows` and configured routes
`routes`. The entries that read the RAM history, the record counts or the crossing records use the
committed updates of the rows. The straddle entry checks the records that `Epoch1.reconstruct`
builds from the rows after the scan. The others are the entries of `Run.ConstraintEquations`.
Nothing here derives these entries from verifier acceptance. -/
structure ConstraintEquations {F : Type*} [Field F] [CharP F 2] {logT : ℕ} (cfg : Configuration)
    (widths : ChunkWidths) (bits : Fin (2 ^ logT) → Fin 256 → F) (rows : List CrossingRow)
    (pub : PublicRows (logKRam widths) (logKBytecode widths)) (lowestAddress : Word)
    (routes : ConfiguredRoutes cfg) (panic : Bool) (r₆ : Fin logT → F)
    (claimedRow : Fin Protocol.Layout.width → F) : Prop where
  /-- Batch `spartan.outer`: the configured lane rows hold on the epoch-1 history. -/
  laneRows : LaneRowsHold cfg widths bits rows pub lowestAddress
  /-- Batch `router.slots`: the routed witness is the lane witness plus the crossing term of
  control bit 3, with the record counts of the rows. -/
  routedWitness : RoutedWitnessIdentity cfg widths bits rows pub lowestAddress routes
  /-- The integer records hold on the epoch-1 base words. -/
  integerRecords : IntegerRecordsHold cfg widths bits rows pub
  /-- The rows straddle, their increments are the reconstructed ones, and the reconstructed
  records satisfy their obligations. -/
  straddleRecords : StraddleRecordsHold cfg widths bits rows pub
  /-- Batch `router.cycles`: the position chunks select one position below 64. -/
  position : Protocol.PositionSelected bits
  /-- Batch `router.cycles`: the bytecode chunks select one public row. -/
  bytecodeRow : Protocol.BytecodeRowSelected widths bits
  /-- Batch `router.cycles`: the register reads. -/
  registerReads : Protocol.RegisterReads widths bits pub
  /-- Batch `router.cycles`: the register write. -/
  registerWrite : Protocol.RegisterWrite widths bits pub
  /-- Batch `router.cycles`: the RAM access with the committed updates. -/
  ramAccess : RamAccess widths bits rows pub
  /-- Batch `router.cycles`: the shifted PC column equals `NextPC`. -/
  pcSuccessor : Protocol.PcSuccessor widths bits pub
  /-- Batch `router.cycles`: the claimed row is the column evaluation at `r₆`. -/
  columnClaims : Protocol.ColumnClaimsCorrect bits r₆ claimedRow
  /-- Batch `memory.read`: the final RAM with the committed updates agrees with the outputs. -/
  outputs : OutputsAgree widths bits rows pub
  /-- Batch `memory.value`: registers start at zero and RAM at the public initial words. -/
  initialMemory : Protocol.InitialMemory widths bits pub
  /-- Batch `memory.bytecode`: the entry PC. -/
  entryPc : Protocol.EntryPc widths bits pub
  /-- Batch `memory.bytecode`: the final row halts under `cfg`. -/
  finalRow : FinalRowHalts cfg widths pub panic
  /-- Batch `reduce.cycles`: every chunk is one-hot. -/
  chunksOneHot : Protocol.ChunksOneHot widths bits
  /-- Batch `reduce.cycles`: the RAM chunks select one word. -/
  ramWord : Protocol.RamWordSelected widths bits
  /-- Every committed entry is 0 or 1. -/
  commitment : Protocol.BitsBoolean bits

/-- **The honest rows rebuild their records.** Let every record's old words be the scan of its
own rows (`honestRows`) before its cycle, at its base word and the next word, and let every
store's source be its cycle's `RdPreValue`. Then the rows straddle, their committed increments
are the rebuilt ones (`DeltasMatch`), and rebuilding gives the committed parts of the records in
order. The premise is the honest RAM history; nothing else about the records is assumed. The
verifier binds the old RAM words and the store operand at the crossing value point, and the
cycle and address through the router members.
`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs::ValuePoint::register`,
`crates/binary-jolt-verifier/src/stages/router/cycles/straddle.rs::StraddleValues::pairs` -/
def HonestRowsReconstruct : Prop :=
  ∀ {T : ℕ} (boolBits : Fin T → Fin 256 → Bool) (widths : ChunkWidths)
    (pub : PublicRows (logKRam widths) (logKBytecode widths)) (straddle : List StraddleRecord),
    let rows := honestRows straddle
    (∀ record ∈ straddle,
      record.oldLow = scanWord boolBits widths rows pub record.cycle record.baseWord ∧
      record.oldHigh = scanWord boolBits widths rows pub record.cycle (record.baseWord + 1) ∧
      (record.kind.isStore = true → record.source = rdPreAt boolBits widths pub record.cycle)) →
    RowsStraddle rows ∧ DeltasMatch boolBits widths pub rows ∧
      records boolBits widths pub rows = straddle.map StraddleRecord.committed

/-- **The epoch-1 entries are the epoch-5 entries of the rebuilt records.** Let the committed table
`bits` embed the Boolean table `boolBits`, let every row straddle and name a cycle of the trace,
and let every committed increment be the rebuilt one under `boolBits`. Then the epoch-1 entries
hold for the rows exactly when the epoch-5 entries hold for the records rebuilt from them.
`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs::ValuePoint::register` -/
def ConstraintEquationsIffReconstructed : Prop :=
  ∀ (F : Type) [Field F] [CharP F 2] (cfg : Configuration) (logT : ℕ) (widths : ChunkWidths)
    (bits : Fin (2 ^ logT) → Fin 256 → F) (boolBits : Fin (2 ^ logT) → Fin 256 → Bool)
    (rows : List CrossingRow) (pub : PublicRows (logKRam widths) (logKBytecode widths))
    (lowestAddress : Word) (routes : ConfiguredRoutes cfg) (panic : Bool) (r₆ : Fin logT → F)
    (claimedRow : Fin Protocol.Layout.width → F),
    (∀ j c, bits j c = Protocol.Tables.ofBool (boolBits j c)) → RowsStraddle rows →
    (∀ row ∈ rows, row.2.cycle < 2 ^ logT) → DeltasMatch boolBits widths pub rows →
    (ConstraintEquations cfg widths bits rows pub lowestAddress routes panic r₆ claimedRow ↔
      Run.ConstraintEquations cfg widths bits (records boolBits widths pub rows) pub
        lowestAddress routes panic r₆ claimedRow)

/-- **The entries read the rows up to order.** For two orderings of the same crossing rows, the
epoch-1 entries hold for one exactly when they hold for the other, the extractor gives the same
states, and the protection entry holds for one exactly when it holds for the other. The honest
prover commits the rows in rank order, and `honestRows` lists them in run order.
`crates/binary-jolt-arith/src/family/dyadic_tiles.rs::DyadicTiledTable::from_counts` -/
def ConstraintEquationsOfPerm : Prop :=
  ∀ (F : Type) [Field F] [CharP F 2] [DecidableEq F] (cfg : Configuration) (logT : ℕ)
    (widths : ChunkWidths) (bits : Fin (2 ^ logT) → Fin 256 → F) (rows rows' : List CrossingRow)
    (pub : PublicRows (logKRam widths) (logKBytecode widths)) (lowestAddress : Word)
    (routes : ConfiguredRoutes cfg) (panic : Bool),
    rows.Perm rows' →
      (∀ (r₆ : Fin logT → F) (claimedRow : Fin Protocol.Layout.width → F),
        ConstraintEquations cfg widths bits rows pub lowestAddress routes panic r₆ claimedRow ↔
          ConstraintEquations cfg widths bits rows' pub lowestAddress routes panic r₆
            claimedRow) ∧
      extract cfg widths bits rows pub = extract cfg widths bits rows' pub ∧
      ∀ ws : List (ℕ × ℕ),
        ProtectionHolds widths bits rows pub ws ↔ ProtectionHolds widths bits rows' pub ws

end BinaryJoltQed.Constraints.Run.Epoch1
