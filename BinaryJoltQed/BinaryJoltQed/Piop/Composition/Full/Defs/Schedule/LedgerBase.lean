import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Order
import BinaryJoltQed.Piop.Composition.Defs.Epoch1.Error

/-!
# The base of the full ledger shape, from the shape alone

The full ledger shape `Ledger.Full.FullShape` has a base, an epoch-1 ledger shape
`Ledger.Epoch1.ReplayShape`. The base covers the M table, the binary products, the crossing
families and the program. This file computes the base from the full shape
`Spec.Full.Epoch1.Shape`, as the Rust verifier computes these counts from the statement.

Today's ledger shape `ReplayShape.ofShape` reads an admitted instance of today's shape. It drops
the products and the committed image, since today's instances have neither. The base here reads
only the shape, so it covers every configuration.

## The parts

* The M table is reserved when the placement reserves M records and the planner selects a plan.
  Its bridge comes from the plan's layout at the declared capacities and live counts. Its front
  has today's plan and zero auxiliary inputs, as in `ReplayShape.ofShape`.
* A binary product is present when the header lists its records. Its record dimension is the
  bit width of its capacity minus one. Its pointer has the digits of the binary pointer.
* A crossing family is present when it reserves ranks.
* A committed program has an image, with the key's image exponent.

## Main definitions

* `Shape.mLayout`, `Shape.mWindows`, `Shape.mTable`, `Shape.mFamilyClaims`: the M table.
* `Shape.product`: a binary product.
* `Shape.crossingRanks`, `Shape.crossingGeometry`, `Shape.crossingDimension`,
  `Shape.crossingDeferred`: the crossing families.
* `Shape.committedImage`: the image exponent of a committed program.
* `Shape.ledgerBase`: the base of the full ledger shape.
-/

noncomputable section

namespace BinaryJoltQed.Spec.Full.Epoch1

open Piop.Composition.Full.Schedule (familyOccupied)
open Piop.Ledger.Epoch1 (ReplayShape MTable ProductShape)
open Piop.Composition (RecordWindows leafKinds sparseKinds)
open Piop.Composition.Epoch1.CrossingRegistration.AdmittedShape (bridgeOf frontOf)
open Piop.Integer.Records (MLayout preparedComposition)
open Piop.Integer.Bridge (SourceId)

/-! ### The M table -/

/-- **The M layout of a plan**, at the declared M capacities and the live M counts.

Read `s.mLayout plan`. The capacities and counts are those of the header's M entries.
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs::IntegerLayout::bind_bigint_counts` -/
def Shape.mLayout (s : Shape) (plan : Spec.BitzPlan) : MLayout :=
  plan.boundLayout s.core.integerCapacity fun c => s.records.liveCount (.m c)

/-- **The record windows of the M bridge.** The record dimension is the logarithm of the shared
ranks, rounded up. The sources and their column reads are those of the prepared composition. The
endpoints and the advice claims split the layout's claims by whether the router reads them. The
pointer digits are balanced over the trace bits.

Read `s.mWindows reservation plan`. `reservation` is the M part of the placement.
`crates/binary-jolt-verifier/src/hosting.rs::Hosting::before_bigint_records` -/
def Shape.mWindows (s : Shape) (reservation : Spec.IntegerPlacement) (plan : Spec.BitzPlan) :
    RecordWindows :=
  let layout := s.mLayout plan
  let sources := preparedComposition layout.capacities
  let claims := leafKinds layout ++ sparseKinds ⟨layout.classBlocks, [], none⟩
  { logRecords := Nat.clog 2 reservation.ranks
    sources := sources.length
    reads := (sources.flatMap SourceId.reads).length
    endpoints := (claims.filter fun c => c.router.isSome).length
    advice := (claims.filter fun c => c.router.isNone).length
    widths := Protocol.Layout.balancedWidths s.logT reservation.pointerChunks }

/-- **The M table of the base.** It is reserved when the placement reserves M records and the
planner selects a plan for the M capacities. Otherwise it is empty under M and absent without M.

The front carries today's plan and zero auxiliary inputs. The auxiliary inputs change no ledger
node, as `ReplayShape.ofShape` explains.
`crates/binary-jolt-verifier/src/statement.rs::FamilyDescriptor::record_arithmetic`,
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_selected` -/
def Shape.mTable (s : Shape) : MTable :=
  match s.core.placement.integer, s.core.bitzPlan with
  | some reservation, some plan =>
    .reserved (bridgeOf (s.mWindows reservation plan)) (frontOf s.core ⟨⟨0, 0⟩, 0, []⟩ plan)
  | _, _ => if s.configuration.m then .empty else .absent

/-- **The number of M claims of the cycle reduction**: the pointer mirrors, the count and the
advice claims of a reserved table, and zero otherwise.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/hosted.rs::FamilyMember::defer` -/
def Shape.mFamilyClaims (s : Shape) : ℕ :=
  match s.core.placement.integer, s.core.bitzPlan with
  | some reservation, some plan =>
    (s.mWindows reservation plan).mirrors + 1 + (s.mWindows reservation plan).advice
  | _, _ => 0

/-! ### The binary products -/

/-- **A binary product, when the header lists its records.** The record dimension is the bit
width of the family capacity minus one. The pointer has the digits of the placement's binary
pointer.

Read `s.product k` for the family `k`, the GF or the CL product. A listed family always has a
binary pointer, so the default of zero digits is never used.
`crates/binary-jolt-verifier/src/stages/link/binary/descriptor.rs::RetainedShape::with_precomputed`,
`crates/binary-jolt-verifier/src/stages/link/binary.rs::shapes` -/
def Shape.product (s : Shape) (k : _root_.BinaryJoltQed.Full.FamilyKind) : Option ProductShape :=
  if familyOccupied s k then
    some ⟨Nat.size (Full.Epoch1.familyCapacity s.records k - 1), s.placement.pointerDigits.getD 0⟩
  else none

/-! ### The crossing families -/

/-- **The reserved ranks of a crossing family**, from the header's entries.
`crates/binary-jolt-verifier/src/statement/straddle.rs::FamilyDescriptor::straddle_table` -/
def Shape.crossingRanks (s : Shape) (family : Piop.Straddle.Family) : ℕ :=
  (s.core.header 0).familyReserved (Spec.Epoch1.familyKind family)

/-- **The census of a crossing family**: each class's live count, in class order.
`crates/binary-jolt-arith/src/family/capacity/entries.rs::RecordEntries::class_tiles` -/
def Shape.crossingCensus (s : Shape) (family : Piop.Straddle.Family) :
    Records.PublicTiles.Census (Fin family.flagCount) where
  order := List.finRange _
  distinct := List.nodup_finRange _
  complete := List.mem_finRange
  count h := s.records.liveCount (Spec.Epoch1.classType family h)

/-- **The geometry of the crossing families**: the trace and RAM exponents, the reserved ranks and
the census. A family is occupied when it reserves ranks.
`crates/binary-jolt-verifier/src/statement/straddle.rs::FamilyDescriptor::straddle_table` -/
def Shape.crossingGeometry (s : Shape) : Piop.Reduce.Ports.Epoch1.Geometry where
  ports :=
    { logCycles := s.logT
      logRamWords := s.logKRam.toNat
      recordCapacity := s.crossingRanks
      occupied := fun family => s.crossingRanks family != 0 }
  census := s.crossingCensus

/-- **The record dimension of a crossing family**, present when it reserves ranks. It is the
logarithm of the ranks, rounded up.
`crates/binary-jolt-arith/src/family/capacity/table.rs::RecordTable::log_records` -/
def Shape.crossingDimension (s : Shape) (family : Piop.Straddle.Family) : Option ℕ :=
  if s.crossingRanks family != 0 then some (Nat.clog 2 (s.crossingRanks family)) else none

/-- **The deferred crossing claims of the cycle reduction**: the field claims of each occupied
crossing family.
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/claims.rs::PortClaims::take_straddles` -/
def Shape.crossingDeferred (s : Shape) : ℕ :=
  let g := s.crossingGeometry
  ((Piop.Reduce.Ports.occupiedFamilies g.ports).flatMap fun family =>
    List.ofFn (Piop.Reduce.Ports.Epoch1.CrossingClaim.field (geometry := g) family)).length

/-! ### The program -/

/-- **The image exponent of a committed program**, from its key. A public program has none.
`crates/binary-jolt-verifier/src/commitment.rs::StaticGeometry::log_image_words` -/
def Shape.committedImage (s : Shape) : Option ℕ :=
  match s.program with
  | .committed key => some key.logImageWords
  | .publicProgram => none

/-! ### The base -/

/-- **The base of the full ledger shape**, from the shape alone.

* The exponents, the chunk widths and the add-on flags are the shape's.
* `m` is the M table `Shape.mTable`.
* `gf` and `cl` are the binary products `Shape.product`.
* `load` and `store` are the crossing dimensions `Shape.crossingDimension`.
* The image is present exactly for a committed program.
* The trace sheets are those of the native layout. The committed sheets are the placement's.
* The family claims are the M claims and the deferred crossing claims.

Read `s.ledgerBase`. At a plain shape with an admitted instance it gives today's ledger
schedule.
`crates/binary-jolt-verifier/src/hosting.rs::Hosting::before_bigint_records`,
`crates/binary-jolt-verifier/src/stages/memory/image/verify.rs::verify_stream` -/
def Shape.ledgerBase (s : Shape) : ReplayShape where
  logT := s.logT
  logKRam := s.logKRam.toNat
  logKBytecode := s.logKBytecode
  widths := s.core.widths
  xgf128 := s.configuration.xgf128
  zbc := s.configuration.zbc
  zicclsm := s.configuration.zicclsm
  m := s.mTable
  gf := s.product .gfMultiply
  cl := s.product .carrylessMultiply
  load := s.crossingDimension .load
  store := s.crossingDimension .store
  logImageWords := s.committedImage.getD 0
  committed := s.committedImage.isSome
  logSheets := s.core.placement.nativeLogSheets s.logKBytecode s.logKRam.toNat
  logCommittedSheets := s.placement.logSheets
  families :=
    { integer := s.mFamilyClaims
      straddleEndpoints := 0
      straddleDeferred := s.crossingDeferred }

end BinaryJoltQed.Spec.Full.Epoch1
