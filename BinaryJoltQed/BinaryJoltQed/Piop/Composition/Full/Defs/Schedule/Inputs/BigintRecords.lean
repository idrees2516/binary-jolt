import BinaryJoltQed.Piop.Integer.Defs.Catalogue
import BinaryJoltQed.Spec.Full.Epoch1.Planner.PointerExtras
import BinaryJoltQed.Spec.Full.Epoch1.Shape

/-!
# The ledger's Xbigint records, from the shape

The full ledger lists the occupied Xbigint classes with their dimensions. Rust lists the classes
with a positive declared capacity, in flavour order. This file computes that list from the
header's capacities, as `Integer.occupiedBigint` states it.

Each class has a record exponent, read from its capacity, and pointer certificate groups: its
record point and its mirror coefficients, read from its capacity and the shared Xbigint pointer
of the trace. Each occupied class pushes two weights in the record phase, one per membership
source. The other dimensions come from Xbigint's record phase and the port plan, which no Lean
layer computes from the shape. The record `BigintRecordParts` carries them.

## Main definitions

* `Shape.bigintCounts`: the declared capacity of each Xbigint call.
* `bigintPointerWidths`, `affineMirrorDraws`, `bigintCertificateGroups`: the Xbigint call
  pointer's digit widths, its mirror coefficient count and a class's certificate groups.
* `BigintRecordParts`: the dimensions that stay parameters.
* `Shape.bigintClass`: the ledger entry of one class.
* `membershipSourceCount`, `Shape.bigintRecords`: the ledger's Xbigint records.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open Ext.Bigint (Call)
open Piop.Ledger (GroupKind)
open Piop.Ledger.Full (BigintClass BigintRecords PortFamily)

/-- **The declared capacity of an Xbigint call**, read from the header's entry of its flavour.
It is zero when the header lists no entry of that flavour.

`crates/binary-jolt-verifier/src/statement/bigint.rs:437` (`present_classes` over the counts) -/
def Shape.bigintCounts (s : Shape) (call : Call) : ℕ :=
  s.records.capacityOf (.bigint (Piop.Ports.bigintFlavour call))

/-- **The digit widths of the Xbigint call pointer** at trace exponent `logT`: rule P7 for a
64-bit advice word at the version's 128-bit record budget. Every Xbigint class shares it. It is
empty where Rust's `RecordLayout::new` fails, which rejects the proof.
`crates/binary-jolt-verifier/src/bitz/bigint/pointer.rs::BigintPointer::geometry`,
`crates/binary-jolt-verifier/src/bitz/plan/version.rs::BitzVersion::bigint_record_layout`,
`crates/binary-jolt-arith/src/integer/record.rs::M_RECORD_BITS`,
`crates/binary-jolt-arith/src/integer/record.rs::RecordLayout::new` -/
def bigintPointerWidths (logT : ℕ) : List ℕ :=
  if _root_.BinaryJoltQed.Full.logTMax < logT then [] else (p7Pointer 64 logT 128).getD []

/-- **The mirror coefficients of an affine pointer**: a padding coefficient per digit and a
mirror coefficient per digit wider than one bit.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::MirrorCoefficients::count`,
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::MirrorCoefficients::affine_draws`,
`crates/binary-jolt-arith/src/mirror.rs::DigitZero::needs_mirror` -/
def affineMirrorDraws (widths : List ℕ) : ℕ :=
  widths.length + (widths.filter (· != 1)).length

/-- **A class's pointer certificate groups in the record phase**: its record point of
`logRecords` coordinates, then its `mirrors` mirror coefficients.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint_record.rs:101`
(`BigintRecordReduction::push_certificate_groups`) -/
def bigintCertificateGroups (logRecords mirrors : ℕ) : List GroupKind :=
  [.point logRecords, .linear mirrors]

/-- **The dimensions of the Xbigint records that no Lean layer computes from the shape.** Each
is to be replaced by a function of the shape.

* `recordMembers`, `port`: a class's record members and RAM port family. They come from the
  class's placement and the port plan.
* `endpoints`: the number of native Xbigint endpoints.
* `familyClaims`: the tensor and deferred claims of the Xbigint family group. -/
structure BigintRecordParts where
  /-- A class's record members at the bytecode stage. -/
  recordMembers : Call → List (List ℕ)
  /-- A class's RAM port family. -/
  port : Call → PortFamily
  /-- The number of native Xbigint endpoints. -/
  endpoints : ℕ
  /-- The tensor and deferred claims of the Xbigint family group. -/
  familyClaims : ℕ

/-- **The ledger entry of one Xbigint class.** Its record exponent is the base-2 logarithm of
its capacity, rounded up. Its certificate groups are its record point and the mirror
coefficients of the shared Xbigint pointer. The parts give the rest.

`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::log_class_records`,
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::append_record_geometry` -/
def Shape.bigintClass (s : Shape) (parts : BigintRecordParts) (call : Call) : BigintClass where
  logRecords := _root_.BinaryJoltQed.Full.clog2 (s.bigintCounts call)
  certificate := bigintCertificateGroups (_root_.BinaryJoltQed.Full.clog2 (s.bigintCounts call))
    (affineMirrorDraws (bigintPointerWidths s.core.logT))
  recordMembers := parts.recordMembers call
  port := parts.port call

/-- **The weights that one class pushes in the record phase**: one per membership source, the
advice and the immediate.

`crates/binary-jolt-verifier/src/bitz/bridge/classes.rs::MEMBERSHIP_SOURCES`,
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::class_pushed_count` -/
def membershipSourceCount : ℕ := 2

/-- **The ledger's Xbigint records.** The classes are the occupied classes in catalogue order,
each replaced by its ledger entry. Each class pushes `membershipSourceCount` weights.

Read `s.bigintRecords parts`. The parts give the dimensions that stay parameters.

`crates/binary-jolt-verifier/src/statement/bigint.rs::FamilyDescriptor::place_classes`,
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::pushed_count` -/
def Shape.bigintRecords (s : Shape) (parts : BigintRecordParts) : BigintRecords where
  classes := (Piop.Integer.occupiedBigint s.bigintCounts).map (s.bigintClass parts)
  endpoints := parts.endpoints
  pushed := membershipSourceCount * (Piop.Integer.occupiedBigint s.bigintCounts).length
  familyClaims := parts.familyClaims

end BinaryJoltQed.Spec.Full.Epoch1
