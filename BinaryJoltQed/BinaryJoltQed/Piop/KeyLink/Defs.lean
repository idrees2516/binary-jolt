import BinaryJoltQed.Piop.Straddle.Defs.Columns
import BinaryJoltQed.Piop.Straddle.Projection
import BinaryJoltQed.Piop.VirtualOperands.Weight
import BinaryJoltQed.Records.PublicTiles.Mass

/-!
# The epoch-1 straddle key link, shared form

For each declared straddle family $P$ the cycle router draws two coefficients
$\alpha_K, \alpha_A$ and a record point $u_P$ of length $m_P$. Write $s(g) = [g < L]$ for the
live selector, $e(g) = \mathrm{eq}(u_P, g)\,s(g)$ and $W_P(j) = \sum_g e(g)\,[\sigma(g) = j]$.
The router's straddle member sums the trace side and the record members sum the record side of

$$\sum_j W_P(j)\,\big(\alpha_K C(j) + \alpha_A \mathrm{lift}_b(\mathrm{addr}(j))\big)
  = \sum_g e(g)\,\big(\alpha_K c_k + \alpha_A(\mathrm{lift}_b(8A) + \mathrm{lift}_b(o))\big).$$

Coverage ties the records to the straddling cycles: each family's count table
$\mathrm{Cnt}_P(j) = \sum_{g < L} [\sigma(g) = j]$ enters the Variant router, whose constraints
force $\mathrm{Str}(j) + \sum_P \mathrm{Cnt}_P(j) = 0$ at every cycle.

The straddle development and the Zicclsm stage name these definitions under their own
namespaces; each of those names is an alias of the definition here.

## Main definitions

* `KeyCoefficients`, `KeyCoefficients.combine`: the two link coefficients and the key value.
* `rankPoint`, `pushWeight`, `countTable`: the Boolean point of a rank, and a record weight and
  the live count pushed to the cycles.
* `keyCycleSum`, `keyRecordSum`, `KeyLinkAt`: the two sides of the key link over a ring.
* `coverCount`, `CoverageHolds`: the live counts and the coverage identity.
* `KeyCycle`, `KeyAgrees`: the trace's key words at a cycle and agreement with a record.
* `Table.records`, `Table.pairAt`, `Table.recordCode`, `Table.recordAddress`, `TableKeyLinkAt`:
  the key link of a decoded straddle table.
-/

namespace BinaryJoltQed.Piop.KeyLink

open scoped BigOperators
open BinaryJoltQed.Protocol (lift)
open BinaryJoltQed.Records.PublicTiles (cubeWeight)
open BinaryJoltQed.Piop.VirtualOperands (RecordTable)
open BinaryJoltQed.Piop.Reduce.Ports (StraddlePair)
open BinaryJoltQed.Piop.Straddle (Family Table kindCodeField boolF)
open BinaryJoltQed.Verifier.Transcript (F128)

/-! ## The key link over a ring -/

section Ring

variable {F : Type} [CommRing F]

variable (F) in
/-- The two link coefficients $(\alpha_K, \alpha_A)$ of one straddle family, drawn as one group
of two before the family's record point.
`crates/binary-jolt-verifier/src/stages/router/cycles/straddle.rs::StraddleDraws::draw_groups` -/
structure KeyCoefficients where
  /-- The kind coefficient $\alpha_K$. -/
  kind : F
  /-- The address coefficient $\alpha_A$. -/
  address : F

/-- The coefficients of a drawn group of two, in draw order.
`crates/binary-jolt-verifier/src/stages/router/cycles/straddle.rs::StraddleDraws::draw_groups` -/
def KeyCoefficients.ofVector (v : Fin 2 → F) : KeyCoefficients F :=
  ⟨v 0, v 1⟩

/-- The key value $\alpha_K\,c + \alpha_A\,a$ of a code $c$ and a lifted address $a$.
`crates/binary-jolt-verifier/src/stages/router/cycles/straddle.rs::LinkDraws::terms` -/
def KeyCoefficients.combine (α : KeyCoefficients F) (code address : F) : F :=
  α.kind * code + α.address * address

/-- The Boolean point of rank `g` with `m` coordinates, low bit first. -/
def rankPoint (m g : ℕ) : Fin m → F :=
  fun k => if g.testBit k then 1 else 0

/-- The push of a record weight to the cycles: cycle `j` receives
$\sum_{g < L} w(g)\,[\sigma(g) = j]$. -/
def pushWeight (T : RecordTable) (w : ℕ → F) (j : ℕ) : F :=
  T.push (fun g _ => w g) j 0

/-- The live count table $\mathrm{Cnt}(j) = \sum_{g < L} [\sigma(g) = j]$ of a family, which the
record member `LinkCount` reduces.
`crates/binary-jolt-verifier/src/stages/reduce/ports/straddle/members.rs:52-79` -/
def countTable (T : RecordTable) : ℕ → F :=
  pushWeight T fun _ => 1

/-- **The trace side** of the key link:
$\sum_{j < 2^{\log T}} W_P(j)\,(\alpha_K C(j) + \alpha_A a(j))$, where $W_P$ pushes
$\mathrm{eq}(u, g)$ and `code`, `address` are the trace's code and lifted address at each cycle.
`crates/binary-jolt-verifier/src/stages/router/cycles/straddle.rs::StraddleValues::pairs` -/
def keyCycleSum (logT : ℕ) (T : RecordTable) (code address : ℕ → F) (α : KeyCoefficients F)
    (u : Fin T.logRecords → F) : F :=
  ∑ j ∈ Finset.range (2 ^ logT), pushWeight T (cubeWeight u) j * α.combine (code j) (address j)

/-- **The record side** of the key link: $\sum_{g < L} \mathrm{eq}(u, g)\,(\alpha_K c(g) +
\alpha_A a(g))$, where `code`, `address` are each live rank's code and lifted address.
`crates/binary-jolt-verifier/src/stages/reduce/ports/straddle/members.rs:80-95` -/
def keyRecordSum (T : RecordTable) (code address : ℕ → F) (α : KeyCoefficients F)
    (u : Fin T.logRecords → F) : F :=
  ∑ g ∈ Finset.range T.live, cubeWeight u g * α.combine (code g) (address g)

/-- **The key link identity** at coefficients $\alpha$ and record point $u$: the trace side
equals the record side. The trace keys are indexed by cycle and the record keys by rank. -/
def KeyLinkAt (logT : ℕ) (T : RecordTable) (traceCode traceAddress recordCode recordAddress :
    ℕ → F) (α : KeyCoefficients F) (u : Fin T.logRecords → F) : Prop :=
  keyCycleSum logT T traceCode traceAddress α u = keyRecordSum T recordCode recordAddress α u

instance [DecidableEq F] (logT : ℕ) (T : RecordTable) (tc ta rc ra : ℕ → F)
    (α : KeyCoefficients F) (u : Fin T.logRecords → F) :
    Decidable (KeyLinkAt logT T tc ta rc ra α u) :=
  inferInstanceAs (Decidable (_ = _))

/-- The number of live records of a family that point at cycle `j`. -/
def coverCount (T : RecordTable) (j : ℕ) : ℕ :=
  ((Finset.range T.live).filter fun g => T.pointer g = j).card

variable (F) in
/-- **The coverage identity** on the cycle cube: at every cycle the straddle selector plus the
live counts of the families is zero. The Variant router writes this sum into a control bit that
the constraints force to zero. An absent family has no live record and counts zero.
`crates/binary-jolt-verifier/src/public/routes.rs:89-92` (the two straddle counts are Variant
source words 13 and 14) -/
def CoverageHolds (logT : ℕ) (straddling : ℕ → Bool) (tables : List RecordTable) : Prop :=
  ∀ j < 2 ^ logT, boolF (straddling j) + (tables.map fun T => countTable T j).sum = (0 : F)

end Ring

/-! ## The key words -/

/-- The trace words that the key link reads at one cycle: the kind code and the relative RAM
byte address. -/
structure KeyCycle where
  /-- The kind code $C(j)$ as a field element. -/
  code : F128
  /-- The relative RAM byte address. -/
  address : BitVec 64

/-- A record of class `pair` and base word $A$ agrees with the key words of a cycle: the cycle's
kind code is the class's and its relative address is $8A + o$. -/
structure KeyAgrees (cycle : KeyCycle) (pair : StraddlePair) (baseWord : ℕ) : Prop where
  /-- The cycle's kind code is the class's. -/
  code : cycle.code = kindCodeField pair.kind
  /-- The cycle's relative address is $8A + o$. -/
  address : cycle.address = BitVec.ofNat 64 (8 * baseWord + pair.offset)

end BinaryJoltQed.Piop.KeyLink

/-! ## The key link of a decoded table -/

namespace BinaryJoltQed.Piop.Straddle

open BinaryJoltQed.Protocol (lift)
open BinaryJoltQed.Piop.VirtualOperands (RecordTable)
open BinaryJoltQed.Piop.Reduce.Ports (StraddlePair)
open BinaryJoltQed.Verifier.Transcript (F128)

variable {family : Family}

/-- The record table of a decoded straddle table: its record dimension, live prefix and cycle
pointers. -/
def Table.records (table : Table family) : RecordTable :=
  ⟨table.logRecords, table.census.live, fun g => (table.row g).cycle⟩

/-- The public class of rank `g`, absent off the live prefix. -/
def Table.pairAt (table : Table family) (g : ℕ) : Option StraddlePair :=
  (table.census.unrank g).map fun p => family.pair p.1

/-- The record-side code of rank `g`: the kind code of its class, zero off the live prefix.
`crates/binary-jolt-verifier/src/stages/reduce/ports/straddle.rs::kind_projection` -/
def Table.recordCode (table : Table family) (g : ℕ) : F128 :=
  ((table.pairAt g).map fun pair => kindCodeField pair.kind).getD 0

/-- The record-side lifted address of rank `g` at the bit point `b`:
$\mathrm{lift}_b(8A) + \mathrm{lift}_b(o)$, zero off the live prefix.
`crates/binary-jolt-verifier/src/stages/reduce/ports/straddle/members.rs:80-95` -/
def Table.recordAddress (table : Table family) (b : Fin 6 → F128) (g : ℕ) : F128 :=
  ((table.pairAt g).map fun pair =>
    lift (BitVec.ofNat 64 (8 * (table.row g).baseWord)) b +
      lift (BitVec.ofNat 64 pair.offset) b).getD 0

end BinaryJoltQed.Piop.Straddle

namespace BinaryJoltQed.Piop.KeyLink

open BinaryJoltQed.Protocol (lift)
open BinaryJoltQed.Piop.Straddle (Family Table)
open BinaryJoltQed.Verifier.Transcript (F128)

variable {family : Family}

/-- **The key link of a decoded table** at coefficients $\alpha$, bit point $b$ and record
point $u$, against the key words of the trace's cycles. -/
def TableKeyLinkAt (logT : ℕ) (table : Table family) (cycles : ℕ → KeyCycle)
    (α : KeyCoefficients F128) (b : Fin 6 → F128) (u : Fin table.logRecords → F128) : Prop :=
  KeyLinkAt logT table.records (fun j => (cycles j).code) (fun j => lift (cycles j).address b)
    table.recordCode (table.recordAddress b) α u

instance (logT : ℕ) (table : Table family) (cycles : ℕ → KeyCycle) (α : KeyCoefficients F128)
    (b : Fin 6 → F128) (u : Fin table.logRecords → F128) :
    Decidable (TableKeyLinkAt logT table cycles α b u) :=
  inferInstanceAs (Decidable (_ = _))

end BinaryJoltQed.Piop.KeyLink
