import BinaryJoltQed.Piop.KeyLink.Defs
import BinaryJoltQed.Piop.Straddle.Defs.Executable
import BinaryJoltQed.Piop.Straddle.Defs.Records
import BinaryJoltQed.Piop.Straddle.Proofs.Family
import BinaryJoltQed.Piop.Straddle.Projection

/-!
# The epoch-1 crossing key link

For each occupied crossing family $P$ the cycle router draws two coefficients
$\alpha_K, \alpha_A$ and a record point $u_P$ of length $m$. Write $s(g) = [g < L]$ for the live
selector, $e(g) = \mathrm{eq}(u_P, g)\,s(g)$ and $W_P(j) = \sum_g e(g)\,[\sigma(g) = j]$. The
router's member sums the trace side and the record members sum the record side of

$$\sum_j W_P(j)\,\big(\alpha_K C(j) + \alpha_A \mathrm{RamAddress}(b, j)\big)
  = \sum_g e(g)\,\big(\alpha_K c_k + \alpha_A(\mathrm{lift}_b(8A) + \mathrm{lift}_b(o))\big),$$

where $C(j)$ is the kind code of the cycle's access kind, $(k, o)$ is the public class of rank
$g$ and $A$ is its committed base word. The link no longer carries a value coefficient: the value
check (`ValueCheck`) binds the trace and RAM words separately, before slot routing.

The record side is evaluated as Rust does. The public class part is one mass per tile
(`classKeySum`), and the base part reads the committed base word on the live ranks
(`baseKeySum`). The record members also read the joint extension of $e$
(`jointTileMass`) at a point off the cube, which is the extension of the pointwise product of
the selector and the equality weight, not the product of their extensions.

Coverage ties the records to the straddling cycles. Each family's count table
$\mathrm{Cnt}_P(j) = \sum_{g < L} [\sigma(g) = j]$ enters the Variant router, whose constraints
force $\mathrm{Str}(j) + \sum_P \mathrm{Cnt}_P(j) = 0$ at every cycle.

The key link itself, its coefficients, key words and coverage identity, and the record side of
a decoded table (`Table.records`, `Table.pairAt`, `Table.recordCode`, `Table.recordAddress`) are
defined once in `BinaryJoltQed.Piop.KeyLink.Defs`; the names here are aliases of those.

## Main definitions

* `KeyCoefficients.toLink`: the two coefficients as the epoch-5 link's three.
* `LinkCycle.key`, `KeyAgreement`: the key words of a cycle and the agreement they give.
* `keyTerms`, `keySource`: the terms of a key link and the cells they read.
* `classKey`, `classKeySum`, `baseKeySum`, `linkTableTarget`, `jointTileMass`: the record side
  as the record members compute it.
* `Table.recordAt`, `recordSource`: the semantic record of a live rank, given the words the
  commitment omits.
* `ValueReads`, `ValueHolds`: what the value identity reads, and the identity on the cube.
-/

namespace BinaryJoltQed.Piop.Straddle

open scoped BigOperators
open BinaryJoltQed.Bytecode BinaryJoltQed.Rv64i
open BinaryJoltQed.Protocol (lift)
open BinaryJoltQed.Records.PublicTiles
open BinaryJoltQed.Piop.VirtualOperands (RecordTable)
open BinaryJoltQed.Piop.Reduce.Ports (StraddlePair)
open BinaryJoltQed.Verifier.Transcript (F128)

export BinaryJoltQed.Piop.KeyLink (KeyCoefficients KeyCoefficients.mk KeyCoefficients.ofVector
  KeyCoefficients.combine rankPoint pushWeight countTable keyCycleSum keyRecordSum KeyLinkAt
  coverCount CoverageHolds KeyCycle KeyAgrees TableKeyLinkAt)

/-! ## The joint tile mass -/

section Ring

variable {F : Type} [CommRing F]

/-- **The joint tile mass** $J(\tau; u) = \sum_{\text{tiles}} \sum_{g \in \text{tile}}
\mathrm{eq}(u, g)\,\mathrm{eq}(\tau, g)$, the extension of $\mathrm{eq}(u, g)\,s(g)$ at $\tau$,
summed over all tiles of the family.
`crates/binary-jolt-verifier/src/stages/reduce/ports/family.rs::TileTable::joint_mass` -/
def jointTileMass {α : Type} {m : ℕ} (census : Census α) (u τ : Fin m → F) : F :=
  (census.tiles.map (Tile.pairMass u τ)).sum

end Ring

/-! ## The key words -/

/-- The key words of a cycle's link words. -/
def LinkCycle.key (cycle : LinkCycle) : KeyCycle :=
  ⟨cycle.code, cycle.address⟩

/-- The part of `StraddleRecord.Agrees` that the key link establishes for a decoded row: the
class's kind is the row's access kind, and the base word and offset are the row's RAM word and
byte offset. The old words and the trace value come from the value check. -/
structure KeyAgreement (config : Configuration) (row : BytecodeRow) (parts : SourceParts)
    (pair : StraddlePair) (baseWord : ℕ) : Prop where
  /-- The class's kind is the access kind of the row. -/
  kind : row.accessKind config = some pair.kind
  /-- The record's base word is the row's RAM word. -/
  baseWord : baseWord = parts.ramIndex.toNat
  /-- The class's byte offset is the row's byte offset. -/
  offset : pair.offset = parts.pos.toNat % 8

/-- The two link coefficients as the epoch-5 link's three, with value coefficient zero. The
epoch-5 link summand under these coefficients is the key link's trace member. -/
def _root_.BinaryJoltQed.Piop.KeyLink.KeyCoefficients.toLink (α : KeyCoefficients F128) :
    Straddle.LinkCoefficients :=
  ⟨α.kind, α.address, 0⟩

export BinaryJoltQed.Piop.KeyLink (KeyCoefficients.toLink)

/-- The two link terms of a crossing family: $\alpha_K$ on the code and $\alpha_A$ on the address,
both on the family's one weight.
`crates/binary-jolt-verifier/src/stages/router/cycles/straddle.rs::LinkDraws::terms` -/
def keyTerms (α : KeyCoefficients F128) : List (F128 × LinkSource) :=
  [(α.kind, .code), (α.address, .address)]

/-- The source of a key link term among the shared cells: the code and the address. The key
link reads no native word.
`crates/binary-jolt-verifier/src/stages/router/cycles/straddle.rs::StraddleValues::pairs` -/
def keySource (cells : RouterCells) : LinkSource → F128
  | .code => cells.code
  | .address => cells.address
  | .rdPre => 0
  | .inc => 0

/-! ## The key link of a decoded table -/

variable {family : Family}

/-- The class key $\alpha_K c_k + \alpha_A \mathrm{lift}_b(o)$ of class `h`.
`crates/binary-jolt-verifier/src/stages/reduce/ports/straddle.rs::StraddleReads::bind` -/
def classKey (family : Family) (α : KeyCoefficients F128) (b : Fin 6 → F128)
    (h : Fin family.flagCount) : F128 :=
  α.combine (kindCodeField (family.pair h).kind) (lift (BitVec.ofNat 64 (family.pair h).offset) b)

/-- **The public class sum**: each tile's mass at $u$ times the class key of its class.
`crates/binary-jolt-verifier/src/stages/reduce/ports/straddle.rs::StraddleReads::bind` -/
def classKeySum {m : ℕ} (census : Census (Fin family.flagCount)) (α : KeyCoefficients F128)
    (b : Fin 6 → F128) (u : Fin m → F128) : F128 :=
  census.codeMass u (classKey family α b)

/-- The base sum $\sum_{g < L} \mathrm{eq}(u, g)\,\mathrm{lift}_b(8A(g))$ that the `LinkTable`
member reads from the committed base word on the live ranks.
`crates/binary-jolt-verifier/src/stages/reduce/ports/straddle/members.rs::PortFamily::plan_straddle` -/
def baseKeySum (table : Table family) (b : Fin 6 → F128) (u : Fin table.logRecords → F128) :
    F128 :=
  ∑ g ∈ Finset.range table.census.live,
    cubeWeight u g * lift (BitVec.ofNat 64 (8 * (table.row g).baseWord)) b

/-- **The `LinkTable` target** $z_P$ as the record members compute it: the public class sum plus
$\alpha_A$ times the base sum.
`crates/binary-jolt-verifier/src/stages/reduce/ports/straddle/members.rs::PortFamily::plan_straddle` -/
def linkTableTarget (table : Table family) (α : KeyCoefficients F128) (b : Fin 6 → F128)
    (u : Fin table.logRecords → F128) : F128 :=
  classKeySum table.census α b u + α.address * baseKeySum table b u

/-- The semantic record of rank `g`, from its decoded row and public class and from the words the
commitment omits: the old pair $B = M_1 \| M_0$ before its cycle and the trace word that a store
reads as its source. It is absent off the live prefix. -/
def Table.recordAt (table : Table family) (old : ℕ → BitVec 128) (source : ℕ → BitVec 64)
    (g : ℕ) : Option StraddleRecord :=
  (table.census.unrank g).map fun p =>
    (table.row g).lift (family.pair p.1) (family.pair_straddles p.1)
      ((old g).extractLsb' 0 64) ((old g).extractLsb' 64 64) (source g)

/-! ## The value identity of a decoded table -/

/-- What the value identity of a family reads, against the decoded table, the trace's link words
and the old pairs: the witness's pointers are the rows' cycles, its trace source at each live
record's cycle holds the cycle's value word, its old words at each live rank are the bits of the
old pair, and, for a store, its committed increment at view `view` agrees with the table's on the
physical ranks and the 128 increment bits. The store's committed claim reads exactly those
entries, and a load registers no committed claim, so a load reads no view.
`crates/binary-jolt-verifier/src/bitz/bridge/straddle.rs::ValuePoint::register` -/
structure ValueReads (table : Table family) (view : ℕ) (cycles : ℕ → LinkCycle)
    (old : ℕ → BitVec 128) (w : ValueWitness F128) : Prop where
  /-- The witness's record pointers are the rows' cycles. -/
  pointer : ∀ g, w.pointer g = (table.row g).cycle
  /-- The trace source at each live record's cycle is the cycle's value word. -/
  sources : ∀ g < table.census.live,
    w.sources family.valueSource (table.row g).cycle =
      wordBits (cycleValueWord family (cycles (table.row g).cycle))
  /-- The old words of each live rank are the bits of its old pair. -/
  oldWords : ∀ g < table.census.live, w.oldWords g = pairBits (old g)
  /-- For a store, the committed increment agrees with the table's on the physical ranks and the
  128 increment bits. -/
  committed : family = .store →
    ∀ g < table.ranks, ∀ i < 128, w.committed view g i = table.deltaColumn F128 g i

/-- The value identity on every Boolean rank and output bit. -/
def ValueHolds (table : Table family) (view : ℕ) (w : ValueWitness F128) : Prop :=
  ∀ g < 2 ^ table.logRecords, ∀ i < family.outputWidth,
    w.residual (table.valueShape view) g i = 0

/-- The source word of the record at rank `g`: the old destination value of its row's cycle.
Only a store reads it. -/
def recordSource (table : Table family) (cycles : ℕ → LinkCycle) (g : ℕ) : BitVec 64 :=
  (cycles (table.row g).cycle).rdPre

end BinaryJoltQed.Piop.Straddle
