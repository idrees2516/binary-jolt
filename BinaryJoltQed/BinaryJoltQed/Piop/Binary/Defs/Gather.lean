import BinaryJoltQed.Piop.Binary.Defs.Product
import BinaryJoltQed.Piop.Router.Cycles.Defs.Join

/-!
# The binary gather: from record claims to trace sources

The product zero-check leaves three claims on record tables: $\tilde A(\rho) = a$,
$\tilde B(\rho) = b$ and $\tilde V(\rho) = v$. The record tables are not committed. Each is a
sum of trace words, read at the cycle that the record names. The gather turns each claim into
a claim on the trace sources.

The verifier first draws a membership point $\tau$ of $m$ coordinates and five coefficients
$\lambda_0, \dots, \lambda_4$. It then registers five claims, each a list of weighted sources:

* the factor claim $A$: for each role term $(s, k)$ of a record's class, the weight
  $\mathrm{eq}(\rho, i) X^k X^b$ on bit $b$ of source $s$; the value is $a$;
* the factor claim $B$ and the trace-part claim $V$, in the same way, with values $b$ and $v$;
* the `Advice` claim: weight $\mathrm{eq}(\tau, i)$ at bit 0 of every live record, value the
  live mass at $\tau$; it says that every record names an `ADVICE` row;
* the `Imm` claim: weight $\mathrm{eq}(\tau, i) X^b$ on every live record, value
  $\sum_i \mathrm{eq}(\tau, i) c_i$ with $c_i$ the code of the record's class; it says that the
  row's immediate is that code.

The gather of a source sums $\lambda_c$ times the weights of claim $c$ on that source. Its value
is $\lambda_c$ times the value of each claim whose first term reads the source. The factor claim
$A$ lists every source first with an empty weight, so every source gets a gather, and the
gathers follow the source order of the kind.

Each gather is one trace product of the cycle join (`Router.Cycles.Join`): the gather weight on
the records, pushed to the cycles through the record pointers, against the source table.
The provider's terminal computes each source from the native openings. `RdOut` adds the
increment read, and Xgf128 sends its three reflected high words after it.

## Main definitions

* `BinaryKind.providerKind`, `BinaryKind.cycleSource`: the kind and sources in the join.
* `roleWeight`, `adviceWeight`, `immWeight`, `immValue`: the claim weights and values.
* `claimWeight`, `claimValue`, `claimSource`, `claimTrace`: the five registered claims.
* `PointersAgree`, `MembershipHolds`: the pointer agreement and the membership relation.
* `gatherWeight`, `gatherValue`: the gathers.
* `binaryTable`, `binaryGathers`, `binaryReads`, `binaryProvider`: the provider of the join.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive Verifier.Transcript
open Integer (cubeWeight multilinearAt)
open Integer.Bridge (rawField wordBits liveMass)
open VirtualOperands (SourceId Weight RecordTable Route)
open Router.Slots.Virtual (Product RoutedGather)
open Router.Cycles.Join (Provider ProviderKind CycleSource atBit traceProducts)

variable {O : OracleBundle}

/-! ## The kind and sources in the join -/

/-- **The provider kind of a binary product** in the cycle join: Zbc is `clmul` and Xgf128 is
`gf`. The kind fixes the read plan, one increment read, and Xgf128's three reflected values.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::cycle_batch` -/
def BinaryKind.providerKind : BinaryKind → ProviderKind
  | .carryless => .clmul
  | .gf128 => .gf

/-- **A gather source as the join's terminal computes it.** A bridge source reads the native
openings. `RdOut` adds the increment read. The three reflected high words are trailing values.
A source outside the binary lists maps to `Advice`; no binary product registers one.
`crates/binary-jolt-verifier/src/bitz/bridge/claims.rs::SourceId::native_value` -/
def BinaryKind.cycleSource : SourceId → CycleSource
  | .rs1Value => .native .rs1
  | .rs2Value => .native .rs2
  | .rdPreValue => .native .rdPre
  | .rdOut => .native .rdOut
  | .imm => .native .imm
  | .rs1Hi => .high 0
  | .rs2Hi => .high 1
  | .rdPreHi => .high 2
  | _ => .native .advice

/-! ## The registered claims -/

/-- The role of each product claim: the two factors and the trace part. -/
def productRole : Fin 3 → ProductRoles → List RoleTerm :=
  ![ProductRoles.left, ProductRoles.right, ProductRoles.virtualPart]

/-- **The first source of each registered claim**, which receives the claim's scaled value.
The factor claim $A$ lists every source first, so its first source is `Rs1Value`.
`crates/binary-jolt-verifier/src/bitz/bridge/gf.rs::register_with` -/
def claimSource : Fin 5 → SourceId :=
  ![.rs1Value, .rs2Value, .rdOut, .advice, .imm]

namespace BinaryView

variable (view : BinaryView O)

/-- **The weight of a role on source `source`**: at record `i` of class $c$ and word bit
$b < 64$, the sum of $\mathrm{eq}(\rho, i) X^{k} X^{b}$ over the terms $(s, k)$ of the role
`pick` of class $c$ with $s$ = `source`. A record outside the tiles has weight zero.

Rust builds it tile by tile: the high equality weight of the tile, times the packed word window
on the low coordinates, times $X^{k}$. The product is $\mathrm{eq}(\rho, i) X^{b} X^{k}$.
`crates/binary-jolt-verifier/src/bitz/bridge/gf.rs::register_with` -/
def roleWeight (rho : Fin view.logRecords → F128) (pick : ProductRoles → List RoleTerm)
    (source : SourceId) : Weight F128 :=
  fun record bit =>
    match view.classOf record with
    | none => 0
    | some c =>
      if bit < 64 then
        cubeWeight rho record * rawField (2 ^ bit) *
          (((pick (view.kind.roles c)).filter (·.source == source)).map
            fun term => rawField (2 ^ term.shift)).sum
      else 0

/-- **The weight of the `Advice` membership claim**: $\mathrm{eq}(\tau, i)$ at bit 0 of every
live record.
`crates/binary-jolt-verifier/src/bitz/bridge/classes.rs::membership_weights` -/
def adviceWeight (tau : Fin view.logRecords → F128) : Weight F128 :=
  fun record bit => if record < view.live ∧ bit = 0 then cubeWeight tau record else 0

/-- **The weight of the `Imm` membership claim**: $\mathrm{eq}(\tau, i) X^b$ at word bit
$b < 64$ of every live record.
`crates/binary-jolt-verifier/src/bitz/bridge/classes.rs::membership_weights` -/
def immWeight (tau : Fin view.logRecords → F128) : Weight F128 :=
  fun record bit =>
    if record < view.live ∧ bit < 64 then cubeWeight tau record * rawField (2 ^ bit) else 0

/-- **The value of the `Imm` membership claim**: $\sum_{i < \mathit{live}} \mathrm{eq}(\tau, i)
c_i$, with $c_i$ the code of record $i$'s class as a field element.

Rust sums one term per tile: the tile's code times its high equality weight. That is the same
sum, since the low equality weights of a tile sum to one.
`crates/binary-jolt-verifier/src/bitz/bridge/classes.rs::membership` -/
def immValue (tau : Fin view.logRecords → F128) : F128 :=
  ∑ record ∈ Finset.range view.live,
    cubeWeight tau record *
      ((view.classOf record).map fun c => rawField (view.kind.modeCode c)).getD 0

/-- **The weight of registered claim `claim` on source `source`**: claims 0 to 2 are the product
claims $A$, $B$, $V$, claim 3 is `Advice` membership and claim 4 is `Imm` membership.
`crates/binary-jolt-verifier/src/bitz/bridge/gf.rs::register_with` -/
def claimWeight (rho tau : Fin view.logRecords → F128) (claim : Fin 5) (source : SourceId) :
    Weight F128 :=
  if h : claim.val < 3 then view.roleWeight rho (productRole ⟨claim.val, h⟩) source
  else if claim.val = 3 then (if source = .advice then view.adviceWeight tau else 0)
  else if source = .imm then view.immWeight tau else 0

/-- **The claimed value of each registered claim**: the three product outputs $a, b, v$, then
the live mass at $\tau$ and the code mass at $\tau$.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::register`,
`crates/binary-jolt-verifier/src/bitz/bridge/classes.rs::membership` -/
def claimValue (tau : Fin view.logRecords → F128) (values : Fin 3 → F128) : Fin 5 → F128 :=
  ![values 0, values 1, values 2, liveMass tau view.live, view.immValue tau]

/-- **The gather weight of a source**: $\sum_c \lambda_c \omega_c$ over the five claims.
`crates/binary-jolt-verifier/src/bitz/bridge/verify.rs::register_claim` -/
def gatherWeight (rho tau : Fin view.logRecords → F128) (lambdas : Fin 5 → F128)
    (source : SourceId) : Weight F128 :=
  fun record bit => ∑ claim, lambdas claim * view.claimWeight rho tau claim source record bit

/-- **The gather value of a source**: $\lambda_c$ times the value of each claim whose first
source it is.
`crates/binary-jolt-verifier/src/bitz/bridge/verify.rs::register_claim` -/
def gatherValue (tau : Fin view.logRecords → F128) (values : Fin 3 → F128)
    (lambdas : Fin 5 → F128) (source : SourceId) : F128 :=
  ∑ claim, if claimSource claim = source then lambdas claim * view.claimValue tau values claim
    else 0

/-- **The true total of registered claim `claim`**: for each source of the kind, the claim's
weight on that source pushed to the cycles through `pointer` and paired with the source's trace
table. The verifier never computes it; the gather argument shows that it equals the claim's
value.
`crates/binary-jolt-verifier/src/bitz/bridge/gather.rs::MixedClaim::register` -/
def claimTrace (rho tau : Fin view.logRecords → F128) (pointer : ℕ → ℕ) (data : O.Data)
    (claim : Fin 5) : F128 :=
  (view.kind.sources.map fun source =>
    VirtualOperands.pair view.logT
      ((⟨view.logRecords, view.live, pointer⟩ : RecordTable).push
        (view.claimWeight rho tau claim source))
      (view.source data source)).sum

/-- **The fixed pointer names the committed cycles**: every live record's fixed pointer is its
committed pointer, and it lies inside the trace. -/
def PointersAgree (data : O.Data) (pointer : ℕ → ℕ) : Prop :=
  ∀ record < view.live, pointer record = view.pointer data record ∧ pointer record < 2 ^ view.logT

/-- **The membership relation**: every live record names a cycle whose `Advice` selector is
one and whose immediate is the code of the record's class.

How to read it: the `Advice` table holds the selector as a scalar that is constant across the
word bits; it is not a word with the selector at bit 0. The membership weight reads it at bit 0
only, which selects that scalar once. The immediate is a word, read as a field element by
`sourceWord`.
`crates/binary-jolt-verifier/src/bitz/bridge/classes.rs::membership` -/
def MembershipHolds (data : O.Data) : Prop :=
  ∀ record < view.live, view.source data .advice (view.pointer data record) 0 = 1 ∧
    view.sourceWord data .imm record =
      ((view.classOf record).map fun c => rawField (view.kind.modeCode c)).getD 0

/-! ## The provider of the join -/

/-- **The record table of the product** with the registered cycle of each record. The pointer
here is the table's fixed pointer. `Proofs/Gather.lean` relates it to the committed pointer.
`crates/binary-jolt-verifier/src/bitz/bridge/records.rs::RecordShape` -/
def binaryTable (pointer : ℕ → ℕ) : RecordTable :=
  ⟨view.logRecords, view.live, pointer⟩

/-- **The registered gathers**, one per source of the kind in wire order: the gather value as
the share, and one trace product that pushes the gather weight to the cycles against the
source's trace table.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::register` -/
def binaryGathers (rho tau : Fin view.logRecords → F128) (values : Fin 3 → F128)
    (lambdas : Fin 5 → F128) (pointer : ℕ → ℕ) : List (RoutedGather O) :=
  view.kind.sources.map fun source =>
    ⟨view.gatherValue tau values lambdas source,
      [⟨Route.trace, view.binaryTable pointer, view.gatherWeight rho tau lambdas source,
        fun data => view.source data source, .cycles⟩]⟩

/-- A trace table at the word-bit point and the cycle point. -/
def traceAt (data : O.Data) (bitPoint : Fin wordBits → F128) (cyclePoint : Fin view.logT → F128)
    (source : SourceId) : F128 :=
  multilinearAt cyclePoint (atBit view.logT bitPoint (view.source data source))

/-- **The true trailing values** at the word-bit point and the cycle point: the increment
read, then for Xgf128 the three reflected high words.

The increment read opens the committed increment columns of the destination. On the trace,
`RdOut` is `RdPreValue` plus that increment, so its true value is the difference of the two
sources. Characteristic two makes the difference a sum.
`crates/binary-jolt-verifier/src/bitz/bridge/gather.rs::cycle_pairs` -/
def binaryReads (data : O.Data) (bitPoint : Fin wordBits → F128)
    (cyclePoint : Fin view.logT → F128) : List F128 :=
  let at_ := view.traceAt data bitPoint cyclePoint
  (at_ .rdOut + at_ .rdPreValue) ::
    match view.kind with
    | .carryless => []
    | .gf128 => [at_ .rs1Hi, at_ .rs2Hi, at_ .rdPreHi]

/-- The sources of the trace products, one per gather in wire order. -/
def termSources : List CycleSource :=
  view.kind.sources.map BinaryKind.cycleSource

/-- **The binary product as a provider of the cycle join**, for a straddle configuration
`load`, `store` that fixes the layout of the native openings.

Its source values are the fixed sources of its kind (`Provider.Fixed`): a bridge source from
the native openings, `RdOut` with the increment read, and the reflected values from the trailing
values.
`crates/binary-jolt-verifier/src/bitz/bridge/gather.rs::cycle_pairs` -/
def binaryProvider (load store : Bool) (rho tau : Fin view.logRecords → F128)
    (values : Fin 3 → F128) (lambdas : Fin 5 → F128) (pointer : ℕ → ℕ) : Provider O view.logT where
  kind := view.kind.providerKind
  gathers := view.binaryGathers rho tau values lambdas pointer
  reads data bitPoint cyclePoint read := (view.binaryReads data bitPoint cyclePoint).getD read 0
  sourceValue bitPoint native reads term :=
    ((view.termSources[term.val]?).map
      (CycleSource.value (Integer.Bridge.GatherSources.ofExpanded load store native)
        (fun index => if h : index < view.kind.providerKind.readCount then reads ⟨index, h⟩
          else 0) bitPoint)).getD 0
  onCycles p hp := by
    obtain ⟨_, hGather, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hGather
    obtain rfl := List.mem_singleton.mp (List.mem_filter.mp hp).1
    rfl

end BinaryView

end BinaryJoltQed.Piop.Binary
