import BinaryJoltQed.Piop.Integer.Bridge.Defs.Gather
import BinaryJoltQed.Piop.Stages.Configured.Cycle.Gather

/-!
# `router.cycles` for RV64IM with registered M gathers

When the M registration is not empty, `router.slots` runs in prefix mode and leaves the pending
cycle claim $(r_{\mathrm{bit}}, \alpha, c)$ (`M.rv64imPending`): the residual
$c = \sum_j \alpha_j \sum_\tau W_j(r_{\mathrm{bit}}, \tau)\,S_j(r_{\mathrm{bit}}, \tau)$ over the
registered sources $j$ and the cycles $\tau$. `router.cycles` then

1. sends one more native cell, `Advice(r_3)`, since the M presence flag is set
   (`crates/binary-jolt-verifier/src/proof/router_cycle.rs::LinkPresence::advice`,
   lines 107-109);
2. hosts one gather member of degree two over the $t = \log T$ cycle rounds beside the five
   native routers, with input claim the residual. At the cycle point $r_3$ it outputs the pushed
   weight $W_j(r_{\mathrm{bit}}, r_3)$ of every source and the column reads of the read plan, and
   its terminal is $\sum_j W_j(r_3)\,\alpha_j S_j(r_3)$
   (`crates/binary-jolt-verifier/src/bitz/bridge/gather.rs::cycle_pairs`, lines 147-177).

There is no link phase and no bind: with no straddle family Rust draws nothing before or after
the batch (`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::cycle_batch`,
lines 592-686).

The value of source $j$ at $r_3$ is affine in the native cells and in the column reads, with
coefficients that depend on $r_{\mathrm{bit}}$
(`crates/binary-jolt-verifier/src/bitz/bridge/claims.rs::SourceId::native_value`, lines 296-346):
a register value or `Advice` is one native cell, `RdOut` is `RdPre` plus the `Inc` read, a
position digit is a combination of its seven stored indicators, and the one-hot digit adds the
constant $\mathrm{eq}(r_{\mathrm{bit}}, 0)$. `CycleSources` records this form.

The native batch and its side family are parameters (`N`, `S`): under RV64IM they are the five
routers with the `Advice(r_3)` cell, and the mirrors.

## Main definitions

* `M.RouterCyclesInput`: the registration's claims and the pending cycle claim.
* `M.CycleSources`: the weight tables, the native cell and read tables, and the affine form of each
  source.
* `M.CycleSources.gather`: the M terms as a gather (`CycleGather`).
* `M.RouterCyclesInput.atBit`, `M.cyclesGatherInput`: the gather's input at the native word-bit
  point.
* `M.rv64imRouterCyclesStage`: the native batch hosted with the M gather member.
* `M.CycleSources.cyclePoint`, `M.CycleSources.gatherState`, `M.CycleSources.bitPoint`: the cycle
  point `r₃`, the gather member's input claims and the word-bit point in the stage's output.

## Main statements

* `M.CycleSources.mleAt_source`: a source table read at a point is the source value of the
  native cells and column reads read at that point.

`M/Bridge/CyclesCert.lean` certifies the stage and computes its error.

## What the verifier checks

The gather member reads the native cells it needs, `Advice(r_3)` among them, from the values that
the native routers send (`native`), as Rust reads them from `RouterCycleValues`
(`crates/binary-jolt-verifier/src/bitz/bridge/gather.rs:152-177`): the prover sends each cell
once. Its word-bit point is $x_{0:6}$ of the native slot point (`bitOf`, `cyclesGatherInput`), as
in Rust (`crates/binary-jolt-verifier/src/verifier/lanes.rs:617`), whose `router.slots` rejects a
prefix that ends anywhere else
(`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs:236-240`). The cell tables of
`CycleSources` must therefore be the router's tables at that point (`CycleGather.ReadsNative`).

The column reads are sent cells in Rust too; the output claims say that they are the true column
values at $r_3$, which `reduce.cycles` authenticates. After the batch Rust checks that the
gather's endpoint point is the native branch point
(`crates/binary-jolt-verifier/src/verifier/lanes.rs:680-685`). `M.rv64imRouterCyclesStage`, whose
side family is a parameter, does not make this check. A stage that makes it as a check of its
side family, with output claims saying that the routers and the gather read the same $r_3$, is
future work.

## References

* `crates/binary-jolt-verifier/src/stages/router/cycles/shape.rs::CyclesShape::members`
  (lines 138-147) and `CyclesShape::plan` (lines 158-163).
* `crates/binary-jolt-verifier/src/bitz/bridge/reads.rs::SourceId::reads` (lines 37-77): the
  column reads of each source.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (mleAt)
open BinaryJoltQed.Verifier.Transcript (F128)

namespace M

open Integer.Bridge (PendingCycleClaim)

/-- **The input claims of the M gather member**: the claims of the registration, which fix the
gather weights, and the pending cycle claim that the prefix of `router.slots` leaves.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::PrefixContinuation::traced` (lines 127-141):
without a memory exit the trace share is the residual, and it goes to the M gather. -/
structure RouterCyclesInput (Γ : Type) (n : ℕ) where
  /-- The claims of the registration. -/
  registered : Γ
  /-- The pending cycle claim $(r_{\mathrm{bit}}, \alpha, c)$. -/
  pending : PendingCycleClaim n

/-- **The tables of the M gather member** over the cycles, for `n` registered sources: each
source's pushed weight $W_j(r_{\mathrm{bit}}, \cdot)$, the native cells and the column reads
that the source values read (both at $r_{\mathrm{bit}}$), and the affine form of each source,
$S_j = o_j + \sum_e a_{j,e}\,\mathrm{cell}_e + \sum_i b_{j,i}\,\mathrm{read}_i$. -/
structure CycleSources (O : OracleBundle) (Γ : Type) (t n : ℕ) where
  /-- The native cells that the sources read. -/
  Cell : Type
  /-- The cells are finitely many. -/
  [fintype : Fintype Cell]
  /-- The number of column reads of the read plan. -/
  readCount : ℕ
  /-- The pushed weight $W_j(r_{\mathrm{bit}}, \tau)$ of each source. -/
  weight : RouterCyclesInput Γ n → O.Data → Fin n → ℕ → F128
  /-- The native cell tables at $r_{\mathrm{bit}}$. -/
  cell : RouterCyclesInput Γ n → O.Data → Cell → ℕ → F128
  /-- The column read tables at $r_{\mathrm{bit}}$, in plan order. -/
  read : RouterCyclesInput Γ n → O.Data → Fin readCount → ℕ → F128
  /-- The constant term $o_j$ of each source. -/
  offset : RouterCyclesInput Γ n → Fin n → F128
  /-- The coefficient $a_{j,e}$ of each native cell. -/
  cellCoeff : RouterCyclesInput Γ n → Fin n → Cell → F128
  /-- The coefficient $b_{j,i}$ of each column read. -/
  readCoeff : RouterCyclesInput Γ n → Fin n → Fin readCount → F128

attribute [instance] CycleSources.fintype

namespace CycleSources

variable {O : OracleBundle} {Γ : Type} {t n : ℕ} (T : CycleSources O Γ t n)

/-- **The value of source `j`** from native cells `c` and column reads `v`: the verifier's
`SourceId::native_value`. -/
def sourceAt (y : RouterCyclesInput Γ n) (c : T.Cell → F128) (v : Fin T.readCount → F128)
    (j : Fin n) : F128 :=
  T.offset y j + ∑ e, T.cellCoeff y j e * c e + ∑ i, T.readCoeff y j i * v i

/-- Reading at a point commutes with a finite sum of tables. -/
private theorem mleAt_fintype_sum {κ : Type} [Fintype κ] (r : Fin t → F128)
    (f : κ → Fin (2 ^ t) → F128) : mleAt r (fun j => ∑ k, f k j) = ∑ k, mleAt r (f k) := by
  simp only [mleAt, Finset.mul_sum]
  exact Finset.sum_comm

/-- **The source table read at a point** is the source value of the read cells and reads. -/
theorem mleAt_source (y : RouterCyclesInput Γ n) (d : O.Data) (r : Fin t → F128) (j : Fin n)
    (α : F128) :
    mleAt r (cycleTable t fun τ =>
        α * T.sourceAt y (fun e => T.cell y d e τ) (fun i => T.read y d i τ) j) =
      α * T.sourceAt y (fun e => mleAt r (cycleTable t (T.cell y d e)))
        (fun i => mleAt r (cycleTable t (T.read y d i))) j := by
  change mleAt r (fun τ => α * (T.offset y j + ∑ e, T.cellCoeff y j e * cycleTable t
    (T.cell y d e) τ + ∑ i, T.readCoeff y j i * cycleTable t (T.read y d i) τ)) = _
  rw [mleAt_const_mul, mleAt_add, mleAt_add, mleAt_const, mleAt_fintype_sum, mleAt_fintype_sum]
  simp only [mleAt_const_mul, sourceAt]

/-- **The M terms as a gather**: term $j$ has weight $W_j$ and word $\alpha_j S_j$; the
terminal reads $S_j(r_3)$ from the native cells, which it takes from the native routers' sent
values, and from the sent column reads.
`crates/binary-jolt-verifier/src/bitz/bridge/gather.rs::cycle_pairs` (lines 147-177) -/
def gather : CycleGather O (RouterCyclesInput Γ n) t where
  Term := Fin n
  Native := T.Cell → F128
  Words := Fin T.readCount → F128
  weight := T.weight
  word y d j τ :=
    y.pending.alphas j * T.sourceAt y (fun e => T.cell y d e τ) (fun i => T.read y d i τ) j
  wordAt y c v j := y.pending.alphas j * T.sourceAt y c v j
  honestNative y r d e := mleAt r (cycleTable t (T.cell y d e))
  honestWords y r d i := mleAt r (cycleTable t (T.read y d i))
  wordAt_honest y r d j := (T.mleAt_source y d r j _).symm

/-- **The cycle point $r_3$** of the output claims `z` of `router.cycles`: the point of the M
gather member's output claims. -/
abbrev cyclePoint {NOut : Type} (z : NOut × T.gather.Out) : Fin t → F128 := z.2.r₃

/-- **The gather member's input claims** in the output claims `z` of `router.cycles`. -/
abbrev gatherState {NOut : Type} (z : NOut × T.gather.Out) : RouterCyclesInput Γ n := z.2.state

/-- **The word-bit point $r_{\mathrm{bit}}$** at which the M gather member of `router.cycles`
read its sources. -/
abbrev bitPoint {NOut : Type} (z : NOut × T.gather.Out) : Fin Integer.Bridge.wordBits → F128 :=
  z.2.state.pending.bitPoint

end CycleSources

/-- **The gather's input at the native word-bit point** `p`: the registration's claims and the
pending cycle claim, with its word-bit point replaced by `p`. Rust computes the source values at
`r_bit`, the first six coordinates of the native slot point `x`
(`crates/binary-jolt-verifier/src/verifier/lanes.rs:617`); `router.slots` has already checked
that its prefix ends at that point
(`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs:236-240`). -/
def RouterCyclesInput.atBit {Γ : Type} {n : ℕ} (y : RouterCyclesInput Γ n)
    (p : Fin Integer.Bridge.wordBits → F128) : RouterCyclesInput Γ n :=
  ⟨y.registered, ⟨p, y.pending.alphas, y.pending.residual⟩⟩

/-- **The gather's input from the pair of native and hosted input claims**: the hosted claims at
the word-bit point `bitOf` of the native claims. -/
def cyclesGatherInput {NIn Γ : Type} {n : ℕ} (bitOf : NIn → Fin Integer.Bridge.wordBits → F128)
    (x : NIn × RouterCyclesInput Γ n) : RouterCyclesInput Γ n :=
  x.2.atBit (bitOf x.1)

/-- **`router.cycles` for RV64IM with registered M gathers**: the native batch `N`, which sends
`Advice(r_3)`, hosted with the M gather member over the $t$ cycle rounds.

The verifier draws the batch coefficients, then one challenge per round; the gather member's
point, the last $t$ challenges, is the cycle point $r_3$. In each round it checks
$g_i(0) + g_i(1)$ against the running claim, which starts from the combination of the native
input claims and the gather's input claim, the residual $c$ of the pending cycle claim
(`Batch.eval_stage`). At the terminal it reads the prover's sent values: the native routers'
values $s_0$, the pushed weight $W_j(r_3)$ of every source and the column reads $v$. It checks
that the final round value equals the combination of the native terms and the gather term
$\sum_j W_j(r_3)\,\alpha_j S_j(r_3)$, where $S_j(r_3)$ is computed from the native cells
`native s₀` and the column reads with the coefficients at the word-bit point `bitOf` of the
native input (`crates/binary-jolt-verifier/src/verifier/lanes.rs:679`, `engine::verify`;
`crates/binary-jolt-verifier/src/bitz/bridge/gather.rs:147-177`, `cycle_pairs`).

*Input claims*: the native batch's and the side family's, and the residual equal to
$\sum_j \alpha_j \sum_\tau W_j(r_{\mathrm{bit}}, \tau)\,S_j(r_{\mathrm{bit}}, \tau)$
(`CycleGather.Holds`). *Output claims*: the native output claims, which give the native cells
that the gather reads, `Advice(r_3)` among them, at $r_3$ (`CycleGather.ReadsNative`, a premise
of the certificate); the pushed weights equal $W_j(r_{\mathrm{bit}}, r_3)$; the
column reads equal the true column values at $r_3$; and the side output claim. The gather
member's input claims, the registration's claims with the gather values and the pending cycle
claim, pass on unchanged (`CycleGather.Out.state`). *Error*: $(5t + 1)/|F|$ when the native
batch has $t$ rounds of degree five (`rv64imRouterCyclesStage_errBound`).

Rust also checks after the batch that the gather's endpoint point is the native branch point
(`crates/binary-jolt-verifier/src/verifier/lanes.rs:680-685`); this stage does not (module
docstring). `crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::cycle_batch`
(lines 592-686) -/
def rv64imRouterCyclesStage {O : OracleBundle} {NIn NOut : Type} (N : Batch O NIn NOut)
    {ι : Type} (S : N.Side ι) {Γ : Type} {t n : ℕ} (T : CycleSources O Γ t n)
    (native : N.SentOut → T.Cell → F128) (bitOf : NIn → Fin Integer.Bridge.wordBits → F128) :
    Stage O (NIn × RouterCyclesInput Γ n) (NOut × T.gather.Out) :=
  T.gather.stageOn N S native (cyclesGatherInput bitOf) fun y => y.pending.residual

end M

end BinaryJoltQed.Piop.Stages
