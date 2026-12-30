import BinaryJoltQed.Piop.Stages.HostedBatch
import BinaryJoltQed.Piop.Stages.TableEval

/-!
# The gather member of `router.cycles`

When `router.slots` ran in prefix mode, it leaves a pending cycle claim for `router.cycles`:
$c = \sum_k \sum_j W_k(j)\,V_k(j)$ over the $2^t$ cycles, one term per gathered source $k$, with
$W_k$ the pushed weight of the source and $V_k$ its gathered trace word, both read at the
word-bit point of `router.slots`. Rust proves it with one hosted member of `router.cycles`, the
gather member, of degree two over the $t$ cycle rounds: at the cycle point $r_3$ the prover
sends the weights $W_k(r_3)$, and the member's terminal is $\sum_k W_k(r_3)\,V_k(r_3)$, with each
word $V_k(r_3)$ computed from the native routers' values and the sent column reads.

A mask with several gathering parts joins their terms into this one member (M first, then the
straddle scalars, `crates/binary-jolt-verifier/src/verifier/lanes.rs::Gather::pairs`, lines
269-312), so the member here is generic over a finite set of terms (`CycleGather`), and
`CycleGather.append` joins two such sets.

## Main definitions

* `cycleTable`: a table on the naturals read on the cycles.
* `CycleGather`: the gather terms, their weight and word tables, and how the terminal reads each
  word from the native values and the sent cells.
* `CycleGather.append`: the terms of two gathers, as one gather.
* `CycleGather.groupOn`: the gather member as a group of one member that reads the native batch.
* `CycleGather.ReadsNative`: the native values that the gather reads are true.
* `CycleGather.stageOn`: a native batch with a side family, hosted with the gather member.

`Configured/Cycle/GatherCert.lean` certifies the stage and computes its error.

## Implementation notes

Rust reads a word that is a native router output (a register value, `Advice(r_3)`, a fold) from
the values that the native routers send (`RouterCycleValues`). Here the gather member is a group
that reads the native batch (`HostedGroupOn`): its terminal reads the native values through
`native : N.SentOut → G.Native`, so the prover sends each such value once. That the native values
are true at the gather's point is the premise `CycleGather.ReadsNative`, which the native output
claims give. The RV64IM gather (`M.CycleSources.gather`, `M/Bridge/Cycles.lean`) has
`Native := T.Cell → F128`, the native cells it reads from the routers' sent values, and
`Words := Fin T.readCount → F128`, its separate column reads, as Rust pairs each source with the
native values and the column reads
(`crates/binary-jolt-verifier/src/bitz/bridge/gather.rs:152-177`).

## References

* `crates/binary-jolt-verifier/src/bitz/bridge/gather.rs::cycle_pairs` (lines 147-177): the
  terminal pairs $(W_k, \alpha_k S_k)$; `CYCLE_DEGREE = 2` (line 145).
* `crates/binary-jolt-verifier/src/stages/router/cycles/shape.rs::CyclesShape::members`
  (lines 138-147): the joined gather is one hosted member.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (mleAt)
open BinaryJoltQed.Verifier.Transcript (F128)

/-- A table on the naturals read on the $2^t$ cycles. -/
def cycleTable (t : ℕ) (f : ℕ → F128) : Fin (2 ^ t) → F128 :=
  fun j => f j.val

/-- **The terms of the gather member** over the $2^t$ cycles, read from input claims of type
`Γ`: for each term $k$ its weight table $W_k$ and word table $V_k$, the native values and the
group's own cells that the terminal reads the words from, the word $V_k(r_3)$ that the terminal
computes from them, and the honest values, from which it computes the true word. The native
values are those the native routers send, such as `RdPre(r_3)` or `Advice(r_3)`
(`crates/binary-jolt-verifier/src/bitz/bridge/claims.rs::SourceId::native_value`, lines
296-351); the group's own cells are the column reads. -/
structure CycleGather (O : OracleBundle) (Γ : Type) (t : ℕ) where
  /-- The gather terms. -/
  Term : Type
  /-- The terms are finitely many. -/
  [fintype : Fintype Term]
  /-- The native values the terminal reads the words from. -/
  Native : Type
  /-- The group's own cells the terminal reads the words from. -/
  Words : Type
  /-- The weight table $W_k$. -/
  weight : Γ → O.Data → Term → ℕ → F128
  /-- The word table $V_k$. -/
  word : Γ → O.Data → Term → ℕ → F128
  /-- The word $V_k(r_3)$ that the terminal computes from the native values and sent cells. -/
  wordAt : Γ → Native → Words → Term → F128
  /-- The true native values at the cycle point. -/
  honestNative : Γ → (Fin t → F128) → O.Data → Native
  /-- The honest cells at the cycle point. -/
  honestWords : Γ → (Fin t → F128) → O.Data → Words
  /-- At the true native values and the honest cells, the terminal computes the true word. -/
  wordAt_honest : ∀ y r d k,
    wordAt y (honestNative y r d) (honestWords y r d) k = mleAt r (cycleTable t (word y d k))

attribute [instance] CycleGather.fintype

namespace CycleGather

variable {O : OracleBundle} {Γ : Type} {t : ℕ} (G : CycleGather O Γ t)

/-- **The sum that the gather member reduces**: $\sum_k \sum_j W_k(j)\,V_k(j)$. -/
def cubeTotal (y : Γ) (d : O.Data) : F128 :=
  ∑ k, ∑ j, cycleTable t (G.weight y d k) j * cycleTable t (G.word y d k) j

/-- **The pending claim `c` is true**: it is the sum that the gather member reduces. -/
def Holds (y : Γ) (d : O.Data) (c : F128) : Prop :=
  c = G.cubeTotal y d

/-- The gather member's polynomial in the cycle variables: $\sum_k \tilde W_k \tilde V_k$. -/
def summand (y : Γ) (d : O.Data) : MvPolynomial (Fin t) F128 :=
  ∑ k, onePartProd [cycleTable t (G.weight y d k), cycleTable t (G.word y d k)]

/-- The terminal at the native values `u`, the sent weights `w` and cells `v`:
$\sum_k w_k\,V_k(r_3)$. -/
def term (y : Γ) (u : G.Native) (w : G.Term → F128) (v : G.Words) : F128 :=
  ∑ k, w k * G.wordAt y u v k

/-- The true weights $W_k(r)$ at the cycle point `r`. -/
def honestWeights (y : Γ) (r : Fin t → F128) (d : O.Data) : G.Term → F128 :=
  fun k => mleAt r (cycleTable t (G.weight y d k))

/-- **The terms of two gathers, as one gather**, the first gather's terms first. Rust joins the
M terms and the straddle scalars into one gather member this way.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::Gather::pairs` (lines 269-312) -/
def append (G₁ G₂ : CycleGather O Γ t) : CycleGather O Γ t where
  Term := G₁.Term ⊕ G₂.Term
  Native := G₁.Native × G₂.Native
  Words := G₁.Words × G₂.Words
  weight y d := Sum.elim (G₁.weight y d) (G₂.weight y d)
  word y d := Sum.elim (G₁.word y d) (G₂.word y d)
  wordAt y u v := Sum.elim (G₁.wordAt y u.1 v.1) (G₂.wordAt y u.2 v.2)
  honestNative y r d := (G₁.honestNative y r d, G₂.honestNative y r d)
  honestWords y r d := (G₁.honestWords y r d, G₂.honestWords y r d)
  wordAt_honest y r d
    | .inl k => G₁.wordAt_honest y r d k
    | .inr k => G₂.wordAt_honest y r d k

end CycleGather

/-- The output of the gather member: the input claims, the cycle point and the sent cells. -/
structure CycleGather.Out {O : OracleBundle} {Γ : Type} {t : ℕ} (G : CycleGather O Γ t) where
  /-- The input claims, passed on. -/
  state : Γ
  /-- The cycle point $r_3$. -/
  r₃ : Fin t → F128
  /-- The sent weights $W_k(r_3)$. -/
  weights : G.Term → F128
  /-- The sent cells. -/
  words : G.Words

namespace CycleGather

variable {O : OracleBundle} {Γ : Type} {t : ℕ} (G : CycleGather O Γ t)

/-- **The gather member** as a group of one member over the $t$ cycle rounds, of degree two,
not deferred, hosted on the native batch `N`. Its input claims are `inp x` for the pair `x` of
native and hosted input claims, its input claim is `claim (inp x)`, and its terminal reads the
native values `native s₀` from the values `s₀` that the native routers send, as Rust reads them
from `RouterCycleValues`. Its output claims say that the sent weights and cells are the true ones
at $r_3$.
`crates/binary-jolt-verifier/src/stages/router/cycles/shape.rs::CyclesShape::plan`
(lines 158-163) and `crates/binary-jolt-verifier/src/bitz/bridge/gather.rs:152-177` -/
def groupOn {NIn NOut Γ₁ : Type} (N : Batch O NIn NOut) (native : N.SentOut → G.Native)
    (inp : NIn × Γ₁ → Γ) (claim : Γ → F128) : HostedGroupOn N Γ₁ G.Out where
  Member := Unit
  rounds := t
  window _ := .full
  degree _ := 2
  degree_pos _ := by omega
  deferred := none
  SentOut := (G.Term → F128) × G.Words
  claim x _ := claim (inp x)
  term x _ s₀ c _ := G.term (inp x) (native s₀) c.1 c.2
  makeOutput x r _ c _ := ⟨inp x, r, c.1, c.2⟩
  summand x d _ := G.summand (inp x) d
  honestSent x r d := (G.honestWeights (inp x) r d, G.honestWords (inp x) r d)
  Pre x d := G.Holds (inp x) d (claim (inp x))
  Post o d := o.weights = G.honestWeights o.state o.r₃ d ∧ o.words = G.honestWords o.state o.r₃ d

/-- **The native values that the gather reads are true**: at the native routers' honest values,
and at sent values whose native output claims are true, `native` gives the true native values
`G.honestNative` at the gather's point. The points are those of the merged batch point `r`: the
native routers' points from its last `n` coordinates, the gather's point its last `t`. -/
structure ReadsNative {NIn NOut Γ₁ : Type} (N : Batch O NIn NOut) (native : N.SentOut → G.Native)
    (inp : NIn × Γ₁ → Γ) : Prop where
  /-- The native routers' honest values give the true native values. -/
  honest : ∀ (x : NIn × Γ₁) d (r : Fin (max N.rounds t) → F128), N.Pre x.1 d →
    native (N.honestSent x.1 (N.points x.1 ((MemberWindow.last _ (le_max_left _ t)).point r)) d) =
      G.honestNative (inp x) ((MemberWindow.last _ (le_max_right N.rounds _)).point r) d
  /-- True native output claims give the true native values. -/
  post : ∀ (x : NIn × Γ₁) d (r : Fin (max N.rounds t) → F128) β s₀ residual,
    N.Post (N.makeOutput x.1 (N.points x.1 ((MemberWindow.last _ (le_max_left _ t)).point r)) β
      s₀ residual) d →
    native s₀ = G.honestNative (inp x) ((MemberWindow.last _ (le_max_right N.rounds _)).point r) d

/-- **A native batch hosted with the gather member**, with the native side family moved to the
native rounds. -/
def stageOn {NIn NOut Γ₁ : Type} (N : Batch O NIn NOut) {ι : Type} (S : N.Side ι)
    (native : N.SentOut → G.Native) (inp : NIn × Γ₁ → Γ) (claim : Γ → F128) :
    Stage O (NIn × Γ₁) (NOut × G.Out) :=
  (hostExtendOn N (G.groupOn N native inp claim)).stageWithSide (hostExtendOnSide S)

end CycleGather

end BinaryJoltQed.Piop.Stages
