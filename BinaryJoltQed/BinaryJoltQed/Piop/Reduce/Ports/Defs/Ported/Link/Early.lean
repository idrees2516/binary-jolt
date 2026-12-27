import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.Link.Address

/-!
# The early Keccak link members of the bytecode host

When the program calls Keccak, the host of `memory.bytecode` starts with the early link members
of every Keccak partition. This file states those members as hosted claims.

## What Rust does

Each partition has five early members, in this order: `LinkWeights`, `LinkCount`, `LinkTable`,
`OneHot` and `GroupFlags`
(`crates/binary-jolt-verifier/src/stages/link/keccak_port/link/members.rs::members`).
Each is a record check over the partition's record bits, with no slot bits. Its summand is a
sum of products. A factor is the equality column $\mathrm{eq}(r_{\rm link}, x)$ or one early
output column.

*Outputs.* The early outputs of a partition are, in wire order, the two flags $Fl_0, Fl_1$, the
cycle reads, the mirrored reads and the padding pieces
(`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::link_outputs`).
The prover sends them once per partition, as the partition's span in the bytecode batch
(`crates/binary-jolt-verifier/src/stages/link/keccak/framework.rs::EarlyMembers::senders`,
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::Partition::terminal`).
`GroupFlags` sends all of them as its output claims. The other four members send nothing
(`members.rs::output_claims`).

*Terminals.* Every member's terminal reads its output columns from that one vector
(`LinkCheck::terminal`,
`crates/binary-jolt-verifier/src/stages/link/keccak_port/link/members.rs:326`). So the first four
members read the block of `GroupFlags`, the partition's fifth member. `GroupFlags` reads its
own block.

*Order in the host.* The early members of all partitions come first in the host, partition by
partition (`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`). So the members of
partition `p` sit at indices `5p` to `5p + 4`.

## How the Lean reads it

An `EarlyPartition` holds the draws, the inputs and the honest output columns of one partition.
`EarlyPartition.claims start` lists its five hosted claims. The partition's first member has
host index `start`, so its `GroupFlags` member has index `start + 4`. `earlyClaims` lists the
members of every partition from index zero.

Rust deduplicates the columns of a member and indexes them by position. Here a factor names its
column directly, which gives the same products. The `OneHot` products come from Rust's
`mirror_terms`; the model takes them as given.

## Main definitions

* `EarlyColumn`, `EarlyTerm`: a factor column and a product of an early member.
* `EarlyPartition`: the data of one partition's early members.
* `EarlyPartition.readingClaim`, `EarlyPartition.groupFlagsClaim`: the two kinds of member.
* `EarlyPartition.claims`, `earlyClaims`: the members of one partition and of all partitions.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript MvPolynomial
open BinaryJoltQed.Piop.Hosted (HostedMember HostView)

variable {O : OracleBundle}

/-- **A factor column of an early member**: the equality column, or one early output.

Read `output o` as the output at position `o` of the partition's wire order.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/link/members.rs::LinkColumn` -/
inductive EarlyColumn (wire : ℕ) where
  /-- The equality column $\mathrm{eq}(r_{\rm link}, x)$ over the record bits. -/
  | equality
  /-- The early output at position `index` of the wire order. -/
  | output (index : Fin wire)

/-- **One product of an early member**: a coefficient times the product of its factor columns.

`crates/binary-jolt-verifier/src/stages/link/record.rs::ProductTerm` -/
structure EarlyTerm (wire : ℕ) where
  /-- The product's coefficient. -/
  coefficient : F128
  /-- The product's factor columns, in order. -/
  factors : List (EarlyColumn wire)

/-- **The early link members of one Keccak partition**: its draws, its inputs and its honest
output columns.

How to read the fields. `wire` counts the early outputs. `flag f` is the wire position of
$Fl_f$. Each entry of `paths` lists the wire positions of one cycle path's reads. `column data o`
is the honest record column of output `o`. The draws $\rho_0, \rho_1$, the prefix coefficient
and the lane come from the Keccak record phase and the router's flag link.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::KeccakPortLinkDraw`,
`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::early_members` -/
structure EarlyPartition (O : OracleBundle) where
  /-- The number of record bits of the partition. -/
  recordBits : ℕ
  /-- The number of early outputs. -/
  wire : ℕ
  /-- The wire position of each flag $Fl_f$. -/
  flag : Fin 2 → Fin wire
  /-- The cycle paths: the wire positions of each path's cycle reads. -/
  paths : List (List (Fin wire))
  /-- The products of `OneHot`, built by Rust's `mirror_terms`. -/
  oneHotTerms : List (EarlyTerm wire)
  /-- The record point $r_{\rm link}$ of the router's flag link. -/
  linkPoint : Fin recordBits → F128
  /-- The flag coefficients $\rho_0, \rho_1$. -/
  rho : Fin 2 → F128
  /-- The prefix coefficient of `GroupFlags`. -/
  prefixCoefficient : F128
  /-- The flag link's lane value. -/
  lane : F128
  /-- The honest record column of each early output. -/
  column : O.Data → Fin wire → Vertex recordBits → F128
  /-- The two weight values that `LinkWeights` combines with $\rho_0, \rho_1$. -/
  weightInputs : Fin 2 → F128
  /-- The count that `LinkCount` claims. -/
  count : F128
  /-- The router's link value $z_{\rm link}$. -/
  linkValue : F128
  /-- The bound address that the prover sends after the draws. -/
  address : F128

namespace EarlyPartition

variable (P : EarlyPartition O)

/-- **The products of `LinkWeights`**: $\rho_f \cdot \mathrm{eq} \cdot Fl_f \cdot \pi$, for each
flag `f` and each cycle path $\pi$.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/link/members.rs::members` -/
def weightsTerms : List (EarlyTerm P.wire) :=
  [0, 1].flatMap fun f : Fin 2 => P.paths.map fun path =>
    ⟨P.rho f, .equality :: .output (P.flag f) :: path.map .output⟩

/-- **The products of `LinkCount`**: $Fl_f \cdot \pi$, for each flag and each cycle path. It has
no equality column.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/link/members.rs::members` -/
def countTerms : List (EarlyTerm P.wire) :=
  [0, 1].flatMap fun f : Fin 2 => P.paths.map fun path =>
    ⟨1, .output (P.flag f) :: path.map .output⟩

/-- **The products of `LinkTable`**: $\lambda \cdot \mathrm{eq} \cdot Fl_f$ for each flag, where
$\lambda$ is the lane.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/link/members.rs::members` -/
def tableTerms : List (EarlyTerm P.wire) :=
  [0, 1].map fun f : Fin 2 => ⟨P.lane, [.equality, .output (P.flag f)]⟩

/-- **The product of `GroupFlags`**: $p \cdot \mathrm{eq} \cdot Fl_1 \cdot Fl_0$, with $p$ the
prefix coefficient.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/link/members.rs::members` -/
def groupFlagsTerms : List (EarlyTerm P.wire) :=
  [⟨P.prefixCoefficient, [.equality, .output (P.flag 1), .output (P.flag 0)]⟩]

/-- **A factor column as a polynomial** over the record bits: the equality polynomial at
$r_{\rm link}$, or the honest output column. -/
def columnPolynomial (data : O.Data) : EarlyColumn P.wire → MvPolynomial (Fin P.recordBits) F128
  | .equality => equalityPolynomial P.linkPoint
  | .output o => recordColumn (P.column data o)

/-- **The summand of a member** with products `terms`: the sum of its products. -/
def termsSummand (terms : List (EarlyTerm P.wire)) (data : O.Data) :
    MvPolynomial (Fin P.recordBits) F128 :=
  (terms.map fun t => C t.coefficient * (t.factors.map (P.columnPolynomial data)).prod).sum

/-- **A factor column's value at the terminal.** The equality column is computed from the point.
An output column is read with `read`. -/
def columnValue (read : Fin P.wire → F128) (point : Fin P.recordBits → F128) :
    EarlyColumn P.wire → F128
  | .equality => eval point (equalityPolynomial P.linkPoint)
  | .output o => read o

/-- **The terminal of a member** with products `terms`: the sum of its products, with output
values from `read`.

`crates/binary-jolt-verifier/src/stages/link/record.rs::RecordCheck::evaluate` -/
def termsValue (terms : List (EarlyTerm P.wire)) (read : Fin P.wire → F128)
    (point : Fin P.recordBits → F128) : F128 :=
  (terms.map fun t => t.coefficient * (t.factors.map (P.columnValue read point)).prod).sum

/-- **The honest early outputs** at a record point: each output column at that point. -/
def honestOutputs (data : O.Data) (point : Fin P.recordBits → F128) (o : Fin P.wire) : F128 :=
  eval point (recordColumn (P.column data o))

end EarlyPartition

/-- **The round degree of an early member**: the largest factor count of a product, and at least
one. Every column is a call column, so every round has this degree.

`crates/binary-jolt-verifier/src/stages/link/record.rs::RecordCheck::degrees` -/
def earlyDegree {wire : ℕ} (terms : List (EarlyTerm wire)) : ℕ :=
  (terms.map fun t => t.factors.length).foldr max 1

/-- The round degree of an early member is positive. -/
theorem earlyDegree_pos {wire : ℕ} (terms : List (EarlyTerm wire)) : 0 < earlyDegree terms := by
  suffices positive : ∀ degrees : List ℕ, 0 < degrees.foldr max 1 from positive _
  intro degrees
  induction degrees with
  | nil => simp
  | cons a rest ih => exact lt_of_lt_of_le ih (le_max_right _ _)

namespace EarlyPartition

variable (P : EarlyPartition O)

/-- A factor column has degree at most one in every record bit. -/
theorem degreeOf_columnPolynomial_le (data : O.Data) (column : EarlyColumn P.wire)
    (round : Fin P.recordBits) : (P.columnPolynomial data column).degreeOf round ≤ 1 := by
  cases column with
  | equality => exact degreeOf_equality_le _ round
  | output o => exact degreeOf_recordColumn_le _ round

/-- **A member's summand fits its round degree.** -/
theorem degreeOf_termsSummand_le (terms : List (EarlyTerm P.wire)) (data : O.Data)
    (round : Fin P.recordBits) : (P.termsSummand terms data).degreeOf round ≤ earlyDegree terms := by
  unfold termsSummand earlyDegree
  refine degreeOf_list_sum_le_foldr _ _ (fun t : EarlyTerm P.wire => t.factors.length)
    fun t _ => ?_
  have product := degreeOf_list_prod_le (i := round) (t.factors.map (P.columnPolynomial data))
    fun p listed => by
      obtain ⟨column, -, rfl⟩ := List.mem_map.1 listed
      exact P.degreeOf_columnPolynomial_le data column round
  rw [List.length_map] at product
  have bound := degreeOf_mul_le_of (degreeOf_C t.coefficient round).le product
  omega

/-- **The shape of an early member** with products `terms` that sends `outputCount` outputs.
Its window is the record bits, each round of degree `earlyDegree terms`. It does not defer. -/
def termsShape (terms : List (EarlyTerm P.wire)) (outputCount : ℕ) : Hosted.MemberShape where
  windowLength := P.recordBits
  degrees _ := earlyDegree terms
  degrees_pos _ := earlyDegree_pos terms
  outputCount := outputCount
  defers := false

/-- **An early member that reads the `GroupFlags` block.** It sends no outputs. Its terminal
reads output `o` at position `o` of the block of member `flagsIndex`, the partition's
`GroupFlags` member.

`LinkCheck::terminal`,
`crates/binary-jolt-verifier/src/stages/link/keccak_port/link/members.rs:326` -/
def readingClaim (terms : List (EarlyTerm P.wire)) (target : F128) (flagsIndex : ℕ) :
    HostedClaim O where
  shape := P.termsShape terms 0
  member :=
    { summand := P.termsSummand terms
      degreeOf_summand_le := P.degreeOf_termsSummand_le terms
      outputs := fun _ _ i => i.elim0
      expectedFinalClaim := fun view =>
        P.termsValue terms (fun o => (view.memberOutputs.getD flagsIndex []).getD o 0)
          view.windowPoint }
  target := target

/-- **The `GroupFlags` member.** It sends every early output and its terminal reads its own
outputs. Its claimed sum is zero.

`link/members.rs::LinkCheck::output_claims` -/
def groupFlagsClaim : HostedClaim O where
  shape := P.termsShape P.groupFlagsTerms P.wire
  member :=
    { summand := P.termsSummand P.groupFlagsTerms
      degreeOf_summand_le := P.degreeOf_termsSummand_le P.groupFlagsTerms
      outputs := P.honestOutputs
      expectedFinalClaim := fun view =>
        P.termsValue P.groupFlagsTerms view.ownOutputs view.windowPoint }
  target := 0

/-- **The five early members of a partition**, in Rust's order. The first has host index
`start`, so `GroupFlags` has index `start + 4`.

The targets follow Rust's input terms: $\rho_0 a + \rho_1 b$ for `LinkWeights`, the count for
`LinkCount`, $z_{\rm link}$ plus the address for `LinkTable`, and zero for `OneHot`.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::input_terms` -/
def claims (start : ℕ) : List (HostedClaim O) :=
  [P.readingClaim P.weightsTerms (P.rho 0 * P.weightInputs 0 + P.rho 1 * P.weightInputs 1)
      (start + 4),
    P.readingClaim P.countTerms P.count (start + 4),
    P.readingClaim P.tableTerms (P.linkValue + P.address) (start + 4),
    P.readingClaim P.oneHotTerms 0 (start + 4),
    P.groupFlagsClaim]

end EarlyPartition

/-- **The early members of a list of partitions**, partition by partition, with the first
member at host index `start`. -/
def earlyClaimsFrom : ℕ → List (EarlyPartition O) → List (HostedClaim O)
  | _, [] => []
  | start, P :: rest => P.claims start ++ earlyClaimsFrom (start + 5) rest

/-- **The early members of the bytecode host.** They come first in the host, so the first
member has index zero.

`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
def earlyClaims (partitions : List (EarlyPartition O)) : List (HostedClaim O) :=
  earlyClaimsFrom 0 partitions

end BinaryJoltQed.Piop.Reduce.Ports.Ported
