import BinaryJoltQed.Exec.SparseIo
import BinaryJoltQed.Piop.KeyLink.Agreement
import BinaryJoltQed.Piop.Field
import BinaryJoltQed.Piop.Straddle.Defs.Columns
import BinaryJoltQed.Piop.Straddle.Projection
import BinaryJoltQed.Piop.VirtualOperands.Weight
import BinaryJoltQed.Records.PublicTiles.Mass
import BinaryJoltQed.Records.PublicTiles.Proofs.Rank

/-!
# The epoch-1 straddle key link

For each declared straddle family $P$ the cycle router draws two coefficients
$\alpha_K, \alpha_A$ and a record point $u_P$ of length $m_P$. Write $s(g) = [g < L]$ for the
live selector, $e(g) = \mathrm{eq}(u_P, g)\,s(g)$ and $W_P(j) = \sum_g e(g)\,[\sigma(g) = j]$.
The router's straddle member sums the trace side and the record members sum the record side of

$$\sum_j W_P(j)\,\big(\alpha_K C(j) + \alpha_A \mathrm{lift}_b(\mathrm{addr}(j))\big)
  = \sum_g e(g)\,\big(\alpha_K c_k + \alpha_A(\mathrm{lift}_b(8A) + \mathrm{lift}_b(o))\big),$$

where $C(j)$ is the kind code of cycle $j$'s access, $(k, o)$ is the public class of rank $g$
and $A$ is its committed base word. The link fixes, for every live record, its cycle's kind code
and relative byte address (`keyLink_agrees`, `tableKey_agrees`). The value of the access is
bound separately, by the value check before slot routing.

Coverage ties the records to the straddling cycles: each family's count table
$\mathrm{Cnt}_P(j) = \sum_{g < L} [\sigma(g) = j]$ enters the Variant router, whose constraints
force $\mathrm{Str}(j) + \sum_P \mathrm{Cnt}_P(j) = 0$ at every cycle. In characteristic two this
fixes the parity of the number of records at each cycle (`coverage_parity`).

A family of capacity one has $m_P = 0$: its record point is empty and the link has no
record-coordinate rounds. When it has one live record, the equality weight of rank $0$ is $1$
and the key link is a single linear equation in $(\alpha_K, \alpha_A)$
(`keyLinkAt_of_logRecords_eq_zero`). A capacity of one also admits zero live records, a case that
lemma does not cover.

Every definition here other than the four table abbreviations is an alias of the shared one in
`BinaryJoltQed.Piop.KeyLink`, and so are the theorems other than the capacity-one lemma.

## Main definitions

* `KeyCoefficients`: the two link coefficients.
* `keyCycleSum`, `keyRecordSum`, `KeyLinkAt`: the two sides of the key link over a ring.
* `countTable`, `coverCount`, `CoverageHolds`: the live counts and the coverage identity.
* `KeyCycle`, `KeyAgrees`: the trace's key words at a cycle and agreement with a record.
* `tableRecords`, `tablePair`, `tableCode`, `tableAddress`, `TableKeyLinkAt`: the key link of a
  decoded straddle table.

## Main statements

* `keyLink_agrees`: the key link at every draw gives rankwise agreement.
* `tableKey_agrees`: the same for a decoded table, in terms of the key words.
* `coverage_parity`, `covered_of_straddling`: what the coverage identity says per cycle.
* `keyLinkAt_of_logRecords_eq_zero`: the key link of a table of capacity one.
-/

namespace BinaryJoltQed.Piop.Stages.Zicclsm

open scoped BigOperators
open BinaryJoltQed.Bytecode
open BinaryJoltQed.Protocol (lift)
open BinaryJoltQed.Records.PublicTiles (Census cubeWeight)
open BinaryJoltQed.Piop.VirtualOperands (RecordTable)
open BinaryJoltQed.Piop.Reduce.Ports (StraddlePair)
open BinaryJoltQed.Piop.Straddle (Family Table kindCodeField kindCode boolF)
open BinaryJoltQed.Verifier.Transcript (F128)

export BinaryJoltQed.Piop.KeyLink (KeyCoefficients KeyCoefficients.mk KeyCoefficients.ofVector
  KeyCoefficients.combine rankPoint pushWeight countTable keyCycleSum keyRecordSum KeyLinkAt
  coverCount CoverageHolds KeyCycle KeyAgrees TableKeyLinkAt cubeWeight_rankPoint keyLink_agrees
  coverage_parity covered_of_straddling tableKey_agrees)

section Ring

variable {F : Type} [CommRing F]

/-- **The key link at capacity one.** A table with record dimension zero and one live record
reads an empty record point. Its key link is the single equation between the trace key at the
record's cycle and the record key, at every draw of the coefficients. -/
theorem keyLinkAt_of_logRecords_eq_zero (logT : ℕ) (T : RecordTable)
    {traceCode traceAddress recordCode recordAddress : ℕ → F}
    (zero : T.logRecords = 0) (one : T.live = 1) (inside : T.pointer 0 < 2 ^ logT)
    (α : KeyCoefficients F) (u : Fin T.logRecords → F) :
    KeyLinkAt logT T traceCode traceAddress recordCode recordAddress α u ↔
      α.combine (traceCode (T.pointer 0)) (traceAddress (T.pointer 0)) =
        α.combine (recordCode 0) (recordAddress 0) := by
  have weight : cubeWeight u 0 = 1 := Finset.prod_eq_one fun k _ => by
    simp only [Nat.zero_testBit, Bool.false_eq_true, ite_false]
    exact absurd k.isLt (by omega)
  simp only [KeyLinkAt, keyCycleSum, keyRecordSum, pushWeight, RecordTable.push, one,
    Finset.sum_range_one, weight, one_mul, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_range, inside, ite_true]

end Ring

/-! ## The key link of a decoded table -/

variable {family : Family}

/-- The record table of a decoded straddle table (`Straddle.Table.records`). -/
abbrev tableRecords (table : Table family) : RecordTable :=
  table.records

/-- The public class of rank `g`, absent off the live prefix (`Straddle.Table.pairAt`). -/
abbrev tablePair (table : Table family) (g : ℕ) : Option StraddlePair :=
  table.pairAt g

/-- The record-side code of rank `g` (`Straddle.Table.recordCode`).
`crates/binary-jolt-verifier/src/stages/reduce/ports/straddle.rs::kind_projection` -/
abbrev tableCode (table : Table family) (g : ℕ) : F128 :=
  table.recordCode g

/-- The record-side lifted address of rank `g` at the bit point `b`
(`Straddle.Table.recordAddress`).
`crates/binary-jolt-verifier/src/stages/reduce/ports/straddle/members.rs:67-76` -/
abbrev tableAddress (table : Table family) (b : Fin 6 → F128) (g : ℕ) : F128 :=
  table.recordAddress b g

end BinaryJoltQed.Piop.Stages.Zicclsm
