import BinaryJoltQed.Piop.Composition.Full.Spine.Bigint.RecordPhase
import BinaryJoltQed.Piop.Integer.Bridge.Defs.Reduction

/-!
# The Xbigint increment read of the committed columns

After the record phase the verifier draws one coefficient $\gamma$ and adds the column claim of
the increment that the cycle stage sent
(`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles`, `:746`,
`increment_claim`). The claim reads the 64 increment columns `INC_COLUMNS` of the committed `Bits`
table at the word-bit point $r_{\mathrm{bit}}$ and the cycle point $r_3$: its support puts weight
$\gamma\, \mathrm{eq}(r_{\mathrm{bit}}, y)$ on column $y < 64$ and its value is $\gamma$ times the
sent increment (`crates/binary-jolt-verifier/src/bitz/bridge/reads.rs::ReadPlan::column_claim`, its
`Read::Inc` arm). The bits reduction then checks it against the committed cells, merged with the
other column claims.

This file names the true value of that read, $\mathrm{inc}^* = \sum_j \mathrm{eq}(r_3, j)
\sum_{y < 64} \mathrm{eq}(r_{\mathrm{bit}}, y)\, \mathrm{Bits}(y, j)$, and states the record
phase's certificate at it.

## Main definitions

* `incrementColumns`: the true increment read of the committed cells.

## Main statements

* `incrementClaim_holds_iff`: the increment's column claim holds on the committed cells exactly
  when $\gamma \cdot \mathrm{inc} = \gamma \cdot \mathrm{inc}^*$.
* `records_checkedAt_increment`: the record phase and the increment read are certified at the
  ledger's rows, from a true increment read to the column claim at the drawn coefficient.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Spine.BigintParts

open Interactive Verifier.Transcript
open Router.Slots (Checked)
open Integer (multilinearAt)
open Integer.Bridge (wordBits PointerLayout BridgeRead bridgeColumnClaim)
open BinaryJoltQed.Piop.Bigint (RecordReduction GatherDraws recordCoordinates RecordInputsTrue
  RecordInputsClose)
open Ledger.Epoch1 (coordinates)

variable {O : OracleBundle} {R : Type} {logT logRecords : ℕ}

/-- **A trace cell of the committed `Bits` table** as a field element: column $y < 256$ of sheet
zero at cycle $j$. The trace columns occupy sheet zero of the commitment.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family.rs::TensorRead::lifted` -/
def traceBit (layout : PointerLayout O logT logRecords) (data : O.Data) (cycle : Fin (2 ^ logT))
    (column : Fin 256) : F128 :=
  if layout.cell data cycle (Fin.castLE (Nat.le_mul_of_pos_right 256 (Nat.two_pow_pos _)) column)
  then 1 else 0

/-- **The true increment read**: the increment columns of the committed `Bits` table at the
word-bit point and the cycle point,
$\sum_j \mathrm{eq}(r_3, j) \sum_y w_y\, \mathrm{Bits}(y, j)$ with
$w_y = \mathrm{eq}(r_{\mathrm{bit}}, y)$ for $y < 64$ and zero for the other columns.

How to read it: `layout` gives the committed cells. Every class's pointer layout reads the same
commitment, so any of them serves. `BridgeRead.weight` of `BridgeRead.increment` is $w_y$.
`crates/binary-jolt-verifier/src/bitz/bridge/reads.rs::ReadPlan::column_claim`
(its `Read::Inc` arm),
`crates/binary-jolt-verifier/src/bitz/bridge/reads.rs::INC_COLUMNS` -/
def incrementColumns (layout : PointerLayout O logT logRecords) (data : O.Data)
    (bitPoint : Fin wordBits → F128) (cycle : Fin logT → F128) : F128 :=
  multilinearAt cycle fun j =>
    ∑ y : Fin 256, BridgeRead.weight bitPoint y .increment * traceBit layout data j y

/-- **The increment's column claim holds on the committed cells exactly when the column claim
of the record phase's certificate holds.** Rust's claim for the one increment read has support
$\gamma w_y$ and value $\gamma \cdot \mathrm{inc}$ (`bridgeColumnClaim`). Its sum over the
committed cells at the cycle point is $\gamma \cdot \mathrm{inc}^*$, so the claim holds iff
$\gamma \cdot \mathrm{inc} = \gamma \cdot \mathrm{inc}^*$, the end claim of
`incrementRead_checked`.
`crates/binary-jolt-verifier/src/bitz/bridge/reads.rs::ReadPlan::column_claim`,
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::increment_claim` -/
theorem incrementClaim_holds_iff (layout : PointerLayout O logT logRecords) (data : O.Data)
    (bitPoint : Fin wordBits → F128) (cycle : Fin logT → F128) (gamma inc : F128) :
    (∀ claim ∈ bridgeColumnClaim ![BridgeRead.increment] bitPoint ![gamma] ![inc],
      claim.value = multilinearAt cycle fun j =>
        ∑ y, claim.columnWeight y * traceBit layout data j y) ↔
      gamma * inc = gamma * incrementColumns layout data bitPoint cycle := by
  have sum : (multilinearAt cycle fun j => ∑ y : Fin 256,
      (gamma * BridgeRead.weight bitPoint y .increment) * traceBit layout data j y) =
        gamma * incrementColumns layout data bitPoint cycle := by
    simp only [incrementColumns, multilinearAt, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have claim : bridgeColumnClaim ![BridgeRead.increment] bitPoint ![gamma] ![inc] =
      some ⟨fun y => gamma * BridgeRead.weight bitPoint y .increment, gamma * inc⟩ := by
    unfold bridgeColumnClaim
    rw [ite_eq_right_of_eq_false _ _ (eq_false Nat.one_ne_zero)]
    simp only [Integer.Bridge.columnValue, Fin.sum_univ_one, Matrix.cons_val_fin_one]
  rw [claim]
  simp only [Option.mem_def, Option.some.injEq, forall_eq']
  rw [sum]

variable {n : ℕ} {T : Type}

/-- **The record phase and the increment read are certified at the ledger's rows, at the true
increment read.** This is `records_checkedAt_rows` with the true increment $\mathrm{inc}^*$ of
the committed columns (`incrementColumns`). The end claim's second part is the increment's
column claim at the drawn coefficient (`incrementClaim_holds_iff`).

How to read it: `layout` gives the committed cells, and `cycle` is the cycle stage's point
$r_3$, at which the bits reduction checks the column claim. The other inputs and the premises
`hD` and `hClasses` are those of `records_checkedAt_rows`.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles`, `:743`
(`RegisteredBigint::prepare`) and `:746` (`increment_claim`) -/
theorem records_checkedAt_increment (records : Ledger.Full.BigintRecords)
    (classes : Fin n → RecordReduction O) (gathers : ∀ j, GatherDraws (classes j))
    (bitPoint : Fin wordBits → F128) (cycles : ∀ j, Fin (classes j).logT → F128)
    (data : O.Data) (pushed : Fin 2 → Fin n → F128) (counts : Fin n → F128)
    (layout : PointerLayout O logT logRecords) (cycle : Fin logT → F128) (inc : F128)
    (shapeOk : Bool) (after : (Fin (recordCoordinates classes) → F128) → (Fin 1 → F128) → T)
    (r : R) (hD : coordinates records.recordGroups = recordCoordinates classes)
    (hClasses : n ≠ 0) :
    Checked ((recordsExchange (O := O) (R := R) _ shapeOk after).protocol r) data
      (RecordInputsTrue classes gathers bitPoint cycles data pushed counts ∧
        inc = incrementColumns layout data bitPoint cycle)
      (fun out _ => RecordInputsClose classes gathers bitPoint cycles data pushed counts out.1.1 ∧
        out.1.2 0 * inc = out.1.2 0 * incrementColumns layout data bitPoint cycle)
      (ledgerError records.recordEvents (bigintRecordsProtocolSpec (recordCoordinates classes)))
    :=
  records_checkedAt_rows records classes gathers bitPoint cycles data pushed counts inc _ shapeOk
    after r hD hClasses

end BinaryJoltQed.Piop.Composition.Full.Spine.BigintParts
