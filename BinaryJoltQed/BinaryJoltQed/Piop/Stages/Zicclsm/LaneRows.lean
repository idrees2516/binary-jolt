import BinaryJoltQed.Piop.Stages.Zicclsm.LaneQuiet
import BinaryJoltQed.Protocol.Constraints.Encoding

/-!
# The mask-2 lane relation from the vanishing lane residual

The first input claim of `ZicclsmNativePre` says that the field rows
$A[i,j]B[i,j]+C[i,j]$ of the mask-2 routed witness `zicclsmLaneWitness` vanish. This file turns
that into the Boolean lane relation of every cycle (`ZicclsmLaneRowsHold`), the premise that
`straddleCyclesQuiet_of_pre` needs.

Under Zicclsm the Variant router adds the crossing bit of the cycle and the two record counts to
control bit 3 of every variant (`Constraints.Run.crossingCorrection`), while the lane witness
keeps that control bit at zero. So on the routed columns the routed witness is the lane witness
plus one crossing term $\kappa\in\{0,1\}$ at column `crossingColumn`. The vanishing residual
forces $\kappa=0$: with $\kappa=1$ the routed witness is the lane witness with control bit 3 set
(`Lane.LaneWords.flipCrossing`), and the lane relation of those words fails, since it requires
the whole control residual to be zero. With $\kappa=0$ the coefficient encoding
(`laneResidual_eq_residual`) gives the lane relation itself. The record parity is therefore not
needed as a separate premise here: the residual already enforces it, as Rust's crossing toggle
does (`crates/binary-jolt-verifier/src/public/routes/builder.rs::Builder::collect`).

The routing identity itself, with the reading of the decoded records in place of a record list,
is the hypothesis `ZicclsmRoutedColumns` here. `Routing.column`
(`Constraints/Run/Proofs/Routes.lean`) proves it for the configured sources of a record list,
and `zicclsmRoutedColumns_of_pre` (`Zicclsm/RoutedColumns.lean`) applies it one cycle at a time
to prove `ZicclsmRoutedColumns` under `ZicclsmPre`.

## Main definitions

* `Lane.LaneWords.flipCrossing`: the lane words with control bit 3 toggled.
* `zicclsmLaneWordsAt`: the mask-2 lane words of a cycle for given base words.
* `ZicclsmRoutedColumns`: the mask-2 routing identity with one crossing term (a hypothesis
  here, proved under `ZicclsmPre` by `zicclsmRoutedColumns_of_pre`).

## Main statements

* `zicclsmLaneRowsHold_of_residual`: `ZicclsmLaneRowsHold` from the vanishing residual and
  `ZicclsmRoutedColumns`.
* `zicclsmLaneRowsHold_of_pre`, `straddleCyclesQuiet_of_routedColumns`: the same under
  `ZicclsmPre`, and the straddling-cycle condition from `ZicclsmPre` and the routing identity.
-/

noncomputable section

namespace BinaryJoltQed.Lane

/-- The lane words `w` with control bit 3 of the control residual toggled: the crossing control
bit (`crates/binary-jolt-arith/src/decode.rs::CrossingControl`), witness column 4. -/
def LaneWords.flipCrossing (w : LaneWords) : LaneWords :=
  { w with controlResidual := w.controlResidual ^^^ BitVec.twoPow 11 3 }

/-- Toggling the crossing control bit toggles witness column 4 and no other column. -/
theorem LaneWords.column_flipCrossing (w : LaneWords) (c : ℕ) :
    w.flipCrossing.witness.column c = (w.witness.column c ^^ decide (c = 4)) := by
  unfold Witness.column
  rcases Nat.lt_or_ge c 64 with h | h
  · have hdiv : c / 64 = 0 := Nat.div_eq_of_lt h
    have hmod : c % 64 = c := Nat.mod_eq_of_lt h
    rw [hdiv, hmod]
    simp only [Witness.word, LaneWords.witness, flipCrossing, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_xor,
      BitVec.getLsbD_twoPow, controlResidualColumn]
    have small : ∀ b : Bool, (BitVec.ofNat 64 b.toNat)[4] = false := fun b => by cases b <;> simp
    by_cases h4 : c = 4
    · subst h4
      simp [rightKeyBitColumn, lessThanColumn, small]
    · have h3 : decide (3 = c - 1) = false := decide_eq_false (by omega)
      simp only [h3, Bool.and_false, Bool.xor_false, decide_eq_false h4]
  · have hc : decide (c = 4) = false := decide_eq_false (by omega)
    rw [hc, Bool.xor_false]
    obtain ⟨n, hn⟩ : ∃ n, c / 64 = n + 1 := ⟨c / 64 - 1, by omega⟩
    rw [hn]
    rcases n with _ | _ | _ | _ | _ | _ | n <;> rfl

/-- **The lane relation rejects a set crossing control bit**: if column 4 of the witness of `w`
is clear, the witness with that bit set fails the lane rows, because `CycleRelation` requires
the control residual to be zero. -/
theorem LaneWords.not_holds_flipCrossing (w : LaneWords) (h : w.witness.column 4 = false) :
    ¬ Holds w.flipCrossing.witness := by
  intro holds
  have zero := ((holds_witness_iff _).mp holds).2.2.2.2.1
  have bit : w.controlResidual.getLsbD 3 = false := by
    have := h
    simp only [Witness.column, Witness.word, LaneWords.witness, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, controlResidualColumn] at this
    simpa using (by simpa [rightKeyBitColumn, lessThanColumn] using this : _ ∧ _).2
  have flipped := congrArg (fun x : BitVec 11 => x.getLsbD 3) zero
  simp only [flipCrossing, BitVec.getLsbD_xor, BitVec.getLsbD_twoPow, bit] at flipped
  simp at flipped

end BinaryJoltQed.Lane

namespace BinaryJoltQed.Piop.Stages

open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.Tables (ofBool)
open BinaryJoltQed.Bytecode (BaseWords)
open BinaryJoltQed.Verifier.Transcript (F128)
open Interactive (OracleBundle)

variable (adm : ZicclsmAdmitted)

/-- The mask-2 lane words of cycle `j` for base words `base`: the configured lane words of the
fetched row (`Constraints.Run.laneRow`) and the committed source parts (`laneParts`). Rust
assembles them per cycle in `crates/binary-jolt-arith/src/words/lane.rs::LaneWitness::compute`.
-/
def zicclsmLaneWordsAt (bits : adm.layout.BitTable) (base : BaseWords)
    (j : Fin (2 ^ adm.layout.logT)) : Lane.LaneWords :=
  Rv64i.Configured.laneWords zicclsmConfiguration adm.lowestAddress.toBitVec
    (Constraints.Run.laneRow zicclsmConfiguration bits adm.widths adm.pub j) base
    (laneParts bits adm.widths j)

/-- **The mask-2 routing identity with one crossing term**: at every cycle
there are base words `base` and a bit `crossing` such that the lane witness of
`zicclsmLaneWordsAt` has a clear crossing control bit, and on every routed column the mask-2
routed witness is that lane witness plus `crossing` at `crossingColumn`. Here `crossing` stands
for the crossing bit plus the two record counts that the Variant router adds there.
`Constraints.Run.Routing.column` proves this for the configured sources of a record list on
one-hot chunks with a stored fetched row, and `zicclsmRoutedColumns_of_pre`
(`Zicclsm/RoutedColumns.lean`) proves it for the reading of the decoded records under
`ZicclsmPre`. Rust routes the witness in
`crates/binary-jolt-verifier/src/public/routes.rs::RouteTensors::lane` (lines 461-474). -/
def ZicclsmRoutedColumns (bits : adm.layout.BitTable) (R : StraddleReading adm.layout) : Prop :=
  ∀ j : Fin (2 ^ adm.layout.logT), ∃ (base : BaseWords) (crossing : Bool),
    (zicclsmLaneWordsAt adm bits base j).witness.column Constraints.Run.crossingColumn = false ∧
    ∀ c, routedColumn c → zicclsmLaneWitness adm bits R c j =
      ofBool ((zicclsmLaneWordsAt adm bits base j).witness.column c.val) +
        if c.val = Constraints.Run.crossingColumn then ofBool crossing else 0

variable {adm}

/-- **The lane relation of every cycle from the vanishing mask-2 residual**: if the field rows of
the mask-2 routed witness vanish and the routing identity `ZicclsmRoutedColumns` holds, then
every cycle satisfies the lane relation (`ZicclsmLaneRowsHold`). The residual forces the crossing
term to zero, so no parity premise is needed. -/
theorem zicclsmLaneRowsHold_of_residual {bits : adm.layout.BitTable}
    {R : StraddleReading adm.layout} (routed : ZicclsmRoutedColumns adm bits R)
    (zero : ∀ i j, Tables.laneResidual Encoding.theta (zicclsmLaneWitness adm bits R) i j = 0) :
    ZicclsmLaneRowsHold adm bits := by
  intro j
  obtain ⟨base, crossing, clear, columns⟩ := routed j
  refine ⟨base, ?_⟩
  cases crossing with
  | false =>
    refine (Lane.holds_witness_iff _).mp fun i => ?_
    refine (laneResidual_eq_residual _ _ j (fun c hc => ?_) i).symm.trans (zero i j)
    rw [columns c hc]
    split_ifs <;> simp only [Tables.ofBool, Bool.false_eq_true, ↓reduceIte, add_zero] <;> rfl
  | true =>
    refine absurd (fun i => ?_) (Lane.LaneWords.not_holds_flipCrossing _ clear)
    refine (laneResidual_eq_residual _ _ j (fun c hc => ?_) i).symm.trans (zero i j)
    rw [columns c hc, Lane.LaneWords.column_flipCrossing]
    by_cases h : c.val = 4
    · have h' : c.val = Constraints.Run.crossingColumn := h
      rw [ite_eq_left h', h]
      rw [show (4 : ℕ) = Constraints.Run.crossingColumn from rfl, clear]
      simp [ofBool]
    · have h' : ¬ c.val = Constraints.Run.crossingColumn := h
      rw [ite_eq_right h', add_zero]
      simp [h]

variable {O : OracleBundle} (view : TableView adm.layout O)
  (bitsOf : O.Data → adm.layout.BitTable)

/-- **The lane relation of every cycle under the input claims of the Zicclsm PIOP** and the
routing identity for the reading of the decoded records. -/
theorem zicclsmLaneRowsHold_of_pre (d : O.Data) (pre : ZicclsmPre adm view bitsOf d)
    (routed : ZicclsmRoutedColumns adm (bitsOf d) (adm.readingOf (adm.straddleRowsOf view d))) :
    ZicclsmLaneRowsHold adm (bitsOf d) :=
  zicclsmLaneRowsHold_of_residual routed pre.1.1

/-- **No native store change at a straddling cycle under the input claims of the Zicclsm PIOP**
and the routing identity `ZicclsmRoutedColumns`. -/
theorem straddleCyclesQuiet_of_routedColumns (d : O.Data) (pre : ZicclsmPre adm view bitsOf d)
    (routed : ZicclsmRoutedColumns adm (bitsOf d) (adm.readingOf (adm.straddleRowsOf view d))) :
    StraddleCyclesQuiet adm (bitsOf d) :=
  straddleCyclesQuiet_of_pre view bitsOf d pre
    (zicclsmLaneRowsHold_of_pre view bitsOf d pre routed)

end BinaryJoltQed.Piop.Stages
