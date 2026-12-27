import BinaryJoltQed.Piop.Memory.Read.Defs.Pair
import BinaryJoltQed.Piop.Memory.Read.Proofs.Cube

/-!
# The reflected term of the pair batch on the Boolean cube

The registers member of the pair batch has a reflected term. Its four factors are the placement
indicator times $\mathrm{eq}(r_3, j)$, the partner selectors combined by $\gamma'$, the register
state at the bit point $p$, and the tag. Summed over the Boolean cube it gives
$\gamma' \cdot (\mathrm{Rs1Hi}, \mathrm{Rs2Hi}, \mathrm{RdHiPre})$, the true high reads
combined by $\gamma'$.

## Main statements

* `reflected_cube_sum`: the cube sum of the reflected term is $\gamma'$ times `trueHighReads`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Memory.Read

open Matrix BinaryJoltQed.Protocol BinaryJoltQed.Verifier.Transcript
open BinaryJoltQed.Protocol.EvalContext (mleAt)

/-- Moving the tag inside the register sum turns a selected state into a high read table. -/
private theorem tagged_reads {n : ℕ} (p : Fin 6 → F128) (r : Fin n → F128)
    (tag : Fin (2 ^ n) → F128) (selector : Fin 32 → Fin (2 ^ n) → F128)
    (state : Fin 32 → Fin 64 → Fin (2 ^ n) → F128) :
    twoPartValue p r (fun i j => ∑ k, tag j * selector (partnerRegister k) j * state k i j) =
      twoPartValue p r (highReadTable tag selector state) := by
  congr 1
  funext i j
  simp only [highReadTable, Finset.mul_sum, mul_assoc]

variable (config : ReadConfig) (bits : ReadBits config) (tag : Fin (2 ^ config.logT) → F128)
  (high : HighIncrements config.logT) (p : Fin 6 → F128) (r₃ : Fin config.logT → F128)
  (γHigh : Fin 3 → F128)

/-- **The reflected term sums to the high reads combined by $\gamma'$.** The product of the four
factors of `pairRegisterFactors`, summed over the Boolean cube, is
$\gamma'_1 \mathrm{Rs1Hi} + \gamma'_2 \mathrm{Rs2Hi} + \gamma'_3 \mathrm{RdHiPre}$ at
$(p, r_3)$, with the high reads of `trueHighReads`. The placement indicator keeps one copy of
each register and cycle. The tag and the partner selectors then form the high read tables.
`crates/binary-jolt-verifier/src/claims/registers_read_checking.rs::RegistersReadCheckingSymbolic` -/
theorem reflected_cube_sum :
    ∑ point : BooleanPoint config,
        pairRegisterFactors config bits tag high p r₃ γHigh 0 point *
          pairRegisterFactors config bits tag high p r₃ γHigh 1 point *
          pairRegisterFactors config bits tag high p r₃ γHigh 2 point *
          pairRegisterFactors config bits tag high p r₃ γHigh 3 point =
      γHigh ⬝ᵥ trueHighReads config bits tag high p r₃ := by
  let table := readFieldTable bits
  let state := pairRegisterState config bits high
  let first := Tables.rs1Ra config.widths table config.pub
  let second := Tables.rs2Ra config.widths table config.pub
  let destination := Tables.rdWa config.widths table config.pub
  let selector := fun k j => tag j *
    (γHigh 0 * first (partnerRegister k) j + γHigh 1 * second (partnerRegister k) j +
      γHigh 2 * destination (partnerRegister k) j)
  have placed := sum_register_cells config (fun k j =>
    Protocol.eq r₃ (Protocol.bits j) * selector k j * mleAt p (fun i => state k i j))
  refine Eq.trans ?_ (placed.trans ((read_sum p r₃ selector state).trans ?_))
  · refine Finset.sum_congr rfl fun point _ => ?_
    simp [pairRegisterFactors, selector, first, second, destination, state, table]
    ring
  · have regroup : (fun i j => ∑ k, selector k j * state k i j) = fun i j => ∑ k,
        (γHigh 0 * (tag j * first (partnerRegister k) j) +
          γHigh 1 * (tag j * second (partnerRegister k) j) +
          γHigh 2 * (tag j * destination (partnerRegister k) j)) * state k i j := by
      funext i j
      exact Finset.sum_congr rfl fun k _ => by simp only [selector]; ring
    refine (congrArg (twoPartValue p r₃) regroup).trans
      ((combined_reads p r₃ γHigh (fun k j => tag j * first (partnerRegister k) j)
        (fun k j => tag j * second (partnerRegister k) j)
        (fun k j => tag j * destination (partnerRegister k) j) state).trans ?_)
    rw [tagged_reads, tagged_reads, tagged_reads]
    simp only [trueHighReads, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, first, second,
      destination, state, table]
