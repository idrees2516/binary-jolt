import BinaryJoltQed.Piop.Binary.Defs.Sound
import BinaryJoltQed.Piop.Binary.Proofs.Gather
import BinaryJoltQed.Piop.Straddle.Proofs.ValueCheck.Zippel
import BinaryJoltQed.Ext.Gf128.Proofs.Multiply
import BinaryJoltQed.Ext.Zbc

/-!
# Soundness of the binary component, one challenge at a time

**Completeness** is `binary_complete` in `Proofs/Canonical.lean`. It runs through the record
reduction that the verifier runs (`BinaryView.canonicalRecords`).

**Soundness, one challenge at a time.** When a claim is false, each challenge makes the false
claim pass only on a small set.

* A record that breaks its product equation survives the zero-check point on at most
  $m q^{m-1}$ of the $q^m$ points (`card_zeroCheckBad_le`).
* A false gather claim survives on at most $q^4$ of the $q^5$ coefficient vectors
  (`BinaryView.card_gatherBad_le`).
* A false pushed weight, count or certificate survives the record draw with probability at most
  $(m + 1)/q$ (`RecordReduction.reduce_round_by_round_sound`). That theorem is stated over the
  record member as Rust runs it, with the digit reads and the mirror certificate.
* A false membership survives the membership point with probability at most $m/q$
  (`BinaryView.card_membershipBad_le`).

The product rounds add $3/q$ each through the host batch. `binaryError` adds the five draws.

**The field equation is the carry-less equation.** Rust checks $a b + v + h = 0$ in
$\mathbb{F}_{2^{128}}$. The carry-less record relation is stated over `BitVec 128`. Two words
have a product of degree at most 126, so the field never reduces it. So the field product of
two words is their carry-less product (`ofBitVec_product`), and the field equation holds exactly
when the bit equation does (`product_eq_xor_iff`).
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive Verifier.Transcript Piop.Hosted
open Integer (cubeWeight multilinearAt)
open Integer.Bridge (wordBits)
open VirtualOperands (SourceId)
open Records.PublicTiles (prefixSum)
open BF128Ghash Polynomial

variable {O : OracleBundle}

/-! ## The carry-less bridge -/

/-- **The carry-less product as a polynomial**: the polynomial of the 128-bit carry-less
product of two words is the product of their polynomials. -/
theorem toPoly_product (a b : Rv64i.Word) :
    toPoly (Full.Zbc.product a b) = toPoly (a.setWidth 128) * toPoly (b.setWidth 128) := by
  have hA : (a.setWidth 128).toNat < 2 ^ 64 := by
    rw [BitVec.toNat_setWidth]
    exact lt_of_le_of_lt (Nat.mod_le _ _) a.isLt
  have hFold : ∀ n, n ≤ 64 → toPoly ((List.range n).foldl
      (fun acc bit => if b.getLsbD bit then acc ^^^ (a.setWidth 128 <<< bit) else acc) 0) =
      ∑ bit ∈ Finset.range n,
        if b.getLsbD bit then toPoly (a.setWidth 128) * X ^ bit else 0 := by
    intro n
    induction n with
    | zero => intro _; exact toPoly_zero_eq_zero
    | succ n ih =>
      intro hn
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Finset.sum_range_succ, ← ih (by omega)]
      split_ifs
      · rw [toPoly_xor, toPoly_shiftLeft_no_overflow _ hA (by omega)]
      · rw [_root_.add_zero]
  have hB : toPoly (b.setWidth 128) =
      ∑ bit ∈ Finset.range 64, if b.getLsbD bit then (X : (ZMod 2)[X]) ^ bit else 0 := by
    rw [show b.setWidth 128 = BinaryField.zeroExtendTo (w := 128) b from rfl,
      BinaryField.toPoly_zeroExtendTo b (by omega), toPoly,
      ← Fin.sum_univ_eq_sum_range (fun bit => if b.getLsbD bit then (X : (ZMod 2)[X]) ^ bit else 0)]
    rfl
  rw [Full.Zbc.product, hFold 64 le_rfl, hB, Finset.mul_sum]
  refine Finset.sum_congr rfl fun bit _ => ?_
  split_ifs <;> simp

/-- **The field product of two words is their carry-less product.** Read the words as field
elements through the polynomial basis. Their field product is the reading of the carry-less
product, since its degree is at most 126 and the field never reduces it.
`crates/binary-jolt-isa/src/binary_multiply.rs::carryless_product` -/
theorem ofBitVec_product (a b : Rv64i.Word) :
    ofBitVec (Full.Zbc.product a b) = ofBitVec (a.setWidth 128) * ofBitVec (b.setWidth 128) := by
  apply eq_of_toQuot_eq
  rw [toQuot_mul]
  simp only [toQuot, toBitVec_ofBitVec, toPoly_product, map_mul]

/-- **The field equation is the bit equation.** The carry-less product of `a` and `b` is
`c XOR d` exactly when $a b + c + d = 0$ in the field. The carry-less record relation has the
left form, with `c` the shifted output word and `d` the packed word $h$. Rust checks the right
form.
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::terminal` -/
theorem product_eq_xor_iff (a b : Rv64i.Word) (c d : BitVec 128) :
    Full.Zbc.product a b = c ^^^ d ↔
      ofBitVec (a.setWidth 128) * ofBitVec (b.setWidth 128) + ofBitVec c + ofBitVec d = 0 := by
  rw [add_assoc, add_eq_zero_iff_eq_neg, CharTwo.neg_eq, ← ofBitVec_product, ← Ext.Gf128.ofBitVec_xor]
  constructor
  · intro h
    rw [h]
  · intro h
    simpa using congrArg ConcreteBF128Ghash.toBitVec h

namespace BinaryView

variable (view : BinaryView O)

/-! ## Soundness of each challenge -/

/-- **A broken product equation survives the zero-check point rarely.** If some record slot
breaks its product equation, the zero-check sum is zero on at most $m q^{m-1}$ of the $q^m$
points $\tau$. So a false input claim of zero passes with probability at most $m/q$. -/
theorem card_zeroCheckBad_le (data : O.Data) (hFalse : ¬ view.RolesHold data) :
    (Finset.univ.filter fun tau : Fin view.logRecords → F128 =>
      cubeSum (productPolynomial view tau data) = 0).card ≤
      view.logRecords * Fintype.card F128 ^ (view.logRecords - 1) := by
  obtain ⟨record, hLt, hNe⟩ : ∃ record < 2 ^ view.logRecords, view.residual data record ≠ 0 :=
    Classical.byContradiction fun h => hFalse fun record hr =>
      Classical.byContradiction fun hne => h ⟨record, hr, hne⟩
  have hEq : ∀ tau, cubeSum (productPolynomial view tau data) =
      prefixSum tau (view.residual data) (2 ^ view.logRecords) := fun tau => by
    rw [cubeSum_productPolynomial, multilinearAt, prefixSum, Finset.sum_range]
    rfl
  simp only [hEq]
  exact Straddle.card_prefixSum_zero_le _ ⟨record, hLt, hNe⟩

end BinaryView

/-- **The error adds up**: the zero-check point's $m/q$, the product rounds' $3m/q$, the
membership point's $m/q$, the gather coefficients' $1/q$ and the record draw's $(m + 1)/q$ sum
to `binaryError`. -/
theorem binaryError_eq (logRecords : ℕ) :
    binaryError logRecords =
      (logRecords : ℚ) / Fintype.card F128 + 3 * logRecords / Fintype.card F128 +
        logRecords / Fintype.card F128 + 1 / Fintype.card F128 +
        (logRecords + 1) / Fintype.card F128 := by
  rw [binaryError]
  ring

end BinaryJoltQed.Piop.Binary
