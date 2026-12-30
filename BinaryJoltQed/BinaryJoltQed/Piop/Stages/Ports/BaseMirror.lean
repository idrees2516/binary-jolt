import BinaryJoltQed.Piop.Stages.Ports.ReadCert

/-!
# Address claims of `memory.read` with ports at the drawn `a_ram`

Rust binds the head of each port's base and its mirror certificate at the RAM address point
`a_ram` that `memory.read` draws
(`crates/binary-jolt-verifier/src/stages/reduce/ports/reads.rs:208-214` and `:236-242`). A claim
about those tables at `a_ram` cannot be moved from another address point: two points can disagree
on it while the tables are the same. It has to come from the batch of `memory.read`, which binds
`a_ram` in its first `a` rounds.

This file adds such claims to `memory.read` with ports. An address family (`AddressFamily`) is a
list of polynomials in the `a` address coordinates, read from the bit point `p`, the cycle point
`r₃` and the committed data, of degree at most two in each coordinate. As a side family of
`readPortsBatch` (`readPortsAddressSide`) each polynomial lives in the batch's address rounds: the
input claim is that it is the zero polynomial, and the output claim is that it vanishes at the
drawn `a_ram`. Since the batch has degree three in every round, the family adds no error
(`Batch.Side.degree_le`). The stage `memoryReadPortsStageAt` is `memoryReadPortsStage` with this
family beside the RAM mirror family: the verifier does the same thing, and the error is the same
(`memoryReadPortsStageAt_errBound`).

## Main definitions

* `AddressFamily`: polynomials in the address coordinates of degree at most two in each.
* `readPortsAddressSide`: an address family as a side family of `readPortsBatch`.
* `memoryReadPortsStageAt`: `memory.read` with ports and an address family.

## Main statements

* `memoryReadPortsStageAt_cert`: the stage is certified.
* `memoryReadPortsStageAt_pre`, `memoryReadPortsStageAt_post`: its input and output claims.
* `memoryReadPortsStageAt_errBound`: its error is that of `memoryReadPortsStage`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open MvPolynomial (rename eval)
open BinaryJoltQed.Protocol
open BinaryJoltQed.Verifier.Transcript (F128)
open scoped ENNReal

variable (mem : MemoryView) (O : OracleBundle) in
/-- **An address family**: polynomials `h_i(a)` in the `a` coordinates of the RAM address point,
read from the bit point `p`, the cycle point `r₃` and the committed data, of degree at most two in
each coordinate. A mirror residual of a base chunk is one: its target `Π_j a_j (1 + a_j)` has
degree two in each coordinate. -/
structure AddressFamily (ι : Type) where
  /-- The polynomial `h_i`. -/
  poly : (Fin 6 → F128) → (Fin mem.logT → F128) → O.Data → ι →
    MvPolynomial (Fin mem.logKRam) F128
  /-- `h_i` has degree at most two in each coordinate. -/
  degree_le : ∀ p r₃ d i j, (poly p r₃ d i).degreeOf j ≤ 2

variable {mem : MemoryView} {O : OracleBundle}

/-- Renaming the address coordinates into the batch rounds keeps a degree bound in each round. -/
private theorem degreeOf_rename_castAdd_le {a t n : ℕ} {g : MvPolynomial (Fin a) F128}
    (hg : ∀ j, g.degreeOf j ≤ n) (i : Fin (a + t)) :
    (rename (Fin.castAdd t) g).degreeOf i ≤ n := by
  classical
  by_cases hi : ∃ j, Fin.castAdd t j = i
  · obtain ⟨j, rfl⟩ := hi
    rw [MvPolynomial.degreeOf_rename_of_injective (Fin.castAdd_injective a t)]
    exact hg j
  · rw [MvPolynomial.degreeOf_def,
      MvPolynomial.degrees_rename_of_injective (Fin.castAdd_injective a t),
      Multiset.count_eq_zero.mpr]
    · exact Nat.zero_le _
    rw [Multiset.mem_map]
    rintro ⟨j, -, hj⟩
    exact hi ⟨j, hj⟩

section Stage

variable (H : PortMemoryHooks O mem.logKRam mem.logT) (hasStore : Bool)
  (bitsOf : O.Data → mem.BitTable) {ι : Type} (A : AddressFamily mem O ι)

/-- **An address family as a side family of the port read batch**: `h_i` in the batch's first
`a` rounds, the address rounds. The output claim is that every `h_i` vanishes at the drawn
`a_ram`, at the bit point and cycle point of the output. -/
def readPortsAddressSide : (readPortsBatch H hasStore bitsOf).Side ι where
  poly x d i := rename (Fin.castAdd mem.logT) (A.poly x.claims.base.p x.claims.base.r₃ d i)
  degree_le x d i j := (degreeOf_rename_castAdd_le (A.degree_le _ _ d i) j).trans
    (by show 2 ≤ 3; omega)
  post y d := ∀ i, eval y.openings.aRam (A.poly y.openings.p y.r₃ d i) = 0
  post_iff x d r _ _ _ := forall_congr' fun i =>
    Iff.of_eq (congrArg (· = 0) (MvPolynomial.eval_rename (Fin.castAdd mem.logT) r
      (A.poly x.claims.base.p x.claims.base.r₃ d i)).symm)

/-- **The side claim of an address family** is that every `h_i` is the zero polynomial:
renaming along the injective `Fin.castAdd` keeps a polynomial nonzero. -/
theorem readPortsAddressSide_zero_iff
    (x : WithValue (ReadPortsInput mem H.readsVirtually)
      (ReadPortsDraws mem H.readsVirtually hasStore)) (d : O.Data) :
    (∀ i, (readPortsAddressSide H hasStore bitsOf A).poly x d i = 0) ↔
      ∀ i, A.poly x.claims.base.p x.claims.base.r₃ d i = 0 :=
  forall_congr' fun i => by
    show rename (Fin.castAdd mem.logT) _ = 0 ↔ _
    rw [← map_zero (rename (Fin.castAdd mem.logT)),
      (MvPolynomial.rename_injective _ (Fin.castAdd_injective _ _)).eq_iff]

/-- **The address claim before the batch**: every `h_i` of the family is the zero polynomial at
the bit point and cycle point of the native input claims. -/
def AddressRestricted (x : ReadInput mem) (d : O.Data) : Prop :=
  ∀ i, A.poly x.p x.r₃ d i = 0

/-- **`memory.read` with ports and an address family**: the joint draw, which carries the mirror
claim and the address claim, then `readPortsBatch` with the RAM mirror family and the address
family as one side family. The verifier does what it does in `memoryReadPortsStage`. -/
def memoryReadPortsStageAt : Stage O (ReadPortsInput mem H.readsVirtually)
    (ReadPortsOutput mem hasStore H.accessors (cond hasStore H.writers 0)) :=
  (drawStage (ReadPortsDraws mem H.readsVirtually hasStore)
      (fun x d => PortInputHolds H hasStore x (bitsOf d) d ∧
        (RamMirrorRestricted mem x.base.r₃ (bitsOf d) ∧ AddressRestricted A x.base d))
      (fun x d => PortSumsHold H hasStore x (bitsOf d) d ∧
        (RamMirrorRestricted mem x.claims.base.r₃ (bitsOf d) ∧
          AddressRestricted A x.claims.base d))
      ((mem.logKRam + hasStore.toNat : ℕ) / Fintype.card F128)).seq
    ((readPortsBatch H hasStore bitsOf).stageWithSide
      ((readPortsMirror H hasStore bitsOf).prod (readPortsAddressSide H hasStore bitsOf A))) id

/-- **The input claims**: `PortInputHolds`, the RAM mirror claim and the address claim. -/
theorem memoryReadPortsStageAt_pre (x : ReadPortsInput mem H.readsVirtually) (d : O.Data) :
    (memoryReadPortsStageAt H hasStore bitsOf A).Pre x d ↔
      PortInputHolds H hasStore x (bitsOf d) d ∧
        RamMirrorRestricted mem x.base.r₃ (bitsOf d) ∧ AddressRestricted A x.base d :=
  Iff.rfl

/-- **The output claims**: those of `memoryReadPortsStage`, and every `h_i` vanishes at the drawn
`a_ram`. -/
theorem memoryReadPortsStageAt_post
    (y : ReadPortsOutput mem hasStore H.accessors (cond hasStore H.writers 0)) (d : O.Data) :
    (memoryReadPortsStageAt H hasStore bitsOf A).Post y d ↔
      (memoryReadPortsStage H hasStore bitsOf).Post y d ∧
        ∀ i, eval y.openings.aRam (A.poly y.openings.p y.r₃ d i) = 0 :=
  ⟨fun ⟨h, mirror, address⟩ => ⟨⟨h, mirror⟩, address⟩,
    fun ⟨⟨h, mirror⟩, address⟩ => ⟨h, mirror, address⟩⟩

/-- **`memory.read` with ports and an address family is certified**: the draw carries both
claims (`readPortsDrawBeside_cert`), and the batch carries the two side families as one, whose
side claim is the mirror claim and the address claim (`Batch.Side.prod_zero_iff`). The address
family adds no error. -/
theorem memoryReadPortsStageAt_cert : (memoryReadPortsStageAt H hasStore bitsOf A).Cert :=
  Stage.Cert.seq (input := id)
    (readPortsDrawBeside_cert H hasStore bitsOf fun x d =>
      RamMirrorRestricted mem x.r₃ (bitsOf d) ∧ AddressRestricted A x d)
    ((readPortsBatch H hasStore bitsOf).stageWithSide_cert
      (readPortsBatch_memberFacts H hasStore bitsOf) _) fun y d =>
    and_congr Iff.rfl (((readPortsMirror H hasStore bitsOf).prod_zero_iff
      (readPortsAddressSide H hasStore bitsOf A) y d).trans
        (and_congr (ramMirrorPoly_eq_zero_iff mem y.claims.base.r₃ (bitsOf d))
          (readPortsAddressSide_zero_iff H hasStore bitsOf A y d))).symm

/-- **The address family adds no error**: the error is that of `memoryReadPortsStage`,
`(4a + 3t + 1 + [store]) / |F|`. -/
theorem memoryReadPortsStageAt_errBound :
    (memoryReadPortsStageAt H hasStore bitsOf A).errBound =
      (memoryReadPortsStage H hasStore bitsOf).errBound :=
  rfl

end Stage

end BinaryJoltQed.Piop.Stages
