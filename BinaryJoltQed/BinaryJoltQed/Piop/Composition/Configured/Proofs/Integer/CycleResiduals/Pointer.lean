import BinaryJoltQed.Piop.Composition.Configured.Proofs.Integer.CycleResiduals.Restriction

/-!
# Pointer certificates for an arbitrary live prefix

The certificate reads the allocated indicators even when the prefix is empty.
Changing the prefix changes only the coefficient of the last read. That read
is constant in the cycle coordinates, so every mirror still has degree at most two.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Configured.CycleResiduals

open Interactive Router Reduce.Ports Verifier.Transcript Integer Integer.Bridge MvPolynomial
open LinkProof CertificateProofs OneHotMirror

variable {B : OracleBundle} {v : BridgeView B} (cert : PointerCertificateView v)
  (d : B.Data) (live : ℕ) (r : Fin (2 ^ v.logRecords))
  (y : Fin v.logT → F128) (m : Fin cert.mirrorCount → F128)

/-- Evaluate the certificate with a separate prefix length. At `v.live` this is
definitionally `pointerResidual`, including when the whole reservation is padding.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::MirrorCertificate::residual` -/
def maskedResidual : F128 :=
  eval (fun read : Option (Fin cert.readCount) => read.elim (if r.val < live then 1 else 0)
    fun i => cert.readTable d y m i r) (cert.residual y m)

/-- The cycle degree bound in M step 3 holds for every mask, rank and coefficient
vector, including all padding. The masked residual is the shared residual at the M
pointer, so the bound is `PointerLayout.residualAt_degree_le`. -/
theorem pointer_degree :
    ∃ q : MvPolynomial (Fin v.logT) F128, (∀ i, q.degreeOf i ≤ 2) ∧
      ∀ point, eval point q = maskedResidual cert d live r point m :=
  v.pointer.residualAt_degree_le live d r m

/-- The restricted equations select one value per live digit and value zero on
each padding digit. M step 3 gets the all-coefficient equations from
`recordPreparationInputLanguage` after restriction. The masked residual is the shared
residual at the M pointer, so `PointerLayout.certified_iff_oneHot` applies.
No lower bound on the prefix or height is needed.
`crates/binary-jolt-verifier/src/bitz/bridge/certificate.rs::PointerCertificate::new` -/
theorem one_hot (vanish : ∀ point draws rank, maskedResidual cert d live rank point draws = 0) :
    v.pointer.OneHot live d :=
  (v.pointer.certified_iff_oneHot live d).mp fun point draws rank => vanish point draws rank

/-- Conversely, valid digits pass for every choice of cycle point and coefficients.
`one_hot` supplies the premise on verified data. Even at zero live count the
last read checks every rank, and padding selects the omitted digit zero.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::MirrorCertificate::residual` -/
theorem certificate (hot : v.pointer.OneHot live d) :
    maskedResidual cert d live r y m = 0 :=
  (v.pointer.certified_iff_oneHot live d).mpr hot y m r

/-- With no live records the certificate is equivalent to zero stored indicators,
including on a singleton table. M step 3 obtains the left side by restricting the
preparation equations. The converse verifies the padding of an empty reservation.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::AuxRead::add_padding` -/
theorem all_padding :
    (∀ point draws rank, maskedResidual cert d 0 rank point draws = 0) ↔
      ∀ rank i k, v.pointer.stored d rank i k = 0 := by
  constructor
  · intro vanish rank i k
    obtain ⟨u, pad, entry⟩ := one_hot cert d 0 vanish rank i
    let j : Fin (2 ^ v.pointer.width i) := ⟨k.val + 1, by omega⟩
    have ne : j ≠ u := by
      intro eq
      have h := (congrArg Fin.val eq).trans (pad (Nat.zero_le _))
      exact Nat.succ_ne_zero k.val h
    have eq := entry j
    rw [ite_eq_right ne] at eq
    simpa [PointerLayout.entryAt, j, Fin.val_inj] using eq
  · intro zero point draws rank
    apply certificate
    intro r i
    refine ⟨⟨0, Nat.two_pow_pos _⟩, fun _ => rfl, fun j => ?_⟩
    rw [PointerLayout.entryAt]
    simp only [zero, ite_self, Finset.sum_const_zero, add_zero]
    split
    · exact (ite_eq_left (Fin.ext ‹_›)).symm
    · exact (ite_eq_right (fun h => ‹j.val ≠ 0› (congrArg Fin.val h))).symm

variable {shape : Spec.Shape} {g : PortGeometry}

/-- The configured router checks all ranks with the same cycle challenges.
`gatherHost_stage` gives the contract, `LivePlan.Matches.native` and `header_ports`
give the dimensions, and M step 2 retains `PointerCertified` for the actual prefix.
A failed certificate fixes a point, coefficient vector and rank before the draw. -/
theorem pointer_restrict
    (batch : Cycles.NativeConfiguration v.admitted ⟨B, v.trace⟩ Unit (linkPhase g))
    (contract : batch.OutputContract) (ht : v.logT = shape.logT) (hg : g = headerPorts shape)
    (rest : batch.batch.Out → Batches B)
    (tail : ∀ l point o, (rest (batch.batch.output l point o)).Proves shape d
      (∀ draws rank, maskedResidual cert d live rank point draws = 0)) :
    (cycleRun v.trace batch rest).Proves shape d (v.pointer.OneHot live d) := by
  by_cases valid : ∀ point draws rank, maskedResidual cert d live rank point draws = 0
  · exact (restrict batch contract ht hg d rest 0 (by simp)
      (fun l point o => (tail l point o).mono (fun _ => map_zero _))).mono
        (fun _ => one_hot cert d live valid)
  push Not at valid
  obtain ⟨point, draws, rank, bad⟩ := valid
  obtain ⟨q, deg, value⟩ := pointer_degree cert d live rank draws
  refine (restrict batch contract ht hg d rest q deg (fun l x o =>
    (tail l x o).mono fun h => (value x).trans (h draws rank))).mono fun eq => ?_
  exact (bad ((value point).symm.trans (by rw [eq, map_zero]))).elim

/-- A reservation tests the masked count and all certificate equations together.
The host premises are those of `pointer_restrict`. `prepared` supplies the
continuation checks at `live = v.live`. The reservation must be positive, but
`v.live` may be zero. A shorter prefix needs its own count and certificate
equations. The certificate still checks every rank with zero record coordinates.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs::check_coverage` -/
theorem reserved (within : live ≤ v.live)
    (batch : Cycles.NativeConfiguration v.admitted ⟨B, v.trace⟩ Unit (linkPhase g))
    (contract : batch.OutputContract) (ht : v.logT = shape.logT) (hg : g = headerPorts shape)
    (rest : batch.batch.Out → Batches B)
    (tail : ∀ l point o, (rest (batch.batch.output l point o)).Proves shape d
      ((∑ rank : Fin (2 ^ v.logRecords), if rank.val < live then digitProduct cert d point rank
        else 0) = multilinearAt point (v.adviceTable d) ∧
      ∀ draws rank, maskedResidual cert d live rank point draws = 0)) :
    (cycleRun v.trace batch rest).Proves shape d
      ((∀ j, (∑ r : Fin (2 ^ v.logRecords), if r.val < live then v.pointerIndicator d r j
        else 0) = v.adviceTable d j) ∧ v.pointer.OneHot live d) := by
  refine Batches.Proves.and ?_ (pointer_restrict cert d live batch contract ht hg rest
    (fun l y o => (tail l y o).mono And.right))
  apply count_restrict batch contract ht hg d rest live (v.pointerIndicator d) (v.adviceTable d)
  intro l y o
  apply (tail l y o).mono
  intro h
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h.1
  split
  · rename_i active
    exact ((Bridge.pointer_residual_degrees v cert d).1 y i (active.trans_le within)).symm
  · rfl

end BinaryJoltQed.Piop.Composition.Configured.CycleResiduals
