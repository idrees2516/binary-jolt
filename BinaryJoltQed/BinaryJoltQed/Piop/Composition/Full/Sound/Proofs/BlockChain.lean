import BinaryJoltQed.Piop.Composition.Full.Sound.BlockChain

/-!
# A chain of soundness blocks certifies all its claims

A chain of blocks gives one soundness certificate for the conjunction of its claims. The
certificate has the same error at every challenge node as each block. The proof is a case split
on the first claim that fails. That block's premise holds, because it follows from the earlier
claims, so its certificate rejects.

## Main results

* `Block.unconditional` makes a block with premise `True` from a certificate.
* `ClaimCertificate.and` and `ClaimCertificate.mono` combine and weaken certificates.
* `ClaimCertificate.extend` adds one block to a certificate for the earlier claims.
* `BlockChain.certificate` gives one certificate for every claim of a chain.
* `BlockChain.certify` gives a certificate for any consequence of the claims of a chain.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction OracleComp PFunctor FreeM Interaction.TwoParty.Lens
open Router.Slots (Checked Errors)
open scoped ENNReal

variable {I : Type*} {O M : OracleBundle} {A : Type} {p : OracleProtocolSpec}
  [Choreo.HasUniformChallenges p]
  {verifier : I → Choreo .oracle (.base O) M Unit Unit A p} {err : Errors p}

/-- A true initial state needs no challenge error: every node keeps the state `True`. -/
private def holdsTree : {p : OracleProtocolSpec} → {accept : OracleTranscript p → Prop} →
    {draw : QueryImpl (challengeSpec oracleRoles p) ProbComp} → {err : Errors p} →
    RBRSoundnessTree oracleRoles p True accept draw err
  | .pure _, _, _, _ => .done fun h => (h True.intro).elim
  | .liftBind pos _, _, _, _ => by
    cases h : owner oracleRoles pos with
    | sender =>
      exact .proverMove h (fun _ => True) (fun h => (h True.intro).elim) fun _ => holdsTree
    | receiver =>
      exact .challenge h (fun _ => True) (fun h => (h True.intro).elim) fun _ => holdsTree

/-- **The empty conjunction holds.** No claim of the empty list can fail. -/
theorem allHold_nil (i : I) (d : O.Data) : AllHold ([] : List (Block verifier err)) i d :=
  fun _ h => by simp at h

/-- **Appending a block adds its claim to the conjunction.** The claims of `blocks ++ [b]` hold
exactly when those of `blocks` hold and the claim of `b` holds. -/
theorem allHold_snoc (blocks : List (Block verifier err)) (b : Block verifier err) (i : I)
    (d : O.Data) : AllHold (blocks ++ [b]) i d ↔ AllHold blocks i d ∧ b.claim i d := by
  simp only [AllHold, List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq]

/-- **A claim that always holds needs no error.** The verifier never has to reject on account of
`True`, so any error table is a valid price. The empty chain uses this certificate. -/
theorem ClaimCertificate.trivial : ClaimCertificate verifier err fun _ _ => True :=
  fun _ _ => ⟨holdsTree⟩

/-- **Weakening a certificate.** A certificate for a stronger claim is one for a weaker claim.
Data that breaks the weaker claim also breaks the stronger one, so the verifier rejects it.

This generalizes `ReservedExtraction.block_mono` to any verifier and error table. -/
theorem ClaimCertificate.mono {strong weak : I → O.Data → Prop}
    (implies : ∀ i d, strong i d → weak i d) (cert : ClaimCertificate verifier err strong) :
    ClaimCertificate verifier err weak :=
  fun i d => (cert i d).weaken (implies i d) fun _ _ h => h

/-- **A block that assumes nothing.** A certificate for `claim` is a block with premise `True`.
Every block of the first tier has this form. -/
def Block.unconditional (claim : I → O.Data → Prop)
    (sound : ClaimCertificate verifier err claim) : Block verifier err where
  premise _ _ := True
  claim := claim
  sound i d := (sound i d).weaken (fun h _ => h) fun _ _ h => h

/-- **Two certificates give one for the conjunction, at the same error.** On data that breaks
`first`, the first certificate rejects. On data where `first` holds and `second` fails, the
second one does. Each input uses only one of the two trees, so the errors do not add up.

The two certificates must share the verifier and the error table. This generalizes
`ReservedExtraction.block_and`. -/
theorem ClaimCertificate.and {first second : I → O.Data → Prop}
    (hf : ClaimCertificate verifier err first) (hs : ClaimCertificate verifier err second) :
    ClaimCertificate verifier err fun i d => first i d ∧ second i d := by
  intro i d
  by_cases holds : first i d
  · exact (hs i d).weaken (fun h => ⟨holds, h⟩) fun _ _ h => h
  · exact (hf i d).weaken (fun h => (holds h).elim) fun _ _ h => h

/-- **Adding one block to the certified claims.** Take a certificate for the claims `earlier`
and a block whose premise follows from them. Together they certify `earlier` and the block's
claim, at the same error.

The premise `premise_of` is what makes the step sound. Where `earlier` holds, the block's
premise holds, so the block's own certificate covers its claim. -/
theorem ClaimCertificate.extend {earlier : I → O.Data → Prop}
    (cert : ClaimCertificate verifier err earlier) (b : Block verifier err)
    (premise_of : ∀ i d, earlier i d → b.premise i d) :
    ClaimCertificate verifier err fun i d => earlier i d ∧ b.claim i d :=
  (cert.and b.sound).mono fun i d h => ⟨h.1, h.2 (premise_of i d h.1)⟩

/-- **A chain certifies all its claims at the error of each block.** Take an ordered chain of
blocks on one verifier and one error table. The verifier rejects data breaking any claim of the
chain, except after a bad challenge. The bad challenges at each node have probability at most
`err` of that node, with no union bound over the blocks.

The chain condition rules out circular premises. Without it, two blocks could each assume the
other's claim, and neither would certify anything. -/
theorem BlockChain.certificate {blocks : List (Block verifier err)} (chain : BlockChain blocks) :
    ClaimCertificate verifier err (AllHold blocks) := by
  induction chain with
  | nil => exact ClaimCertificate.trivial.mono fun i d _ => allHold_nil i d
  | snoc b _ premise_of earlier =>
    exact (earlier.extend b premise_of).mono fun i d h => (allHold_snoc _ b i d).mpr h

/-- **A chain certifies every consequence of its claims.** If the claims of a chain imply
`goal` on every input and data, then `goal` has a certificate at the same error. A typical
`goal` is the full witness relation of the verifier. -/
theorem BlockChain.certify {blocks : List (Block verifier err)} (chain : BlockChain blocks)
    {goal : I → O.Data → Prop} (implies : ∀ i d, AllHold blocks i d → goal i d) :
    ClaimCertificate verifier err goal :=
  chain.certificate.mono implies

end BinaryJoltQed.Piop.Composition.Full
