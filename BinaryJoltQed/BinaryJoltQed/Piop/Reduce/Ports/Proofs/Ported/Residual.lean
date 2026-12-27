import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.Family
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.LawfulDraws

/-!
# The port reduction checks the increment residual of a ported family

The write member of a ported family has target $T + \mu' c_{\Delta,P}$ and cube sum
$W + \mu' I$, where $I$ is the cube sum of the increment summand. Neither $T$ nor $W$ reads
$\mu'$. If the member's claim is true at every $\mu'$, then $c_{\Delta,P} = I$: compare
$\mu' = 0$ with $\mu' = 1$.

The port reduction is sound for the statement "the host input holds at every draw"
(`portProtocol_checked`). So it is also sound for $c_{\Delta,P} = I$.

## Main statements

* `PortedFamily.residual_eq_of_claims`: true claims at every draw give $c_{\Delta,P} = I$.
* `family_claims_true`: a true host input at every draw makes every claim of a listed family
  true, at every value of its draws.
* `residual_eq_of_inputs`: a true host input at every draw gives $c_{\Delta,P} = I$.
* `portProtocol_checked_residual`, `portProtocol_checked_residual_of_lawful`: the port
  reduction is sound for $c_{\Delta,P} = I$.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Interaction Verifier.Transcript MvPolynomial
open BinaryJoltQed.Piop.Ports (PortId)
open Router.Slots (Checked Errors)
open Memory.Bytecode.HostComposition (errors)
open General

variable {O : OracleBundle} {S : Type}

/-- **The cube sum is linear**: the cube sum of $p + a\,q$ is that of $p$ plus $a$ times that
of $q$. -/
theorem cubeSum_add_C_mul {n : ℕ} (p q : MvPolynomial (Fin n) F128) (a : F128) :
    Hosted.cubeSum (p + C a * q) = Hosted.cubeSum p + a * Hosted.cubeSum q := by
  simp only [Hosted.cubeSum, map_add, map_mul, eval_C, Finset.sum_add_distrib, Finset.mul_sum]

namespace PortedFamily

variable (family : PortedFamily O S)

/-- Clearing $\mu'$ forgets the value of $\mu'$. -/
theorem clear_update (slice : Fin (groupDrawCount family.groups) → F128) (value : F128) :
    family.clear (Function.update slice family.muPrime value) = family.clear slice := by
  simp only [clear, Function.update_idem]

/-- **True claims at every draw give a true residual.** If every claim of the family is true at
every value of its draws, the residual $c_{\Delta,P}$ is the cube sum of the increment summand.

Read `first` as the index of the family's first member. The premise is needed at two draws
only: all zero, and all zero except $\mu' = 1$. -/
theorem residual_eq_of_claims (statement : S) (first : ℕ) (data : O.Data)
    (holds : ∀ slice : Fin (groupDrawCount family.groups) → F128,
      ∀ c ∈ family.claims statement slice first, c.target = Hosted.cubeSum (c.member.summand data)) :
    family.residual statement = Hosted.cubeSum (family.incrementSummand statement data) := by
  have write : ∀ slice, family.writeClaim statement slice first ∈ family.claims statement slice first :=
    fun _ => List.mem_append_right _ List.mem_cons_self
  have h0 := holds 0 _ (write 0)
  have h1 := holds _ _ (write (Function.update 0 family.muPrime 1))
  simp only [writeClaim, residualClaim, cubeSum_add_C_mul, clear_update, Function.update_self,
    family.increment_summand,
    Pi.zero_apply] at h0 h1
  linear_combination h1 - h0

end PortedFamily

variable (contracts : PortId → PortFamilyContract O S) (ids : List PortId)

/-- **A listed family's draws end inside the batch's draws.** -/
theorem drawOffset_add_le (id : PortId) :
    ∀ ids : List PortId, id ∈ ids →
      drawOffset contracts ids id + (contracts id).drawCount ≤ drawCount contracts ids
  | [], listed => absurd listed List.not_mem_nil
  | a :: ids, listed => by
    by_cases same : a = id
    · subst same
      simp [drawOffset, drawCount]
    · have ih := drawOffset_add_le id ids ((List.mem_cons.mp listed).resolve_left (Ne.symm same))
      have ne : (a != id) = true := bne_iff_ne.mpr same
      simp only [drawOffset, drawCount, List.takeWhile_cons, ne, ↓reduceIte, List.map_cons,
        List.sum_cons] at ih ⊢
      omega

/-- **A batch draw vector with a given slice for one listed family**, and zero elsewhere. -/
def drawsWith (id : PortId) (slice : Fin (contracts id).drawCount → F128) :
    Draws contracts ids := fun index =>
  if h : drawOffset contracts ids id ≤ index.val ∧
      index.val - drawOffset contracts ids id < (contracts id).drawCount then
    slice ⟨_, h.2⟩
  else 0

/-- The family's slice of `drawsWith` is the given slice. -/
theorem familyDraws_drawsWith (id : PortId) (listed : id ∈ ids)
    (slice : Fin (contracts id).drawCount → F128) :
    familyDraws contracts ids (drawOf contracts ids (drawsWith contracts ids id slice)) id =
      slice := by
  funext j
  have fits : drawOffset contracts ids id + j.val < drawCount contracts ids :=
    lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) (drawOffset_add_le contracts id ids listed)
  have inside : drawOffset contracts ids id ≤ drawOffset contracts ids id + j.val ∧
      drawOffset contracts ids id + j.val - drawOffset contracts ids id <
        (contracts id).drawCount := ⟨Nat.le_add_right _ _, by simp⟩
  simp only [familyDraws, drawOf, drawsWith, fits, inside.1, inside.2, and_self, dite_true]
  congr 1
  ext
  simp

section Host

variable {shape : Hosted.NativeShape} (native : Hosted.NativePart O shape)
  (preceding : List (HostedClaim O)) (nativeTargets : Fin shape.claimCount → F128)

/-- **A true host input at every draw makes a listed family's claims true** at every value of
its own draws.

Read `inputs` as the state that the port reduction's soundness speaks about. The claims sit at
the family's first member index `firstMember`. -/
theorem family_claims_true (statement : S) (data : O.Data) (id : PortId) (listed : id ∈ ids)
    (inputs : ∀ draws, (targetsAt contracts ids preceding nativeTargets statement draws, data) ∈
      Hosted.hostInputLanguage native (membersAt contracts ids preceding statement draws)) :
    ∀ slice : Fin (contracts id).drawCount → F128,
      ∀ c ∈ (contracts id).claims statement slice (firstMember contracts ids preceding.length id),
        c.target = Hosted.cubeSum (c.member.summand data) := by
  intro slice c hc
  have holds := ((host_input_iff contracts ids native preceding nativeTargets statement
    (drawsWith contracts ids id slice) data).mp (inputs _)).2
  refine holds c (List.mem_append_right _ (List.mem_flatMap.mpr ⟨id, listed, ?_⟩))
  rw [familyDraws_drawsWith contracts ids id listed]
  exact hc

/-- **A true host input at every draw gives a true residual.** If the ported family `family` is
listed under `id`, the residual $c_{\Delta,P}$ is the cube sum of its increment summand.

The premise `named` says the batch uses the family's contract under the name `id`. -/
theorem residual_eq_of_inputs (family : PortedFamily O S) (statement : S) (data : O.Data)
    (id : PortId) (listed : id ∈ ids) (named : contracts id = family.contract)
    (inputs : ∀ draws, (targetsAt contracts ids preceding nativeTargets statement draws, data) ∈
      Hosted.hostInputLanguage native (membersAt contracts ids preceding statement draws)) :
    family.residual statement = Hosted.cubeSum (family.incrementSummand statement data) := by
  have holds := family_claims_true contracts ids native preceding nativeTargets statement data id
    listed inputs
  rw [named] at holds
  exact family.residual_eq_of_claims statement _ data holds

/-- **The port reduction checks the residual of a ported family.** If the residual is false,
the verifier accepts with output `post` only on a bad draw, with the error of the batch.

Read `cert` as the port reduction's soundness for the state "the host input holds at every
draw", such as `portProtocol_checked_lawful` gives.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/members.rs::member_target` -/
theorem portProtocol_checked_residual (family : PortedFamily O S) (statement : S)
    (data : O.Data) (id : PortId) (listed : id ∈ ids) (named : contracts id = family.contract)
    {post : PortOutput contracts ids ×
      Hosted.HostOutput shape (claimShapes preceding ++ General.portShapes contracts ids) → O.Data → Prop}
    {err : Errors (portProtocolSpec contracts ids shape (claimShapes preceding))}
    (cert : Checked (portProtocol contracts ids native preceding nativeTargets statement) data
      (∀ draws, (targetsAt contracts ids preceding nativeTargets statement draws, data) ∈
        Hosted.hostInputLanguage native (membersAt contracts ids preceding statement draws))
      post err) :
    Checked (portProtocol contracts ids native preceding nativeTargets statement) data
      (family.residual statement = Hosted.cubeSum (family.incrementSummand statement data))
      post err :=
  cert.weaken (residual_eq_of_inputs contracts ids native preceding nativeTargets family statement
    data id listed named) fun _ _ h => h

/-- **The port reduction checks the residual of a ported family, for lawful families.** The
error is the phase error, the host error and nothing for the final check.

The premises `lawful`, `agree` and `finish` are those of `portProtocol_checked_of_lawful`.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/pipeline.rs::prepare_ports` -/
theorem portProtocol_checked_residual_of_lawful (family : PortedFamily O S) (statement : S)
    (data : O.Data) (id : PortId) (listed : id ∈ ids) (named : contracts id = family.contract)
    {post : PortOutput contracts ids ×
      Hosted.HostOutput shape (claimShapes preceding ++ General.portShapes contracts ids) → O.Data → Prop}
    (lawful : ∀ id ∈ ids, (contracts id).Lawful)
    (agree : ∀ draws, Hosted.TermsAgree native (membersAt contracts ids preceding statement draws))
    (finish : ∀ draws result e, result.2.2.2.2.isNone = true →
      post (portOutput contracts ids draws preceding result, result) e →
      (result, e) ∈ Hosted.hostOutputLanguage native
        (membersAt contracts ids preceding statement draws)) :
    Checked (portProtocol contracts ids native preceding nativeTargets statement) data
      (family.residual statement = Hosted.cubeSum (family.incrementSummand statement data))
      post
      (errors (drawErrors contracts ids) (errors (q := OracleProtocolSpec.done)
        (Hosted.hostRbrError shape (claimShapes preceding ++ General.portShapes contracts ids))
        (fun _ => 0))) :=
  portProtocol_checked_residual contracts ids native preceding nativeTargets family statement data
    id listed named
    (portProtocol_checked_of_lawful contracts ids native preceding nativeTargets statement data
      lawful agree finish)

end Host

end BinaryJoltQed.Piop.Reduce.Ports.Ported
