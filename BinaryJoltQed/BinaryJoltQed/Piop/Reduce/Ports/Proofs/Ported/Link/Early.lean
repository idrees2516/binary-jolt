import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.Link.Early
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.PrecedingTerms

/-!
# The early Keccak link members agree in the bytecode host

The first four early members of a Keccak partition send no outputs. Their terminals read the
block of the partition's `GroupFlags` member. So they do not have the own-terminal law
`OwnTerminalLaw`: their terminal is wrong when that block is wrong.

This file proves what does hold. A reading member agrees when the block at the `GroupFlags`
index is the honest `GroupFlags` block. `GroupFlags` itself reads only its own outputs. In the
bytecode host the early members come first, so the block at each `GroupFlags` index is that
member's honest block. So every early member agrees there.

The earlier claims of the bytecode host are the early members, then record members with the
own-terminal law. `precedingTermsAgree_of_early` gives `PrecedingTermsAgree` for that list.
It replaces the premise `∀ c ∈ preceding, OwnTerminalLaw c`, which fails for the early members.

## Main statements

* `EarlyPartition.termsValue_eq_eval`: on honest output reads, a terminal is its summand.
* `EarlyPartition.readingClaim_termAgrees`: a reading member agrees on the honest
  `GroupFlags` block.
* `EarlyPartition.groupFlags_ownTerminalLaw`: `GroupFlags` reads only its own outputs.
* `EarlyPartition.claims_termAgree`: every member of a partition agrees on that block.
* `earlyClaimsFrom_termsAgree`: every early member agrees in a host that lists them first.
* `precedingTermsAgree_of_early`: `PrecedingTermsAgree` for the early members and records.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript MvPolynomial
open BinaryJoltQed.Piop.Ports (PortId)
open BinaryJoltQed.Piop.Hosted (tailPoint)
open General

variable {O : OracleBundle} {S : Type}

/-- Position `o` of a list of values `f` is `f o`. -/
private theorem ofFn_getD {n : ℕ} (f : Fin n → F128) (o : Fin n) :
    (List.ofFn f).getD o 0 = f o := by
  simp [List.getD_eq_getElem?_getD]

namespace EarlyPartition

variable (P : EarlyPartition O)

/-- **On honest output reads, a terminal is its summand at the point.**

Why the premise is there: `honest` says each output read is the output column at `point`. The
equality column is public, so the terminal computes it itself. -/
theorem termsValue_eq_eval (terms : List (EarlyTerm P.wire)) (data : O.Data)
    (read : Fin P.wire → F128) (point : Fin P.recordBits → F128)
    (honest : ∀ o, read o = P.honestOutputs data point o) :
    P.termsValue terms read point = eval point (P.termsSummand terms data) := by
  have column : ∀ c, P.columnValue read point c = eval point (P.columnPolynomial data c) := by
    intro c
    cases c with
    | equality => rfl
    | output o => exact honest o
  simp only [termsValue, termsSummand, map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply, map_mul, eval_C, map_list_prod, List.map_map]
  congr 2
  exact List.map_congr_left fun c _ => column c

/-- **A reading member agrees on the honest `GroupFlags` block.** This covers `LinkWeights`,
`LinkCount`, `LinkTable` and `OneHot`.

Why the premise is there: `block` says the block at `flagsIndex` is the honest block of the
partition's `GroupFlags` member. Both members have the record bits as window, so they share
their point.

`LinkCheck::terminal`,
`crates/binary-jolt-verifier/src/stages/link/keccak_port/link/members.rs:326` -/
theorem readingClaim_termAgrees (terms : List (EarlyTerm P.wire)) (target : F128)
    (flagsIndex : ℕ) (data : O.Data) {n : ℕ} (point : Fin n → F128) (nativeValues : List F128)
    (blocks : List (List F128))
    (block : blocks.getD flagsIndex [] = outputBlock data point P.groupFlagsClaim) :
    ClaimTermAgrees data point nativeValues blocks (P.readingClaim terms target flagsIndex) := by
  intro _
  change P.termsValue terms (fun o => (blocks.getD flagsIndex []).getD o 0)
      (tailPoint P.recordBits point) =
    eval (tailPoint P.recordBits point) (P.termsSummand terms data)
  rw [block]
  exact P.termsValue_eq_eval terms data _ _ fun o =>
    ofFn_getD (P.honestOutputs data (tailPoint P.recordBits point)) o

/-- **`GroupFlags` reads only its own outputs.** Its terminal reads the outputs it sends.

`link/members.rs::LinkCheck::output_claims` -/
theorem groupFlags_ownTerminalLaw : OwnTerminalLaw P.groupFlagsClaim := by
  intro _ data host own
  exact P.termsValue_eq_eval _ data _ _ fun o => congrFun own o

/-- **Every early member of a partition agrees on the honest `GroupFlags` block.**

Why the premise is there: `block` says the block at index `start + 4`, where the partition's
`GroupFlags` member sits, is that member's honest block. -/
theorem claims_termAgree (start : ℕ) (data : O.Data) {n : ℕ} (point : Fin n → F128)
    (nativeValues : List F128) (blocks : List (List F128))
    (block : blocks.getD (start + 4) [] = outputBlock data point P.groupFlagsClaim) :
    ∀ c ∈ P.claims start, ClaimTermAgrees data point nativeValues blocks c := by
  have reading : ∀ terms target, ClaimTermAgrees data point nativeValues blocks
      (P.readingClaim terms target (start + 4)) := fun terms target =>
    P.readingClaim_termAgrees terms target (start + 4) data point nativeValues blocks block
  intro c listed
  simp only [claims, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl
  · exact reading _ _
  · exact reading _ _
  · exact reading _ _
  · exact reading _ _
  · exact claimTermAgrees_of_own P.groupFlags_ownTerminalLaw data point nativeValues blocks

end EarlyPartition

/-- In a host that lists a partition's members from index `before.length`, the block at its
`GroupFlags` index is that member's honest block. -/
private theorem groupFlags_block (data : O.Data) {n : ℕ} (point : Fin n → F128)
    (P : EarlyPartition O) (before rest : List (HostedClaim O)) :
    (honestBlocks data point (before ++ (P.claims before.length ++ rest))).getD
        (before.length + 4) [] =
      outputBlock data point P.groupFlagsClaim := by
  simp [honestBlocks, EarlyPartition.claims, List.getD_eq_getElem?_getD]

/-- **Every early member agrees in a host that lists them in order.** The early members start
at index `start`, after the claims `before`, and the claims `after` follow them. The terminal
sees the honest blocks of the whole host.

Why the premise is there: `placed` says the early members start at index `start`, so each
`GroupFlags` index points at its own partition's `GroupFlags` member. -/
theorem earlyClaimsFrom_termsAgree (data : O.Data) {n : ℕ} (point : Fin n → F128)
    (nativeValues : List F128) :
    ∀ (partitions : List (EarlyPartition O)) (start : ℕ) (before after : List (HostedClaim O)),
      before.length = start →
      ∀ c ∈ earlyClaimsFrom start partitions,
        ClaimTermAgrees data point nativeValues
          (honestBlocks data point (before ++ earlyClaimsFrom start partitions ++ after)) c := by
  intro partitions
  induction partitions with
  | nil => intro _ _ _ _ c listed; simp [earlyClaimsFrom] at listed
  | cons P rest ih =>
    intro start before after placed c listed
    rw [earlyClaimsFrom] at listed ⊢
    rcases List.mem_append.mp listed with own | later
    · refine P.claims_termAgree start data point nativeValues _ ?_ c own
      subst placed
      rw [List.append_assoc]
      exact groupFlags_block data point P before _
    · have shifted : (before ++ P.claims start).length = start + 5 := by
        simp [EarlyPartition.claims, placed]
      simpa only [List.append_assoc] using
        ih (start + 5) (before ++ P.claims start) after shifted c later

/-- **The earlier claims of the bytecode host agree.** They are the early Keccak link members
of every partition, then record members that read only their own outputs.

Why each premise is there:
* the earlier claims are `earlyClaims partitions ++ records`, Rust's host order;
* `laws`: each record member has the own-terminal law, such as `integerRecord_ownTerminalLaw`.

The early members need no law: their blocks are the honest ones in this batch.

`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
theorem precedingTermsAgree_of_early (contracts : PortId → PortFamilyContract O S)
    (ids : List PortId) {shape : Hosted.NativeShape} (native : Hosted.NativePart O shape)
    (partitions : List (EarlyPartition O)) (records : List (HostedClaim O)) (statement : S)
    (laws : ∀ c ∈ records, OwnTerminalLaw c) :
    PrecedingTermsAgree contracts ids native (earlyClaims partitions ++ records) statement := by
  intro draws data point c listed
  rcases List.mem_append.mp listed with early | record
  · simp only [General.portClaims, List.append_assoc]
    exact earlyClaimsFrom_termsAgree data point _ partitions 0 [] _ rfl c early
  · exact claimTermAgrees_of_own (laws c record) data point _ _

end BinaryJoltQed.Piop.Reduce.Ports.Ported
