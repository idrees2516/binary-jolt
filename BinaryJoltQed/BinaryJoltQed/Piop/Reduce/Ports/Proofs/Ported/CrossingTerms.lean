import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.ClaimTerms
import BinaryJoltQed.Piop.Reduce.Ports.Defs.Epoch1.Contracts
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Epoch1.Endpoint

/-!
# The terminals of a crossing family agree with their summands

The crossing families are the two straddle families, the port families of today's protocol.
Their contract `zicclsmContract` takes the crossing input as its statement. A batch that also
hosts ported families has a richer statement, so `crossingContract` reads the crossing input
from it.

Every member of a crossing family ends at one point. Its terminal reads the family's fields
from the block of the family's first member, `LinkWeights`. If that block holds the honest
fields, every terminal is its summand at its point (`crossing_claims_agree`). This needs one
law of the tables: the ranks past the family's capacity are unused (`PastCapacityUnused`).

## Main definitions

* `crossingContract`: a straddle family's contract, reading its input from a larger statement.

## Main statements

* `crossing_claims_head`: the family's first claim is its `LinkWeights` claim.
* `crossing_outputBlock`: that claim's honest block is the family's honest fields.
* `crossing_claims_agree`: every claim of the family is its summand at its point.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript MvPolynomial
open BinaryJoltQed.Piop.Hosted (tailPoint)
open Epoch1 (Geometry Input Tables MemberKind kinds familyClaim sliceParameters fieldOutputs
  fieldValues fieldRead blockField PastCapacityUnused terminal_honest)

variable {O : OracleBundle} {S : Type}

/-- **A straddle family's contract over a larger statement.** It is `zicclsmContract`, with the
crossing input read from the statement by `input`.

Read `S` as the statement of a batch that may also host ported families. At `S = Input
geometry` and `input = id` this is `zicclsmContract` itself (`crossingContract_id`).

`reduce/ports/batch/carrier.rs::family_checks` -/
def crossingContract (geometry : Geometry) (family : StraddleFamily)
    (view : O.Data → Tables geometry) (input : S → Input geometry) :
    General.PortFamilyContract O S where
  parameterGroups := (General.zicclsmContract geometry family view).parameterGroups
  shapes := (General.zicclsmContract geometry family view).shapes
  pointBits := (General.zicclsmContract geometry family view).pointBits
  claims statement slice first :=
    (General.zicclsmContract geometry family view).claims (input statement) slice first
  claims_shapes statement :=
    (General.zicclsmContract geometry family view).claims_shapes (input statement)

/-- **Over the crossing input itself, the contract is `zicclsmContract`.** -/
theorem crossingContract_id (geometry : Geometry) (family : StraddleFamily)
    (view : O.Data → Tables geometry) :
    crossingContract geometry family view id = General.zicclsmContract geometry family view :=
  rfl

variable (geometry : Geometry) (family : StraddleFamily) (view : O.Data → Tables geometry)
  (input : S → Input geometry)

/-- **The family's first claim is its `LinkWeights` claim.** This is the member that sends the
family's fields.

`reduce/ports/batch/carrier.rs::family_checks` -/
theorem crossing_claims_head (statement : S)
    (slice : Fin (crossingContract geometry family view input).drawCount → F128) (first : ℕ) :
    ∃ rest, (crossingContract geometry family view input).claims statement slice first =
      familyClaim geometry family view (input statement)
        (sliceParameters geometry family (General.sliceAt slice)) first .linkWeights :: rest := by
  cases family <;> exact ⟨_, rfl⟩

/-- **The honest block of the `LinkWeights` claim is the family's honest fields** at the last
`m + 1` coordinates of the host point, the lane and the record point.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::FamilyEnd::at` -/
theorem crossing_outputBlock (inputValue : Input geometry)
    (params : Epoch1.Parameters geometry family) (first : ℕ) (data : O.Data) {n : ℕ}
    (point : Fin n → F128) :
    outputBlock data point (familyClaim geometry family view inputValue params first .linkWeights) =
      List.ofFn (fieldOutputs inputValue.shared params (view data family)
        (tailPoint (geometry.recordBits family + 1) point)) :=
  rfl

/-- The lane of the endpoint is the first of the last `m + 1` host coordinates. -/
theorem endpointLane_ofFn {m n : ℕ} (point : Fin n → F128) (fits : m + 1 ≤ n) :
    endpointLane m (List.ofFn point) = tailPoint (m + 1) point 0 := by
  have inside : n - (m + 1) < n := by omega
  simp [endpointLane, List.getD_eq_getElem?_getD, inside, tailPoint]

/-- The record point is the tail of the last `m + 1` host coordinates. -/
private theorem record_suffix {m n : ℕ} (point : Fin n → F128) (fits : m + 1 ≤ n) :
    Fin.tail (tailPoint (m + 1) point) = tailPoint m point := by
  funext j
  simp only [Fin.tail_def, tailPoint, Fin.val_succ,
    show n - (m + 1) + (j.val + 1) = n - m + j.val by omega]

/-- **A member's window point at the endpoint is the tail of the host point** that its window
covers. -/
theorem windowPoint_tail (kind : MemberKind) {n : ℕ} (point : Fin n → F128)
    (fits : geometry.recordBits family + 1 ≤ n) :
    kind.windowPoint geometry family (tailPoint (geometry.recordBits family + 1) point) =
      tailPoint (kind.window geometry family) point := by
  have tail := record_suffix point fits
  cases kind <;> first | rfl | exact tail

/-- Reading the block that holds the honest fields gives `fieldValues`. -/
private theorem blockField_honest (shared : SharedPoints geometry.ports)
    (params : Epoch1.Parameters geometry family)
    (table : Vertex (geometry.recordBits family) → Epoch1.Row geometry family)
    (endpoint : Fin (geometry.recordBits family + 1) → F128) (first : ℕ)
    (blocks : List (List F128))
    (block : blocks.getD first [] = List.ofFn (fieldOutputs shared params table endpoint)) :
    blockField first blocks = fieldValues shared params table endpoint := by
  funext j
  unfold blockField
  rw [block]
  by_cases inside : j < (Epoch1.fieldPlan geometry family).length <;>
    simp [fieldValues, List.getD_eq_getElem?_getD, inside]

/-- **Every terminal of a crossing family is its summand at its point**, when the block at the
family's first member holds the honest fields.

How to read it. `first` is the index of the family's first member. `blocks` lists every member's
output block. The conclusion is `ClaimTermAgrees` for each claim of the family.

Why each premise is there:
* `fits`: the host's point covers the lane and the record point, as in any host of the family.
* `unused`: the ranks past the family's capacity are unused rows. The terminals read the fields,
  which sum over the allocated ranks only. The summands range over all ranks.
* `block`: the block at `first` is the `LinkWeights` member's honest output.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::expected_final_claim`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::FamilyEnd::at` -/
theorem crossing_claims_agree (statement : S)
    (slice : Fin (crossingContract geometry family view input).drawCount → F128) (first : ℕ)
    (data : O.Data) {n : ℕ} (point : Fin n → F128)
    (fits : geometry.recordBits family + 1 ≤ n)
    (unused : PastCapacityUnused geometry family (view data family))
    (nativeValues : List F128) (blocks : List (List F128))
    (block : blocks.getD first [] = List.ofFn (fieldOutputs (input statement).shared
      (sliceParameters geometry family (General.sliceAt slice)) (view data family)
      (tailPoint (geometry.recordBits family + 1) point))) :
    ∀ c ∈ (crossingContract geometry family view input).claims statement slice first,
      ClaimTermAgrees data point nativeValues blocks c := by
  intro c listed _
  obtain ⟨kind, own, rfl⟩ := List.mem_map.mp listed
  have terminal := terminal_honest geometry family (input statement)
    (sliceParameters geometry family (General.sliceAt slice)) (view data)
    (tailPoint (geometry.recordBits family + 1) point) kind own unused
  rw [windowPoint_tail geometry family kind point fits] at terminal
  dsimp only [familyClaim, MemberKind.shape]
  rw [endpointLane_ofFn point fits,
    blockField_honest geometry family _ _ _ _ first blocks block]
  exact terminal

end BinaryJoltQed.Piop.Reduce.Ports.Ported
