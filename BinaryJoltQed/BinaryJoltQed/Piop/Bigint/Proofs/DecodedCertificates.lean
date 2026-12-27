import BinaryJoltQed.Piop.Bigint.Proofs.DecodedRecords
import BinaryJoltQed.Piop.Bigint.Proofs.PhaseDraws

/-!
# The Xbigint membership certificates for the decoded pointers

`Proofs/PhaseDraws.lean` gives the two membership certificates in Rust's draw shape. The
registration certificate takes the premise that every live record points inside the trace. This
file states both certificates for the classes whose pointers are decoded from the commitment.
There the premise holds for any committed pointer (`RegisteredClass.decodedRecords_valid`).

Each class's record reduction is built from the class itself and its own pointer layout
(`decodedClasses`), so a class's live count and code cannot come from another class. Every
pointer layout is over the same trace.

The certificates need no one-hot premise. The one-hot pointer matters when the trace side of a
membership sum is read through the committed indicators. `RecordReduction.push_decodedTable`
gives that step, from the state the pointer certificate yields.

## Main definitions

* `decodedClasses`: the registered classes with their decoded records.

## Main statements

* `decodedRegistrationPoints_checked`: the registration certificate, with no `hValid`.
* `decodedGatherCoefficients_checked`: the gather coefficient certificate.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Bigint

open Interactive Interaction OracleComp Verifier.Transcript
open scoped ENNReal
open VirtualOperands (Weight)
open Integer.Bridge (PointerLayout)
open Router.Slots (Checked Errors)

variable {O : OracleBundle} {n : ℕ}

/-- **The registered classes with their decoded records**: class $j$ has the records of
`registered j`, with the record reduction of `registered j` at its own pointer layout
`pointers j`, and the pointer decoded from `data`.

How to read it: `RegisteredClass.recordReduction` builds each reduction from its class, so
class $j$'s capacity, live count and code come from `registered j` alone. `lives` are the live
counts by flavour. `hPos` and `hLive` are the premises of `RegisteredClass.recordReduction`.
All classes read a trace of $2^{\log T}$ cycles.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register` -/
def decodedClasses (registered : Fin n → RegisteredClass) (lives : Fin 10 → ℕ)
    (hPos : ∀ j, 0 < (registered j).capacity)
    (hLive : ∀ j, (registered j).live lives ≤ (registered j).capacity) {logT : ℕ}
    (pointers : ∀ j, PointerLayout O logT (registered j).logRecords) (data : O.Data) :
    Fin n → ClassRecords O :=
  fun j => (registered j).decodedRecords
    ((registered j).recordReduction lives (hPos j) (hLive j) (pointers j)) data

/-- **Every live record of every decoded class points inside the trace.** -/
theorem decodedClasses_valid (registered : Fin n → RegisteredClass) (lives : Fin 10 → ℕ)
    (hPos : ∀ j, 0 < (registered j).capacity)
    (hLive : ∀ j, (registered j).live lives ≤ (registered j).capacity) {logT : ℕ}
    (pointers : ∀ j, PointerLayout O logT (registered j).logRecords) (data : O.Data) (j : Fin n) :
    ∀ record < (decodedClasses registered lives hPos hLive pointers data j).reduction.live,
      (decodedClasses registered lives hPos hLive pointers data j).pointer record < 2 ^ logT :=
  (registered j).decodedRecords_valid _ data

/-- **The registration phase is checked, for the decoded pointers.** The verifier draws the
registration vector, then runs the rest `k`. Suppose each continuation is checked from "every
class's sums close at its point". Then the whole is checked from "every class's membership
holds". The error is $\max_j m_j/q$.

How to read it: this is `registrationPoints_checked` for `decodedClasses`. Its premise that
pointers lie inside the trace is discharged.

`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register` -/
theorem decodedRegistrationPoints_checked {logT : ℕ} (registered : Fin n → RegisteredClass)
    (lives : Fin 10 → ℕ) (hPos : ∀ j, 0 < (registered j).capacity)
    (hLive : ∀ j, (registered j).live lives ≤ (registered j).capacity)
    (pointers : ∀ j, PointerLayout O logT (registered j).logRecords)
    (advice imm : Weight F128) (data : O.Data)
    {M : OracleBundle} {A : Type} {tail : OracleProtocolSpec} [Choreo.HasUniformChallenges tail]
    {k : (Fin (pointCoordinates (decodedClasses registered lives hPos hLive pointers data)) →
        F128) → Choreo .oracle (.base O) M Unit Unit A tail}
    {post : A → M.Data → Prop}
    {err : Errors (OracleProtocolSpec.challenge
      (Fin (pointCoordinates (decodedClasses registered lives hPos hLive pointers data)) → F128)
      tail)}
    (price : err ⟨.inl ⟨⟩, rfl⟩ =
      (maxPointLength (decodedClasses registered lives hPos hLive pointers data) : ℝ≥0∞) /
        Fintype.card F128)
    (children : ∀ v, Checked (k v) data
      (∀ j, (decodedClasses registered lives hPos hLive pointers data j).SumsClose logT advice
        imm (splitPoints (decodedClasses registered lives hPos hLive pointers data) v j)) post
      (errChild oracleRoles err v)) :
    Checked (.challenge _ k) data
      (∀ j, (decodedClasses registered lives hPos hLive pointers data j).MembershipHolds advice imm)
      post err :=
  registrationPoints_checked logT _ advice imm
    (decodedClasses_valid registered lives hPos hLive pointers data) price children

/-- **The gather coefficients are checked, for the decoded pointers.** The verifier draws Rust's
coefficient vector, then runs the rest `k`. Suppose each continuation is checked from "the
router's sum closes". Then the whole is checked from "every native endpoint closes and every
class's membership sums close". The error is $1/q$.

How to read it: this is `gatherCoefficients_checked` for `decodedClasses`. It has no pointer
premise. `residuals` are the residuals of the native RAM endpoints (`GathersClose`).
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register` -/
theorem decodedGatherCoefficients_checked {logT : ℕ} (registered : Fin n → RegisteredClass)
    (lives : Fin 10 → ℕ) (hPos : ∀ j, 0 < (registered j).capacity)
    (hLive : ∀ j, (registered j).live lives ≤ (registered j).capacity)
    (pointers : ∀ j, PointerLayout O logT (registered j).logRecords) (data : O.Data)
    (taus : ∀ j,
      Fin (decodedClasses registered lives hPos hLive pointers data j).reduction.logRecords → F128)
    (advice imm : O.Data → Weight F128) {endpoints : ℕ} (residuals : Fin endpoints → F128)
    (other : F128)
    {M : OracleBundle} {A : Type} {tail : OracleProtocolSpec} [Choreo.HasUniformChallenges tail]
    {k : (Fin (endpoints + 2 * n) → F128) → Choreo .oracle (.base O) M Unit Unit A tail}
    {post : A → M.Data → Prop}
    {err : Errors (OracleProtocolSpec.challenge (Fin (endpoints + 2 * n) → F128) tail)}
    (price : err ⟨.inl ⟨⟩, rfl⟩ = (Fintype.card F128 : ℝ≥0∞)⁻¹)
    (children : ∀ v, Checked (k v) data
      (GathersClose logT (decodedClasses registered lives hPos hLive pointers data) taus advice imm
        data residuals other v) post (errChild oracleRoles err v)) :
    Checked (.challenge _ k) data
      ((∀ e, residuals e = 0) ∧
        ∀ j, (decodedClasses registered lives hPos hLive pointers data j).SumsClose logT
          (advice data) (imm data) (taus j)) post err :=
  gatherCoefficients_checked logT _ taus advice imm data residuals other price children

end BinaryJoltQed.Piop.Bigint
