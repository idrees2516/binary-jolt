import BinaryJoltQed.Piop.Stages.M.Tail.Tail

/-!
# The verifier's checks on the RV64IM tail

This file states what the verifier checks on a full transcript of the RV64IM tail, in
transcript order, as `eval_rv64iTail` does for RV64I: the checks of each of the six stages, each
run on the input built from the tail input and the earlier outputs.

## Main definitions

* `mBytecodeBatch`: the merged batch of `memory.bytecode` with the M record reduction.
* `configuredBytecodeWithMTranscript`: a transcript of that stage from its challenges, rounds and
  messages.
* `rv64imTailTranscript`: a transcript of the tail from the six stage transcripts.

## Main statements

* `eval_configuredBytecodeWithM`: the halt check, the round checks of the merged batch and the
  terminal check of `memory.bytecode` with the record reduction, as formulas.
* `eval_rv64imTail_of_stages`: the checks of the tail, as the six stages' evaluations.
* `eval_rv64imTail`: the checks of the tail with those of `memory.bytecode`, `reduce.cycles`
  and the auxiliary opening written as formulas; `memory.read`, `memory.value` and
  `open.columns` stay stage evaluations, since their eval theorems are stated at the program's
  rows or split by branch.

## References

* `crates/binary-jolt-verifier/src/verifier/memory/stream.rs:42-54` runs `memory.read`, lines
  81-104 `memory.value` and lines 187-232 `memory.bytecode` with its hosted senders.
* `crates/binary-jolt-verifier/src/verifier/openings.rs:100-109` runs `reduce.cycles`, lines
  127-151 `open.columns`, and lines 212-234 the auxiliary opening.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.Tables (BytecodeGroup)
open BinaryJoltQed.Piop.Integer (ExponentSchedule)
open BinaryJoltQed.Piop.Integer.Bridge
open BinaryJoltQed.Verifier.Transcript (F128)

variable {O : OracleBundle} (bview : BridgeView O) (certificate : PointerCertificateView bview)
  (view : TableView bview.admitted O) (shape : CycleBatchShape bview.admitted)
  {logBits : ℕ} (levels : ExponentSchedule logBits) (otherCount : ℕ)
  (family : (Fin otherCount → TensorClaim view) → MRecordOutput bview certificate →
    Fin (familySize shape) → TensorClaim view)
  (bitsOf : O.Data → BitTable bview.admitted) (oracle : TraceOracle view)
  (aux : AuxClaimOracle levels O)

/-! ## `memory.bytecode` with the record reduction -/

/-- **The merged batch of `memory.bytecode` with the M record reduction**: the configured native
address batch, extended by the record reduction (`hostExtend`). -/
abbrev mBytecodeBatch :
    Batch O (WithValue (ConfiguredBytecodeInput bview.admitted Unit) (BytecodeTerm ⊕ Unit → F128) ×
        (MRecordWeights bview × MRecordInput bview certificate))
      (ConfiguredBytecodeOutput bview.admitted Unit × MRecordOutput bview certificate) :=
  hostExtend (configuredBytecodeBatch bview.bytecode (rv64imAdvice bview.bytecode) bitsOf)
    (mRecordReductionGroup bview certificate)

/-- **The transcript of `memory.bytecode` with the record reduction**: the halt check sends and
draws nothing, then the 18 coefficients `γ`, the batch coefficients `β`, the rounds of the merged
batch, the address claim `z_bc` and the certificate reads `v`. -/
def configuredBytecodeWithMTranscript (γ : BytecodeTerm ⊕ Unit → F128)
    (β : (mBytecodeBatch bview certificate bitsOf).Member → F128)
    (rounds : OracleTranscript (mBytecodeBatch bview certificate bitsOf).roundsSpec)
    (z : F128) (v : Fin certificate.readCount → F128) :
    OracleTranscript (configuredBytecodeWithM bview certificate bitsOf).spec :=
  Stage.seqTranscript _ _ ⟨⟩ (Stage.seqTranscript _ _ ⟨γ, ⟨⟩⟩
    ((mBytecodeBatch bview certificate bitsOf).transcript β rounds (z, v)))

/-- **The verifier's checks of `memory.bytecode` with the M record reduction**, in transcript
order, on the input claims `x = (x_bc, (Ω, x_rec))`. With `b = log K_bc` native rounds and
`m = log_records` record rounds, the merged batch has `N = max b m` rounds, and both blocks end
at its last round.

1. The halt check on the configured rows (`nativeHaltCheck`).
2. The draw of the 17 native coefficients and the `Advice` coefficient `γ`, then of the batch
   coefficients `β = (β_bc, β_rec)`.
3. The round checks of the merged batch from `β_bc c_in + β_rec c_rec`, where
   `c_in = ∑_s γ_s c_s` combines the claimed values of the bytecode terms
   (`configuredInputClaim`) and `c_rec` is the record reduction's input claim. They give the
   batch point `r`, whose last `b` coordinates are the address point `a_bc` and whose last `m`
   are the record point `ρ`, and the final value `v'`.
4. The terminal check
   `v' = s_bc(r) β_bc (z_bc + γ_κ eq(f, a_bc) ∑_y col_y(a_bc)) + s_rec(r) β_rec T_rec(ρ, v)`,
   where `s_bc(r) = ∏_{j < N − b} (1 − r_j)` and `s_rec(r) = ∏_{j < N − m} (1 − r_j)` are the
   blocks' idle factors and `T_rec` is the record reduction's terminal at the sent reads `v`
   (`mRecordTerminal`).

The output is the address claim `z_bc` at `a_bc` with `γ`, beside the record input, `ρ` and `v`;
the committed data is kept.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs:189-234`;
`crates/binary-jolt-verifier/src/stages/engine.rs:748-753` sums the merged terminal. -/
theorem eval_configuredBytecodeWithM
    (x : ConfiguredBytecodeInput bview.admitted Unit ×
      (MRecordWeights bview × MRecordInput bview certificate))
    (d : O.Data) (γ : BytecodeTerm ⊕ Unit → F128)
    (β : (mBytecodeBatch bview certificate bitsOf).Member → F128)
    (rounds : OracleTranscript (mBytecodeBatch bview certificate bitsOf).roundsSpec)
    (z : F128) (v : Fin certificate.readCount → F128) :
    ((configuredBytecodeWithM bview certificate bitsOf).script x).eval d
        (configuredBytecodeWithMTranscript bview certificate bitsOf γ β rounds z v) =
      let B := mBytecodeBatch bview certificate bitsOf
      let b := bview.admitted.logKBytecode
      let m := bview.logRecords
      let claim := β (.inl ()) * configuredInputClaim bview.bytecode x.1 γ +
        β (.inr ()) * x.2.2.claim
      let tr := B.decode claim rounds
      let r := B.point tr
      let v' := B.finalValue claim tr
      let aBc := (MemberWindow.last b (le_max_left b m)).point r
      let ρ := (MemberWindow.last m (le_max_right b m)).point r
      let s_bc := (MemberWindow.last b (le_max_left b m)).idleScale r
      let s_rec := (MemberWindow.last m (le_max_right b m)).idleScale r
      (⟨"public halt", nativeHaltCheck bview.bytecode⟩ :: (B.roundChecks claim tr ++
          [⟨"terminal", decide (v' =
            s_bc * (β (.inl ()) * (z + γ (.inl .kappa) * eqFinalOn bview.bytecode.pub aBc *
              configuredColumnSum bview.bytecode aBc)) +
            s_rec * (β (.inr ()) * mRecordTerminal bview certificate x.2.1 x.2.2 ρ v))⟩]),
        (⟨x.1, γ, aBc, z⟩, ⟨x.2.2, ρ, v⟩), d) := by
  have batch := eval_hostExtend
    (configuredBytecodeBatch bview.bytecode (rv64imAdvice bview.bytecode) bitsOf)
    (mRecordReductionGroup bview certificate) rfl rfl (⟨x.1, γ⟩, x.2) d β rounds (z, v)
  dsimp -zeta only [configuredBytecodeWithM, configuredHostedBytecodeStage,
    BytecodeView.hostedStage, BytecodeView.hostedAddressStage, BytecodeView.haltCheckStage,
    configuredBytecodeWithMTranscript]
  erw [Stage.eval_seq, eval_checkStage]
  dsimp only
  erw [Stage.eval_seq]
  dsimp only
  erw [batch]
  have one (f : (configuredBytecodeBatch bview.bytecode (rv64imAdvice bview.bytecode)
      bitsOf).Member → F128) : ∑ m, f m = f () := Fintype.sum_unique (ι := Unit) f
  have oneRec (f : ((mRecordReductionGroup bview certificate).on
      (configuredBytecodeBatch bview.bytecode (rv64imAdvice bview.bytecode) bitsOf)).Member →
        F128) : ∑ m, f m = f () := Fintype.sum_unique (ι := Unit) f
  have split (f : (mBytecodeBatch bview certificate bitsOf).Member → F128) :
      ∑ m, f m = f (.inl ()) + f (.inr ()) :=
    (Fintype.sum_sum_type f).trans (congrArg₂ (· + ·) (one _) (oneRec _))
  have full (r : Fin (configuredBytecodeBatch bview.bytecode (rv64imAdvice bview.bytecode)
      bitsOf).rounds → F128) :
      ((configuredBytecodeBatch bview.bytecode (rv64imAdvice bview.bytecode) bitsOf).window
        ()).idleScale r = 1 :=
    MemberWindow.idleScale_full r
  have fullRec (r : Fin (mRecordReductionGroup bview certificate).rounds → F128) :
      ((mRecordReductionGroup bview certificate).window ()).idleScale r = 1 :=
    MemberWindow.idleScale_full r
  have claimBc : (mBytecodeBatch bview certificate bitsOf).claim (⟨x.1, γ⟩, x.2) (.inl ()) =
      configuredInputClaim bview.bytecode x.1 γ := rfl
  have claimRec : (mBytecodeBatch bview certificate bitsOf).claim (⟨x.1, γ⟩, x.2) (.inr ()) =
      x.2.2.claim := rfl
  have termBc (a : Fin bview.admitted.logKBytecode → F128) :
      (configuredBytecodeBatch bview.bytecode (rv64imAdvice bview.bytecode) bitsOf).term
        ⟨x.1, γ⟩ a z () =
      z + γ (.inl .kappa) * eqFinalOn bview.bytecode.pub a *
        configuredColumnSum bview.bytecode a := rfl
  have termRec (ρ : Fin bview.logRecords → F128) :
      (mRecordReductionGroup bview certificate).term x.2 ρ v () =
        mRecordTerminal bview certificate x.2.1 x.2.2 ρ v := rfl
  have drawEval (Q : ConfiguredBytecodeInput bview.admitted Unit ×
      (MRecordWeights bview × MRecordInput bview certificate) → O.Data → Prop) :
      ((bview.bytecode.view.draw (rv64imAdvice bview.bytecode) ConfiguredBytecodeInput.toView
        bitsOf Prod.fst Q).script x).eval d ⟨γ, ⟨⟩⟩ = ([], ⟨x, γ⟩, d) := rfl
  simp only [BatchSpec.combinedClaim, split, one, oneRec, full, mul_one, claimBc, claimRec,
    id_eq]
  erw [termBc, termRec, drawEval, fullRec]
  simp only [mul_one, List.nil_append, List.singleton_append]
  rfl

/-- **The transcript of the RV64IM tail**: the transcripts of `memory.read` (`trRead`),
`memory.value` (`trValue`), `memory.bytecode` with the record reduction (`trBytecode`),
`reduce.cycles` (`trCycles`), `open.columns` (`trOpen`) and the auxiliary opening (`trAux`), in
order. -/
def rv64imTailTranscript
    (trRead : OracleTranscript (memoryReadStage bview.admitted bitsOf bview.bytecode.pub).spec)
    (trValue : OracleTranscript (memoryValueStage bview.admitted bitsOf bview.bytecode.pub).spec)
    (trBytecode : OracleTranscript (configuredBytecodeWithM bview certificate bitsOf).spec)
    (trCycles : OracleTranscript (cycleReductionStage view shape).spec)
    (trOpen : OracleTranscript (columnOpeningStage view shape oracle).spec)
    (trAux : OracleTranscript (auxOpeningStage levels aux).spec) :
    OracleTranscript (rv64imTailSpec bview certificate view shape levels bitsOf oracle aux) :=
  Generic.Transcript.append _ (fun _ => _) trRead <|
    Generic.Transcript.append _ (fun _ => _) trValue <|
      Generic.Transcript.append _ (fun _ => _) trBytecode <|
        Generic.Transcript.append _ (fun _ => _) trCycles <|
          Generic.Transcript.append _ (fun _ => _) trOpen <|
            Generic.Transcript.append _ (fun _ => _) trAux ⟨⟩

/-- **The verifier's checks on the RV64IM tail, stage by stage**, in transcript order, each stage
on the input built from the tail input `x` and the earlier outputs (`eval_rv64imTail` writes the
checks of `memory.bytecode`, `reduce.cycles` and the auxiliary opening as formulas):

* `memory.read` at the slot's bit point and `r₃` (`eval_memoryRead`);
* `memory.value` at the output of `memory.read` (`eval_memoryValue`);
* `memory.bytecode` with the record reduction: the halt check on the configured rows, the round
  checks of the merged batch from `β_bc c_in + β_rec c_rec`, and the terminal check, whose record
  term is `mRecordTerminal` at the record point `ρ`;
* `reduce.cycles` at the cycle input, with the pointer claims of the reads at `ρ` among its
  tensor claims (`eval_cycleReduction`);
* the endpoint and opening checks of `open.columns` (`eval_columnOpeningStage`);
* the auxiliary opening's checks of the partials against the auxiliary oracle
  (`eval_auxOpening`), none when the schedule has one level.

The tail outputs nothing and keeps the committed data. -/
theorem eval_rv64imTail_of_stages (x : MTailInput bview certificate view shape levels otherCount)
    (d : O.Data)
    (trRead : OracleTranscript (memoryReadStage bview.admitted bitsOf bview.bytecode.pub).spec)
    (trValue : OracleTranscript (memoryValueStage bview.admitted bitsOf bview.bytecode.pub).spec)
    (trBytecode : OracleTranscript (configuredBytecodeWithM bview certificate bitsOf).spec)
    (trCycles : OracleTranscript (cycleReductionStage view shape).spec)
    (trOpen : OracleTranscript (columnOpeningStage view shape oracle).spec)
    (trAux : OracleTranscript (auxOpeningStage levels aux).spec) :
    (rv64imTail bview certificate view shape levels otherCount family bitsOf oracle aux x).eval d
        (rv64imTailTranscript bview certificate view shape levels bitsOf oracle aux trRead trValue
          trBytecode trCycles trOpen trAux) =
      let read := ((memoryReadStage bview.admitted bitsOf bview.bytecode.pub).script
        (mReadInputOf x)).eval d trRead
      let value := ((memoryValueStage bview.admitted bitsOf bview.bytecode.pub).script
        (valueInputOfRead read.2.1.openings)).eval d trValue
      let bytecode := ((configuredBytecodeWithM bview certificate bitsOf).script
        (mBytecodeInputOf x read.2.1 value.2.1)).eval d trBytecode
      let cycles := ((cycleReductionStage view shape).script
        (mCycleInputOf family x read.2.1 value.2.1 bytecode.2.1)).eval d trCycles
      let opening := ((columnOpeningStage view shape oracle).script cycles.2.1).eval d trOpen
      let auxOpening := ((auxOpeningStage levels aux).script x.aux).eval d trAux
      (read.1 ++ (value.1 ++ (bytecode.1 ++ (cycles.1 ++ (opening.1 ++ auxOpening.1)))), (),
        d) := by
  rw [rv64imTail_eq_bind, rv64imTailTranscript,
    Stage.Cert.eval_bind (memoryReadStage_cert bview.admitted bitsOf bview.bytecode.pub),
    Stage.Cert.eval_bind (memoryValueStage_cert bview.admitted bitsOf bview.bytecode.pub),
    Stage.Cert.eval_bind (configuredBytecodeWithM_cert bview certificate bitsOf),
    Stage.Cert.eval_bind (cycleReductionStage_cert view shape),
    Stage.Cert.eval_bind (columnOpeningStage_cert view shape oracle),
    Stage.Cert.eval_bind_output (auxOpeningStage_cert levels aux)]

/-- **The verifier's checks on the RV64IM tail**, in transcript order, as formulas where the
stages' eval theorems give them. On the transcripts of `memory.read` and `memory.value`, the
challenges, rounds and messages of `memory.bytecode` (`γ_bc`, `β_bc`, the rounds, `z_bc`, the
certificate reads `v_rec`) and of `reduce.cycles` (`θ`, `β_red`, the rounds, the column values
`C`), and the transcript of `open.columns`:

1. `memory.read` at the slot's bit point and `r₃` and `memory.value` on its openings, at the
   configured rows (their stage evaluations: `eval_memoryRead` and `eval_memoryValue` state the
   checks at the program's rows).
2. `memory.bytecode` with the record reduction (`eval_configuredBytecodeWithM`): the halt check
   on the configured rows, the round checks of the merged batch from
   `β_bc c_in + β_rec c_rec`, which give the batch point `r_bc` with the address point `a_bc` as
   its last `b` coordinates and the record point `ρ` as its last `m`, and the terminal check
   `v' = s_bc β_bc (z_bc + γ_κ eq(f, a_bc) ∑_y col_y(a_bc)) + s_rec β_rec T_rec(ρ, v_rec)`.
3. `reduce.cycles` (`eval_cycleReduction`) on the cycle input `cyc`, whose tensor claims include
   the pointer claims of the reads at `ρ`: the round checks from `σ = ∑_m β_m claim_m`, which give
   `r₆` and `v₆`, then `v₆ = e` for `e = ∑_m β_m term_m(r₆, C)` over the members that do not
   defer, unless the family defers.
4. `open.columns` on the output of `reduce.cycles` (its stage evaluation;
   `eval_columnOpeningStage` splits it into the deferred and the direct opening).
5. The auxiliary opening (`eval_auxOpening`): with two levels or more, that every partial at the
   auxiliary point, as the payload oracle answers it, is the claimed one; with one level,
   nothing.

The tail outputs nothing and keeps the committed data. -/
theorem eval_rv64imTail (x : MTailInput bview certificate view shape levels otherCount)
    (d : O.Data)
    (trRead : OracleTranscript (memoryReadStage bview.admitted bitsOf bview.bytecode.pub).spec)
    (trValue : OracleTranscript (memoryValueStage bview.admitted bitsOf bview.bytecode.pub).spec)
    (γBc : BytecodeTerm ⊕ Unit → F128)
    (βBc : (mBytecodeBatch bview certificate bitsOf).Member → F128)
    (roundsBc : OracleTranscript (mBytecodeBatch bview certificate bitsOf).roundsSpec)
    (zBc : F128) (vRec : Fin certificate.readCount → F128)
    (θ : CycleCoefficients shape) (βReduce : CycleBatchMember shape.familyCount.isSome → F128)
    (roundsReduce : OracleTranscript (cycleBatch view shape).roundsSpec)
    (C : Fin view.traceColumns → F128)
    (trOpen : OracleTranscript (columnOpeningStage view shape oracle).spec) :
    (rv64imTail bview certificate view shape levels otherCount family bitsOf oracle aux x).eval d
        (rv64imTailTranscript bview certificate view shape levels bitsOf oracle aux trRead trValue
          (configuredBytecodeWithMTranscript bview certificate bitsOf γBc βBc roundsBc zBc vRec)
          (cycleTranscript view shape θ βReduce roundsReduce C) trOpen ⟨⟩) =
      -- `memory.read` and `memory.value` at the configured rows
      let read := ((memoryReadStage bview.admitted bitsOf bview.bytecode.pub).script
        (mReadInputOf x)).eval d trRead
      let value := ((memoryValueStage bview.admitted bitsOf bview.bytecode.pub).script
        (valueInputOfRead read.2.1.openings)).eval d trValue
      -- `memory.bytecode` with the record reduction: rounds to `r_bc`, then `z_bc` and `v_rec`
      let xBc := mBytecodeInputOf x read.2.1 value.2.1
      let B_bc := mBytecodeBatch bview certificate bitsOf
      let b := bview.admitted.logKBytecode
      let m := bview.logRecords
      let claim_bc := βBc (.inl ()) * configuredInputClaim bview.bytecode xBc.1 γBc +
        βBc (.inr ()) * xBc.2.2.claim
      let tr_bc := B_bc.decode claim_bc roundsBc
      let r_bc := B_bc.point tr_bc
      let aBc := (MemberWindow.last b (le_max_left b m)).point r_bc
      let ρ := (MemberWindow.last m (le_max_right b m)).point r_bc
      let s_bc := (MemberWindow.last b (le_max_left b m)).idleScale r_bc
      let s_rec := (MemberWindow.last m (le_max_right b m)).idleScale r_bc
      -- `reduce.cycles`: rounds to `r₆`, then the column values `C`
      let cyc := mCycleInputOf family x read.2.1 value.2.1
        (⟨xBc.1, γBc, aBc, zBc⟩, ⟨xBc.2.2, ρ, vRec⟩)
      let B_red := cycleBatch view shape
      let σ := ∑ m, βReduce m * m.claim cyc θ
      let tr_red := B_red.decode σ roundsReduce
      let r₆ := B_red.point tr_red
      let v₆ := B_red.finalValue σ tr_red
      let e := ∑ m, if cycleDeferred view shape = some m then 0 else βReduce m * m.term cyc θ r₆ C
      -- `open.columns` on the output of `reduce.cycles`
      let opening := ((columnOpeningStage view shape oracle).script
        ⟨r₆, C, ((cycleDeferred view shape).map fun _ => v₆ - e).map fun ρ' =>
          ⟨cyc.family, θ.γF, familyWeight βReduce, ρ'⟩⟩).eval d trOpen
      (read.1 ++ (value.1 ++
        ((⟨"public halt", nativeHaltCheck bview.bytecode⟩ :: (B_bc.roundChecks claim_bc tr_bc ++
          [⟨"terminal", decide (B_bc.finalValue claim_bc tr_bc =
            s_bc * (βBc (.inl ()) * (zBc + γBc (.inl .kappa) *
              eqFinalOn bview.bytecode.pub aBc * configuredColumnSum bview.bytecode aBc)) +
            s_rec * (βBc (.inr ()) *
              mRecordTerminal bview certificate xBc.2.1 xBc.2.2 ρ vRec))⟩])) ++
        ((B_red.roundChecks σ tr_red ++
          [⟨"terminal", decide (cycleDeferred view shape ≠ none ∨ v₆ = e)⟩]) ++
        (opening.1 ++
          if h : levels.nonterminalCount = 0 then [] else [⟨"auxiliary opening",
            decide (∀ b, auxPartial levels (aux.f d) x.aux.point b =
              x.aux.partials ⟨(), h⟩ b)⟩])))),
        (), d) := by
  refine (eval_rv64imTail_of_stages bview certificate view shape levels otherCount family bitsOf
    oracle aux x d trRead trValue _ _ trOpen ⟨⟩).trans ?_
  dsimp only
  rw [eval_configuredBytecodeWithM, eval_auxOpening, ← cycleReduction_eq_script,
    eval_cycleReduction]

end BinaryJoltQed.Piop.Stages
