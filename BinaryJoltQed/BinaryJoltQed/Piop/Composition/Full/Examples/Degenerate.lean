import BinaryJoltQed.Piop.Composition.Full.Headline
import BinaryJoltQed.Piop.Composition.Full.Interface.PathBound
import BinaryJoltQed.Piop.Composition.Full.Program.Proofs.UniqueSource

/-!
# Parts with no challenge satisfy the three headlines

The headlines `FullComplete`, `FullRbrKnowledgeSound` and `FullPathErrorLe` take any value of
`FullProtocolParts`. No field and no premise of a headline ties the parts to Rust's stages. This
file shows that the headlines therefore do not say that Rust's verifier is sound: parts whose
verifier draws no challenge and decides the relation directly satisfy all three.

The verifier of `degenerateParts` receives the witness message and ignores it. Every host step and
every extension stage is the empty step. Its closing script reads the whole committed program
table through the input oracle, with one column query per bit, and checks that some witness
satisfies `FullRelation` at the statement and that table. The check is a classical decision, not
an algorithm, which the `Choreo` language allows. The wire after the message has no move.

* Knowledge soundness holds at every error. The state function is the same at every partial
  transcript: some witness satisfies the relation. A challenge can never turn it from false to
  true, and an accepting transcript makes it true.
* The path bound holds because the protocol has no challenge, so every path sum is zero.
* Completeness holds on an honest input exactly when the input has a witness of the relation.
  For a public program `HonestRun` gives one. For a committed table `HonestRun` names one encoded
  program that halts, while the relation asks every encoded program to halt. A table encodes at
  most one program (`Program.EncodesSource.eq`), so the two agree (`honestRunInRelation`). Any
  parts that satisfy completeness and knowledge soundness with path errors below one need the
  same fact: an honest input outside the relation would be accepted with probability one and
  extracted with probability at most the path error.

The construction needs nothing about the sheets: the relation is decided from the statement and
the input oracle, which the verifier reads in full.

## Main definitions

* `Degenerate.readTable`, `Degenerate.readProgram`: the verifier reads the program table.
* `Degenerate.closeScript`: the closing script that checks the relation.
* `Degenerate.HonestRunInRelation`: an honest input has a witness of the relation.
* `degenerateParts`: the parts with no challenge.

## Main results

* `degenerateParts_rbrKnowledgeSound`: knowledge soundness at every admitted shape.
* `degenerateParts_pathErrorLe`: the path bound.
* `Degenerate.honestRunInRelation`: every honest input has a witness of the relation.
* `degenerateParts_complete`: completeness.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor.FreeM
open Spec.Full.Epoch1 (Shape ProgramIndex)
open Schedule (HostBatches Step Rest BytecodeStage)
open Program (StaticShape CommittedTable ColumnQuery programSlot columnValue Face)
open BinaryJoltQed.Bytecode (Configuration)
open Verifier.Transcript (F128)
open OracleComp
open scoped ENNReal

namespace Degenerate

/-! ### Reading the program table -/

/-- A column of the table at the bits of a row is the table's bit there. -/
theorem columnValue_bits {shape : StaticShape} (table : CommittedTable shape) (face : Face)
    (k : Fin (2 ^ shape.rowBits face)) (c : Fin 256) :
    columnValue table face (Protocol.bits k) c = Protocol.Tables.ofBool (table face k c) := by
  simp [columnValue, Protocol.EvalContext.mleAt, Protocol.eq_bits]

variable (M : OracleBundle)

/-- The verifier reads the partial `i` at the last coordinate `last` of row `k` of face `face`,
with one query, and keeps whether the answer is 1. At the last coordinate 0 the partial is
column `i`, and at 1 it is column `128 + i`. -/
def readEntry (shape : StaticShape) (face : Face) (k : Fin (2 ^ shape.rowBits face))
    (last : F128) (i : Fin 128) :
    Choreo.VerifierComp (.base ((programSlot shape).bundle.sum M)) Bool := do
  let answer : F128 ← Choreo.VerifierComp.query (c₀ := .base ((programSlot shape).bundle.sum M))
    (OracleMap.fst (programSlot shape).bundle M)
    (⟨face, Protocol.bits k, last, i⟩ : ColumnQuery shape)
  pure (decide (answer = 1))

/-- The verifier reads row `k` of face `face`: 256 queries, one per column. -/
def readRow (shape : StaticShape) (face : Face) (k : Fin (2 ^ shape.rowBits face)) :
    Choreo.VerifierComp (.base ((programSlot shape).bundle.sum M)) (Fin 256 → Bool) := do
  let low ← Choreo.VerifierComp.ofFn 128 (readEntry M shape face k 0)
  let high ← Choreo.VerifierComp.ofFn 128 (readEntry M shape face k 1)
  pure fun c => if h : c.val < 128 then low ⟨c, h⟩ else high ⟨c - 128, by omega⟩

/-- The verifier reads face `face`, row by row. -/
def readFace (shape : StaticShape) (face : Face) :
    Choreo.VerifierComp (.base ((programSlot shape).bundle.sum M))
      (Fin (2 ^ shape.rowBits face) → Fin 256 → Bool) :=
  Choreo.VerifierComp.ofFn _ (readRow M shape face)

/-- **The verifier reads the whole committed table**, both faces. -/
def readTable (shape : StaticShape) :
    Choreo.VerifierComp (.base ((programSlot shape).bundle.sum M)) (CommittedTable shape) := do
  let bytecode ← readFace M shape .bytecode
  let image ← readFace M shape .image
  pure fun
    | .bytecode => bytecode
    | .image => image

/-- **The verifier reads the program's input oracle.** A public program has none. -/
def readProgram {cfg : Configuration} :
    (index : ProgramIndex cfg) →
      Choreo.VerifierComp (.base ((programBundleOf index).sum M)) (programBundleOf index).Data
  | .publicProgram => pure ()
  | .committed key => readTable M (StaticShape.ofKey key)

section Eval

variable {M} {shape : StaticShape} {face : Face} (k : Fin (2 ^ shape.rowBits face))
  (d : ((programSlot shape).bundle.sum M).Data)

theorem decide_ofBool (b : Bool) : decide (@Eq F128 (Protocol.Tables.ofBool b) 1) = b := by
  cases b <;> simp [Protocol.Tables.ofBool]

theorem readEntry_eval_zero (i : Fin 128) :
    (readEntry M shape face k 0 i).eval (c := .base _) d =
      ([], d.1 face k (Fin.castAdd 128 i)) := by
  simp only [readEntry, Choreo.VerifierComp.eval_monadBind, Choreo.VerifierComp.eval_monadPure,
    List.append_nil]
  refine Prod.ext rfl ?_
  show decide (@Eq F128 (Memory.Fold.columnPartials _ 0 i) 1) = _
  simp only [Memory.Fold.columnPartials, zero_mul, add_zero, columnValue_bits]
  exact decide_ofBool _

theorem readEntry_eval_one (i : Fin 128) :
    (readEntry M shape face k 1 i).eval (c := .base _) d =
      ([], d.1 face k (Fin.natAdd 128 i)) := by
  simp only [readEntry, Choreo.VerifierComp.eval_monadBind, Choreo.VerifierComp.eval_monadPure,
    List.append_nil]
  refine Prod.ext rfl ?_
  show decide (@Eq F128 (Memory.Fold.columnPartials _ 1 i) 1) = _
  simp only [Memory.Fold.columnPartials, one_mul, ← add_assoc, CharTwo.add_self_eq_zero,
    zero_add, columnValue_bits]
  exact decide_ofBool _

theorem readRow_eval : (readRow M shape face k).eval (c := .base _) d = ([], d.1 face k) := by
  simp only [readRow, Choreo.VerifierComp.eval_monadBind, Choreo.VerifierComp.eval_monadPure,
    Choreo.VerifierComp.eval_ofFn_of_checks_eq_nil _ _ _
      fun i => congrArg Prod.fst (readEntry_eval_zero k d i),
    Choreo.VerifierComp.eval_ofFn_of_checks_eq_nil _ _ _
      fun i => congrArg Prod.fst (readEntry_eval_one k d i),
    readEntry_eval_zero, readEntry_eval_one, List.append_nil]
  refine Prod.ext rfl (funext fun c => ?_)
  dsimp only
  split_ifs with h
  · exact congrArg (d.1 face k) (Fin.ext rfl)
  · exact congrArg (d.1 face k) (Fin.ext (by simp only [Fin.natAdd_mk]; omega))

variable (M) in
theorem readFace_eval (shape : StaticShape) (face : Face)
    (d : ((programSlot shape).bundle.sum M).Data) :
    (readFace M shape face).eval (c := .base _) d = ([], d.1 face) := by
  simp [readFace, readRow_eval]

end Eval

/-- **The read returns the table**, with no check. -/
theorem readTable_eval (shape : StaticShape) (d : ((programSlot shape).bundle.sum M).Data) :
    (readTable M shape).eval (c := .base _) d = ([], d.1) := by
  simp only [readTable, Choreo.VerifierComp.eval_monadBind, readFace_eval,
    Choreo.VerifierComp.eval_monadPure, List.append_nil]
  exact Prod.ext rfl (funext fun face => by cases face <;> rfl)

/-- **The read returns the program's input oracle data**, with no check. -/
theorem readProgram_eval {cfg : Configuration} :
    (index : ProgramIndex cfg) → (d : ((programBundleOf index).sum M).Data) →
      (readProgram M index).eval (c := .base _) d = ([], d.1)
  | .publicProgram, _ => rfl
  | .committed key, d => readTable_eval M (StaticShape.ofKey key) d

/-! ### The closing script -/

/-- Some witness satisfies the relation at the statement and the input oracle data. -/
def inRelation (s : Shape) (x : FullInput s) : Bool :=
  @decide (∃ w, FullRelation fullTyping s x w) (Classical.propDecidable _)

/-- **The closing script.** It reads the program's input oracle in full and checks that some
witness satisfies the relation there. It draws no challenge. -/
def closeScript (s : Shape) (x : PublicStatement s) :
    Rest (committedBundle s) OracleProtocolSpec.done :=
  .verifierRun (readProgram (OracleBundle.of (WitnessMessage s) (messageInterface s)) s.index)
    fun d => Choreo.check "full relation" (inRelation s (x, d))
      (Choreo.done () (OracleMap.toEmpty _))

theorem closeScript_eval (s : Shape) (x : PublicStatement s) (d : (committedBundle s).Data)
    (tr : OracleTranscript OracleProtocolSpec.done) :
    ((closeScript s x).eval d tr).1 = [⟨"full relation", inRelation s (x, d.1)⟩] := by
  simp only [closeScript, Choreo.eval, readProgram_eval, Choreo.eval_check]
  rfl

/-- **The host batches of the degenerate parts.** Every step is empty, and the closing script
decides the relation. -/
def hostBatches (s : Shape) : HostBatches (Unit × PublicStatement s) (committedBundle s) Unit where
  start _ := ()
  bytecode := .plain .pass
  step _ := .pass
  closeWire := OracleProtocolSpec.done
  closeUniform := Choreo.HasUniformChallenges.done
  close i _ := closeScript s i.2

/-- Every stage of the degenerate parts is the empty step, so the body is. -/
theorem fullStep_eq_pass (s : Shape) (facts : Schedule.DerivedFacts) :
    Schedule.fullStep facts s (hostBatches s) (fun _ => Step.pass) = Step.pass := by
  refine Step.chain_eq_pass _ fun a ha => ?_
  obtain ⟨st, -, rfl⟩ := List.mem_map.mp ha
  have host : (hostBatches s).hostStep st = Step.pass := by
    unfold HostBatches.hostStep
    split <;> rfl
  unfold Schedule.guardedStep Schedule.stageStep
  rw [host, ite_self, Step.when_pass]

/-- A step equal to the empty step evaluates as its rest, on some transcript of the rest. -/
theorem eval_run_of_eq_pass {I : Type} {B : OracleBundle} {σ : Type} (t : Step I B σ)
    (empty : t = Step.pass) (i : I) (x : σ) (q : OracleProtocolSpec) (k : σ → Rest B q)
    (d : B.Data) (tr : OracleTranscript (t.wire q)) :
    ∃ tr' : OracleTranscript q, (t.run i x q k).eval d tr = (k x).eval d tr' := by
  subst empty
  exact ⟨tr, rfl⟩

/-- A step equal to the empty step is perfectly complete when its rest is. -/
theorem perfectlyComplete_run_of_eq_pass {I J : Type} {B : OracleBundle} {σ : Type}
    (t : Step I B σ) (empty : t = Step.pass) (i : J → I) (x : J → σ) (q : OracleProtocolSpec)
    (k : J → σ → Rest B q) {relIn : Set ((J × B.Data) × Unit)}
    {relOut : Set ((Unit × OracleBundle.empty.Data) × Unit)}
    (h : Choreo.PerfectlyComplete (fun j => k j (x j)) relIn relOut) :
    Choreo.PerfectlyComplete (fun j => t.run (i j) (x j) q (k j)) relIn relOut := by
  subst empty
  exact h

/-- A step equal to the empty step draws no challenge before the rest `done`. -/
theorem sum_challengeNodesOn_of_eq_pass {I : Type} {B : OracleBundle} {σ : Type} (t : Step I B σ)
    (empty : t = Step.pass) (price : ChallengeNode oracleRoles (t.wire .done) → ℝ≥0∞)
    (path : Path (t.wire .done)) :
    ∑ n ∈ challengeNodesOn oracleRoles (t.wire .done) path, price n = 0 := by
  subst empty
  rfl

/-! ### Knowledge soundness of a verifier that decides the relation -/

/-- **A verifier that accepts only statements with a witness is round-by-round knowledge sound
at every error.** The state function is the same at every partial transcript: some witness
satisfies the input relation. A challenge never turns it from false to true, and an accepting
transcript makes it true. -/
theorem rbrKnowledgeSoundness_of_accepts {protocol : OracleProtocolSpec} {StmtIn StmtOut : Type}
    {In Out : OracleBundle} [∀ c, SampleableType (challengeSpec oracleRoles protocol c)]
    {WitIn : StmtIn × In.Data → Type}
    {W : StmtIn × In.Data → OracleTranscript protocol → Type}
    (V : OracleVerifier protocol StmtIn StmtOut In Out)
    (relIn : (stmt : StmtIn × In.Data) → WitIn stmt → Prop)
    (relOut : (stmt : StmtIn × In.Data) → (tr : OracleTranscript protocol) →
      OracleVerifier.Output StmtOut Out → W stmt tr → Prop)
    (ε : ChallengeNode oracleRoles protocol → ℝ≥0∞)
    (accepts : ∀ stmt tr wit, V.validAcceptance stmt tr {o | relOut stmt tr o wit} →
      ∃ w, relIn stmt w) :
    V.rbrKnowledgeSoundness relIn relOut ε := by
  rw [OracleVerifier.rbrKnowledgeSoundness_iff_using,
    OracleVerifier.rbrKnowledgeSoundnessUsing_iff]
  refine ⟨{
    Witness := fun _ {_} _ _ => Unit
    toFun := fun stmt {_} _ _ _ => ∃ w, relIn stmt w
    extractRoot := fun stmt _ =>
      @dite _ (∃ w, relIn stmt w) (Classical.propDecidable _)
        (fun h => some (Classical.choose h)) fun _ => none
    extractStep := fun _ {_ _} _ _ _ _ => ()
    extractLeaf := fun _ _ _ _ => ()
    emptyTranscript := fun _ _ h => ⟨_, by simp [h], Classical.choose_spec h⟩
    proverMove := fun _ _ _ _ _ _ h => h
    fullTranscript := fun _ _ stmt wit h => accepts stmt _ wit h }, ?_⟩
  intro stmt a next pathPrefix h history
  exact le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun _ ⟨_, hn, hy⟩ => hn hy) zero_le

/-! ### Completeness -/

/-- **An honest input has a witness of the relation.** `honestRunInRelation` proves it. For a
public program `HonestRun` gives a halting run of the program, which is a witness. For a
committed table `HonestRun` names one program that the table encodes and its halting run, while
`FullRelation` asks every program that the table encodes to halt. The two agree because a table
encodes at most one program. Rust identifies the committed program by its key:
`crates/binary-jolt-verifier/src/key.rs::ProgramKey`,
`crates/binary-jolt-verifier/src/program.rs::PublicProgram`. -/
def HonestRunInRelation : Prop :=
  ∀ s (x : FullInput s) w, HonestRun (Program.committedSupplement fullTyping)
    (semanticInstance x.1 x.2) w → ∃ w', FullRelation fullTyping s x w'

/-- **Every honest input has a witness of the relation**: its own witness. A committed table
encodes at most one program, since the image bytes at each listed PC decode to at most one
instruction of `fullSet` (`BinaryJoltQed.Full.fullSet_lawful`). -/
theorem honestRunInRelation : HonestRunInRelation := fun s _ w honest =>
  ⟨w, programRuns_of_honestProgramRun (BinaryJoltQed.Full.fullSet_lawful s.configuration)
    s.index _ honest⟩

/-- The closing script accepts every input in the relation. -/
theorem closeScript_perfectlyComplete (s : Shape) :
    Choreo.PerfectlyComplete (closeScript s)
      {z | ∃ w, FullRelation fullTyping s (z.1.1, z.1.2.1) w} Set.univ := by
  rintro ⟨x, d⟩ _ hw obs hobs
  have ok : inRelation s (x, d.1) = true := @decide_eq_true _ (Classical.propDecidable _) hw
  simp only [Choreo.jointRun, closeScript, Choreo.jointRunAux_verifierRun, readProgram_eval,
    Choreo.jointRunAux_check, Choreo.jointRunAux_finish, ok, support_pure,
    Set.mem_singleton_iff] at hobs
  subst hobs
  exact ⟨rfl, Set.mem_univ _⟩

end Degenerate

open Degenerate

/-- **Parts whose verifier draws no challenge.** The route and the carried value are `Unit`.
Every host step and every extension stage is empty, and the closing script `closeScript` decides
the relation. The honest sheets and the ledger dimensions are arbitrary: the verifier reads
neither. The span map is the unit span. -/
def degenerateParts (sheets : (s : Shape) → FullInput s → Spec.Full.Epoch1.Witness s →
    TraceSheets s) (ledgerParts : Shape → Spec.Full.Epoch1.LedgerInputParts) :
    FullProtocolParts where
  Route _ := Unit
  defaultRoute _ := ()
  honestRoute _ _ _ := ()
  Carried _ := Unit
  batches := Degenerate.hostBatches
  extensions _ _ := Step.pass
  wireSpan _ := unitSpan oracleRoles _
  sheets := sheets
  ledgerParts := ledgerParts


namespace Degenerate

variable (sheets : (s : Shape) → FullInput s → Spec.Full.Epoch1.Witness s → TraceSheets s)
  (ledgerParts : Shape → Spec.Full.Epoch1.LedgerInputParts)

/-- The body of the degenerate parts is the empty step. -/
theorem parts_fullStep_eq_pass (s : Shape) :
    Schedule.fullStep s.derivedFacts s ((degenerateParts sheets ledgerParts).batches s)
      ((degenerateParts sheets ledgerParts).extensions s) = Step.pass :=
  fullStep_eq_pass s s.derivedFacts

/-- The checks of a verifier with the witness message are those of the verifier after it. -/
theorem eval_withMessage {Stmt : Type} {In : OracleBundle} {s : Shape} {rest : OracleProtocolSpec}
    (R : AfterMessage Stmt In s rest) (x : Stmt) (d : In.Data) (m : WitnessMessage s)
    (tr : OracleTranscript rest) :
    ((withMessage R x).eval d ⟨m, tr⟩).1 = ((R x).eval (d, m) tr).1 :=
  congrArg Prod.fst (Choreo.eval_bind (Choreo.attachWitness (messageInterface s) x) R d
    (⟨m, ⟨⟩⟩ : OracleTranscript
      (OracleProtocolSpec.oracle (WitnessMessage s) (messageInterface s) .done)) tr)

/-- **The verifier of the degenerate parts accepts only inputs in the relation.** Its only
check is the relation's. -/
theorem accepts (s : Shape) (x : FullInput s)
    (tr : OracleTranscript ((degenerateParts sheets ledgerParts).spec s)) (L : Set _)
    (h : (Choreo.oracleVerifier ((degenerateParts sheets ledgerParts).verifier s)).validAcceptance
      x tr L) :
    ∃ w, FullRelation fullTyping s x w := by
  obtain ⟨m, tr⟩ := tr
  have checks := ((Choreo.oracleVerifier_validAcceptance_iff _ x.1 x.2 _ L).1 h).1
  rw [FullProtocolParts.verifier, eval_withMessage] at checks
  change ∀ chk ∈ (Choreo.eval ((Schedule.fullStep s.derivedFacts s
      ((degenerateParts sheets ledgerParts).batches s)
      ((degenerateParts sheets ledgerParts).extensions s)).run ((), x.1) () OracleProtocolSpec.done
      fun _ => closeScript s x.1) (x.2, m) tr).1, chk.holds = true at checks
  obtain ⟨tr', eq⟩ := eval_run_of_eq_pass _ (parts_fullStep_eq_pass sheets ledgerParts s)
    ((), x.1) () _ (fun _ => closeScript s x.1) (x.2, m) tr
  rw [eq, closeScript_eval] at checks
  exact @of_decide_eq_true _ (Classical.propDecidable _) (checks _ (.head _))

end Degenerate

/-- **The degenerate parts are round-by-round knowledge sound at every shape**, with the node
error of the parts or any other. -/
theorem degenerateParts_rbrKnowledgeSound (sheets : (s : Shape) → FullInput s →
    Spec.Full.Epoch1.Witness s → TraceSheets s)
    (ledgerParts : Shape → Spec.Full.Epoch1.LedgerInputParts)
    (mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors) (support : SupportFlags) :
    FullRbrKnowledgeSound (degenerateParts sheets ledgerParts) mirrors support :=
  fun s _ _ _ => rbrKnowledgeSoundness_of_accepts _ _ _ _
    fun x tr _ h => Degenerate.accepts sheets ledgerParts s x tr _ h

/-- **The degenerate parts meet the path bound**: they draw no challenge, so every path sum is
zero. -/
theorem degenerateParts_pathErrorLe (sheets : (s : Shape) → FullInput s →
    Spec.Full.Epoch1.Witness s → TraceSheets s)
    (ledgerParts : Shape → Spec.Full.Epoch1.LedgerInputParts)
    (mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors) (support : SupportFlags) :
    FullPathErrorLe (degenerateParts sheets ledgerParts) mirrors support := by
  rintro s - - - ⟨⟨⟩, path⟩
  rw [FullProtocolParts.spanNodeError, sum_withMessageError]
  exact (sum_challengeNodesOn_of_eq_pass _
    (Degenerate.parts_fullStep_eq_pass sheets ledgerParts s) _ path).trans_le zero_le

/-- **The degenerate parts are complete.** Every honest input has a witness of the relation
(`honestRunInRelation`), and the closing script accepts every input that has one. -/
theorem degenerateParts_complete (sheets : (s : Shape) → FullInput s →
    Spec.Full.Epoch1.Witness s → TraceSheets s)
    (ledgerParts : Shape → Spec.Full.Epoch1.LedgerInputParts)
    (mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors) (support : SupportFlags) :
    FullComplete (degenerateParts sheets ledgerParts) mirrors support := by
  intro s _ _ _ oracle
  have run : Choreo.PerfectlyComplete ((degenerateParts sheets ledgerParts).remainingAt s ())
      {z | ∃ w, FullRelation fullTyping s (z.1.1, z.1.2.1) w} Set.univ :=
    perfectlyComplete_run_of_eq_pass _ (Degenerate.parts_fullStep_eq_pass sheets ledgerParts s)
      (fun x => ((), x)) (fun _ => ()) _ (fun x _ => closeScript s x)
      (closeScript_perfectlyComplete s)
  have full := (Choreo.PerfectlyComplete.bind
    (Choreo.attachWitness_perfectlyComplete (I := messageInterface s)
      (rel := fun z _ => ∃ w, FullRelation fullTyping s z w)
      (L := {o | ∃ w, FullRelation fullTyping s (o.1, o.2.1) w}) fun _ _ _ h => h)
    run).completeness oracle
  exact fun x w hw => full x _ (honestRunInRelation s x w hw)

end BinaryJoltQed.Piop.Composition.Full
