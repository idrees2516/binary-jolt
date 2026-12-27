import BinaryJoltQed.Piop.Binary.Proofs.Field
import BinaryJoltQed.Piop.Binary.Proofs.Sound
import BinaryJoltQed.Constraints.Run.Proofs.Records.Gf128

/-!
# The binary view on typed records

On Boolean columns the view's product equation is the typed record relation.

* A Boolean word column packs to the field reading of the word (`wordValue_bitColumn` in
  `Proofs/Field.lean`).
* For Zbc, the residual of a record vanishes exactly when `CarrylessRecord.ProductHolds` holds
  (`residual_eq_zero_iff_productHolds`). This covers the `CLMULR` mask on the committed word.
* For Xgf128, the residual vanishes exactly when `GfProductHolds` holds
  (`residual_eq_zero_iff_gfProductHolds`), and the gather sources are `gfSourceOrder` in order
  (`gf128_sources`).
* The `ADVICE` column is a scalar, and its bit-zero read is the selector
  (`GfColumns.advice_bitZero`). Honest columns satisfy `GfColumns` (`GfColumns.of_honest`), so
  an honest record has zero residual (`residual_eq_zero_of_honest`).
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive Verifier.Transcript
open Integer.Bridge (rawField)
open VirtualOperands (SourceId)
open Constraints.Run (CarrylessRecord CarrylessRow GfRecord GfSource GfSources GfProductHolds
  GfStep gfRoles gfSourceOrder shiftedWord packComplement carrylessShift)
open BF128Ghash Polynomial

/-! ## Zbc -/

/-- **The committed part of a Zbc record is its placed complementary word.** -/
theorem carryless_high (c : Fin 3) (h : Rv64i.Word) :
    ∑ bit ∈ Finset.range 64, BinaryKind.packWeight .carryless (some c) bit * bitColumn h bit =
      ofBitVec (packComplement (carrylessOp c) h) := by
  fin_cases c
  · exact sum_shifted_bitColumn h le_rfl
  · exact wordValue_bitColumn h
  · show ∑ bit ∈ Finset.range 64, (if bit < 63 then rawField (2 ^ bit) else 0) * bitColumn h bit =
      ofBitVec ((h &&& (BitVec.allOnes 64 >>> 1)).setWidth 128)
    rw [← wordValue_bitColumn, wordValue]
    refine Finset.sum_congr rfl fun bit _ => ?_
    rw [bitColumn_mask h bit]
    split_ifs <;> simp

/-- One role term on a source whose word is `w`, at shift `s ≤ 64`. -/
private theorem roleValue_single (word : SourceId → F128) (source : SourceId) (w : Rv64i.Word)
    {s : ℕ} (hs : s ≤ 64) (hWord : word source = ofBitVec (w.setWidth 128)) :
    roleValue [⟨source, s⟩] word = ofBitVec (w.setWidth 128 <<< s) := by
  simp [roleValue, RoleTerm.value, hWord, rawField_mul_word w hs]

/-- The Zbc residual in typed words, for any shift of the output word. -/
private theorem carryless_residual (word : SourceId → F128) (a b o : Rv64i.Word) {s : ℕ}
    (hs : s ≤ 64) (P : F128) (ha : word .rs1Value = ofBitVec (a.setWidth 128))
    (hb : word .rs2Value = ofBitVec (b.setWidth 128))
    (ho : word .rdOut = ofBitVec (o.setWidth 128)) :
    roleValue [⟨.rs1Value, 0⟩] word * roleValue [⟨.rs2Value, 0⟩] word +
        roleValue [⟨.rdOut, s⟩] word + P =
      ofBitVec (a.setWidth 128) * ofBitVec (b.setWidth 128) + ofBitVec (o.setWidth 128 <<< s) +
        P := by
  rw [roleValue_single word _ a (Nat.zero_le _) ha, roleValue_single word _ b (Nat.zero_le _) hb,
    roleValue_single word _ o hs ho,
    BitVec.shiftLeft_zero, BitVec.shiftLeft_zero]

namespace BinaryView

variable {O : OracleBundle} (view : BinaryView O)

/-- On a Boolean column, the source word of a record is the field reading of the typed word. -/
theorem sourceWord_eq (data : O.Data) (source : SourceId) (record : ℕ) (w : Rv64i.Word)
    (h : view.source data source (view.pointer data record) = bitColumn w) :
    view.sourceWord data source record = ofBitVec (w.setWidth 128) := by
  rw [sourceWord, h, wordValue_bitColumn]

/-- **On Boolean columns the Zbc product equation is the carry-less record relation.** The
residual of the record vanishes exactly when the carry-less product of the row's sources equals
the shifted output word XOR the placed complementary word.

How to read it: the premise `hColumns` says the view's columns at the record are those of the
typed record `r` and its row. The `CLMULR` mask comes from the packing weights.
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::terminal`,
`crates/binary-jolt-verifier/src/stages/link/binary/gf.rs::pack_h` -/
theorem residual_eq_zero_iff_productHolds (data : O.Data) (record : ℕ) (r : CarrylessRecord)
    (row : CarrylessRow) (hKind : view.kind = .carryless)
    (hColumns : view.CarrylessColumns data record r row) :
    view.residual data record = 0 ↔ r.ProductHolds row := by
  obtain ⟨cycle, op, complement⟩ := r
  obtain ⟨c, hClass, hOp⟩ := hColumns.class_eq
  dsimp only at hOp
  subst hOp
  have hHigh : view.high data record = ofBitVec (packComplement (carrylessOp c) complement) := by
    rw [high, hClass, hKind, hColumns.committed]
    exact carryless_high c complement
  have ha := view.sourceWord_eq data _ record _ hColumns.rs1
  have hb := view.sourceWord_eq data _ record _ hColumns.rs2
  have ho := view.sourceWord_eq data _ record _ hColumns.rdOut
  rw [residual, left, right, virtualPart, hHigh, CarrylessRecord.ProductHolds, product_eq_xor_iff]
  simp only [roleTable, hClass, hKind]
  fin_cases c
  · exact iff_of_eq (congrArg (· = 0) (carryless_residual _ _ _ _ (Nat.zero_le 64) _ ha hb ho))
  · exact iff_of_eq (congrArg (· = 0) (carryless_residual _ _ _ _ le_rfl _ ha hb ho))
  · exact iff_of_eq (congrArg (· = 0)
      (carryless_residual _ _ _ _ (by norm_num : 63 ≤ 64) _ ha hb ho))

end BinaryView

/-! ## Xgf128 -/

/-- **The Xgf128 gather sources are the record sources in wire order.**
`crates/binary-jolt-verifier/src/bitz/bridge/gf.rs::SOURCES` -/
theorem gf128_sources : BinaryKind.sources .gf128 = gfSourceOrder.map gfSourceId := rfl

/-- **The Xgf128 role table is the record role table**, term by term. -/
theorem gf128_roles (c : Fin 3) :
    BinaryKind.roles .gf128 c = ⟨(gfRoles (gfOp c)).left.map gfTerm,
      (gfRoles (gfOp c)).right.map gfTerm, (gfRoles (gfOp c)).virtualPart.map gfTerm⟩ := by
  fin_cases c <;> rfl

/-- **The product roles read only word sources**: no role term of any class reads the
`ADVICE` selector or the immediate.
`crates/binary-jolt-verifier/src/bitz/bridge/gf.rs::roles` -/
theorem gfRoles_roleSource (op : Ext.Gf128.Op) :
    ∀ term ∈ (gfRoles op).left ++ (gfRoles op).right ++ (gfRoles op).virtualPart,
      gfRoleSource term.1 = true := by
  cases op <;> decide

/-- On words read through `gfSourceId`, a role's value is the record role's value. The premise
asks for the words of the role's own sources only. -/
theorem roleValue_gfTerm (word : SourceId → F128) (s : GfSources) (terms : List (GfSource × ℕ))
    (hWord : ∀ term ∈ terms, word (gfSourceId term.1) = ofBitVec ((s.read term.1).setWidth 128)) :
    roleValue (terms.map gfTerm) word = s.roleValue terms := by
  induction terms with
  | nil => rfl
  | cons term terms ih =>
    rw [List.forall_mem_cons] at hWord
    simp only [roleValue, GfSources.roleValue, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih hWord.2, RoleTerm.value, gfTerm, hWord.1, shiftedWord_eq]

/-- The committed part of an Xgf128 record is its high increment at $X^{64}$. -/
theorem gf128_high (h : Rv64i.Word) (c : Option (Fin 3)) :
    ∑ bit ∈ Finset.range 64, BinaryKind.packWeight .gf128 c bit * bitColumn h bit =
      shiftedWord h 64 := by
  rw [shiftedWord_eq, rawField_mul_word h le_rfl]
  exact sum_shifted_bitColumn h le_rfl

namespace BinaryView

variable {O : OracleBundle} (view : BinaryView O)

/-- **On Boolean columns the Xgf128 product equation is the record relation.** The residual of
the record vanishes exactly when `GfProductHolds` holds for its sources.

How to read it: the premise `hColumns` says the view's columns at the record are those of the
typed record `r` and its sources `s`.
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::terminal` -/
theorem residual_eq_zero_iff_gfProductHolds (data : O.Data) (record : ℕ) (r : GfRecord)
    (s : GfSources) (hKind : view.kind = .gf128) (hColumns : view.GfColumns data record r s) :
    view.residual data record = 0 ↔ GfProductHolds s r := by
  obtain ⟨c, hClass, hOp⟩ := hColumns.class_eq
  have hRole : ∀ terms : List (GfSource × ℕ), (∀ term ∈ terms, gfRoleSource term.1 = true) →
      roleValue (terms.map gfTerm) (fun x => view.sourceWord data x record) =
        s.roleValue terms := fun terms hTerms =>
    roleValue_gfTerm _ s terms fun term hTerm =>
      view.sourceWord_eq data _ record _ (hColumns.source term.1 (hTerms term hTerm))
  have hSources := gfRoles_roleSource r.op
  simp only [List.mem_append, or_imp, forall_and] at hSources
  have hHigh : view.high data record = r.highValue := by
    rw [high, hKind, hColumns.committed]
    exact gf128_high _ _
  rw [residual, left, right, virtualPart, hHigh, GfProductHolds]
  simp only [roleTable, hClass, hKind, gf128_roles, hOp]
  rw [hRole _ hSources.1.1, hRole _ hSources.1.2, hRole _ hSources.2]

/-- **The `ADVICE` membership read returns the selector.** The membership weight reads the
`ADVICE` column at bit 0 only. On a scalar column that read is the selector itself.
`crates/binary-jolt-verifier/src/bitz/bridge/classes.rs::membership_weights` -/
theorem GfColumns.advice_bitZero {data : O.Data} {record : ℕ} {r : GfRecord} {s : GfSources}
    (hColumns : view.GfColumns data record r s) :
    view.source data .advice (view.pointer data record) 0 = if s.advice then 1 else 0 := by
  rw [hColumns.advice, scalarColumn]

/-- **An `ADVICE` row passes the membership read**: when the selector is set, the bit-0 read of
the `ADVICE` column is one, as `MembershipHolds` asks.
`crates/binary-jolt-verifier/src/bitz/bridge/classes.rs::membership` -/
theorem GfColumns.advice_eq_one {data : O.Data} {record : ℕ} {r : GfRecord} {s : GfSources}
    (hColumns : view.GfColumns data record r s) (hAdvice : s.advice = true) :
    view.source data .advice (view.pointer data record) 0 = 1 := by
  simp [GfColumns.advice_bitZero view hColumns, hAdvice]

/-- **Honest columns satisfy `GfColumns`.** Take an Xgf128 step and a record whose class names
the step's operation. Suppose each source column at the record's cycle is the honest trace
column (`gfCycleColumn`), and the committed column is the high increment. Then the view's
columns are those of the step's record and sources.

Why it is here: it shows that the premise of `residual_eq_zero_iff_gfProductHolds` holds on
honest rows, where `ADVICE` is a scalar one at every word bit.
`crates/binary-jolt-verifier/src/bitz/bridge/claims.rs::SourceId::native_value` -/
theorem GfColumns.of_honest (data : O.Data) (record : ℕ) (st : GfStep) (c : Fin 3)
    (hClass : view.classOf record = some c) (hOp : gfOp c = st.instr.op)
    (hSources : ∀ src, view.source data (gfSourceId src) (view.pointer data record) =
      gfCycleColumn st.sources src)
    (hCommitted : view.committed data record = bitColumn st.record.highIncrement) :
    view.GfColumns data record st.record st.sources where
  class_eq := ⟨c, hClass, hOp⟩
  source src hSrc := by
    rw [hSources src]
    cases src <;> first | rfl | exact absurd hSrc (by decide)
  advice := hSources .advice
  committed := hCommitted

/-- **An honest Xgf128 record has zero residual.** Under the honest columns of
`GfColumns.of_honest`, the product equation of the record holds. -/
theorem residual_eq_zero_of_honest (data : O.Data) (record : ℕ) (st : GfStep) (c : Fin 3)
    (hKind : view.kind = .gf128) (hClass : view.classOf record = some c)
    (hOp : gfOp c = st.instr.op)
    (hSources : ∀ src, view.source data (gfSourceId src) (view.pointer data record) =
      gfCycleColumn st.sources src)
    (hCommitted : view.committed data record = bitColumn st.record.highIncrement) :
    view.residual data record = 0 :=
  (view.residual_eq_zero_iff_gfProductHolds data record _ _ hKind
    (GfColumns.of_honest view data record st c hClass hOp hSources hCommitted)).2
    st.record_holds.product

end BinaryView

end BinaryJoltQed.Piop.Binary
