import BinaryJoltQed.Piop.Binary.Defs.ReflectedWords

/-!
# The register reads with register pairs hold bits

The register reads of `Defs/ReflectedWords.lean` are sums of products of fetched public bits,
register selectors, register history and high increments. A ring hom commutes with each of
them, so over $\mathbb{F}_{2^{128}}$ they are images of the same reads over $\mathbb{F}_2$,
hence bits, once the trace and the high increments are bits. Without high increments the pair
state is the native register history, so the ordinary reads are the native tables.

## Main statements

* `pairState_map`, `registerRead_map`, `pairTag_map`, `reflectedRead_map`: the tables commute
  with a ring hom.
* `pairState_zero`, `registerRead_zero`: with zero high increments, the native tables.
* `registerRead_isBit`, `reflectedRead_isBit`: on a Boolean trace with Boolean high increments,
  each read bit is a bit.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Protocol.Tables (PublicRows logKRam logKBytecode IsBit mapTable ofBool bitHom)

section Map

variable {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {T : ℕ}
  (cfg : Bytecode.Configuration) (widths : Protocol.Layout.ChunkWidths)
  (bits : Fin T → Fin 256 → R) (pub : PublicRows (logKRam widths) (logKBytecode widths))
  (high : Fin 64 → Fin T → R)

/-- The pair state commutes with a ring hom applied to the trace and the high increments. -/
theorem pairState_map (u : Fin 32) (i : Fin 64) (j : Fin T) :
    pairState widths (mapTable φ bits) pub (fun i l => φ (high i l)) u i j =
      φ (pairState widths bits pub high u i j) := by
  simp only [pairState, map_add, map_sum, map_mul, Protocol.Tables.map_indicator,
    Protocol.Tables.rdWa_map, Protocol.Tables.regVal_map]

/-- The register selectors commute with a ring hom. -/
theorem registerSelector_map (r : Fin 3) (u : Fin 32) (j : Fin T) :
    registerSelector widths (mapTable φ bits) pub r u j =
      φ (registerSelector widths bits pub r u j) := by
  fin_cases r
  · exact Protocol.Tables.rs1Ra_map φ widths bits pub _ j
  · exact Protocol.Tables.rs2Ra_map φ widths bits pub _ j
  · exact Protocol.Tables.rdWa_map φ widths bits pub _ j

/-- The ordinary register reads commute with a ring hom. -/
theorem registerRead_map (r : Fin 3) (i : Fin 64) (j : Fin T) :
    registerRead widths (mapTable φ bits) pub (fun i l => φ (high i l)) r i j =
      φ (registerRead widths bits pub high r i j) := by
  simp only [registerRead, map_sum, map_mul, registerSelector_map, pairState_map]

/-- The pair tag commutes with a ring hom. -/
theorem pairTag_map (j : Fin T) :
    pairTag cfg widths (mapTable φ bits) pub j = φ (pairTag cfg widths bits pub j) := by
  rw [pairTag, pairTag, ← Protocol.Tables.fetch_map]
  simp only [Protocol.Tables.map_ofBool]

/-- The reflected high words commute with a ring hom. -/
theorem reflectedRead_map (r : Fin 3) (i : Fin 64) (j : Fin T) :
    reflectedRead cfg widths (mapTable φ bits) pub (fun i l => φ (high i l)) r i j =
      φ (reflectedRead cfg widths bits pub high r i j) := by
  simp only [reflectedRead, reflectedSelector, map_sum, map_mul, registerSelector_map,
    pairState_map, pairTag_map]

end Map

section Zero

variable {R : Type*} [CommRing R] {T : ℕ} (widths : Protocol.Layout.ChunkWidths)
  (bits : Fin T → Fin 256 → R) (pub : PublicRows (logKRam widths) (logKBytecode widths))

/-- **Without high increments the pair state is the native register history** `RegVal`. This
is the state of a configuration without the GF family. -/
theorem pairState_zero : pairState widths bits pub (fun _ _ => 0) =
    Protocol.Tables.regVal widths bits pub := by
  funext u i j
  simp [pairState]

/-- **Without high increments the register reads are the native tables** `Rs1`, `Rs2` and
`RdPre`. -/
theorem registerRead_zero :
    registerRead widths bits pub (fun _ _ => 0) =
      ![Protocol.Tables.rs1 widths bits pub, Protocol.Tables.rs2 widths bits pub,
        Protocol.Tables.rdPre widths bits pub] := by
  funext r i j
  fin_cases r <;> simp [registerRead, registerSelector, pairState_zero, Protocol.Tables.rs1,
    Protocol.Tables.rs2, Protocol.Tables.rdPre]

end Zero

section Bits

variable {F : Type*} [Field F] [CharP F 2] {T : ℕ} (boolBits : Fin T → Fin 256 → Bool)
  (boolHigh : Fin 64 → Fin T → Bool) (cfg : Bytecode.Configuration)
  (widths : Protocol.Layout.ChunkWidths) (pub : PublicRows (logKRam widths) (logKBytecode widths))

/-- Embedded Boolean high increments are the image of the same increments over $\mathbb{F}_2$. -/
theorem embedHigh_eq_map :
    (fun i l => (ofBool (boolHigh i l) : F)) =
      fun i l => bitHom (ofBool (boolHigh i l) : ZMod 2) :=
  funext₂ fun i l => (Protocol.Tables.map_ofBool bitHom (boolHigh i l)).symm

/-- **Each ordinary register read is a bit** on a Boolean trace with Boolean high increments,
over a field of characteristic two.

Why it holds: the reads are the image of the same reads over $\mathbb{F}_2$
(`registerRead_map`), and every element of $\mathbb{F}_2$ maps to 0 or 1. -/
theorem registerRead_isBit (r : Fin 3) (i : Fin 64) (j : Fin T) :
    IsBit (registerRead widths (fun j y => (ofBool (boolBits j y) : F)) pub
      (fun i l => ofBool (boolHigh i l)) r i j) := by
  rw [embedHigh_eq_map, Protocol.Tables.embed_eq_mapTable, registerRead_map]
  exact Protocol.Tables.isBit_bitHom _

/-- **Each reflected bit is a bit** on a Boolean trace with Boolean high increments, over a
field of characteristic two.

Why it holds: as for `registerRead_isBit`, by `reflectedRead_map`. -/
theorem reflectedRead_isBit (r : Fin 3) (i : Fin 64) (j : Fin T) :
    IsBit (reflectedRead cfg widths (fun j y => (ofBool (boolBits j y) : F)) pub
      (fun i l => ofBool (boolHigh i l)) r i j) := by
  rw [embedHigh_eq_map, Protocol.Tables.embed_eq_mapTable, reflectedRead_map]
  exact Protocol.Tables.isBit_bitHom _

end Bits

end BinaryJoltQed.Piop.Binary
