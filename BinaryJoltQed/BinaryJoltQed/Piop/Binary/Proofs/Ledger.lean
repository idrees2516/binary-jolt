import BinaryJoltQed.Piop.Binary.Defs.Sound
import BinaryJoltQed.Piop.Ledger.Defs.Epoch1.Schedule

/-!
# The binary draws against the ledger

The epoch-1 ledger prices each draw phase by `phaseLoss`, in units of $1/q$. This file compares
the two binary phases that this development bounds with the ledger's price.

* The non-closing `BinaryGather` phase draws the membership point and five gather coefficients.
  The ledger charges $m + 1$ (`binaryGather_phaseLoss`), the membership point's $m/q$ plus the
  coefficients' $1/q$ of `binaryError`.
* The `BinaryRecords` phase draws the record coefficients, the record point and the mirror
  draws. The ledger charges at least $m + 1$ (`binaryRecords_le_phaseLoss`), which covers the
  record draw's $(m + 1)/q$. With mirror draws it charges $m + 2$.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::register`
-/

namespace BinaryJoltQed.Piop.Binary

open Ledger (phaseLoss group GroupKind)

/-- **The ledger charges $m + 1$ for a non-closing binary gather phase**: $m$ for the membership
point and 1 for the five gather coefficients, which share relation 0.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::register` -/
theorem binaryGather_phaseLoss (logRecords : ℕ) :
    phaseLoss (group (.point logRecords) 0 ++ group (.linear 5) 0) = logRecords + 1 := by
  cases logRecords <;>
    simp [phaseLoss, group, GroupKind.len, GroupKind.loss, Ledger.relationBit, add_comm]

/-- **The ledger charges at least $m + 1$ for the binary record phase**, for $k \ge 1$ record
coefficients and any number of mirror draws. The record draw's Lean bound is $(m + 1)/q$.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::prepare`
-/
theorem binaryRecords_le_phaseLoss (logRecords coefficients mirrors : ℕ)
    (hCoefficients : 0 < coefficients) :
    logRecords + 1 ≤ phaseLoss (group (.linear coefficients) 0 ++ group (.point logRecords) 0 ++
      group (.linear mirrors) 0) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hCoefficients
  cases logRecords <;> cases mirrors <;>
    simp [phaseLoss, group, GroupKind.len, GroupKind.loss, Ledger.relationBit]

end BinaryJoltQed.Piop.Binary
