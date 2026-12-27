import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.EndpointReads
import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.Bigint

/-!
# The word forms of the Keccak partitions and of two Xbigint classes

A ported family sends one word field per word form, before its other fields. Only a port with
an output view stores an increment, so only it has a word form. This file computes the word
forms of both Keccak partitions and of one `MULMOD` and one `INVMOD` class. Each has read-only
ports, which add no form.

## Main statements

* `wordForms_keccak_sponge`: the sponge partition has the one form (0, 25).
* `wordForms_keccak_short`: the short partition has the one form (2, 4).
* `wordForms_bigint_mulmod`, `wordForms_bigint_invmod`: the result port's form alone.
-/

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

/-- **The sponge partition has one word form**: the state port, 25 words. The message port of
`KECCAKF_XOR` has 17 words but is read-only. So it adds no form after (0, 25).

How to read it. The partition's key plan activates both flavours (`keccakKeyCalls`).

`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::word_functionals`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/direction.rs::PortLowering::new` -/
theorem wordForms_keccak_sponge :
    wordForms (keccakWords true keccakKeyCalls) (keccakRoutes true keccakKeyCalls) =
      [(0, 25)] := by
  decide +kernel

/-- **The short partition has one word form**: the written digest port, port 2, with 4 words.
The two message halves are read-only ports, so they add no form. Both flavours share the form.

`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::word_functionals`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/direction.rs::PortLowering::new` -/
theorem wordForms_keccak_short :
    wordForms (keccakWords false keccakKeyCalls) (keccakRoutes false keccakKeyCalls) =
      [(2, 4)] := by
  decide +kernel

/-- **A `MULMOD` class has one word form**: the result port, port 2, with 4 words. Its two
operand ports are read-only.

How to read it. Flavour index 0 is `MULMOD` modulo the secp256k1 base field.

`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::word_functionals`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/direction.rs::PortLowering::new` -/
theorem wordForms_bigint_mulmod : wordForms (bigintWords 0) (bigintRoutes 0) = [(2, 4)] := by
  decide +kernel

/-- **An `INVMOD` class has one word form**: the result port, port 1, with 4 words. Its operand
port is read-only.

How to read it. Flavour index 1 is `INVMOD` modulo the secp256k1 base field.

`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::word_functionals`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/direction.rs::PortLowering::new` -/
theorem wordForms_bigint_invmod : wordForms (bigintWords 1) (bigintRoutes 1) = [(1, 4)] := by
  decide +kernel

end BinaryJoltQed.Piop.Reduce.Ports.Ported
