#!/usr/bin/env python3
"""Convert the fork's Lean/Rust fixtures into the EVM tests' JSON.

Sources (regenerate with BinaryJoltQed/scripts/fixtures/fixtures.sh, never edit):
  BinaryJoltQed/fixtures/duplex_scripts.json, draws.json
  crates/binary-jolt-keccak/tests/vectors/KeccakF-1600-IntermediateValues.txt
  BinaryJoltQed/BinaryJoltQed/Tests/Field.lean (Rust-generated products)
Outputs, each numeric array one hex string (a count word, then 16-byte
big-endian words; `Test._fixture` decodes it as `bytes` and strips the count):
  evm/test/fixtures/{keccakf_zero,duplex,draws,f128}.json
The F128 products cross-check the Rust products against an independent
bit-serial reference and add the reference's own vectors.
"""
import json
import os
import random
import re

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")
FIX = os.path.join(ROOT, "BinaryJoltQed", "fixtures")
OUT = os.path.join(ROOT, "evm", "test", "fixtures")
os.makedirs(OUT, exist_ok=True)


def hex_words(values):
    """Numeric values as one hex string: a leading count word, then 16
    big-endian bytes per value. forge encodes a hex string of exactly 32
    bytes as one `uint256`, so the string is padded to three words, which
    decode as `bytes`; `Test._fixture` reads the count back."""
    words = [f"{int(value):032x}" for value in values]
    words = [f"{len(words):032x}", *words]
    while len(words) < 3:
        words.append("0" * 32)
    return "0x" + "".join(words)


def hex_words_flat(blobs):
    """32-byte values as two 16-byte words each, with the count word."""
    return hex_words(int.from_bytes(blob[i:i + 16], "big") for blob in blobs for i in (0, 16))


def blob_hex(blobs):
    """Messages as 16-byte words, each padded to a multiple of 16: forge
    encodes a 32-byte hex string as a `uint256`, so messages travel in one
    blob beside their lengths."""
    words = []
    for blob in blobs:
        padded = blob + bytes(-len(blob) % 16)
        words += [int.from_bytes(padded[i:i + 16], "big") for i in range(0, len(padded), 16)]
    return hex_words(words)


def write(name, obj):
    path = os.path.join(OUT, name + ".json")
    with open(path, "w") as handle:
        json.dump(obj, handle, separators=(",", ":"))
    print(f"{name}: {os.path.getsize(path)} bytes")


# --- Keccak-f[1600]: the zero state through all 24 rounds (XKCP order). ---
# Each round block ends with its "After iota" matrix: rows of y, columns of x.
# The file holds two runs of 24 rounds: from the zero state, then from that
# output again.
text = open(os.path.join(ROOT, "crates/binary-jolt-keccak/tests/vectors/KeccakF-1600-IntermediateValues.txt")).read()
states = []
for block in re.split(r"--- Round \d+ ---", text)[1:]:
    iota = block.split("After iota:")[-1]
    words = re.findall(r"[0-9A-Fa-f]{16}", iota)[:25]
    assert len(words) == 25, len(words)
    states.append([int(w, 16) for w in words])
assert len(states) == 48, len(states)
# The state before the permutation, after one and after two permutations.
runs = [[0] * 25, states[23], states[47]]
write("keccakf_zero", {"lanes": hex_words(v for row in runs for v in row)})

# --- The lane duplex: step-by-step scripts with the full state after each
# step. forge encodes nested JSON arrays as tuples, so every field is one
# flat array with a per-script step count to index it. ---
duplex = json.load(open(os.path.join(FIX, "duplex_scripts.json")))["fixtures"]["scripts"]


def flat(items):
    return [entry for item in items for entry in item]


steps = [script["steps"] for script in duplex]
write("duplex", {
    "steps": hex_words(len(script) for script in steps),
    "initial_lanes": hex_words(int(lane, 16) for script in duplex for lane in script["initial"]["lanes"]),
    "initial_absorbed": hex_words(script["initial"]["absorb_pos"] for script in duplex),
    "initial_squeezed": hex_words(script["initial"]["squeeze_pos"] for script in duplex),
    "ops": flat([[step["op"] for step in script] for script in steps]),
    "lengths": hex_words(step.get("length", 0) for script in steps for step in script),
    "inputs": flat([["0x" + step.get("bytes", "") for step in script] for script in steps]),
    "outputs": flat([["0x" + step.get("output", "") for step in script] for script in steps]),
    "after_lanes": hex_words(int(lane, 16) for script in steps for step in script for lane in step["state"]["lanes"]),
    "after_absorbed": hex_words(step["state"]["absorb_pos"] for script in steps for step in script),
    "after_squeezed": hex_words(step["state"]["squeeze_pos"] for script in steps for step in script),
})

# --- Challenge draws: the state before and after, and the values drawn. A
# draw's `length` counts field elements (16 bytes each). `challenge_powers`
# draws one element whatever the power count, and the cap family pins the
# largest byte length `challenge_vector` admits and the first it rejects. ---
fixtures = json.load(open(os.path.join(FIX, "draws.json")))["fixtures"]
draws, powers = fixtures["draws"], fixtures["powers"]


def states(family, moment):
    return {
        f"{moment}_lanes": hex_words(int(lane, 16) for item in family for lane in item[moment]["lanes"]),
        f"{moment}_absorbed": hex_words(item[moment]["absorb_pos"] for item in family),
        f"{moment}_squeezed": hex_words(item[moment]["squeeze_pos"] for item in family),
    }


write("draws", {
    **states(draws, "before"),
    **states(draws, "after"),
    "draw_lengths": hex_words(draw["length"] for draw in draws),
    "values": hex_words(int(value, 16) for draw in draws for value in draw["values"]),
    **{f"powers_{key}": value for key, value in {**states(powers, "before"), **states(powers, "after")}.items()},
    "cap_bytes": hex_words(item["length"] for item in fixtures["cap"]),
})

# --- The Keccak-256 sponge of the lane's on-chain challenger: scripted
# sessions against an independent Keccak-256 (pycryptodome), the EVM's
# `keccak256`. A step's state is the sponge's state after it; the Rust
# `KeccakSponge` pins a vector from this reference in its own test. ---
DOMAIN = b"binary-jolt-aggproof/v2"


def keccak256(data):
    from Crypto.Hash import keccak

    return keccak.new(data=data, digest_bits=256).digest()


def sponge(session, ops):
    """`ops`: (tag, message, length) with tag "absorb" or "squeeze"; returns
    the states after init and after every step and the squeezed bytes."""
    state = keccak256(bytes([0]) + DOMAIN + session)
    states, outputs = [state], []
    for tag, message, length in ops:
        if tag == "absorb":
            state = keccak256(bytes([1]) + state + len(message).to_bytes(8, "big") + message)
        else:
            out = b""
            while len(out) < length:
                state = keccak256(bytes([2]) + state)
                out += state
            outputs.append(out[:length])
        states.append(state)
    return states, outputs


PATTERN = bytes(range(256))
sessions = [bytes([0x11]) * 32, bytes([0x22]) * 32, bytes(32)]
scripts = [
    [("absorb", DOMAIN, 0), ("absorb", bytes(16), 0), ("squeeze", b"", 16), ("squeeze", b"", 16),
     ("absorb", bytes(range(32)), 0), ("squeeze", b"", 48), ("absorb", b"", 0), ("squeeze", b"", 16)],
    [("absorb", b"\x01", 0), ("squeeze", b"", 16), ("absorb", PATTERN[:200], 0), ("squeeze", b"", 32)],
    [("squeeze", b"", 16)],
]
states, outputs, ops, lengths = [], [], [], []
for session, script in zip(sessions, scripts):
    run_states, run_outputs = sponge(session, script)
    states.append(run_states[0])
    for (tag, message, length), state in zip(script, run_states[1:]):
        states.append(state)
        ops.append(tag)
        lengths.append(length)
    outputs += run_outputs
# Per session: its initial state, then the state after each of its steps.
write("keccak_transcript", {
    "steps": hex_words(len(script) for script in scripts),
    "sessions": hex_words_flat(sessions),
    "ops": ops,
    "lengths": hex_words(lengths),
    "input_lengths": hex_words(len(message) for _, message, _ in [op for script in scripts for op in script]),
    "inputs_blob": blob_hex(message for _, message, _ in [op for script in scripts for op in script]),
    "output_lengths": hex_words(len(out) for out in outputs),
    "outputs_blob": blob_hex(outputs),
    "states": hex_words_flat(states),
})
# The vector the Rust test pins: session A's first squeeze and state.
VECTOR = {"session": sessions[0].hex(), "challenge": outputs[0].hex(), "state": states[2].hex()}
print("keccak vector:", VECTOR)

# --- F128: the Rust/Lean products plus an independent bit-serial reference. ---
def clmul(a, b):
    result = 0
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
    return result


def reduce256(p):
    low = (1 << 128) - 1
    while p >> 128:
        high = p >> 128
        p = (p & low) ^ high ^ (high << 1) ^ (high << 2) ^ (high << 7)
    return p


def mul(a, b):
    return reduce256(clmul(a, b))


def inverse(a):
    result, exponent, base = 1, (1 << 128) - 2, a
    while exponent:
        if exponent & 1:
            result = mul(result, base)
        base = mul(base, base)
        exponent >>= 1
    return result


lean = open(os.path.join(ROOT, "BinaryJoltQed/BinaryJoltQed/Tests/Field.lean")).read()
products = []
for match in re.finditer(r"ofBitVec 0x([0-9a-f]{32})#128 \* ofBitVec 0x([0-9a-f]{32})#128\)\.toBitVec == 0x([0-9a-f]{32})#128", lean):
    a, b, c = (int(group, 16) for group in match.groups())
    assert mul(a, b) == c, "the bit-serial reference disagrees with the Rust product"
    products.append([str(a), str(b), str(c)])
assert len(products) >= 16, len(products)

rng = random.Random(0x6A7)
vectors = list(products)
edge = [0, 1, 1 << 127, (1 << 128) - 1, 0x87, 1 << 64]
for a in edge:
    for b in edge:
        vectors.append([str(a), str(b), str(mul(a, b))])
for _ in range(256):
    a, b = rng.getrandbits(128), rng.getrandbits(128)
    vectors.append([str(a), str(b), str(mul(a, b))])
inverses = [[str(a), str(inverse(a))] for a in edge[1:] + [rng.getrandbits(128) or 1 for _ in range(16)]]
write("f128", {"products": hex_words(v for vector in vectors for v in vector), "inverses": hex_words(v for vector in inverses for v in vector)})
