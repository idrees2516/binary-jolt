// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

/// @title The lane's Keccak-256 transcript sponge for on-chain verification.
/// @notice `binary-jolt-aggproof`'s `KeccakSponge`: every transcript event is
///         one `keccak256` — the EVM precompile — over the event's tag, the
///         state and the message, so a contract replays the prover's
///         transcript at the precompile's price. The state is the last hash.
///         Checked against the fixtures an independent Keccak-256 generates.
struct KeccakState {
    bytes32 state;
}

library KeccakTranscript {
    uint256 private constant INIT_TAG = 0;
    uint256 private constant ABSORB_TAG = 1;
    uint256 private constant SQUEEZE_TAG = 2;
    string private constant DOMAIN = "binary-jolt-aggproof/v2";

    /// @notice The initial state: the session id behind the lane's domain label.
    function init(bytes32 session) internal pure returns (KeccakState memory s) {
        s.state = keccak256(abi.encodePacked(uint8(INIT_TAG), DOMAIN, session));
    }

    /// @notice `state = keccak256(1 ‖ state ‖ len ‖ message)`, the length as
    ///         eight big-endian bytes.
    function absorb(KeccakState memory s, bytes memory message) internal pure {
        s.state = keccak256(
            abi.encodePacked(uint8(ABSORB_TAG), s.state, uint64(message.length), message)
        );
    }

    /// @notice One field challenge: the first 16 bytes of the next state,
    ///         least significant first.
    function challenge(KeccakState memory s) internal pure returns (uint256 value) {
        bytes32 next = keccak256(abi.encodePacked(uint8(SQUEEZE_TAG), s.state));
        s.state = next;
        for (uint256 i = 0; i < 16; i++) {
            value |= uint256(uint8(next[i])) << (i << 3);
        }
    }

    /// @notice `length` squeezed bytes, one hash per 32.
    function squeeze(KeccakState memory s, uint256 length) internal pure returns (bytes memory out) {
        out = new bytes(length);
        for (uint256 offset = 0; offset < length; offset += 32) {
            bytes32 next = keccak256(abi.encodePacked(uint8(SQUEEZE_TAG), s.state));
            s.state = next;
            uint256 take = length - offset;
            if (take > 32) {
                take = 32;
            }
            for (uint256 i = 0; i < take; i++) {
                out[offset + i] = next[i];
            }
        }
    }
}
