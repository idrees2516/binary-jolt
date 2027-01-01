// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {KeccakF} from "./KeccakF.sol";

/// @title The fork's lane transcript sponge for on-chain verification.
/// @notice `binary-jolt-transcript`'s `LaneKeccak`: a Keccak-f[1600] duplex
///         with a 128-byte rate (16 little-endian lanes; capacity 72 bytes),
///         overwrite absorption, no padding, and lazy rate exhaustion:
///         `absorb` resets the squeeze cursor and permutes only when the rate
///         is full and a byte remains; `squeeze` resets the absorb cursor
///         likewise. The initial state is zero with the absorb cursor at 0
///         and the squeeze cursor at the rate.
struct Duplex {
    uint256[25] lanes;
    uint256 absorbed;
    uint256 squeezed;
}

library LaneKeccak {
    uint256 internal constant RATE_BYTES = 128;
    /// @dev The fork's `MAX_CHALLENGE_BYTES`: the longest `challenge_vector`
    ///      the transcript admits, in bytes.
    uint256 internal constant MAX_CHALLENGE_BYTES = 1 << 20;

    /// @notice Whether `challenge_vector` admits a vector of `byteLength` squeezed
    ///         bytes, the fork's length check.
    function within_cap(uint256 byteLength) internal pure returns (bool) {
        return byteLength <= MAX_CHALLENGE_BYTES;
    }

    /// @notice The initial state, then the session id absorbed.
    function init(bytes memory sessionId) internal pure returns (Duplex memory d) {
        d.absorbed = 0;
        d.squeezed = RATE_BYTES;
        absorb(d, sessionId);
    }

    /// @notice Overwrites the input into the rate, permuting as the rate fills.
    function absorb(Duplex memory d, bytes memory input) internal pure {
        if (input.length == 0) {
            return;
        }
        d.squeezed = RATE_BYTES;
        uint256 offset = 0;
        while (offset < input.length) {
            if (d.absorbed == RATE_BYTES) {
                KeccakF.permute(d.lanes);
                d.absorbed = 0;
            }
            uint256 take = input.length - offset;
            if (take > RATE_BYTES - d.absorbed) {
                take = RATE_BYTES - d.absorbed;
            }
            for (uint256 i = 0; i < take; i++) {
                uint256 position = d.absorbed + i;
                uint256 lane = position >> 3;
                uint256 shift = (position & 7) << 3;
                d.lanes[lane] =
                    (d.lanes[lane] & ~(uint256(0xFF) << shift)) |
                    (uint256(uint8(input[offset + i])) << shift);
            }
            d.absorbed += take;
            offset += take;
        }
    }

    /// @notice Reads `length` rate bytes out, permuting as the rate drains.
    function squeeze(Duplex memory d, uint256 length) internal pure returns (bytes memory out) {
        out = new bytes(length);
        if (length == 0) {
            return out;
        }
        d.absorbed = 0;
        uint256 offset = 0;
        while (offset < length) {
            if (d.squeezed == RATE_BYTES) {
                KeccakF.permute(d.lanes);
                d.squeezed = 0;
            }
            uint256 take = length - offset;
            if (take > RATE_BYTES - d.squeezed) {
                take = RATE_BYTES - d.squeezed;
            }
            for (uint256 i = 0; i < take; i++) {
                uint256 position = d.squeezed + i;
                out[offset + i] = bytes1(uint8(d.lanes[position >> 3] >> ((position & 7) << 3)));
            }
            d.squeezed += take;
            offset += take;
        }
    }

    /// @notice One field challenge: 16 squeezed bytes, least significant first.
    function challenge(Duplex memory d) internal pure returns (uint256) {
        bytes memory out = squeeze(d, 16);
        return _element(out, 0);
    }

    /// @notice A vector of field challenges, `challenge_vector` of the fork:
    ///         16 squeezed bytes each, least significant byte first, the
    ///         length capped as the fork caps it. A zero-length draw leaves
    ///         the state and both cursors as they are.
    function draw(Duplex memory d, uint256 elements) internal pure returns (uint256[] memory values) {
        require(within_cap(elements << 4), "challenge vector too long");
        values = new uint256[](elements);
        if (elements == 0) {
            return values;
        }
        bytes memory out = squeeze(d, elements << 4);
        for (uint256 i = 0; i < elements; i++) {
            values[i] = _element(out, i << 4);
        }
    }

    function _element(bytes memory out, uint256 offset) private pure returns (uint256 value) {
        for (uint256 i = 0; i < 16; i++) {
            value |= uint256(uint8(out[offset + i])) << (i << 3);
        }
    }

    /// @notice One field element absorbed, least significant byte first.
    function observe(Duplex memory d, uint256 value) internal pure {
        bytes memory input = new bytes(16);
        for (uint256 i = 0; i < 16; i++) {
            input[i] = bytes1(uint8(value >> (i << 3)));
        }
        absorb(d, input);
    }
}
