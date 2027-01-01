// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Test} from "./Test.sol";
import {KeccakTranscript, KeccakState} from "../src/KeccakTranscript.sol";

/// @notice The lane's Keccak-256 sponge against the fixtures an independent
///         Keccak-256 generates (`scripts/evm/make_fixtures.py`): the state
///         after every step and the squeezed bytes of three scripted sessions.
contract KeccakTranscriptTest is Test {
    using KeccakTranscript for KeccakState;
    event Gas(string op, uint256 gas);

    function test_Scripts() public view {
        string memory json = vm.readFile(string.concat(vm.projectRoot(), "/test/fixtures/keccak_transcript.json"));
        bytes memory steps = _fixture("keccak_transcript", ".steps");
        bytes memory sessions = _fixture("keccak_transcript", ".sessions");
        string[] memory ops = abi.decode(vm.parseJson(json, ".ops"), (string[]));
        bytes memory lengths = _fixture("keccak_transcript", ".lengths");
        bytes memory inputLengths = _fixture("keccak_transcript", ".input_lengths");
        bytes memory inputsBlob = _fixture("keccak_transcript", ".inputs_blob");
        bytes memory outputLengths = _fixture("keccak_transcript", ".output_lengths");
        bytes memory outputsBlob = _fixture("keccak_transcript", ".outputs_blob");
        bytes memory states = _fixture("keccak_transcript", ".states");
        uint256 scripts = _count(steps);
        require(_count(sessions) == 2 * scripts, "session count");
        uint256 step = 0;
        uint256 drawn = 0;
        uint256 consumed = 0;
        uint256 produced = 0;
        for (uint256 s = 0; s < scripts; s++) {
            KeccakState memory state = KeccakTranscript.init(_word(sessions, s));
            require(state.state == _word(states, step + s), "initial state");
            uint256 count = _at(steps, s);
            for (uint256 i = 0; i < count; i++) {
                if (keccak256(bytes(ops[step])) == keccak256("absorb")) {
                    uint256 length = _at(inputLengths, step);
                    KeccakTranscript.absorb(state, _slice(inputsBlob, consumed, length));
                    consumed += _padded(length);
                } else {
                    uint256 length = _at(lengths, step);
                    bytes memory out = KeccakTranscript.squeeze(state, length);
                    require(
                        keccak256(out) == keccak256(_slice(outputsBlob, produced, _at(outputLengths, drawn))),
                        "squeezed bytes"
                    );
                    produced += _padded(_at(outputLengths, drawn));
                    drawn++;
                }
                require(state.state == _word(states, step + s + 1), "state");
                step++;
            }
        }
        require(drawn == _count(outputLengths), "draw count");
    }

    function test_ChallengeGas() public {
        KeccakState memory state = KeccakTranscript.init(bytes32(uint256(0x11)));
        uint256 before = gasleft();
        KeccakTranscript.absorb(state, hex"00000000000000000000000000000000");
        emit Gas("absorb", before - gasleft());
        before = gasleft();
        uint256 value = state.challenge();
        emit Gas("challenge", before - gasleft());
        require(value != 0);
    }

    function _slice(bytes memory blob, uint256 offset, uint256 length) private pure returns (bytes memory out) {
        out = new bytes(length);
        for (uint256 i = 0; i < length; i++) {
            out[i] = blob[offset + i];
        }
    }

    /// The blob pads every message to a multiple of 16 bytes.
    function _padded(uint256 length) private pure returns (uint256) {
        return ((length + 15) / 16) * 16;
    }

    function _word(bytes memory words, uint256 index) private pure returns (bytes32) {
        return bytes32((_at(words, 2 * index) << 128) | _at(words, 2 * index + 1));
    }
}
