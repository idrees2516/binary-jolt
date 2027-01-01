// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Test} from "./Test.sol";
import {LaneKeccak, Duplex} from "../src/LaneKeccak.sol";

/// @notice The lane duplex against the fork's fixtures
///         (`BinaryJoltQed/fixtures`): absorb/squeeze scripts with the full
///         25-lane state after every step, and the challenge draws the Lean
///         verifier's tests pin.
contract LaneKeccakTest is Test {
    using LaneKeccak for Duplex;

    event Gas(string op, uint256 gas);

    function test_Scripts() public view {
        string memory json = vm.readFile(string.concat(vm.projectRoot(), "/test/fixtures/duplex.json"));
        bytes memory steps = _fixture("duplex", ".steps");
        bytes memory initialLanes = _fixture("duplex", ".initial_lanes");
        bytes memory initialAbsorbed = _fixture("duplex", ".initial_absorbed");
        bytes memory initialSqueezed = _fixture("duplex", ".initial_squeezed");
        string[] memory ops = abi.decode(vm.parseJson(json, ".ops"), (string[]));
        bytes memory lengths = _fixture("duplex", ".lengths");
        bytes[] memory inputs = abi.decode(vm.parseJson(json, ".inputs"), (bytes[]));
        bytes[] memory outputs = abi.decode(vm.parseJson(json, ".outputs"), (bytes[]));
        bytes memory afterLanes = _fixture("duplex", ".after_lanes");
        bytes memory afterAbsorbed = _fixture("duplex", ".after_absorbed");
        bytes memory afterSqueezed = _fixture("duplex", ".after_squeezed");
        uint256 scripts = _count(steps);
        uint256 step = 0;
        for (uint256 s = 0; s < scripts; s++) {
            Duplex memory d = _duplex(initialLanes, initialAbsorbed, initialSqueezed, s);
            uint256 count = _at(steps, s);
            for (uint256 i = 0; i < count; i++) {
                if (keccak256(bytes(ops[step])) == keccak256("absorb")) {
                    d.absorb(inputs[step]);
                } else {
                    bytes memory out = d.squeeze(_at(lengths, step));
                    require(keccak256(out) == keccak256(outputs[step]), "squeezed bytes");
                }
                _check(d, afterLanes, step * 25, _at(afterAbsorbed, step), _at(afterSqueezed, step));
                step++;
            }
        }
        require(step == ops.length, "step count");
    }

    /// A draw's length counts field elements, sixteen rate bytes each.
    function test_Draws() public view {
        bytes memory beforeLanes = _fixture("draws", ".before_lanes");
        bytes memory beforeAbsorbed = _fixture("draws", ".before_absorbed");
        bytes memory beforeSqueezed = _fixture("draws", ".before_squeezed");
        bytes memory lengths = _fixture("draws", ".draw_lengths");
        bytes memory values = _fixture("draws", ".values");
        bytes memory afterLanes = _fixture("draws", ".after_lanes");
        bytes memory afterAbsorbed = _fixture("draws", ".after_absorbed");
        bytes memory afterSqueezed = _fixture("draws", ".after_squeezed");
        uint256 draws = _count(beforeAbsorbed);
        require(_count(beforeLanes) == 25 * draws, "draw count");
        uint256 drawn = 0;
        for (uint256 i = 0; i < draws; i++) {
            Duplex memory d = _duplex(beforeLanes, beforeAbsorbed, beforeSqueezed, i);
            uint256 length = _at(lengths, i);
            uint256[] memory out = d.draw(length);
            require(out.length == length, "draw length");
            for (uint256 v = 0; v < length; v++) {
                require(out[v] == _at(values, drawn + v), "drawn value");
            }
            drawn += length;
            _check(d, afterLanes, i * 25, _at(afterAbsorbed, i), _at(afterSqueezed, i));
        }
        require(drawn == _count(values), "value count");
    }

    /// `challenge_powers` draws one challenge whatever the power count.
    function test_Powers() public view {
        bytes memory beforeLanes = _fixture("draws", ".powers_before_lanes");
        bytes memory beforeAbsorbed = _fixture("draws", ".powers_before_absorbed");
        bytes memory beforeSqueezed = _fixture("draws", ".powers_before_squeezed");
        bytes memory afterLanes = _fixture("draws", ".powers_after_lanes");
        bytes memory afterAbsorbed = _fixture("draws", ".powers_after_absorbed");
        bytes memory afterSqueezed = _fixture("draws", ".powers_after_squeezed");
        uint256 count = _count(beforeAbsorbed);
        for (uint256 i = 0; i < count; i++) {
            Duplex memory d = _duplex(beforeLanes, beforeAbsorbed, beforeSqueezed, i);
            d.challenge();
            _check(d, afterLanes, i * 25, _at(afterAbsorbed, i), _at(afterSqueezed, i));
        }
    }

    /// The cap: the longest byte length `challenge_vector` admits, and the
    /// first it rejects.
    function test_Cap() public {
        bytes memory capBytes = _fixture("draws", ".cap_bytes");
        require(_count(capBytes) == 2, "cap count");
        require(LaneKeccak.within_cap(_at(capBytes, 0)), "cap admits");
        require(!LaneKeccak.within_cap(_at(capBytes, 1)), "cap rejects");
        CapProbe probe = new CapProbe();
        vm.expectRevert("challenge vector too long");
        probe.drawTooLong();
    }

    function test_ChallengeGas() public {
        Duplex memory d = LaneKeccak.init(hex"00");
        d.absorb(hex"62696e6172792d6a6f6c742d61676770726f6f662f7632");
        uint256 before = gasleft();
        uint256 first = d.challenge();
        emit Gas("challenge", before - gasleft());
        before = gasleft();
        d.observe(first);
        emit Gas("observe", before - gasleft());
    }

    function _duplex(
        bytes memory lanes,
        bytes memory absorbed,
        bytes memory squeezed,
        uint256 index
    ) private pure returns (Duplex memory d) {
        for (uint256 l = 0; l < 25; l++) {
            d.lanes[l] = _at(lanes, index * 25 + l);
        }
        d.absorbed = _at(absorbed, index);
        d.squeezed = _at(squeezed, index);
    }

    function _check(Duplex memory d, bytes memory lanes, uint256 offset, uint256 absorbed, uint256 squeezed) private pure {
        for (uint256 l = 0; l < 25; l++) {
            require(d.lanes[l] == _at(lanes, offset + l), "lane mismatch");
        }
        require(d.absorbed == absorbed, "absorb cursor");
        require(d.squeezed == squeezed, "squeeze cursor");
    }
}

/// @dev `expectRevert` needs the revert in an external frame; `draw` is
///      internal.
contract CapProbe {
    using LaneKeccak for Duplex;

    function drawTooLong() external pure {
        Duplex memory d = LaneKeccak.init(hex"00");
        d.draw(LaneKeccak.MAX_CHALLENGE_BYTES / 16 + 1);
    }
}
