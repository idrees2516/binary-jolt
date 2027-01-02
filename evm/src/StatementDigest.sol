// SPDX-License-Identifier: MIT
pragma solidity ^0.8.30;

/// @title The aggregate statement's digest tree — the Solidity mirror of
///        `crates/binary-jolt-aggproof/src/statement.rs`'s
///        `AggregateStatement::digest`.
/// @notice The aggregate statement's member list — the evaluation points
///         and values every member claims, megabytes at real batch sizes —
///         crosses the chain as one 32-byte root. The leaf is the
///         Keccak-256 of the member's canonical serialization (the
///         domain label, the claim count as a little-endian word, then
///         every claim's point coordinates and value as little-endian
///         16-byte words); the root is the binary Keccak-256 Merkle tree
///         over the leaves, a power-of-two member count by the statement's
///         own shape check. The words serialize little-endian exactly as
///         the Rust side's `to_le_bytes` does — the pinned vectors in
///         `StatementDigest.t.sol` cross-check the pair.
library StatementDigest {
    /// @dev The leaf hashing's domain label, 34 bytes.
    bytes internal constant LEAF_LABEL = "binary-jolt-aggproof/digest/v1";

    /// @notice One member's digest leaf: the Keccak-256 of the label, the
    ///         claim count as a little-endian 8-byte word, then `words` —
    ///         the claim's point coordinates and value, each a
    ///         little-endian 16-byte word.
    /// @param claimCount The member's evaluation claim count.
    /// @param words The claims' coordinates and values, in binding order.
    /// @return The leaf hash.
    function leaf(uint64 claimCount, bytes32[] memory words) internal pure returns (bytes32) {
        bytes memory buf = new bytes(LEAF_LABEL.length + 8 + words.length * 16);
        uint256 p = 0;
        for (uint256 i = 0; i < LEAF_LABEL.length; ++i) {
            buf[p++] = LEAF_LABEL[i];
        }
        for (uint256 i = 0; i < 8; ++i) {
            buf[p++] = bytes1(uint8(uint64(claimCount) >> uint8(i * 8)));
        }
        for (uint256 j = 0; j < words.length; ++j) {
            uint256 w = uint256(words[j]);
            for (uint256 k = 0; k < 16; ++k) {
                buf[p++] = bytes1(uint8(w >> uint8(k * 8)));
            }
        }
        return keccak256(buf);
    }

    /// @notice The statement digest: the binary Keccak-256 Merkle root over
    ///         the members' leaves. A single member's digest is its own
    ///         leaf; a power-of-two count folds level by level.
    /// @param leaves The members' digest leaves, in statement order.
    /// @return The root hash the on-chain verifier binds the statement by.
    function digest(bytes32[] memory leaves) internal pure returns (bytes32) {
        uint256 n = leaves.length;
        require(n != 0 && (n & (n - 1)) == 0, "leaf count");
        bytes32[] memory level = leaves;
        while (level.length > 1) {
            bytes32[] memory next = new bytes32[](level.length / 2);
            for (uint256 i = 0; i < next.length; ++i) {
                next[i] = keccak256(abi.encodePacked(level[2 * i], level[2 * i + 1]));
            }
            level = next;
        }
        return level[0];
    }
}
