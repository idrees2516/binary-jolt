// SPDX-License-Identifier: MIT
pragma solidity ^0.8.30;

/// @title The WHIR opening verifier route, priced and deferred.
/// @notice The complete succinct mode's binding closes by one 256-bit
///         column WHIR opening over the Keccak-256 hash suite. On-chain
///         verification of the opening as it stands is priced out of
///         reach — about 50,000 F128 multiplications and 3,700 node
///         hashes, roughly 280 million gas, over a mainnet block's gas
///         limit (`specs/aggproof-ethereum-verification.md`). This
///         interface pins the shape the settlement route replaces it
///         with: the verifier receives the statement's digest tree root
///         and the opening's proof, never the member list.
interface IWhirOpeningVerifier {
    /// @notice Verify a WHIR opening against the statement digest.
    /// @param statementRoot The statement digest tree's root
    ///        (`StatementDigest.digest` of the members' leaves).
    /// @param opening The WHIR opening's proof bytes.
    /// @return accepted Whether the opening verifies.
    function verifyWhirOpening(bytes32 statementRoot, bytes calldata opening)
        external
        view
        returns (bool accepted);
}
