// SPDX-License-Identifier: MIT
pragma solidity ^0.8.30;

/// @title The settlement commitment route — the on-chain end of the
///        aggregate lane.
/// @notice The lane's Ethereum specification prices the direct routes
///         out of reach (the WHIR binding near 280 million gas) and
///         names the replacement: a Keccak-256 sponge transcript bound
///         to the statement digest, closed by a Reed-Solomon settlement
///         commitment (`ars-pcs`/`gust-pcs`), estimated at a few million
///         gas and not yet measured. This interface is that end: the
///         aggregate proof arrives as digest root plus a settlement
///         opening, and the on-chain verifier checks the whole composed
///         statement — the members' claims under the digest tree, the
///         transcript under the sponge, the walk outputs under the
///         settlement commitment.
interface ISettlementVerifier {
    /// @notice Verify one aggregate proof's settlement.
    /// @param statementRoot The statement digest tree's root — the
    ///        12.6-megabyte member list of a 65,536-member batch as 32
    ///        bytes.
    /// @param transcriptDigest The Keccak-256 sponge transcript's digest
    ///        over the challenge stream.
    /// @param settlement The settlement commitment's opening.
    /// @return accepted Whether the whole aggregate statement verifies.
    function verifyAggregate(
        bytes32 statementRoot,
        bytes32 transcriptDigest,
        bytes calldata settlement
    )
        external
        view
        returns (bool accepted);
}
