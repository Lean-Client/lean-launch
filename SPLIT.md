# Choosing a Fair Launch token split

In [Create a Fair Launch](https://leanclient.app/presales/new), open the liquidity step and choose **Token split → Custom**. Enter the contributor percentage with up to two decimal places. The remaining tokens go to the pool. **Auto** keeps the earlier sizing rule, which targets the sale price before taxes, rounding and pool-specific settings. Switching the token split does not change how the money is distributed.

## What buyers receive

Team and protocol allocations come out first. For a deposit of 1,000,000 tokens, a 10% team allocation leaves 900,000 tokens. Selecting 70% for contributors gives them 630,000 tokens and sends 270,000 to liquidity. Those amounts are 63% and 27% of the original deposit. The team share vests under the existing rules.

The sale price is the accepted raise divided by the contributor allocation. The initial pool price depends on the quote and tokens that reach the pool. With 100 SOL accepted, no protocol handover and no transfer tax, Lean receives 5 SOL and the pool gets 95 SOL. For the split above, the sale price is about 0.000159 SOL and a constant-product pool without virtual reserves opens around 0.000352 SOL per token. A larger allocation to liquidity can put the opening price **below** the sale price. Neither estimate predicts the price a trader will receive.

Review the two prices and the implied valuations at both caps. Check virtual reserves, the price bin on DLMM, transfer taxes, who holds mint authority and who can withdraw liquidity. Receipt payouts round down in base units. A small contribution can round to zero tokens at high demand. The fee remains 5% of accepted SOL or USDC, rounded down. Lean receives no token allocation.

## Agent and SDK integration

Pass `contributor_bps` to `plan_presale` or `build_announce` in Lean Core MCP. Use 7000 for 70% of the spendable tokens left after team and protocol allocations. Valid settings range from 1 through 9999. Omit the field for Auto. Inspect the exact token amounts in `split`, the two valuation ranges in `starting_fdv` and `opening_pool_fdv`, the selected program, wallet policy and warnings. An agent link for a custom split uses draft version 7.

Use [splitTable](web/launch.js) with amounts in base units. The contributor allocation rounds down. The pool receives the exact remainder, so no rounding burn is needed.

```js
const table = splitTable(1_000_000_000_000n, 100_000_000_000n, 0n, 7000)
const entries = [[1, table.presale], [2, table.pool], [3, table.team], [4, table.protocol]]
```

The on-chain program checks the **amounts** in the existing allocation table. It does not store a contributor percentage. Keep `poolBps` for the share of the accepted quote sent to liquidity. Without a protocol handover this is 9500. A launch requires at least 1,000,000 contributor base units and 10,000 pool base units. DLMM additionally requires 1,000,000 pool units and 900,000 quote units at the soft cap. The team maximum remains 10%. A tax can reduce what reaches the vault, pool or contributors.

Use the verified owner program and [build manifest](build/SPLIT-SHA256SUMS) to choose the release. Never infer a custom split from a price difference. The [account layout](web/INTERFACE.md) is unchanged. All four split releases settle from the scheduled close. All support fixed wallet caps and the option to disable caps. Lean AMM v2 and DLMM also support percentage caps. Announce has 304 bytes with limits off, 312 with a fixed cap or 314 with a percentage cap. DLMM appends four more bytes. A nonzero limit requires the seeded receipt. A zero limit uses ordinary signer-created receipts.

For native settlement use `customSplit: true`, `configurableFees: true` and `walletCaps: false` in the verified release descriptor. The last field selects the build variant. Read the actual limit from the launch account. Verify the AMM and the frozen lookup table as described in [Creator settings](CREATOR.md). The deployment pins for the AMM and [DLMM](DLMM.md) remain mandatory. An upgrade of either venue can prevent settlement. If the deadline passes without settlement, contributors can claim refunds.

## Frozen mainnet releases

All four deployments match [the source and build manifest](https://github.com/Lean-Client/lean-launch/tree/ceab4d03d48d27b50e239faac96bb4fb71572347). The upgrade authority on each Fair Launch program has been revoked.

| Venue | Fair Launch program | Deployment slot |
|---|---|---:|
| Lean AMM v2 | [EzainJbdmVDDM7Kryf9NY9BBBP3By43Xs3XQM4tBxdsh](https://explorer.solana.com/address/EzainJbdmVDDM7Kryf9NY9BBBP3By43Xs3XQM4tBxdsh) | 481666038 |
| Raydium CPMM | [37AZS8wv4YfvnLSbNXwwsNJqSzPfT9ce5nQD67TgH15Z](https://explorer.solana.com/address/37AZS8wv4YfvnLSbNXwwsNJqSzPfT9ce5nQD67TgH15Z) | 481666252 |
| Meteora DAMM v2 | [9NEgTJH6AD3deyLiWstiSPJ81whV5FArjpXXmkV83fbs](https://explorer.solana.com/address/9NEgTJH6AD3deyLiWstiSPJ81whV5FArjpXXmkV83fbs) | 481666471 |
| Meteora DLMM | [BWLiF79J2z9xPyeeqwW9nuC6pytSEJ6goCcT8idsVw9B](https://explorer.solana.com/address/BWLiF79J2z9xPyeeqwW9nuC6pytSEJ6goCcT8idsVw9B) | 481666520 |

## Reproduction and proof scope

```sh
make -j1 check-split-built
make -j1 split-proofs
DLMM_ELF=dlmm.chain make -j1 split-test
```

Compare each deployed executable with the exact matching file listed in the manifest and check that the upgrade authority is absent. Use the pinned toolchain and dependencies, the [AMM fixtures](AMM-V2.md#verify-the-release), the [DLMM fixture](DLMM.md#reproduction) and these additional public venue fixtures for the local simulator.

```text
967ff9fb161eec2e62f66d2c899100739fb747c445f697b8625c86b31b9a2022  tests/fixtures/damm_v2.so
31f0a627dba051a938de650464e55cc5397a4be0fd496929c1f9cf02fe5e9011  tests/fixtures/mpl_metadata.so
c383e1c5b1f578f3d1bf42f12360fca67225b9adda0f3b6c293ad0d6b966818d  tests/fixtures/raydium_cpmm.so
efd657a986796e1b204ebae198e691d4137d5f89a401693b83f7fb1a142f802d  tests/fixtures/raydium_lock.so
```

[Lean source proofs](LeanLaunch/Proofs/Split.lean) establish postconditions of the terms checker on successful execution, including the total allocation, token floors, team ceiling, quote constraints and timing. Separate arithmetic lemmas cover conservation, rounding and minimum amounts in a model of the percentage calculation. They do not cover the complete Announce path, the JavaScript implementation, the compiler, compiled bytecode, settlement or external programs. LiteSVM tests exercise specific settlement, claim, refund and rejection scenarios.
