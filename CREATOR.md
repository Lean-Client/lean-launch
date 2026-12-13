# Creator settings for Fair Launch on Lean AMM v2

[Create a Fair Launch](https://leanclient.app/presales/new) · [Client interface](web/INTERFACE.md) · [Build hashes](build/CREATOR-SHA256SUMS)

Creators choose the pool fee, price settings, position recipient, lock, token permissions and wallet limit before contributions open. A fixed 1% **total swap fee** is the initial selection. A creator can change it. At 1%, the nominal split is 0.75% for liquidity providers and 0.25% for the AMM protocol, subject to rounding. The separate Fair Launch fee remains 5% of accepted SOL or USDC. Lean Launch takes no percentage of the tokens.

## Deployed builds

Both programs were frozen on Solana mainnet on 2026-12-13. These slots link to the deployment and upgrade authority removal transactions.

| Wallet policy | Program | Deployment | Freeze |
|---|---|---|---|
| Off | [9B4bhHEJaPpV1YQNfuR7SrXN3TweugAso1t95wR8TXKH](https://explorer.solana.com/address/9B4bhHEJaPpV1YQNfuR7SrXN3TweugAso1t95wR8TXKH) | [481185027](https://explorer.solana.com/tx/5BLZXzFwN5jWA5dPzda7Xve4dwK3c1aiMpXPCyNmba1YjtV1nPvtn3CodgGzKwVchGKwdw8zz6Y7iNaJ6XBPAFTX) | [481185757](https://explorer.solana.com/tx/47FN1w8wNrDNccMcu5ko8ut59MaFHQhfz6FvxQq6p2JVKDLVdiKGLdvZ6dhpCx7rCDwGk9DCWqjcfYi2YzGbt2MX) |
| Percentage or fixed amount | [CcTZirMgNUhuwqC8Z8MjUB1LiW6v7cgrUNym9mGvLuyP](https://explorer.solana.com/address/CcTZirMgNUhuwqC8Z8MjUB1LiW6v7cgrUNym9mGvLuyP) | [481185088](https://explorer.solana.com/tx/JwGFzngpHupZgbTRtZiLKzdFqGKxEQ9ePsnZAoQ4kWgWtfzLaGoNgpJDbPiftBTSvkJAhmiK5ezWfNgdx2m5gyS) | [481185764](https://explorer.solana.com/tx/4UtFTMQn1AG29utU4Fn7wTdDgLgPJkNfrTJ66HTEZyfLhBJFjc6W6naaxSprBHJpUxbR6XoEDRxUfme3BgPRtRta) |

The frozen [address lookup table](https://explorer.solana.com/address/A16cxxaB4QvmUtPhDGH1caZyrxTKwBSXvL8NuRGQMwVw) contains the 14 addresses returned by `creatorAddresses()`. The [earlier native programs](AMM-V2.md) still use their original lookup table and 1% fee. Always select the release from the sale account owner and verify its bytes. The AMM itself is upgradeable. These launch programs verify its pinned deployment at settlement. A change to that deployment can prevent settlement. If the launch cannot settle by the deadline, contributors can request refunds.

## Wallet limits

The default is 2%. The creator can change it in increments of 0.01 percentage points up to 100%, set a fixed amount or disable the limit. Lean Core MCP accepts `wallet_cap_bps` in basis points. Use 200 for 2% or 0 to turn it off. For a fixed amount, use the quote-specific `wallet_cap_sol` or `wallet_cap_usdc` field alone.

For each deposit, the program calculates the wallet's cumulative allowance in base units.

```text
allowance = floor(max(soft cap, gross deposits before this instruction) × basis points / 10,000)
room = max(0, allowance – this wallet's gross deposits)
```

With a 50 SOL soft cap, 2% gives each wallet 1 SOL of room at opening. After 75 SOL has been raised, the allowance is 1.5 SOL. A wallet that contributed 1 SOL can add 0.5 SOL. Splitting contributions across transactions from the same wallet uses the same receipt. A person can control multiple wallets.

The usual minimum deposit is 0.01 SOL or 1 USDC. A smaller opening allowance lowers this minimum to the opening allowance. A smaller top-up can fill the exact remaining room. First-come sales clip at the global hard cap and wait until the announced close to settle. Pro-rata sales use gross deposits including oversubscription, before refunds.

## What buyers should check

- **Pool.** The total swap fee can be fixed or decline linearly or exponentially, with an optional volatility component. Total rates range from 0.05% to 89%. Check the fee collection asset, compounding share, activation delay, virtual reserves and whether the position holder can adjust the price. Virtual balances influence price without adding spendable tokens. Pool opening price can differ from the sale price.
- **Liquidity.** The position NFT receives fee rights. An unlocked position permits withdrawals. Price adjustments require an adjustable pool and the AMM's position and lock conditions.
- **Authorities.** A creator can revoke mint authority, retain an authority or transfer it to a verified protocol at settlement. A failed protocol handover can leave the authority at the launch PDA permanently. A retained authority can mint more. A permanent delegate can transfer or burn tokens from holders and vaults. Freeze and hook authorities can restrict transfers even after settlement.
- **Transfer taxes and hooks.** Allocations must total the spendable tokens actually deposited. A later tax can reduce pool reserves and claims again. Check both the current and scheduled rates, caps and recipients. A hook can refuse payment. The client resolves literal accounts and PDA seeds based on literals, account addresses or instruction bytes. Account-data seeds, additional signers and transactions beyond the network packet limit need separate integration. The AMM accepts at most eight extra accounts per token transfer. Settlement checks backing at that instant. External authorities can change it later.

## Replay

From a checkout pinned to the release commit with the project's Lean toolchain, Cargo dependencies and web dependencies available, run the following. The LiteSVM suite also needs the [two AMM fixtures and their verified hashes](AMM-V2.md#verify-the-release). The test hook is built locally from [Lean source](LeanLaunch/TestHook.lean).

```sh
make -j1 check-creator-built
make -j1 creator-proofs
make -j1 creator-test
```

For a read-only Solana check, set the private RPC environment variable `SOLANA_RPC_URL` locally and run the simulation helper. It checks the loader, executable hashes and sale records. It generates unsigned transactions with fresh token addresses and never submits them.

```sh
node scripts/check-creator-announce.mjs --simulate-mainnet \
  9B4bhHEJaPpV1YQNfuR7SrXN3TweugAso1t95wR8TXKH \
  CcTZirMgNUhuwqC8Z8MjUB1LiW6v7cgrUNym9mGvLuyP
```

The [wallet cap theorems](LeanLaunch/Proofs/CreatorCap.lean) cover the arithmetic and acceptance guard under the stated assumptions. They include rounding, growth, cumulative limits and the minimum number of wallets to reach the soft cap under a 2% limit. These checks use standard axioms. The integration tests exercise the compiled programs, including transfer fees, delegate shortfalls and hook rollback. Full program behavior, external hooks, future custody and compiler equivalence remain outside the proof scope. Earlier settlement proofs apply only to their original release.
