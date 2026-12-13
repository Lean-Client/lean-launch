# Fair Launch on Lean AMM v2

For new Lean AMM v2 Fair Launches, see [creator settings, wallet limits and the current mainnet releases](CREATOR.md). The earlier programs below retain their original terms.

A successful Fair Launch on venue 4 opens a two-sided constant-product pool. The pool receives actual sale tokens and either wrapped SOL or mainnet USDC. A direct single-sided pool launch is a separate flow. An existing sale always uses the program that owns its record. Venue 1 continues to target the original frozen AMM.

## Verify the release

Use the following mainnet program IDs only after verifying the loader accounts, a removed Launch upgrade authority, the exact builds in [the manifest](build/AMM-V2-SHA256SUMS) and the AMM dependency at a finalized slot. The two devnet builds in the manifest are for local replay. Historical devnet deployments have separate hashes.

| Contribution limit | Program | ELF bytes | File in `build/` |
|---|---|---:|---|
| No wallet limit | `GCck9xGUuG2ywejB7KAcP6uxtosDe5rnJKw6vJyS8JaF` | 72,304 | `lean_launch_amm_v2.so` |
| Cumulative per wallet | `5yWdcV6zERowB67UScWYwjSuv5UxXunZKccfEgHHuLi9` | 69,040 | `lean_launch_amm_v2_capped.so` |

Both Launch adapters were deployed and frozen on 2026-12-13. The slot numbers link to the finalized transactions.

| Variant | Deployment slot | Authority removal slot |
|---|---:|---:|
| Regular | [481086019](https://explorer.solana.com/tx/4CckefZ3YWPSvWwZ2CPJTExz5DHi1cRwMtR6evPWwWD7gYaHQa965GSGYzmGuaqXEVvrR37PzYUftEZWTVd63NgW) | [481086465](https://explorer.solana.com/tx/JaRoCYa7hdv6jQJ9auB1uPhSFd5HQKdVGcDig1fMAmPrXp1bKEMTYNKhdoZcyVD7zW5VThcdBUDSB8KrxaRLtGd) |
| Wallet limit | [481086093](https://explorer.solana.com/tx/2u53Q9bJ5mMqmEsDABYccpi8YRodVoqoiWMkWkh7tDNKM7aDxFBKJ7mgAXemoJq4RAB7nhVFfZ2Y8zX6RvyQVWgC) | [481086588](https://explorer.solana.com/tx/3mhwY5BvWs9UPsb9H87a7gnhyxKASqc1rCuj2djxnigw2xwCqnFKcUQgnKDp6ZTRZejTwVhWx2PBHs9XztJ7NNoY) |

The [adapter](LeanLaunch/AmmV2.lean) checks the AMM ID `E7t84KhzNoYonT5UmzYKPVvW3WJKazj2Q34A1fhiCDJs`, loader, linked ProgramData, deployment slot and hash of the entire 89,232-byte mainnet payload after the 45-byte header. The SHA-256 including padding is `a63b91054d46052e87021c84cf9904d2f368b8385ca6a59a3b91c6d21fa4181d`. The deployment slot must precede the current slot.

**The AMM can be upgraded.** A change to the pinned code or allocation can prevent new settlements. Changes after settlement can affect an existing lock. USDC account freezes can independently block transfers. Contributors can request a refund if the minimum is missed at close or settlement misses the deadline. The Launch refund path has no AMM dependency.

## From announcement to trading

1. Choose SOL or USDC, a minimum of at least 0.01 SOL or 1 USDC, a maximum and an optional cumulative wallet limit. The creator sets the destination for the SPL position NFT and chooses permanent lock under the current AMM code or unlocked liquidity. An unlocked position permits withdrawals. Both modes convey fee rights. Burn mode is unavailable.
2. Announce records the terms and takes custody of the sale supply at least one day before opening. First-come deposits stop at the hard cap. A pro-rata sale accepts excess funds and returns each participant's rounded share at claim. Both modes wait until the announced close.
3. Anyone may settle a funded sale from its close up to, but excluding, the deadline 48 hours later. Someone must sign and pay for settlement. The first transaction prepares accounts. The second opens the pool, funds it, applies the chosen lock, delivers the position NFT and completes all transfers atomically. An unsuccessful second transaction leaves the preparation accounts funded.
4. Contributors claim their allocation plus any excess. For a capped sale each wallet has one seeded receipt. For an uncapped sale each receipt is independent. Existing claim, refund, vesting and reclaim instructions still apply.

For 120 USDC contributed to a pro-rata sale with a 100 USDC maximum and no protocol allocation, the accepted amount is 100 USDC. The two fee destinations receive 2.5 USDC each. The pool receives 95 USDC and the advertised pool tokens. The remaining 20 USDC stays in the quote vault for excess claims, subject to rounding.

The launch fee is the accepted amount divided by 20, rounded down once in quote base units. No sale tokens are charged. A pinned protocol can reserve part of the net raise. Its pool share is the accepted amount times the announced basis points divided by 10,000, rounded down. See [the shared settlement code](LeanLaunch/Program.lean). Pool creation uses no virtual reserves, no adjustable price and a fixed 1% trading fee including the 0.25% protocol share. The NFT mint and freeze authorities are absent after settlement.

## Wallet and SDK

Follow [the venue 4 interface](web/INTERFACE.md#native-lean-amm-v2). Use the existing frozen lookup table and two v0 messages. The largest tested message is 1,226 bytes, leaving only six bytes under the standard limit. Simulate both stages separately. Preserve the exact signer set and transaction bytes. The USDC protocol path prepares three associated token accounts early to fit. The pool's quote vault is created in Finalize.

The website derives temporary signers locally from a repeatable, wallet-signed message specific to this sale, program and payer. Keep this signature private. The public recovery journal and transaction signatures are saved in the browser. Use the same wallet, origin and browser profile until finality. A lost journal, a competing settlement or an expired window can strand preparation rent. Check the previous signature and finalized account state before retrying.

The 744-byte sale records the pool at offset 320 and the NFT mint at 712. After settlement the position is at 80 for SOL and at 676 for USDC. USDC keeps its quote vault at 80 for claims. Read the position and current balances separately from the recorded opening amounts.

## Replay

Use the pinned Lean toolchain and dependencies. First rebuild, compare the checksums and compare the two mainnet files to the corresponding ProgramData payloads. Check the loader linkage and authority independently. The proof checks require no signing key.

```sh
make -j1 check-amm-v2-built
make -j1 scheduled-proofs amm-v2-proofs
```

The [timing proof](LeanLaunch/Proofs/AmmV2Time.lean) covers both mainnet entry points under parsed Finalize and stack assumptions. The close is the recorded value at instruction entry. The [handler proofs](LeanLaunch/Proofs/AmmV2Finalize.lean) connect the accepted amount, quote fee, allocation, delivery and [pool checks](LeanLaunch/Proofs/AmmV2Settlement.lean) under modeled memory, stack, program identity and external ownership conditions. Both vaults must hold the exact offered amounts. The common debit check permits USDC rounding of at most the pool quote divided by 100,000 and rounded down. Proofs cover successful source executions. They leave the complete history from Announce, external programs, compiler equivalence, future custody and settlement liveness open.

For offline execution, prepare Cargo and web dependencies and the following unpadded 44,616-byte AMM fixtures under `tests/fixtures/`. Verify SHA-256 before running. The local LiteSVM tests add the mainnet padding. Historical devnet SDK tests are optional and skipped without the two older Launch binaries.

| File | SHA-256 |
|---|---|
| `lean_amm_v2.so` | `487a7a9b77bdb4a2f12bea1482d107440af0ebce31aad5214338e36756d8e640` |
| `lean_amm_v2_devnet.so` | `2743a223337093ddd076404cb75660448477358ec594899788a81b74e5304719` |

```sh
make -j1 amm-v2-test
node web/test/launch.mjs
```

LiteSVM executes the compiled Launch and AMM programs together. It covers both quote currencies, fill rules, wallet modes, SPL and metadata-only Token-2022 sale mints, protocol handover, substituted keys, code changes, the close boundary, refunds, position delivery and withdrawals. Local tests spend no mainnet funds.
