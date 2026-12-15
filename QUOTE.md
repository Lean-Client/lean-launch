# Raising in an SPL token

The `quote` programs let a creator choose which token contributors pay with. That same mint supplies the pool, pays the launch fee and returns any refunds. Each launch accepts one currency. For example, a USDT raise pairs the sale token with USDT at settlement. Contributors need SOL separately for transaction fees and any account rent.

All four venues accept USDC and other initialized mints owned by the original SPL Token program. **Lean AMM v2** also accepts Token-2022 mints with no extensions or only metadata pointer and token metadata. This lets a project use an existing community token created on Lean to fund its next launch. The sale and raise mints must differ. For SOL use an [instant launch](INSTANT.md). Both wrapped SOL mints are excluded.

For a raise token with a transfer fee or hook, use the [extended Lean AMM v2 release](EXTENDED-QUOTE.md).

The four programs on this page exclude transfer fees, hooks, permanent delegates, close authorities and every other extension outside the metadata allowlist. Token accounts may have only the immutable-owner extension or no extensions. These limits apply to the currency being raised. The **sale token** keeps its own [creator settings](CREATOR.md).

## Mainnet programs

Each program below matched the [published builds](https://github.com/Lean-Client/lean-launch/blob/cdabef47cbdeb01df5766393008ba62d34962fe2/build/QUOTE-SHA256SUMS) after deployment. The upgrade authority on each of these four Fair Launch programs was revoked. The pool programs are separate dependencies.

| Pool | Fair Launch program | Deployment slot | Bytes |
| --- | --- | ---: | ---: |
| Lean AMM v2 | [`CFwz4jvPshhhRHYw2ZjcKHyis9k3kwtypdqUAWhuBgES`](https://explorer.solana.com/address/CFwz4jvPshhhRHYw2ZjcKHyis9k3kwtypdqUAWhuBgES) | 481901575 | 94,744 |
| Raydium CPMM | [`5XiJXq8mK4BEfEwg5RwFi2TgbA1XSAMbFntVpTxMHmAo`](https://explorer.solana.com/address/5XiJXq8mK4BEfEwg5RwFi2TgbA1XSAMbFntVpTxMHmAo) | 481901785 | 72,432 |
| Meteora DAMM v2 | [`88gNoDFRZaEYUuif8oXqbeAF8gxtNgQBqwyMSZvwNZFn`](https://explorer.solana.com/address/88gNoDFRZaEYUuif8oXqbeAF8gxtNgQBqwyMSZvwNZFn) | 481901832 | 68,400 |
| Meteora DLMM | [`4YKAW6raRYzvARoMnQJYatactzJza19CfQadfmgijKTp`](https://explorer.solana.com/address/4YKAW6raRYzvARoMnQJYatactzJza19CfQadfmgijKTp) | 481902046 | 86,864 |

## Before contributing

1. Verify the sale account owner and executable against the [release registry](scripts/fair-launch-releases.json). These are separate programs. Earlier USDC-only token instructions retain their mint check.
2. Resolve the full raise mint address from the recorded vault. Check that address against the token issuer's published address. Anyone can copy a ticker, logo or decimal count.
3. Review the issuer's mint and freeze powers. Issuance can dilute holders. Freezing a vault or destination can prevent contributions, settlement, refunds and claims that include a quote payment. After settlement, a receipt with zero excess quote can still claim its sale tokens.
4. Review the [token split](SPLIT.md), pool terms, soft and hard caps, contribution limit and [funding window](INSTANT.md). A first-come sale can fill before closing. Pro-rata sale amounts and excess refunds round down. A tiny contribution can yield zero sale tokens or zero excess after rounding.

## Amounts, fees and limits

All amounts use integer base units. With an eight-decimal quote, 12.5 tokens is `1250000000` units. If the sale accepts that amount without a linked protocol, the fee is 0.625 tokens and 11.875 tokens go to liquidity. The contributor and pool allocations of the **sale** token are independent of these amounts.

- The accepted amount is the smaller of total contributions and the hard cap. The 5% fee is `floor(accepted / 20)`. The treasury gets the fee divided by two, rounded down. The buyback account gets the remainder.
- With a linked protocol, the pool receives `floor(accepted × poolBps / 10000)` and the protocol receives what remains after that and the fee. Without one, `poolBps` must be 9500 and the pool gets the accepted amount less the fee. Venue rounding limits still apply.
- The minimum request is one raw unit for other SPL mints and 1,000,000 units for mainnet USDC. The existing wallet allowance and final first-come clipping rules apply. For a zero-decimal mint, one unit is a whole token.
- At announcement the program checks the conservative floor `floor(soft × poolBps / 10000)` even without a protocol. For example, with 9500 basis points, a floor of 100 requires a soft cap of at least 106 raw units.

| Venue | Number | Minimum quote floor | Additional rules |
|---|---:|---:|---|
| Lean AMM v2 | 4 | 100 | USDC soft cap at least 1,000,000. Fixed or percentage wallet caps optional |
| Raydium CPMM | 2 | 100 | Fixed wallet cap optional |
| Meteora DAMM v2 | 3 | 100 | Fixed wallet cap optional |
| Meteora DLMM | 5 | 900,000 | At least 1,000,000 sale-token units for the pool. Fixed or percentage wallet caps optional |

The floors use raw units regardless of token price or decimals. Simulate settlement at both caps. Venue price ranges, pool availability, transfer restrictions and upgrades can still affect execution. After a missed soft cap, refunds open at close. For a funded sale that fails to settle, refunds open 48 hours after close. A transaction is required to receive a refund.

## Claiming after settlement

The launch calculates each receipt’s quote payment as
`floor(receipt amount × (raised − accepted) / raised)`. This can be zero even when
the raise is oversubscribed. For example, if contributors deposit 151 and 150 raw
units against a hard cap of 300, the single excess unit rounds
down to zero for each receipt.

- **Zero excess.** The same Claim instruction pays the sale tokens and returns receipt rent. It checks the recorded quote vault, mint and token program by identity. There is no quote transfer. A frozen quote vault, a frozen recipient account or an uncreated recipient account does not block this path. Keep the same account slots and supply the recipient’s associated address even when it has no account. Sold-token restrictions and hooks still apply.
- **Positive excess.** Claim transfers both assets atomically. If the quote transfer cannot execute, the entire transaction fails and the receipt remains open. The contributor can retry after the issue is resolved. Refunds always use the full quote checks.

## Client checklist

Use the [SDK and wire guide](web/INTERFACE.md#spl-raise-mints). The announcement includes the mint account and an empty vault controlled by the launch authority. The 744-byte record stores the vault address and actual mint decimals. To display an existing sale, read the mint from that vault, validate the vault and recheck the mint account. If any check fails, stop and report the missing or inconsistent data.

Prepare the associated token accounts of both fixed fee recipients for the selected mint. Use the selected mint's token program when deriving addresses. The SDK's `quoteFeeAtas` builds idempotent creation instructions. If the accounts are missing, their creation requires rent. Finalize checks both token account owners, mint, state and custody before and after settlement. USDC also requires the published associated account addresses. For other SPL mints use the canonical accounts derived by `quoteAccounts`.

## Reproduce the checks

Match the deployment to the registry entry for the relevant network, source revision and venue before sending funds. A local build is evidence about the source, independent of whether a program is deployed. Use the [pinned Lean toolchain](lean-toolchain), Lake dependencies, GNU Make and a systemd user session for [the build wrapper](scripts/run.sh).

| Venue | Executable | Bytes |
|---|---|---:|
| Lean AMM v2 | [lean_launch_quote_creator.so](build/lean_launch_quote_creator.so) | 94,744 |
| Raydium CPMM | [lean_launch_quote_cpmm.so](build/lean_launch_quote_cpmm.so) | 72,432 |
| Meteora DAMM v2 | [lean_launch_quote_damm.so](build/lean_launch_quote_damm.so) | 68,400 |
| Meteora DLMM | [lean_launch_quote_dlmm.so](build/lean_launch_quote_dlmm.so) | 86,864 |

```sh
make -j1 check-quote-built
make -j1 quote-proofs
make -j1 instant-proofs
```

The build target checks [QUOTE-SHA256SUMS](build/QUOTE-SHA256SUMS) and rebuilds each executable for byte comparison. The [quote proofs](LeanLaunch/Proofs/Quote.lean) check postconditions of the [Lean source guards](LeanLaunch/Quote.lean) for the mint, token account, vault binding, custody, fee recipients and liquidity floor. The no-substitution result assumes the vault's mint and the recorded decimal count remain unchanged between checks. Given the standard input account layout, `claimRoute_ok` proves that the source branch decision checks the finalized launch, receipt, contributor, vault and destination, preserves the computed token amount and selects sale-token-only delivery exactly when the receipt’s calculated excess is zero. It covers the decision before payment. The [Token-2022 proofs](LeanLaunch/Proofs/Quote2022.lean) check [individual extension reads](LeanLaunch/Quote2022.lean) for tag and length bounds, the account layouts, the transfer program ID and fee custody. These checks cover the individual guards. The full metadata parser and all its call sites are outside these statements. The [instant proofs](LeanLaunch/Proofs/Instant.lean) cover timing and allocation checks reused at announcement. Both proof targets check for standard Lean axioms only.

These statements do not establish complete instruction coverage, bytecode equivalence, PDA derivation, account history, the behavior of other programs or future settlement. The [LiteSVM cases](tests/src/quote_mint.rs), [Token-2022 cases](tests/src/quote_t22.rs) and venue tests exercise actual compiled instructions including substituted accounts, refunds, fee custody and all four pool integrations. They freeze the quote accounts after settlement and check delivery with zero excess, rollback with positive excess and successful retry after thaw.

For an offline run, prepare the locked Cargo dependencies, [venue fixtures](SPLIT.md#reproduction-and-proof-scope), original instant executables and [pinned DLMM payload](DLMM.md#reproduction). Set `DLMM_ELF` to its absolute path.

```sh
DLMM_ELF="$PWD/dlmm.chain" make -j1 quote-test
```
