# Fair Launch with Token-2022 fees and hooks

Use the **extended quote** release on Lean AMM v2 when the token people contribute has a transfer fee, a transfer hook or both. At settlement that same mint becomes the pool’s quote token. For SOL, USDC, classic SPL and metadata-only mints see [raise currencies](QUOTE.md). This release keeps the [opening window](INSTANT.md) and [allocation controls](SPLIT.md).

## Choosing the two tokens

- **Raise token.** Mint and freeze authorities can remain active. The allowed mint extensions are TransferFeeConfig, TransferHook, MetadataPointer and TokenMetadata. A permanent delegate could remove funds from the vault, so these mints are excluded. Mint close authority and other extensions outside this list are also excluded. Check both fee schedules, their maximum amounts and who can change the fee or hook.
- **Sale token.** The independent [creator settings](CREATOR.md) still apply. A hook and a transfer fee can be present on either or both tokens. Assess retained authorities separately on each mint.
- **Transfer hooks.** A hook may reject a specific payment or change during a sale. A freeze can also block withdrawals. Check each transfer route including the two fee recipients. The [SDK](web/INTERFACE.md#token-2022-raise-mints-with-fees-or-hooks) resolves up to six extra accounts plus the hook program and its account list per transfer, with fixed keys and supported PDA seeds. Signer extras, account-data seeds and repeats of protected accounts are unsupported. Complex hooks can exceed transaction limits.

## What contributors receive

For example, with a 1% transfer fee below its maximum, sending 100 tokens records a 99-token receipt. The raise total and wallet limits use that 99. If the sale fails, the vault returns 99 and a second 1% transfer fee leaves 98.01, assuming unchanged terms and enough decimals. No launch fee applies to that refund.

The deposit instruction includes a minimum spendable credit. If a first-come contribution no longer fits, refresh the amount and try again. A successful sale deducts the 5% launch fee from the accepted raise. Issuer fees can also reduce the amounts delivered to the pool, protocol and fee accounts. Check pool reserves after settlement. Estimates made earlier can change with the epoch.

A refund must deliver a positive amount. A claim with no excess skips the quote transfer entirely. If the issuer fee would consume all of a positive excess, the receipt stays open unless the owner signs an explicit opt-in and receives spendable sale tokens. That choice closes the receipt and forfeits the excess to the issuer fee.

## Mainnet deployment

[`3c9LT6hB32ddjXBZTsYM5rRKK2A3s7YCTCz8VtDYYtKU`](https://explorer.solana.com/address/3c9LT6hB32ddjXBZTsYM5rRKK2A3s7YCTCz8VtDYYtKU) was deployed at slot 481907736. Its executable matched the [release build](https://github.com/Lean-Client/lean-launch/blob/9c9ddc1cf6844ccb4cf77236b940d1f73337b1c3/build/EXTENDED-QUOTE-SHA256SUMS) and its upgrade authority was revoked. The separate AMM, issuer and hook authorities require their own checks. For an existing launch use [replay by sale address](REVIEW.md).

## Reproduction and coverage

Use the [Lean toolchain](lean-toolchain), locked dependencies and [AMM fixture](AMM-V2.md) to rebuild the [79,960-byte executable](build/lean_launch_extended_quote_creator.so) and compare it with the [manifest](build/EXTENDED-QUOTE-SHA256SUMS).

```sh
make -j1 check-extended-quote-built
make -j1 extended-quote-proofs
make -j1 extended-quote-test
```

The [Lean proofs](LeanLaunch/Proofs/ExtendedQuote.lean) cover selected [source checks](LeanLaunch/ExtendedQuote.lean) including transfer credit bounds, the signed opt-in condition, extension types and lengths, vault and fee account checks and hook account counts. They assume the relevant account inputs and arithmetic conditions. They do not establish full program behavior, compiler correctness, deployed bytecode equivalence, execution of external programs or future availability of settlement and refunds.

The [LiteSVM tests](tests/src/quote_extensions.rs) separately exercise the compiled program, including simultaneous hooks, fee changes, rollback and owner authorization.
