# Fair Launch interface

Select the program by verified sale account owner and executable hash using the [release registry](../scripts/fair-launch-releases.json). The [instant](../INSTANT.md) and [split](../SPLIT.md) families both accept contributor and pool token amounts independent of the quote share. The [quote family](../QUOTE.md) adds a selectable SPL raise mint to instant terms. Both instant and quote accept a zero start. Earlier programs keep their original price and timing constraints.

For new Lean AMM v2 sales use [venue 4](#native-lean-amm-v2). Venue 1 is the original Lean AMM integration. Existing sales settle through the program that owns their record.

For a Token-2022 raise mint with a transfer fee or hook, use the separate
[extended quote release](#token-2022-raise-mints-with-fees-or-hooks) on venue 4.

For the earlier [scheduled releases](../SCHEDULED.md), select the matching venue and wallet-limit setting. Use `scheduledNet()` for their instructions, the original frozen lookup table for message compilation and `scheduled: true` on the decoded record passed to `phase`. Derive the flag from the verified owner program. When a scheduled sale is `filled`, wait for the recorded close before preparing Finalize.

The [wallet-limit family](../CAPPED.md) has its own program IDs, 312-byte Announce layout, one seeded receipt per contributing wallet and an additional error (23, `walletFull`). Use the owner program to select the correct layout. An original v5 sale remains uncapped.

[Overview](../README.md) · [Programs](#1-programs-and-builds) · [Accounts](#3-accounts) · [Instructions](#4-instructions) · [Errors](#5-errors) · [Formulas](#6-display-formulas)

Use this guide with [launch.js](launch.js) and the [Lean source](../LeanLaunch/Program.lean).
Integers are little-endian. Amounts are base units, usually u64, and times are Unix seconds from the
Clock sysvar. Public addresses use base58 in this guide and 32 raw bytes on chain.

To read an original v5 launch, select `PROGRAM_IDS[cluster][venue]` and check the account owner against that ID.
Use `launchFilters()` with `getProgramAccounts` and `decodeLaunch(data, address)` for each result.
Use `receiptFilters(launch, contributor)` and `decodeReceipt` for receipts, then `phase(L, now)` and
`shares(L, amount)` for display. Pass amounts as `bigint` to preserve precision. The
[fixture checks](test/launch.mjs) show how to build each instruction and compare the resulting records.

## SPL raise mints

The [quote programs](../QUOTE.md) accept a legacy SPL mint on venues 2–5. Venue 4 also
accepts plain and metadata-only Token-2022 raise mints. Select this mode from
a trusted program ID, network and [pinned executable](quoteBuilds.js). An earlier release with
`quote === 1` still expects USDC. A quote program accepts only token payments. Tags 0, 2, 5
and 7 for SOL are disabled. The [timing](#instant-openings), split rules, wallet policy,
instruction sizes and signer requirements follow the instant release.

### Read and validate the currency

1. Check the sale account owner and program bytes. Decode the 744-byte record with
   `decodeLaunch(data, address)`. Confirm the venue, quote flag 1 and stored decimal count at
   byte 13. The public key at byte 80 is the **vault**.
2. Read that vault by its recorded address. Call `bindQuote(sale, vaultAccount, program)`.
   Its result holds `customQuote: true`, `quoteTokenProgram` and the mint key read at vault
   offset 0. Verify the initialized token account, the launch PDA at vault offset 32 and absence of
   native reserve, delegate and close authority. The program derives the PDA using
   `["auth", launch, bump]` with the recorded bump. The SDK creates the canonical PDA.
3. Read the mint account at the resulting key. Check that `quoteMintDecimals(quoteMint, account)`
   equals `sale.quoteDecimals`. This mint must be initialized and owned by the same token
   program as the vault. Exclude both wrapped SOL mints and the token being sold.
   Validate all three accounts in a consistent finalized snapshot before quoting a sale.
   Resolve the mint by address even if its name or six decimals suggest USDC.

A legacy SPL mint is 82 bytes and its token accounts are 165 bytes. For Token-2022
accept either an 82-byte plain mint or a mint with zero padding through byte 164 and
account type 1 at 165. From byte 166 read one or two TLV entries with u16 type and
u16 length. Only metadata pointer (18, length 64) and token metadata (19, length
at least 80, embedded mint at value offset 32) are accepted, in either order without
duplicates. The only allowed trailing padding is two zeros after byte 354 to avoid
the 355-byte multisig layout. Use token accounts of 165 bytes or 170 bytes with
account type 2 and ImmutableOwner alone (type 7, length zero). Derive all quote
associated addresses under the verified quote token program.

For native v2, pass the verified release descriptor with `customQuote: true` to
`reviewVenue4`. It reads the quote accounts with the launch and both program pins.
The low-level `decodeLaunchV2(pin, key, account, quoteVaultAccount)` also needs the vault
account in this mode. Separately verify the mint's decimals whenever using that low-level path.

### Build an announcement

This example uses an independently verified launch program address and a complete native
sale with creator fee terms. Supply all monetary amounts as `bigint` in the selected
mint's raw units. Prepare the sale accounts and vaults separately.

```js
import * as L from './launch.js'
import { verifyVenue4Release } from './venue4Client.js'
import { announceV2 } from './ammV2.js'

const pin = await verifyVenue4Release(connection, {
  cluster: 'mainnet', program: quoteProgram, walletCaps: false,
  configurableFees: true, customSplit: true, instant: true, customQuote: true
})
const account = await connection.getAccountInfo(quoteMint, 'finalized')
const quoteDecimals = L.quoteMintDecimals(quoteMint, account)
const launch = {
  ...sale, venue: 4, quote: 1, customQuote: true, quoteMint, quoteDecimals,
  quoteTokenProgram: account.owner, start: 0n, end: 86_400n
}
if (launch.soft < L.quoteSoftMinimum(launch)) throw new Error('Soft cap too low')
const setup = L.quoteFeeAtas({ payer, L: launch })
const announcement = announceV2(pin, launch)
```

Use `announce` on CPMM and DAMM v2 or `announceDlmm` on DLMM. Include the same currency
fields. Pass the correct verified program and venue-specific terms. Simulate, check size
and confirm account rent before sending. The two idempotent fee account creations can
run separately before settlement. A new mint and its fee accounts may be absent from
the frozen lookup table. Check that each transaction fits the chosen wallet and network.

### Account slots

Use the [instruction layouts](#4-instructions) below with the selected mint in the USDC
slots. Indices start at zero. The quote vault must be empty at announcement and remain
under launch PDA custody. Keep the quote vault for excess claims after Finalize.

| Action | Tag | Quote slots |
|---|---:|---|
| Announce | 1 | Vault 8, mint 9 |
| Contribute | 3 | Contributor account 3, vault 4, mint 5, quote program 6 |
| Finalize | 4 | Vault 6, mint 7, SPL Token 8, treasury token account 10, buyback token account 11 |
| Claim | 6 | Contributor account 8, vault 9, mint 10, quote program 11 |
| Refund | 8 | Contributor account 3, vault 4, mint 5, authority 6, quote program 7 |

For a **Token-2022 quote on venue 4**, Finalize keeps legacy SPL Token at 8 for the
position NFT. Insert Token-2022 at slot 24 immediately after Clock. This entry may
repeat the sold token program at 5. The optional protocol accounts then start at 25
and hook extras follow them. Claim slot 11 can repeat slot 7 when both tokens use
the same program. For legacy SPL quotes, omit the extra Finalize slot.

Use the bound sale as `L` for `contribute`, `claim` and `refund`. The optional `contributorQuote`
defaults to the contributor's associated account for the mint. For [zero excess](../QUOTE.md#claiming-after-settlement),
keep all twelve Claim slots. Pass the recipient’s associated address at 8, even if the
account is missing. The quote vault and mint must still match. Slots 8 and 9 can be
read-only in this case. The program checks the receipt share on chain and issues no
quote transfer. Sold-token hook extras must exclude the quote vault, mint and destination.
With any positive excess, both quote accounts must be usable and writable. Pass the selected
mint through protocol and venue account derivation as well. `quoteAccounts(L)` returns the mint and both associated fee accounts.
The program enforces their token owner fields against the fixed treasury and buyback addresses.
Both accounts must be initialized, belong to the selected mint and have no delegate or separate
close authority. Mainnet USDC additionally pins both associated addresses.

Use `quoteMinimum(L)` for the ordinary request minimum. Use `quoteSoftMinimum(L)` for the
[venue-specific floor](../QUOTE.md#amounts-fees-and-limits). A contribution in raw units can
round to zero sale tokens. Show the estimated allocation and any excess refund before signing.

## Token-2022 raise mints with fees or hooks

The [extended quote program](../EXTENDED-QUOTE.md) uses the same 744-byte record,
Announce data and [base account slots](#account-slots) as a Token-2022 quote on
venue 4. Select the release from the verified program ID and [executable pin](extendedQuoteBuilds.js).
Use the mainnet descriptor with `walletCaps: false`, `configurableFees: true`,
`customSplit: true`, `instant: true`, `customQuote: true` and `extendedQuote: true`.
Pass both quote flags, venue 4, `quote: 1` and `quoteTokenProgram: L.TOKEN_2022`
in the sale passed to `announceV2`. Verify the mint before creating the sale.
The frozen `quote` programs keep their original mint and instruction rules.

Use `bindQuote(raw, vaultAccount, program, {extendedQuote:true})` and
`quoteMintDecimals(quoteMint, mintAccount, {extendedQuote:true})` on the finalized
snapshot. Use `validQuoteAccount(account, L.TOKEN_2022, {extendedQuote:true})`
for the layout, then verify the mint, owner and applicable custody checks.
Mint and freeze authorities may remain. Allowed mint extensions are TransferFeeConfig
(1), TransferHook (14), MetadataPointer (18) and TokenMetadata (19). A permanent
delegate or mint close authority is unsupported. Token accounts allow TransferFeeAmount
(2), ImmutableOwner (7) and idle TransferHookAccount (15). Duplicate and unknown
extensions are rejected.

### Deposit and payout amounts

A deposit debits the **gross** amount. The receipt, caps and raised amount count
only the spendable **net** credit. If the net credit would exceed the available
first-come allocation, the entire transaction fails. Refresh the sale and choose
a smaller deposit. Show the wallet debit, estimated credit and minimum credit.
The following example assumes an existing receipt, a validated sale and its
current quote mint account. Read the epoch from Clock at offset 16 in the same
snapshot. The `read` callback receives an array of base58 addresses and returns
account infos in the same order.

```js
import * as L from './launch.js'
import { addQuoteHook, quotePolicy } from './creatorHook.js'
import { netAmount } from './creatorToken.js'

const policy = quotePolicy(sale, mintAccount)
const minNet = netAmount(gross, policy.transferFee, epoch)
const preview = L.contribution(sale, minNet, receiptAmount)
if (preview.error) throw new Error('Refresh the launch limits and amount')
const ix = L.contribute({ program, L: sale, receipt, contributor, amount: gross, minNet })
await addQuoteHook(ix, read, { sale, amount: gross })
```

Use `L.shares(sale, receiptAmount)` for a finalized claim. Pass `receiptAmount`
to `L.claim`. Append sold-token extras with `addTokenHook` for a positive sold
share, then call `addQuoteHook(ix, read, {sale, amount: share.back})` even when
`share.back` is zero. On Refund, pass the entire receipt amount to
`addQuoteHook`. Outgoing shares are gross vault debits. Recalculate the expected
wallet credit at the current epoch. A frozen quote account can block a payment.
For a finalized sale with **zero excess**, pass `allowFrozenFinalized: true`
alongside `extendedQuote: true` when binding the vault. Keep the quote slots,
including the intended address of the possibly absent destination account.
The program skips the quote transfer and its hook.

A positive refund or excess must deliver at least one spendable unit. For a
claim whose positive excess would be entirely withheld, show the exact loss
and ask for explicit consent. Only then pass `acceptWithheldExcess: true` to
`L.claim`. The program requires the opt-in bit, the receipt owner's signature
and a positive spendable sale-token credit. The exception never applies to refunds.

### Extended instruction data and hook resolution

| Action | Data | Extra account groups in order |
|---|---|---|
| Contribute | `[3, gross u64, minNet u64]` | Quote to launch vault |
| Finalize | `[4, bump, soldPool, quotePool, soldProtocol, quoteProtocol, treasury, buyback]` | One group for each count, in order |
| Claim | `[6, flags]` | Sold payout, then quote excess |
| Refund | `[8]` | Quote to contributor |

Each Finalize count is one byte. Claim's low seven flag bits count sold extras,
and bit `0x80` is the signed excess opt-in. Each group has 0–8 entries.
Omit extras for a zero transfer. Groups may share accounts. Extras cannot be
signers or repeat protected base slots. The SDK caps settlement at 64 distinct
transaction accounts and checks both messages before preparing accounts.

The [resolver](creatorHook.js) reads the current mint's hook and derives
`["extra-account-metas", mint]` under that program. A successful read returning
`null` for the list means the SDK supplies only the executable hook program.
An unavailable read, wrong list owner or malformed list stops construction.
For an Execute list the SDK accepts up to six extra entries, followed by the
program and list. It resolves fixed keys and PDAs under the hook or an earlier
account key. Supported seeds are literals, slices of Execute data (including
the actual gross amount), and account keys such as source or destination.
Account-data seeds and public keys loaded from account data require a separate
resolver. Always simulate the exact transaction. A hook can reject transfers,
and a hook or transfer fee may change between contribution and settlement.

`prepareVenue4Step` discovers both hooks and validates the current lists again
in the settlement snapshot. For manual `settlementAccountsV2` planning, pass
`args.hookHint` and `args.quoteHookHint` from the current mints. The returned
`quote` reports gross `poolQuote`, `protocolQuote`, `treasury` and `buyback`
alongside `poolQuoteCredit`, `protocolQuoteCredit`, `treasuryCredit` and
`buybackCredit` at the snapshot epoch. The AMM receives the net pool credit.
Use the measured pool balances for live pricing. Current fee settings alone
cannot establish past transfer taxes or original liquidity.

## Instant openings

The [instant family](../INSTANT.md) supports SOL and USDC on venues 2 through 5. Use the
[pinned executable lengths and SHA-256 values](instantBuilds.js) together with the trusted
program ID. Announce tags, account order and allocation fields follow the corresponding
split release. Only the meaning and bounds of the two u64 time fields change.

| Announce | Offset 2 (`start`) | Offset 10 (`end`) |
|---|---|---|
| Immediate | `0n` | Duration in seconds from 86,400 to 2,592,000 inclusive |
| Scheduled | Unix start from the chain timestamp through 30 days ahead | Unix close from 24 hours to 30 days after start |

Use `announce` for CPMM and DAMM v2, `announceDlmm` for DLMM and `announceV2` for native v2.
The following example assumes a complete native sale with creator fee terms and an independently
verified instant program address. Recheck the settings and simulate the full transaction before signing.

```js
import { verifyVenue4Release } from './venue4Client.js'
import { announceV2 } from './ammV2.js'

const pin = await verifyVenue4Release(connection, {
  cluster: 'mainnet', program: instantProgram, walletCaps: false,
  configurableFees: true, customSplit: true, instant: true
})
const ix = announceV2(pin, { ...sale, venue: 4, start: 0n, end: 86_400n })
```

For the split, instant and quote families `walletCaps: false` selects the shared build. Read the actual
policy from the sale. An uncapped launch uses 304 bytes. Append a u64 fixed limit for 312 bytes.
On venues 4 and 5, a zero u64 followed by a u16 basis-point limit gives 314 bytes. DLMM appends
four more bytes after those fields. A nonzero allowance requires the [seeded receipt](../CAPPED.md).

Use **absolute dates** in the 744-byte sale record, including after an immediate announcement.
The program stores the announcement at 176, opening at 184, close at 192 and exclusive deadline
at 200. For immediate sales `start === announced`. The requested duration begins at execution,
so wallet delays do not shorten the window. Cancellation requires `now < start`.

For an instant or quote record, validate `validInstantWindow(announced, start, end)` and
`deadline === end + 172_800n`. Pass `now: announced`, `instant: true` and `customSplit: true`
to `checkTerms` with the absolute dates, supply and allocation pairs. Derive
`scheduled: true` from the verified release before calling `phase`. Even an immediate first-come
sale waits for the recorded close to settle. See [opening and settlement examples](../INSTANT.md).

## Native Lean AMM v2

Use [AMM-V2.md](../AMM-V2.md) for the original adapters. A mainnet client needs a trusted release
descriptor from its own configuration. Select the correct build and capabilities before Announce
and verify both the frozen launch program and the AMM at a finalized
slot. Keep this configuration independent of the address or account supplied by the user. The AMM can
be upgraded. A change to its pinned bytes blocks settlement and future code may change the treatment
of existing positions. Refunds after a missed deadline use the launch program independently.

1. Call `await verifyVenue4Release(connection, release)` from [venue4Client.js](venue4Client.js).
   Pass that result as `pin` to `announceV2(pin, { ...args, venue: 4 })` from [ammV2.js](ammV2.js).
   For SOL use `quote: 0` and a minimum target of 10,000,000 lamports. For USDC use `quote: 1`,
   `usdc: NETS.mainnet.usdc` and a minimum of 1,000,000 base units. Supply a named `terms.lpDest`
   and `terms.lpLock` of 0 for locked or 1 for unlocked. The recipient receives the position NFT.
   The 304-byte and 312-byte layouts use the existing contribution, claim and refund instructions.
2. Call `await reviewVenue4(connection, address, undefined, release)` for the current phase, figures
   and any finalized position. All amounts in `figures` are decimal strings in base units. A full
   first-come sale stops accepting deposits and waits for the announced close. Mainnet settlement
   opens at the close and ends exactly 172,800 seconds later, exclusive.
3. To settle, retain the fresh signers separately in wallet-controlled storage before funding.
   Use `await openVenue4Journal('mainnet')` from [venue4Journal.js](venue4Journal.js) and call
   `await prepareVenue4Step(connection, inputs, journal, release)` for each transaction. Inputs are
   the public addresses `launch`, `payer`, `pool`, `position`, `nft`, `wsol`, `tokenProgram` and
   an explicit `maxRentLamports` for both transactions. Keep the same `wsol` address for retries
   even on USDC, where it is unused. Check the stage, amounts, recipient, signers and exact message
   before authorizing each wallet signature. Record the transaction signature before broadcasting.
   Reconcile it at finality before moving to the next step. An expired blockhash or an interrupted
   wallet prompt requires a fresh preflight. Keep the journal and original signers intact.
4. Prepare creates pool and position state, the NFT mint and token accounts, and on SOL the temporary
   wrapped account. For a USDC protocol sale, Prepare also creates both protocol ATAs and the pool's
   sale-token ATA. Finalize creates the remaining pool and protocol ATAs, opens the pool and delivers
   the position NFT. A competing settlement or failure to finalize can strand preparation rent.

The original native release uses the frozen v5 lookup table. Finalize sends `[4, poolAuthorityBump]`. Slots 0–12
follow the common layout below. Slots 13–23 are pool (S, W), AMM authority, token vault (W), quote
vault (W), position (S, W), NFT mint (W), launch authority NFT account (W), recipient, recipient NFT
account (W), AMM ProgramData and Clock. A pinned protocol adds slots 24–28, or 25–29 on a [Token-2022 raise](#account-slots). The record stores
the pool at 320 and NFT mint at 712. On SOL the position starts at 80. A token raise retains the sale quote
vault at 80 for claims and uses 676 for the position. `decodeLaunchV2` checks the owner against the
pin and sets the scheduled flag. See the [offline client tests](test/ammV2.mjs) for both quote modes.

### Creator settings for venue 4

The original frozen adapters always open pools at a **1% total swap fee**, including the protocol
share. The launch fee is separate and remains 5% of the accepted quote funds. For configurable
settings, pin a creator program and pass `configurableFees: true` to the verifier together with
the cluster, program and wallet-cap variant. The verifier checks a different binary for each
variant. A source build alone does not establish a live deployment. Keep the original release
pins available to read and settle earlier sales.

This example starts at 0.6% and reduces the fee by 0.05 percentage points per hour to 0.3%.
It uses the capped creator build and a 2% wallet limit.

```js
import { validateV2Fees } from './ammV2Fees.js';
import { verifyVenue4Release } from './venue4Client.js';
import { announceV2 } from './ammV2.js';

const pin = await verifyVenue4Release(connection, {
  cluster: 'mainnet', program: creatorCappedProgram, walletCaps: true, configurableFees: true
});
const ammV2Fees = validateV2Fees({
  cliff: 6_000_000n, schedule: 1, byTime: true,
  periods: 6n, frequency: 3_600n, reduction: 500_000n
});
const ix = announceV2(pin, {
  ...sale, venue: 4, walletCap: 0n, walletCapBps: 200,
  terms: { fill: 0, lpLock: 0, lpDest: recipient, ammV2Fees }
});
```

- **Fees.** `cliff` is the total starting rate in parts per billion, from 500,000 to 890,000,000.
  Use schedule 0 for fixed, 1 for linear or 2 for exponential. Exponential reduction uses basis
  points of the remaining rate. The ending base fee must be at least 0.05%. Optional `dynamic`
  adds a volatility charge and caps the combined rate at 89%. `mode` 0 collects on output,
  1 collects in quote, and 2 reinvests `compound` basis points of the LP share in quote.
  See [validator and rate helpers](ammV2Fees.js) for every field and [wire tests](test/ammV2Fees.mjs)
  for byte offsets. Announce stores the policy around the LP recipient in slices 198–239 and 272–303.
- **Curve.** `activationDelay` runs from settlement in slots, or in seconds with `byTime: true`.
  Opening spot in base units is `(poolQuote + virtualB) / (netPoolTokens + virtualA)`.
  Virtual reserves can move spot away from the sale price. An adjustable pool has one position.
  Its holder can reprice the pool when all liquidity is unlocked.
- **Wallet limit.** Uncapped Announce is 304 bytes. A fixed `walletCap` appends a u64. A percentage
  appends zero u64 and `walletCapBps` u16 (1–10,000). The latter limits cumulative deposits to
  `floor(max(soft, raisedBefore) × walletCapBps / 10000)`. Use `effectiveMinimum` and `contribution`
  for the opening floor, hard-cap clipping and exact remaining allowance. A wallet limit
  does not limit how many wallets one person may use.
- **Custom token.** With `customToken: true`, inspect all authorities and extensions. `mintMode`
  0 requires revoked mint authority, 1 hands it to the pinned protocol at settlement and 2 retains an
  existing external authority. In mode 1, reclaiming tokens leaves mint authority at the launch PDA.
  Transfer the gross supply and allocate its spendable balance using [netAmount](creatorToken.js)
  at the current epoch. Subsequent transfers can incur further tax. Freeze, delegate and hook
  authorities can affect balances or prevent settlement and claims.
- **Transactions.** Resolve each hook from the current mint and its extra-account manifest with
  [creatorHook.js](creatorHook.js). Each transfer allows up to eight extra accounts including the
  hook program and validation list. Finalize with extras appends a byte counting pool extras.
  Append the pool accounts before any protocol extras. For a creator release, verify the frozen
  `CREATOR_TABLE` against all 14 entries of `creatorAddresses()` in order. Verify both transactions
  fit the 1,232-byte limit and simulate before signing. Some hooks require unsupported seeds
  or more transaction space.

## 1. Programs and builds

For newer release families use the [release registry](../scripts/fair-launch-releases.json) and
[opening time comparison](../INSTANT.md#release-selection). The following tables describe v5.

Each build targets one cluster and one venue. Mainnet v5 is frozen and accepts SOL only.
Devnet accepts SOL and USDC. See the [mainnet deployment record](../DEPLOY.md#49-v5-on-mainnet-2026-12-11)
for the build hashes and [replay instructions](../README.md#replay-v5) for verification.

| Build | Venue byte (launch[10]) | Notice (Announce → window opens, at least) | Finalize window (end → deadline) |
|---|---|---|---|
| `lean_launch_amm.so`, `…_cpmm.so`, `…_damm.so` (mainnet) | 1 Lean AMM, 2 Raydium CPMM, 3 Meteora DAMM v2 | 86,400 s (1 day) | 172,800 s (2 days) |
| `…_amm_devnet.so`, `…_cpmm_devnet.so`, `…_damm_devnet.so` | same | 60 s | 600 s |

The launch program IDs and frozen address lookup tables are exported as `PROGRAM_IDS` and `ALTS`.

| Cluster | Lean AMM build | CPMM build | DAMM v2 build |
|---|---|---|---|
| mainnet | `FgaGBnR2mw3Yjqifmb78JXBpDXHH2FkxbCxutHBdx44N` | `Hg6wmthzWZcsZAK2iq4kRSxYxVKLpyCgQGsfhbd3XLgd` | `C6ajA8V37cYSuDwxaiegExSAZ5CZNghs2ToXQwDLYFsj` |
| devnet | `BWrehXKKiqkMo3hdeBRZG5Y6ycDyd6br5H6myBzftsdz` | `13uzgVZ3NRvEVkLjioR7aVtPSaQ6Gz5PFfGLc6K53bz` | `MtzDSP86sqUBHzSFayUE23MG6PfgoGYYE2ZvgF9v5dK` |

Use `NETS[cluster]` for network addresses. For CPMM, read the config named in the launch terms.
`cpmmTiers` lists candidate accounts for a new launch. Check their current contents before use.

| | mainnet | devnet |
|---|---|---|
| USDC mint | `EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v` | `4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU` |
| Lean AMM (frozen copy) | `BgUcdcjV71LtCFMa8cKqa2EitBgVVuSsffxC9cs57ptN` | `HahrVLi2i6VpjhdfxMPhgbMTrfZqcosMGmov3YQ5qTLQ` |
| Raydium CPMM | `CPMMoo8L3F4NbTegBCKVNunggL7H1ZpdTHKxQB5qKP1C` | `CPMDWBwJDtYax9qW7AyRuVC19Cc4L4Vcy4n2BHAbHkCW` |
| CPMM example AmmConfig | `D4FPEruKEHrG5TenZ2mpDGEfu1iUvTiqBxvpU8HLBvC2` | `9zSzfkYy6awexsHvmggeH36pfVUdDGyCcwmjT3AQPBj6` |
| CPMM authority | `GpMZbSM2GgvTKHJirzeGfMFoaZ8UR2X7F4v8vHTvxFbL` | `7rQ1QFNosMkUCuh7Z7fPbTHvh73b68sQYdirycEzJVuw` |
| CPMM create-pool fee receiver | `DNXgeM9EiiaAbaWvwjHj9fQQLAX5ZsfHyvmYUNRAdNC8` | `G11FKBRaAkHAKuLCgLM6K6NUc9rTjPAznRCjZifrTQe2` |
| Raydium locking program | `LockrWmn6K5twhz3y9w1dQERbmgSaRkfnTeTKbpofwE` | `DLockwT7X7sxtLmGH9g5kmfcjaBtncdbUmi738m5bvQC` |
| Locking authority | `3f7GcQFG397GAaEnv51zR6tsTVihYRydnydDD1cXekxH` | `7AFUeLVRjBfzqK3tTGw8hN48KLQWSk6DTE8xprWdPqix` |
| DAMM v2 / its pool authority / event authority | `cpamdpZCGKUy5JxQXB4dcpGPiikHawvSWAd6mEn1sGG` / `HLnpSz9h2S4hiLQ43rnSD9XkcUThA7B8hQMKmDaiTLcC` / `3rmHSu74h1ZcmAisVcWerTCiRDQbUrBKmcwptYGjHfet` | same |
| SOL fee recipients | `NETS.mainnet.treasury` and `NETS.mainnet.buyback` | `NETS.devnet.treasury` and `NETS.devnet.buyback` |
| USDC fee recipients | USDC disabled. AnnounceUsdc returns error 9 | `NETS.devnet.treasuryUsdc` and `NETS.devnet.buybackUsdc` |
| Address lookup table | `zUuxR62oX9oAEewDyX8ZgkwCcWsBt5o4hZR5Ch9BXqR` | `5au8bW9zybU2DE9W1t4BLMKcdypJirRWbcUrh6o2exkR` |

The shared program addresses include SPL Token `TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA`, Token-2022
`TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb`, ATA `ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL`, native mint
`So11111111111111111111111111111111111111112`, Rent sysvar `SysvarRent111111111111111111111111111111111`.

## 2. Addresses

- Derive the launch authority with `findProgramAddress(["auth", launch], program)`. The program accepts
  any valid bump and stores it at offset 8. The JavaScript builder defaults to the canonical bump.
  The authority holds the vault, quote vault and temporary accounts.
- Create the launch (744 bytes) and receipt (80 bytes) as rent-exempt accounts owned by the selected
  program in the transaction that announces the launch or makes the first contribution on the receipt.
- For a pinned protocol the destination uses `createProgramAddress([seed, [destBump]], protocolProgram)`.
  The on-chain derivation uses the first `seedLen` bytes, omits the off-curve test and stores the result
  at offset 536. Before Announce, derive a canonical address and bump with
  `PublicKey.findProgramAddressSync([seed], protocolProgram)`. The SDK checks that the
  given bump is a byte and the derived address is off curve. Before contributing, pass the
  full decoded record to `contribute`. It calls `validHandover(record.protocol)` to rederive
  and compare the stored destination, including for launches built by other clients.
  Invalid destinations block deposits and settlement in this SDK. Claims and refunds remain available
  under the original rules. This check establishes address derivability only. Review the
  receiving program separately to see whether it actually uses these seeds to sign.
- Derive the CPMM pool with `["pool", config, mint0, mint1]`. Sort the mints by bytes. Other seeds are
  `["pool_lp_mint", pool]` for the LP mint, `["pool_vault", pool, mint]` for each vault and
  `["observation", pool]` for the observation. The authority uses its associated LP token account.
- Derive the DAMM v2 pool using `["cpool", max(mintA, mintB), min(mintA, mintB)]`. Use
  `["position", nftMint]` for the position, `["position_nft_account", nftMint]` for the NFT account
  and `["token_vault", mint, pool]` for the vaults.
- Derive the Lean AMM pool authority with `["auth", pool]` under the AMM.

## 3. Accounts

### Launch (744 bytes, owned by the program)

| Offset | Size | Field | Notes |
|---|---|---|---|
| 0 | 8 | magic | ASCII `LLAUNCH1` (u64 0x3148434e55414c4c), zero before Announce |
| 8 | 1 | bump | the authority's bump |
| 9 | 1 | quote | 0 SOL, 1 token (USDC on earlier builds, selected SPL mint on quote builds) |
| 10 | 1 | venue | 1 original Lean AMM, 2 CPMM, 3 DAMM v2, 4 native Lean AMM v2, 5 DLMM |
| 11 | 1 | state | 1 ANNOUNCED, 2 FINALIZED, 3 RECLAIMED |
| 12 | 1 | token decimals | |
| 13 | 1 | quote decimals | 9 for SOL or the actual quote mint decimals (6 for USDC) |
| 14 | 2 | walletCapBps | Percentage limit for venues 4 and 5 when enabled, zero otherwise |
| 16 | 32 | mint | the launched token |
| 48 | 32 | vault | the authority's token account holding the supply |
| 80 | 32 | quote vault | The authority's token account for an SPL raise. Position address on finalized venue 4 SOL launches. Zero on other SOL launches |
| 112 | 32 | launcher | |
| 144 | 32 | team recipient | the team's tokens go to a token account it owns |
| 176 | 8 | announced | time of Announce |
| 184 | 8 | start | absolute opening timestamp, equal to announced on immediate sales |
| 192 | 8 | end | absolute closing timestamp, including on immediate sales |
| 200 | 8 | deadline | end + the build's finalize window |
| 208 | 8 | soft cap | quote base units |
| 216 | 8 | hard cap | quote base units |
| 224 | 8 | t_presale | tokens for contributors (sum of kind-1 entries) |
| 232 | 8 | t_pool | tokens for the pool (kind 2) |
| 240 | 8 | t_team | tokens for the team (kind 3) |
| 248 | 8 | vest | 15,768,000 seconds (182.5 days) |
| 256 | 8 | raised | sum of contributions |
| 264 | 8 | open | receipts not yet settled |
| 272 | 8 | used | min(raised, hard), written by Finalize |
| 280 | 8 | opened | time of Finalize (the vesting's start) |
| 288 | 8 | paidBack | quote paid back (refunds and the excess of claims) |
| 296 | 8 | claimed | contributors' tokens paid |
| 304 | 8 | teamClaimed | team tokens paid |
| 312 | 8 | base | Initial lamports at Announce for SOL, zero for token raises |
| 320 | 32 | pool | the venue's pool (Finalize) |
| 352 | 6 × 16 | allocation table | Entry i starts at 352 + 16i with kind u8 at +0 (0 empty, 1 presale, 2 pool, 3 team, 4 protocol) and amount u64 at +8 |
| 356 and 372 | 2 × 4 | wallet allowance | Low and high u32 words in table padding. Zero when disabled, opening allowance in percentage mode |
| 448 | 8 | poolBps | the pool's share of `used`, basis points (9500 without a protocol) |
| 456 | 8 | t_protocol | tokens for the protocol (kind 4) |
| 464 | 1 | mintMode | 0 revoked, 1 transferred to the protocol at Finalize, 2 retained on custom creator sales |
| 465 | 1 | customToken | 1 for creator token controls, zero otherwise |
| 466 | 1 | seedLen | ≤ 32 |
| 467 | 1 | destBump | |
| 468 | 4 | activationDelay | Configurable native releases. Virtual A uses u32 words at 388 and 404, virtual B at 420 and 436, low word first |
| 472 | 32 | protocol program | zero if absent |
| 504 | 32 | protocol ELF sha256 | of the program data after its 45-byte header (upgradeable loader) |
| 536 | 32 | protocol destination | computed at Announce |
| 568 | 32 | seed | its first seedLen bytes are the seed |
| 600 | 108 | terms | [Pool and liquidity terms](#pool-and-liquidity-terms) copied from Announce |
| 708 | 1 | lpDone | CPMM only. Set to 1 when LockLp completes |
| 712 | 32 | lpKey | Lean AMM v2 or DAMM v2 position NFT mint, DLMM position, locked CPMM fee NFT mint or LP mint for unlocked or burned LP tokens. Zero until recorded |

Announce writes the fixed terms in `[8, 256)` except the state byte, and `[352, 708)`.
Venue 4 reuses the unused 32 bytes at 80 on SOL or 676 on token raises for the position at Finalize.
Venue 5 records its bin step at 602, base fee at 604 and signed opening bin at 606.
Finalize records the pool at 320 and, on Lean AMM and DAMM v2, the mint at 712. On CPMM, LockLp
records the mint. Filter launches by size 744 and magic `LLAUNCH1` at offset zero.

### Receipt (80 bytes, closed when settled)

| Offset | Size | Field |
|---|---|---|
| 0 | 8 | magic `LLRCPT01` (u64 0x3130545043524c4c) |
| 8 | 32 | launch |
| 40 | 32 | contributor |
| 72 | 8 | amount (quote base units, all of this contributor's contributions through this receipt) |

Filter by size 80, launch address at offset 8 and contributor at 40. A contributor may have multiple
receipts. No per-wallet cap applies in v5. Claim and Refund clear the record and return its lamports to
the contributor.

## 4. Instructions

The first data byte is the tag. **S** means signer and **W** means writable. Account counts are exact.
Use the [DLMM account and instruction rules](../DLMM.md#client-interface) for venue 5.
Use distinct accounts except for the repeated token program slots marked below, the team recipient
repeating the launcher, or the LP destination repeating the finalizer or LockLp payer. In a Lean AMM or DAMM v2
Finalize the protocol destination may also repeat the LP destination.

| Tag | Name | Data | Accounts |
|---|---|---|---|
| 0 | AnnounceSol | 304 bytes | launch (S, W), launcher (S), launcher's token account (W), vault (W), mint, authority, token program, team recipient. Append the CPMM config on CPMM, then the protocol program and program-data account if pinned |
| 1 | AnnounceUsdc | 304 bytes | same order as 0, inserting quote vault (W) and USDC mint after the team recipient and before any config or protocol accounts. Mainnet scheduled releases, native mainnet venue 4 and v5 devnet |
| 2 | ContributeSol | `[2, amount u64]` | launch (W), receipt (W, S when new), contributor (S, W), System program |
| 3 | ContributeUsdc | `[3, amount u64]` | launch (W), receipt (W, S when new), contributor (S), contributor's USDC account (W), quote vault (W), USDC mint, SPL Token |
| 4 | Finalize | `[4, quoteFirst u8, venue args]` | §4.2 |
| 5 | ClaimSol | `[5]` | launch (W), receipt (W), contributor (W), contributor's token account (W), vault (W), mint, authority, token program |
| 6 | ClaimUsdc | `[6]` | as 5, then contributor's USDC account (W), quote vault (W), USDC mint, SPL Token (*dup ok* with the token program) |
| 7 | RefundSol | `[7]` | launch (W), receipt (W), contributor (W) |
| 8 | RefundUsdc | `[8]` | launch (W), receipt (W), contributor (W), contributor's USDC account (W), quote vault (W), USDC mint, authority, SPL Token |
| 9 | Reclaim | `[9]` | launch (W), launcher (S), launcher's token account (W), vault (W), mint, authority, token program |
| 10 | TeamClaim | `[10]` | launch (W), team recipient's token account (W), vault (W), mint, authority, token program |
| 11 | LockLp | `[11]` | [CPMM only](#43-locklp) |

Anyone can submit Claim, Refund and TeamClaim. Payment goes to the receipt's contributor or the recorded
team recipient. Token accounts must belong to that recipient and match the mint. The token program must
own the mint and be SPL Token or Token-2022. For [Token-2022 raises](#account-slots), use the quote program in the relevant payment slots and legacy SPL Token for the position NFT. Vaults held by the
launch authority must have no delegate or close authority.

A new uncapped 80-byte receipt signs its first Contribute. Wallet limits use seeded receipts.
On a [quote program](#spl-raise-mints), the minimum is one raw unit for any mint other than USDC.
The usual minimum **request** is 0.01 SOL (10,000,000 lamports)
or 1 USDC (1,000,000 base units). When `fill = 1`, the final transfer can be smaller if less room remains.

### 4.1 Announce data (304 bytes)

These are the base fields. Apply the [instant time encoding and optional wallet suffix](#instant-openings)
when the verified release supports them.

| Offset | Size | Field |
|---|---|---|
| 0 | 1 | tag (0 SOL, 1 token) |
| 1 | 1 | the authority's bump |
| 2 | 8 | start (≥ now + notice, ≤ now + 30 days). For instant releases use zero or an absolute start from now through 30 days ahead |
| 10 | 8 | end (> start, ≤ start + 30 days). For instant releases use a 24-hour to 30-day duration when start is zero, otherwise an absolute close within those bounds |
| 18 | 8 | soft cap (> 0) |
| 26 | 8 | hard cap (≥ soft) |
| 34 | 8 | poolBps (1 to 9500, exactly 9500 without a protocol) |
| 42 | 1 | mintMode (0, 1 with a protocol, or 2 on custom creator sales) |
| 43 | 1 | customToken (creator only, zero otherwise) |
| 44 | 1 | seedLen (≤ 32) |
| 45 | 1 | destBump |
| 46 | 6 × 9 | allocation table. Entry i at 46 + 9i contains kind u8 then amount u64. Empty entries use kind 0, amount 0 |
| 100 | 32 | protocol program ID (zero if absent) |
| 132 | 32 | its ELF sha256 |
| 164 | 32 | seed (zero-padded) |
| 196 | 108 | pool and liquidity terms, below |

#### Pool and liquidity terms

For [creator sales](#creator-settings-for-venue-4) use `decodeTerms(instructionTerms, 4)` on
Announce and `decodeLaunchV2` on the full launch record. It reconstructs the retained curve
settings after settlement. The following table describes the older releases.
Use `encodeTerms` and `decodeTerms` for the same 108 bytes in those records. Validate with
`checkPoolTerms(venue, terms)` in addition to `checkTerms`. The on-chain checks remain authoritative.

| Announce offset | Launch offset | Bytes | Field | Meaning |
| --- | --- | --- | --- | --- |
| 196 | 600 | 1 | fill | 0 pro rata, 1 stop at hard cap |
| 197 | 601 | 1 | lpLock | 0 locked permanently, 1 unlocked, 2 burned |
| 198 | 602 | 1 | collect | DAMM v2 fees in both tokens (0) or only in the quote (1) |
| 199 | 603 | 1 | dynamicFee | 0 off, 1 on |
| 200 | 604 | 2 | periods | Number of fee reductions |
| 202 | 606 | 8 | cliff | Initial fee numerator over 10⁹ |
| 210 | 614 | 8 | period | Seconds per reduction |
| 218 | 622 | 8 | reduction | Numerator decrease each period |
| 226 | 630 | 2 | filter | Dynamic fee filter period |
| 228 | 632 | 2 | decay | Dynamic fee decay period |
| 230 | 634 | 2 | dynReduction | Dynamic fee reduction factor |
| 232 | 636 | 4 | maxVolatility | Maximum volatility accumulator |
| 236 | 640 | 4 | variableFeeControl | Variable fee control |
| 240 | 644 | 32 | lpDest | Destination for LP tokens, fee rights or position NFT. Zero only for burns |
| 272 | 676 | 32 | config | CPMM AmmConfig. Zero at Announce on other venues. Position on finalized venue 4 token raises |

Original Lean AMM allows `lpLock` 1 or 2. Native Lean AMM v2, CPMM and DAMM v2 allow 0 or 1. The LP destination is independent
of the protocol. On CPMM, pass the recorded config account at Announce and Finalize. Both instructions
check its owner, shape and availability for new pools.

The fields from `collect` through `variableFeeControl` are zero outside DAMM v2. DAMM v2 accepts a
constant base fee from 0.01% to 10% with `periods`, `period` and `reduction` zero. A schedule may start as
high as 50% and must end within the 0.01% to 10% range in at most 86,400 seconds. All three schedule
fields must then be positive. When the dynamic fee is off, clear the fields from `filter` through
`variableFeeControl`. When enabled, require `filter < decay`, `dynReduction < 10000` and both 32-bit fields
at most 16,777,215.

#### Allocation and mint checks

These rules cover standard tokens. For creator sales with custom controls apply the
[custom token rules](#creator-settings-for-venue-4) above and use net deposits as allocation supply.

The table must sum to the whole supply. The minima are 10⁶ base units for buyers and 10⁴ for the pool.
Team tokens are capped at `⌊supply / 10⌋`. Split, instant and quote programs take the pool token amount from the allocation table. Earlier programs require `⌊t_presale × poolBps / 10000⌋` tokens.
DLMM additionally requires at least 1,000,000 pool token units and 900,000 pool quote units at the soft cap.
Without a protocol, `poolBps = 9500`, `t_protocol = 0` and `mintMode = 0`. With one, the program verifies
the upgradeable loader, absence of upgrade authority and SHA-256 of at most 1 MiB of program data after
the 45-byte header. Finalize repeats that check.

The mint must be initialized, have no freeze authority and either no mint authority or the launch
authority in mode 1. Token-2022 permits only the metadata pointer and token metadata extensions.
The vault and any quote vault must be empty, unfrozen, held by the authority and free of delegates and
close authorities. They occupy 165 bytes or 170 bytes with only the immutable-owner extension. The launch
authority must not sign. The launcher's token account must contain the entire supply.

Create the 744-byte launch account and the vaults before Announce in the same transaction. Set the team
recipient even if the team allocation is zero. That account may repeat the launcher. Account for any
rounding in the allocation table before Announce. Rounding dust after claims stays in the vault.

### 4.2 Finalize

Use `[4, activeBin i32]` for DLMM, `[4, poolAuthorityBump]` for native Lean AMM v2, `[4, quoteFirst]` for original Lean AMM and CPMM or `[4, quoteFirst, liquidity u128, sqrtPrice u128]`
for DAMM v2. Set `quoteFirst` to 1 when the first mint is the quote. CPMM sorts the mint addresses
by bytes. The DAMM v2 builder sets it to zero and passes token A and quote B.

All venues start with these 13 accounts.

| # | Account | Flags |
|---|---|---|
| 0 | launch | W |
| 1 | finalizer (anyone) | S, W |
| 2 | authority | W |
| 3 | vault | W |
| 4 | mint | W if mintMode = 1, else read-only |
| 5 | token program (of the mint) | |
| 6 | quote source, a fresh empty 165-byte wSOL account of the authority on SOL launches or the quote vault on token raises | W |
| 7 | quote mint (native mint, USDC or selected SPL mint) | |
| 8 | SPL Token (*dup ok* with #5) | |
| 9 | System program | |
| 10 | treasury address for SOL or treasury token account for token raises | W |
| 11 | buyback (same) | W |
| 12 | venue program | |

Append the venue accounts in order. The totals below include the common accounts.

| Venue | Venue accounts | Total without protocol | Total with protocol |
| --- | ---: | ---: | ---: |
| [Lean AMM v2](#native-lean-amm-v2) | 11 | 24 | 29 |
| Original Lean AMM | 8 | 21 | 26 |
| Raydium CPMM | 11 | 24 | 29 |
| Meteora DAMM v2 | 12 | 25 | 30 |

- **Original Lean AMM** uses pool (W), pool authority, vault A (W), vault B (W), LP mint (W), launch authority's
  LP account (W), LP destination (W), destination's LP account (W). For a burn, supply distinct unused
  addresses for the last two slots.
- **Raydium CPMM** uses the recorded config, CPMM authority, pool (W), LP mint (W), launch authority's
  associated LP account (W), vault 0 (W), vault 1 (W), create-pool fee receiver (W), observation (W),
  associated token account program and Rent sysvar. The LP stays with the authority until LockLp.
- **Meteora DAMM v2** uses a new position NFT mint (S, W), position NFT account (W), DAMM authority,
  pool (W), position (W), vault A (W), vault B (W), Token-2022 (may repeat #5), event authority,
  LP destination (W), destination's associated Token-2022 account for the NFT (W) and associated token
  account program. The position NFT goes to that destination whether locked or unlocked.

For a pinned protocol, append five more accounts in order. They are the protocol program, program-data
account, destination (W), destination's token account (W) and destination's quote token account (W). Use a distinct
unused account in the last slot for SOL. The program-data address occupies `[4, 36)` in the protocol account.

#### Transaction sequence for venues 1–3

1. For Lean AMM, use `ammPrepare` in a preceding transaction to open an empty 256-byte pool with a
   1% fee. It creates the two associated vaults, an 82-byte LP mint with nine decimals, and the necessary
   LP accounts. The payer, pool and LP mint sign. Finalize checks that the pool is fresh.
2. Use `computeBudget()` and `finalizePrelude`. SOL launches need a new 165-byte wSOL account held by
   the authority. For CPMM and DAMM v2 the finalizer also advances lamports for venue rent and fees.
   Unused lamports and wSOL account rent return to the finalizer. For DAMM v2, `dammLiquidity` computes
   the full-range liquidity and Q64.64 square-root price from `tPool` and `poolQuote(L)`.
3. Build `finalize` with the venue helper's result. Send a versioned v0 transaction using the cluster's
   frozen table from `ALTS`, checked with `altOk(table, net)`. Check the serialized size against 1,232 bytes.
   CPMM's `lockLp` instructions may follow in the same transaction if they fit, or separately.
4. Read the launch again. Confirm the pool, `used` and LP disposition. For CPMM, check `lpDone` before
   reporting that liquidity has been locked or transferred.

Finalize checks the venue's pool and the increase in its quote vault. For SOL the allowed remainder is
at most 16 lamports, sent to the buyback address. A small fee payment to an empty account below the
rent-exempt minimum can cause finalization to fail.

### 4.3 LockLp

Only the CPMM build accepts `[11]`. Anyone can call it once after Finalize while `lpDone = 0`. The
payer covers rent. `lockLp` returns the instructions, any additional signer addresses, the fee NFT mint
when locked, and the output account.

| Index | Accounts in order |
| --- | --- |
| 0–4 | launch (W), payer (S, W), launch authority (W), CPMM program, recorded pool |
| 5–8 | LP mint (W), launch authority's LP account (W), pool vault 0 (W), pool vault 1 (W) |
| 9–12 | SPL Token, System program, associated token account program, Rent sysvar |
| 13–16 | LP destination (W), destination's output account (W), Raydium locking program, locking authority |
| 17–21 | fee NFT mint (S when locked, W), locked liquidity account (W), lock vault (W), metadata (W), Metaplex program |

With `lpLock = 0` the locking program locks the authority's LP and the destination receives a fee NFT.
With `lpLock = 1` create the destination's associated LP account first and use distinct spare addresses for
slots 17–20. The program transfers the authority's LP tokens to the destination. In both cases, the amount
comes from the authority's current balance. Other deposits may have increased the total LP supply since
Finalize. A successful LockLp sets `lpDone = 1` and records the resulting mint at `lpKey`.

The fee NFT holder can use `cpmmCollectFees`. On DAMM v2 the position NFT holder can use `dammClaimFees`.
These helpers call the relevant venue programs directly.

## 5. Errors

The program returns custom errors as `InstructionError::Custom(n)`.

| n | Name | Meaning |
|---|---|---|
| 1 | badLaunch | an account is not this launch's (vault, quote vault, mint, launcher, receipt's launch) |
| 2 | badReceipt | the receipt is another contributor's, or not open |
| 3 | badParams | Announce times, caps, poolBps or modes violate the terms |
| 4 | badMint | a mint authority, a freeze authority, or an extension that is not metadata |
| 5 | badVault | Invalid account shape, owner, starting balance, delegate or close authority for a vault or wSOL account |
| 6 | authSigned | the authority signed |
| 7 | notNow | not open at this time or in this state |
| 8 | tooSmall | a contribution under the minimum |
| 9 | wrongQuote | Instruction and launch quote differ, incorrect quote mint or AnnounceUsdc on mainnet |
| 10 | wrongDest | a payment to (or a transfer from) a token account that is not the payee's (payer's) |
| 11 | venue | a venue account or fee destination is not the build's, or the pool is not fresh |
| 12 | remainder | Venue remainder or pool vault shortfall beyond the allowed amount (1 in 100,000 for tokens or USDC, 16 lamports for SOL) |
| 13 | notLocked | LP tokens, fee rights or position NFT do not match the recorded destination or lock terms |
| 14 | supply | the vault does not hold the whole supply after Announce |
| 15 | moved | a call did not move exactly what was asked |
| 16 | badTable | Invalid allocation kind or totals, team above 10% or fewer than 10⁶ presale or 10⁴ pool base units |
| 17 | notFrozen | (Announce, Finalize) the protocol program is not the upgradeable loader's, can be upgraded, is over 1 MiB, or is not the pinned one |
| 18 | wrongHash | The protocol program or native AMM program differs from the pinned bytes |
| 19 | badDest | A protocol or LP account differs from the recorded destination |
| 20 | counters | The launch's counters would pay back more than it holds |
| 21 | full | A stop-at-cap launch is full |
| 22 | badPool | Invalid pool or LP terms, mismatched CPMM tier or tier closed to new pools |
| 23 | walletFull | The deposit would exceed this wallet's cumulative limit |

Runtime errors (`ProgramError`) include IllegalOwner, InvalidAccountData (also a non-writable account or disallowed repeat),
UninitializedAccount (not a launch), AccountAlreadyInitialized (second Announce), MissingRequiredSignature,
NotEnoughAccountKeys (wrong account count), InvalidInstructionData (wrong data length), IncorrectProgramId (not a
token program), ArithmeticOverflow.

## 6. Display formulas

Compute in base units with `bigint`. Integer divisions round down. Use the cluster's Unix time for
`now`. A launch is `full` when `terms.fill === 1 && raised >= hard`.

| state | condition | phase | open instructions |
|---|---|---|---|
| no magic | | unannounced | Announce |
| 1 | now < start | `notice` | Reclaim (cancel) |
| 1 | start ≤ now < end and not full | `open` | Contribute |
| 1 | start ≤ now < end and full, scheduled program including mainnet venue 4 | `filled` | Wait for the announced close |
| 1 | start ≤ now < end and full, older program | `finalize` | Finalize |
| 1 | end ≤ now < deadline and raised < soft | `refund` | Refund, Reclaim |
| 1 | end ≤ now < deadline and raised ≥ soft | `finalize` | Finalize |
| 1 | now ≥ deadline | `refund` | Refund, Reclaim |
| 2 | | `claim` | Claim, TeamClaim and, on CPMM with lpDone = 0, LockLp |
| 3 | | `reclaimed` | Refund if eligible |

Refunds open for an unfinalized launch if `now ≥ end` and `raised < soft`, or if `now ≥ deadline`.
Contribute also requires `paidBack = 0`. Use the recorded `raised` at 256 to show progress against each cap.
For mode 0, `takes(L, amount)` returns the requested amount. For mode 1, it returns at most
`max(0, hard − raised)`. A full launch refuses further contributions.

| Figure | Calculation |
| --- | --- |
| Accepted quote | `used = min(raised, hard)` until Finalize records the actual `used` at 272 |
| Launch fee | `fee = ⌊used / 20⌋`, `treasury = ⌊fee / 2⌋`, `buyback = fee − treasury`. The buyback recipient also gets any SOL venue remainder up to 16 lamports |
| Pool quote | `used − fee` without a protocol, `⌊used × poolBps / 10000⌋` with one |
| Protocol quote | `used − fee − poolQuote` |
| Presale price | `used / t_presale` in quote base units per token base unit. Multiply by `10^(token decimals − quote decimals)` for whole units |
| Opening pool price | `poolQuote / t_pool` before venue rounding |
| Claim for a receipt of amount `a` | `⌊a × t_presale / raised⌋` tokens plus `⌊a × (raised − used) / raised⌋` quote back |
| Refund | Full receipt amount, no launch fee |
| Team vesting | Once finalized, `elapsed = max(0, now − opened)` and `vested = ⌊t_team × min(elapsed, vest) / vest⌋`. Subtract `teamClaimed` for the claimable amount |

Sum the six table entries by kind, skipping kind 0. Compare the totals to offsets 224, 232, 240 and 456.
After finalization, `t_presale − claimed` includes any token rounding dust. If `[472, 504)` is nonzero,
show the protocol program, recorded SHA-256, destination, mint authority mode and share of proceeds.
Show `lpLock` and `lpDest` even on a launch without a protocol.
