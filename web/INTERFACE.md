# Lean Launch: the on-chain interface, for a front end

Everything a page needs to read a launch and build its instructions. The program's source is the reference
(`LeanLaunch/Program.lean`); `web/launch.js` implements this file and `web/test/launch.mjs` checks it against the
LiteSVM run of the builds (`make web-fixtures`). All integers are little-endian; amounts are base units (u64); times
are unix seconds from the Clock sysvar (not slots). Keys below are base58.

## 1. Programs and builds

Six builds of one source, one program id each. A build calls one venue and pins one cluster's addresses:

| Build | Venue byte (launch[10]) | Notice (Announce → window opens, at least) | Finalize window (end → deadline) |
|---|---|---|---|
| `lean_launch_amm.so`, `…_cpmm.so`, `…_damm.so` (mainnet; built once the owner's fee addresses are in `scripts/keys.mjs`) | 1 Lean AMM, 2 Raydium CPMM, 3 Meteora DAMM v2 | 86,400 s (1 day) | 172,800 s (2 days) |
| `…_amm_devnet.so`, `…_cpmm_devnet.so`, `…_damm_devnet.so` | same | 60 s | 600 s |

Program ids (`PROGRAM_IDS` in launch.js; their keypairs are generated, the programs are deployed per DEPLOY.md):

| | Lean AMM build | CPMM build | DAMM v2 build |
|---|---|---|---|
| mainnet | `3n692FrkAEfVgvrX3e9tgFMnrQTu5o6Y44phakKVTbkG` | `AYfyDUMDZ6ByEF2YuneQUdmbvj6BX6cuyd2GJ15JG1Yt` | `3mYWY2kgxzKf2JuitQReA8i8hXXjfXAmY7JQDj5nchKx` |
| devnet | `9ZdUWupirbetjYc5FSsuLFE7xBsSc9LEwM1C3uFZGq8J` | `6dBM48nuy4M5EbxDro9uXFePVKeywN2McmkV8K2z6abP` | `EFen8qeoojRCVpd8VVVK4cGkmTFEVt9TJJV8SG3TDAdg` |

A page lists launches per program id (`getProgramAccounts`, §3).

Addresses each build pins (launch.js `NETS`):

| | mainnet | devnet |
|---|---|---|
| USDC mint | `EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v` | `4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU` |
| Lean AMM (frozen copy) | `BgUcdcjV71LtCFMa8cKqa2EitBgVVuSsffxC9cs57ptN` | `HahrVLi2i6VpjhdfxMPhgbMTrfZqcosMGmov3YQ5qTLQ` |
| Raydium CPMM | `CPMMoo8L3F4NbTegBCKVNunggL7H1ZpdTHKxQB5qKP1C` | `DRaycpLY18LhpbydsBWbVJtxpNv9oXPgjRSfpF2bWpYb` |
| CPMM AmmConfig (index 0) | `D4FPEruKEHrG5TenZ2mpDGEfu1iUvTiqBxvpU8HLBvC2` | `5MxLgy9oPdTC3YgkiePHqr3EoCRD9uLVYRQS2ANAs7wy` |
| CPMM authority | `GpMZbSM2GgvTKHJirzeGfMFoaZ8UR2X7F4v8vHTvxFbL` | `CXniRufdq5xL8t8jZAPxsPZDpuudwuJSPWnbcD5Y5Nxq` |
| CPMM create-pool fee receiver | `DNXgeM9EiiaAbaWvwjHj9fQQLAX5ZsfHyvmYUNRAdNC8` | `3oE58BKVt8KuYkGxx8zBojugnymWmBiyafWgMrnb6eYy` |
| DAMM v2 / its pool authority / event authority | `cpamdpZCGKUy5JxQXB4dcpGPiikHawvSWAd6mEn1sGG` / `HLnpSz9h2S4hiLQ43rnSD9XkcUThA7B8hQMKmDaiTLcC` / `3rmHSu74h1ZcmAisVcWerTCiRDQbUrBKmcwptYGjHfet` | same |
| Fee destinations, SOL: treasury share, buyback share (direct lamport moves from the launch account, after the last call: an executable address is paid too; the buyback one also gets what the venue left of the pool's share, at most 16 lamports) | two addresses the owner controls, each funded with 0.001 SOL before the first Finalize: treasury `5nz2dksxmDg2wwbbTEdQuYsn6KgwWmgMxog4xeYqC61F`, buyback `5PHS2HPbzMHQ5PVWMJMdABqhUNoZdKvLjqDfybHdySk8` (`scripts/keys.mjs`, the one place they are set; `NETS.mainnet` must equal them: `make web-test`) | the treasury admin `9eGyw8gbxfdL4fCcoWZp5GpQ6Ls2QjEPk6ixqGj9msQ4`, the treasury config `Gj2uVn22iZsiAUf5iB9LFg98xn8UWcyJ9VBeAZJit1QG` |
| Fee destinations, USDC (two token accounts) | none yet: **the mainnet builds take no USDC launch** (`NETS.mainnet.usdcLaunches` false; AnnounceUsdc fails with 9). Turning USDC on needs the two addresses' associated USDC accounts (created) in `scripts/keys.mjs` and its `usdc` flag, then new builds | `GuQycsetax8ZkewGsTfa2dUegAJV98uj7ZwUQTdzSSFL`, `AACH4Mm9BAiGWY6QmGNd6bwYQH2WqHWSsDnti1eKGMPD` |

Well-known: SPL Token `TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA`, Token-2022
`TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb`, ATA `ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL`, native mint
`So11111111111111111111111111111111111111112`, Rent sysvar `SysvarRent111111111111111111111111111111111`.

## 2. Addresses

- **Authority** of a launch: `findProgramAddress(["auth", launch], program)`; the record keeps its bump at [8] (the
  program accepts any bump that gives the address; launch.js uses the canonical one). It holds the vault, the
  quote vault and Finalize's temporary accounts; only the program signs for it.
- **Launch** and **receipt** accounts are new keypair accounts (not PDAs), created owned by the program in the same
  transaction as Announce / the first Contribute: launch 600 bytes, receipt 80 bytes, rent-exempt.
- **Protocol destination** (launches that pin a protocol): `createProgramAddress([seed, [destBump]], protocolProgram)`
  with the one seed of `seedLen` bytes; the program computes it at Announce without the off-curve test and stores it
  at [536].
- **Venue PDAs** (Finalize): CPMM pool `["pool", config, mint0, mint1]` (mint0 < mint1 by bytes), LP mint
  `["pool_lp_mint", pool]`, vaults `["pool_vault", pool, mint]`, observation `["observation", pool]`, the authority's
  LP account = ATA(auth, SPL Token, lpMint); DAMM v2 pool `["cpool", max(mintA, mintB), min(…)]`, position
  `["position", nftMint]`, NFT account `["position_nft_account", nftMint]`, vaults `["token_vault", mint, pool]`;
  Lean AMM pool authority `["auth", pool]` under the AMM.

## 3. Accounts

### Launch (600 bytes, owner = the program)

| Offset | Size | Field | Notes |
|---|---|---|---|
| 0 | 8 | magic | ASCII `LLAUNCH1` (u64 0x3148434e55414c4c); 0 before Announce |
| 8 | 1 | bump | the authority's bump |
| 9 | 1 | quote | 0 SOL, 1 USDC |
| 10 | 1 | venue | 1 Lean AMM, 2 CPMM, 3 DAMM v2 |
| 11 | 1 | state | 1 ANNOUNCED, 2 FINALIZED, 3 RECLAIMED |
| 12 | 1 | token decimals | |
| 13 | 1 | quote decimals | 9 (SOL) or the USDC mint's (6) |
| 16 | 32 | mint | the launched token |
| 48 | 32 | vault | the authority's token account holding the supply |
| 80 | 32 | quote vault | USDC: the authority's USDC account holding the raise; SOL: zero (the raise is this account's lamports) |
| 112 | 32 | launcher | |
| 144 | 32 | team recipient | the team's tokens go to a token account it owns |
| 176 | 8 | announced | time of Announce |
| 184 | 8 | start | window opens |
| 192 | 8 | end | window closes |
| 200 | 8 | deadline | end + the build's finalize window |
| 208 | 8 | soft cap | quote base units |
| 216 | 8 | hard cap | quote base units |
| 224 | 8 | t_presale | tokens for contributors (sum of kind-1 entries) |
| 232 | 8 | t_pool | tokens for the pool (kind 2) |
| 240 | 8 | t_team | tokens for the team (kind 3) |
| 248 | 8 | vest | the team's vesting length: 15,768,000 s (182.5 days) |
| 256 | 8 | raised | sum of contributions |
| 264 | 8 | open | receipts not yet settled |
| 272 | 8 | used | min(raised, hard), written by Finalize |
| 280 | 8 | opened | time of Finalize (the vesting's start) |
| 288 | 8 | paidBack | quote paid back (refunds and the excess of claims) |
| 296 | 8 | claimed | contributors' tokens paid |
| 304 | 8 | teamClaimed | team tokens paid |
| 312 | 8 | base | SOL: the account's lamports at Announce (its rent); USDC: 0 |
| 320 | 32 | pool | the venue's pool (Finalize) |
| 352 | 6 × 16 | allocation table | entry i at 352 + 16i: kind u8 at +0 (0 empty, 1 presale, 2 pool, 3 team, 4 protocol), amount u64 at +8 |
| 448 | 8 | poolBps | the pool's share of `used`, basis points (9500 without a protocol) |
| 456 | 8 | t_protocol | tokens for the protocol (kind 4) |
| 464 | 1 | mintMode | 0 mint authority revoked; 1 held by the authority, handed to the protocol at Finalize |
| 465 | 1 | lpMode | 0 LP burned / position locked; 1 LP handed to the protocol |
| 466 | 1 | seedLen | ≤ 32 |
| 467 | 1 | destBump | |
| 472 | 32 | protocol program | zero: none |
| 504 | 32 | protocol ELF sha256 | of the program data after its 45-byte header (upgradeable loader) |
| 536 | 32 | protocol destination | computed at Announce |
| 568 | 32 | seed | its first seedLen bytes are the seed |

Bytes 8–256 (but the state at 11) and 320–600 (but the pool at 320, written once by Finalize) are written once, by
Announce. List launches: `getProgramAccounts(program, { filters: [{ dataSize: 600 }] })` (add
`memcmp { offset: 0, bytes: base58("LLAUNCH1") }` to skip unannounced ones).

### Receipt (80 bytes, owner = the program; closed when settled)

| Offset | Size | Field |
|---|---|---|
| 0 | 8 | magic `LLRCPT01` (u64 0x3130545043524c4c) |
| 8 | 32 | launch |
| 40 | 32 | contributor |
| 72 | 8 | amount (quote base units, all of this contributor's contributions through this receipt) |

A contributor's receipts: `getProgramAccounts(program, { filters: [{ dataSize: 80 }, { memcmp: { offset: 8, bytes:
launch } }, { memcmp: { offset: 40, bytes: contributor } }] })`. Settling (Claim or Refund) zeroes the record and
moves its lamports to the contributor (the account disappears). One receipt per contributor is the usual case; more
are allowed.

## 4. Instructions

Tag = data[0]. Account flags: **S** signer, **W** writable. Every account is a distinct entry, except a token
program's slot that repeats the token's own program (marked *dup ok*; a client simply names the same key twice and
the message de-duplicates it), and Announce's team recipient, which may repeat the launcher (a launch with no team
share names the launcher). The number of accounts must be exact.

| Tag | Name | Data | Accounts |
|---|---|---|---|
| 0 | AnnounceSol | 196 bytes, below | launch (S, W), launcher (S), launcher's token account (W), vault (W), mint, authority, token program, team recipient (*dup ok* with the launcher); then, only if the launch pins a protocol, the protocol program and its program-data account |
| 1 | AnnounceUsdc | 196 bytes | as 0 (the protocol's two accounts last), with the quote vault (W) and USDC mint after the team recipient; not on mainnet |
| 2 | ContributeSol | `[2, amount u64]` | launch (W), receipt (W; S when new), contributor (S, W), System program |
| 3 | ContributeUsdc | `[3, amount u64]` | launch (W), receipt (W; S when new), contributor (S), contributor's USDC account (W), quote vault (W), USDC mint (the build's), SPL Token |
| 4 | Finalize | `[4, quoteFirst u8, venue args]` | §4.2 |
| 5 | ClaimSol | `[5]` | launch (W), receipt (W), contributor (W), contributor's token account (W), vault (W), mint, authority, token program |
| 6 | ClaimUsdc | `[6]` | as 5, then contributor's USDC account (W), quote vault (W), USDC mint, SPL Token (*dup ok* with the token program) |
| 7 | RefundSol | `[7]` | launch (W), receipt (W), contributor (W) |
| 8 | RefundUsdc | `[8]` | launch (W), receipt (W), contributor (W), contributor's USDC account (W), quote vault (W), USDC mint, authority, SPL Token |
| 9 | Reclaim | `[9]` | launch (W), launcher (S), launcher's token account (W), vault (W), mint, authority, token program |
| 10 | TeamClaim | `[10]` | launch (W), team recipient's token account (W), vault (W), mint, authority, token program |

Claim, Refund and TeamClaim need no signature but the fee payer's: anyone may send them, and they pay only the
receipt's contributor (any token account the contributor owns, of the launch's mint for the tokens and of USDC for a
USDC claim's quote back: 10 otherwise) or the team recipient. In every instruction the
token program must be SPL Token or Token-2022 and the owner of the mint (IncorrectProgramId otherwise), the SPL
Token slot SPL Token, and the USDC mint the build's; and after the calls of an instruction that signs for the
authority, the vault and the quote vault must still be the authority's with no delegate and no close authority (5). A new receipt is created by
the contributor in the same transaction (System CreateAccount, 80 bytes, owner = program) and signs its first
Contribute. Minimum contribution: 0.01 SOL (10,000,000 lamports), 1 USDC (1,000,000).

### 4.1 Announce data (196 bytes)

| Offset | Size | Field |
|---|---|---|
| 0 | 1 | tag (0 SOL, 1 USDC) |
| 1 | 1 | the authority's bump |
| 2 | 8 | start (≥ now + notice, ≤ now + 30 days) |
| 10 | 8 | end (> start, ≤ start + 30 days) |
| 18 | 8 | soft cap (> 0) |
| 26 | 8 | hard cap (≥ soft) |
| 34 | 8 | poolBps (1..9500; exactly 9500 without a protocol) |
| 42 | 1 | mintMode (0; 1 only with a protocol) |
| 43 | 1 | lpMode (0; 1 only with a protocol, and not on the DAMM v2 build) |
| 44 | 1 | seedLen (≤ 32) |
| 45 | 1 | destBump |
| 46 | 6 × 9 | allocation table: entry i at 46 + 9i, kind u8 then amount u64; empty entries are kind 0, amount 0 |
| 100 | 32 | protocol program id (zero: none) |
| 132 | 32 | its ELF sha256 |
| 164 | 32 | seed (zero-padded) |

Announce requires: the entries' totals by kind add up to the mint's whole supply exactly; t_presale ≥ 10^6 and t_pool ≥
10^4 base units (16 otherwise); t_team ≤ ⌊supply / 10⌋; t_pool = ⌊t_presale · poolBps / 10000⌋ with 1 ≤ poolBps ≤ 9500 (so a protocol may take
up to 94.99% of what is used: a page shows it); without a protocol, t_protocol = 0 and both modes 0. With a protocol,
its program is checked as at Finalize: the upgradeable loader's, no upgrade authority, at most 1 MiB (1,048,576 bytes)
after its data account's 45-byte header, the SHA-256 of those bytes the pinned one (17, 18). The window opens within 30
days of Announce and lasts at most 30 days (3). The mint: SPL Token or Token-2022 (extensions: metadata pointer and token metadata only), no freeze
authority, no mint authority (mintMode 0) or the launch's authority as mint authority (mintMode 1), initialized. The
vault (and USDC quote vault): a token account of the authority, of that mint, 165 bytes (or 170 with the
immutable-owner extension alone: a Token-2022 ATA), empty, not frozen, no delegate, no close authority. The
launcher's token account must be owned by the launcher and hold the whole supply (all of it moves to the vault). The
authority must not sign.

The team recipient is any account: with no team share a page may name the System program's address (no account is
needed for it: nothing is ever paid; what this site does) or the launcher. The table must equal the supply exactly,
and `t_pool = ⌊t_presale · poolBps / 10000⌋`: when the supply does not split exactly, the leftover base unit goes to
the protocol's allocation, or, without a protocol, the Announce transaction first burns that unit (SPL `Burn` by the
launcher) so that the table equals the supply. The rounding dust of claims stays in the vault for ever.

Typical transaction (launcher pays): SystemProgram.createAccount(launch, 600 bytes, owner program) · ATA create
(authority, mint) · [USDC: ATA create (authority, USDC)] · Announce. Signers: launcher, the launch keypair.

### 4.2 Finalize

Data: `[4, quoteFirst]` (Lean AMM, CPMM: 2 bytes) or `[4, quoteFirst, liquidity u128, sqrtPrice u128]` (DAMM v2:
34 bytes). `quoteFirst` = 1 when the venue's first mint is the quote: Lean AMM the pool's mint A, CPMM `quoteMint <
mint` by bytes; DAMM v2 launch.js passes 0 (A = the token, B = the quote).

Accounts, common part (13):

| # | Account | Flags |
|---|---|---|
| 0 | launch | W |
| 1 | finalizer (anyone) | S, W |
| 2 | authority | W |
| 3 | vault | W |
| 4 | mint | W if mintMode = 1, else read-only |
| 5 | token program (of the mint) | |
| 6 | quote source: SOL, a fresh empty wSOL account of the authority (165 bytes, made in the same transaction); USDC, the quote vault | W |
| 7 | quote mint (native mint or USDC) | |
| 8 | SPL Token (*dup ok* with #5) | |
| 9 | System program | |
| 10 | treasury (SOL: the build's address; USDC: the build's USDC token account) | W |
| 11 | buyback (same) | W |
| 12 | venue program | |

Then the venue's accounts:

- **Lean AMM (6)**: pool (W; a fresh pool opened by OpenPool with fee 100 = 1%, mints in its A/B order), AMM pool
  authority, vault A (W), vault B (W), LP mint (W), the authority's LP account (W; a token account of the LP mint,
  owner = authority, made beforehand).
- **Raydium CPMM (11)**: config, CPMM authority, pool (W), LP mint (W), the authority's LP ATA (W; made by CPMM),
  vault0 (W), vault1 (W), create-pool fee receiver (W), observation (W), ATA program, Rent sysvar.
- **Meteora DAMM v2 (9)**: position NFT mint (S, W; a fresh keypair), NFT account (W), pool authority, pool (W),
  position (W), vault A (W), vault B (W), Token-2022 (*dup ok* with #5), event authority.

Then, **only if the launch pins a protocol** (6): protocol program, its program-data account (the address in the
program account at [4..36]), destination (W), destination's token account
for the mint (W), destination's USDC account (W; SOL launches: any unused account), destination's LP account (W; when
lpMode = 1: Lean AMM, a token account of the LP mint owned by the destination, made beforehand; CPMM, ATA(destination,
SPL Token, lpMint), made by the program; otherwise any unused account). Every account distinct.

Finalize totals: Lean AMM 19 (25), CPMM 24 (30), DAMM v2 22 (28) accounts.

What a finalizer sends:

1. **Lean AMM only, a transaction before** (`ammPrepare`): System createAccount of the pool (a new keypair, 256 bytes,
   owner the AMM), the AMM pool authority's (`["auth", pool]`) associated accounts for the token and the quote, an LP
   mint (a new keypair, 82 bytes, InitializeMint2 with 9 decimals, mint authority the AMM pool authority, no freeze
   authority), OpenPool `[0, bump, 100 u16]` with the token as mint A (`quoteFirst` = 0), the launch authority's
   associated LP account and, if the launch hands its LP over, the destination's. Signers: the payer, the pool, the
   LP mint (980 bytes with the lookup table; 1,054 with the destination's LP account). It cannot be folded into the Finalize transaction (the size
   limit), and need not be: before Finalize the whole supply is in the vault, so nobody can deposit into the pool,
   and Finalize requires it empty (reserves, shares) and of fee 1%. A pool someone else opened is simply not used:
   each finalizer opens its own.
2. **The Finalize transaction**: ComputeBudget (256 KB heap frame, 1,400,000 units; a protocol check adds about
   0.5 CU per byte of its program), then `finalizePrelude`: SOL launches create the wSOL account (System createAccount
   165 bytes owned by SPL Token + InitializeAccount3(native mint, owner = authority)); CPMM and DAMM v2 lend the
   authority lamports for the venue's rent and pool fee (a System transfer finalizer → authority; launch.js uses 1
   SOL; what is not spent, and the wSOL account's rent, come back in the same instruction); then Finalize. DAMM v2's
   `liquidity` and `sqrtPrice` (Q64.64) come from t_pool and the pool's quote (`dammLiquidity`: the square-root price at which
   the whole-range position's quote/token ratio is the offer's, both ends of the range counted, found by bisection,
   then the largest liquidity that fits; the venue leaves at most a lamport or two, down to the lowest prices: a SOL Finalize is
   refused (12) if the venue leaves more than 16 lamports of the pool's share, and what it leaves goes to the buyback
   address, not the finalizer). If a mainnet fee address was emptied (below its rent-exempt minimum) and its part is
   small, the Finalize fails until someone funds it: a finalizer may put a System transfer of 0.001 SOL to it first.
   Finalize also checks, after its calls, that the pool is the venue's, that its record names the LP mint (Lean AMM,
   CPMM) and, on the quote side, a vault of the quote mint whose amount rose by the pool's share (13, 11, 12 otherwise).
   **Send it as a v0 transaction with the cluster's address lookup table** (`ALTS`, its contents `altAddresses(net)`:
   the token programs, System, ATA, Rent, the native mint, USDC, the fee destinations (each address once), the three venues and their
   fixed accounts). Without it a Finalize with a protocol is over 1,232 bytes on CPMM and DAMM v2; with it the largest
   is 1,170 bytes (DAMM v2 with a protocol, USDC), checked for every Finalize of the fixtures.

**The lookup table.** One per cluster, made once by the deployer after deployment and **frozen** (no authority left:
nobody can change or close it), `altInstructions` (create, extend, then freeze a slot later; DEPLOY.md). Before using
it a page checks it with `altOk(table, net)` (frozen, exactly the fixed addresses). A table cannot be abused: it only
shortens how the message names accounts, the transaction still lists exactly those accounts, and the program checks
every one of them. If `ALTS` is not set yet, a finalizer may make a table of its own with `altInstructions` (anyone
can; about 0.003 SOL of rent).

## 5. Errors

Custom codes (`InstructionError::Custom(n)`):

| n | Name | Meaning |
|---|---|---|
| 1 | badLaunch | an account is not this launch's (vault, quote vault, mint, launcher, receipt's launch) |
| 2 | badReceipt | the receipt is another contributor's, or not open |
| 3 | badParams | Announce: times, caps, poolBps or modes out of the rules; DAMM: LP handover refused |
| 4 | badMint | a mint authority, a freeze authority, or an extension that is not metadata |
| 5 | badVault | a token account the authority must hold is not plain, empty, or its own (also the wSOL account); after the calls, a vault has a delegate or a close authority, or is not the authority's |
| 6 | authSigned | the authority signed |
| 7 | notNow | not open at this time or in this state |
| 8 | tooSmall | a contribution under the minimum |
| 9 | wrongQuote | a SOL instruction on a USDC launch, or the reverse; another quote mint; AnnounceUsdc on a mainnet build |
| 10 | wrongDest | a payment to (or a transfer from) a token account that is not the payee's (payer's) |
| 11 | venue | a venue account or fee destination is not the build's, or the pool is not fresh |
| 12 | remainder | the venue took less than offered: tokens and a USDC quote beyond the dust (1 part in 100,000), SOL beyond 16 lamports; or the pool's vault holds less |
| 13 | notLocked | the LP is not burned, or the position not locked, after the call |
| 14 | supply | the vault does not hold the whole supply after Announce |
| 15 | moved | a call did not move exactly what was asked |
| 16 | badTable | the allocation table: an unknown kind, not the whole supply, team > 10%, under 10^6 presale or 10^4 pool tokens |
| 17 | notFrozen | (Announce, Finalize) the protocol program is not the upgradeable loader's, can be upgraded, is over 1 MiB, or is not the pinned one |
| 18 | wrongHash | the protocol program's bytes are not the pinned ones |
| 19 | badDest | a protocol account is not its destination's |
| 20 | counters | the launch's counters would pay back more than it holds |

Runtime errors (ProgramError): IllegalOwner, InvalidAccountData (also a non-writable account, a repeated account),
UninitializedAccount (not a launch), AccountAlreadyInitialized (second Announce), MissingRequiredSignature,
NotEnoughAccountKeys (wrong account count), InvalidInstructionData (wrong data length), IncorrectProgramId (not a
token program), ArithmeticOverflow.

## 6. What a page shows: formulas

All divisions round down (⌊⌋), in exact integer arithmetic (BigInt), as the program does.

**Phase from the clock** (`now` = the cluster's unix time; prefer the Clock sysvar or `getBlockTime` over the
browser's clock):

| state | condition | phase | open instructions |
|---|---|---|---|
| no magic | | not announced | Announce |
| 1 | now < start | `notice` | Reclaim (cancel) |
| 1 | start ≤ now < end | `open` | Contribute |
| 1 | now ≥ end, raised < soft | `refund` (soft cap missed) | Refund, Reclaim |
| 1 | end ≤ now < deadline, raised ≥ soft | `finalize` | Finalize (anyone) |
| 1 | now ≥ deadline | `refund` (not finalized in time) | Refund, Reclaim |
| 2 | | `claim` | Claim, TeamClaim |
| 3 | | `reclaimed` (supply back to the launcher) | Refund (if refundable as above) |

Refundable = state ≠ 2 and ((now ≥ end and raised < soft) or now ≥ deadline). Contribute also requires paidBack = 0.

**Raised**: launch[256] (SOL: also the account's lamports − base, while ANNOUNCED). Progress: raised / soft, raised /
hard. Above the hard cap contributions are still taken and refunded pro rata.

**Used**: `used = min(raised, hard)` (written at Finalize; before it, a preview).

**Fee**: `fee = ⌊used / 20⌋`, `treasury = ⌊fee / 2⌋`, `buyback = fee − treasury` (SOL: plus the venue's rounding,
at most 16 lamports).

**Pool's quote**: no protocol `poolQ = used − fee`; with a protocol `poolQ = ⌊used · poolBps / 10000⌋`, and the
protocol's quote `used − fee − poolQ`.

**Price** (quote per token, both in base units): contributors `used / t_presale`; pool at opening `poolQ / t_pool`
(equal to within rounding, since t_pool = ⌊t_presale · poolBps / 10000⌋). In whole units multiply by 10^(token
decimals − quote decimals). Before the end, the indicative price is `min(raised, hard) / t_presale`.

**A receipt of `amount`**: tokens `⌊amount · t_presale / raised⌋`; quote back `⌊amount · (raised − used) / raised⌋`
(0 unless raised > hard); the part used `amount − back`. Refund (refundable launches): the whole `amount`.

**Team vesting**: `elapsed = max(0, now − opened)`; `vested = ⌊t_team · min(elapsed, vest) / vest⌋`; claimable
`vested − teamClaimed`; fully vested at `opened + vest`.

**Allocation table**: the six entries at 352 + 16i (skip kind 0); percent of supply = amount / (t_presale + t_pool +
t_team + t_protocol). Totals by kind are at 224, 232, 240, 456.

**Remaining owed**: tokens still owed to contributors `t_presale − claimed` (less rounding); quote held for receipts
SOL `lamports − base`, USDC the quote vault's balance.

**Protocol**: pinned if launch[472..504] is not zero; show the program id, the sha256, the destination, the modes;
the check at Finalize (frozen and of those bytes) is the program's, a page may repeat it from the chain.
