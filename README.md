# Lean Launch: a fair-presale program for Solana, written in Lean

A launch is **announced** with every term fixed and the token's whole supply in the program's vault. After a notice
period (one day on mainnet builds), anyone can contribute **SOL or USDC** during a window. When the window closes:

- if the soft cap is met, **anyone** can finalize before the deadline. In one instruction the program takes exactly
  **5%** of what is used (2.5% to the treasury, 2.5% to a buyback pot), puts the pool's share of the raise with the
  pool's tokens into a **new pool** on the venue this build calls (a frozen copy of the Lean AMM, Raydium CPMM or
  Meteora DAMM v2) at the price contributors paid, and **burns the LP** (Lean AMM, CPMM) or **locks the position for
  ever** (DAMM v2). If the launch pins a protocol, it checks on chain (at Announce, and again here) that the
  protocol is **frozen** and its bytes hash to the **pinned SHA-256**, then hands it its allocation;
- every contributor then claims tokens at **one price**, and the part of their contribution above the hard cap back,
  pro rata;
- if the soft cap is missed, or nobody finalizes before the deadline, **anyone can refund anyone**, exactly.

There is no admin, no pause, no parameter setter, and no instruction that moves the raise or the LP otherwise.
The vaults stay held by the launch's authority (an address only the program can sign for, by the runtime's rule),
with no delegate and no close authority, checked before and after every call. DESIGN.md is the design; its §A says what the build changed, what
the owner decided, and what the reviews found (§A.7, §A.8, §A.9).

**Mainnet:** the 5% fee goes to two addresses the owner controls (2.5% each, as direct lamport moves from the launch
account; the buyback one also gets a SOL Finalize's venue rounding, at most 16 lamports): treasury `5nz2dksxmDg2wwbbTEdQuYsn6KgwWmgMxog4xeYqC61F`,
buyback `5PHS2HPbzMHQ5PVWMJMdABqhUNoZdKvLjqDfybHdySk8`. They are set in one place, `scripts/keys.mjs`, and compiled
into the mainnet builds. Each must hold 0.001 SOL before the first Finalize (DEPLOY.md §4.0; each holds 0.002). The mainnet builds take **SOL launches
only** for now; turning USDC on needs only the two addresses' USDC accounts. Devnet takes both.

> **Legal review first.** A token presale is a token sale. Nothing here is advice on that (DESIGN.md §10.1).

## What a launch fixes at Announce

- the window (start ≥ now + notice and within 30 days, end at most 30 days later), the deadline (end + 2 days), the
  soft and hard caps;
- an **allocation table** of up to six entries — presale buyers (at least 10^6 base units), pool (at least 10^4), team
  (≤ 10% of supply, vested linearly over 182.5 days from the pool's opening), protocol — that must make exactly the
  whole supply; it is stored in the launch
  account, entry by entry, with the totals by kind;
- the pool's share of the raise (95% without a protocol; otherwise a fixed share, the rest after the fee going to the
  protocol) and the pool's tokens in the same ratio to the contributors', so the pool opens at their price;
- optionally a **protocol**: its program id (an upgradeable-loader program with no upgrade authority and at most 1 MiB,
  checked at Announce), the SHA-256 of its bytes, and the destination derived from it with stated seeds (computed on chain);
  whether it receives the mint authority (which the launch then holds from Announce) and the LP (instead of burning
  it). Its share of what is used has no cap (up to 94.99%): the page shows it.

## Builds

`make` writes the three devnet programs to `build/` (`…_devnet.so`) and the LiteSVM-only builds (never deployed):
`…_main_test.so`, the mainnet code as it is, and `…_test.so`, the mainnet code with USDC launches on. `make mainnet`
writes `lean_launch_{amm,cpmm,damm}.so`, with the owner's fee addresses of `scripts/keys.mjs` (the same bytes as the
`…_main_test.so`). The builds of a venue
are the same source; the devnet one has a 60-second notice, a 10-minute finalize window, and the devnet addresses. Lean 4.36 (`lean-toolchain`), lean-solana-kit v0.2.0, compiled to sBPF v3 by lean-svm.

```
make            # the devnet builds and the LiteSVM-only ones
make mainnet    # the mainnet builds (refused while the fee addresses are placeholders)
make venues     # dump Raydium CPMM and Meteora DAMM v2 from mainnet into tests/fixtures/ (HELIUS_RPC_URL; not committed)
make test       # LiteSVM: 1121 checks (build/test.log)
make check-built  # the .so are build/SHA256SUMS, the proven source rebuilt byte for byte, and the ones tested
make web-test   # web/launch.js against the LiteSVM fixtures
make proofs     # the standard and the program's theorems, and what each rests on
```

The program file is `LeanLaunch/Program.lean` (its header has the record layouts and the 11 instructions); the call
helpers the kit lacked are in `LeanLaunch/Calls.lean` (signed Burn, SyncNative, signed CloseAccount, a System transfer
signed for the authority, SetAuthority, the associated-token-account create, the venue call writer, the 16-byte
argument copy, SHA-256 and address derivation). Nothing was changed in the kit.

## Tests

`tests/` (Rust, LiteSVM 0.18 = Agave 4.3, with the runtime features active on devnet and mainnet: `tests/features.txt`,
`make features`) runs the builds against the real SPL Token, Token-2022 and associated token account programs, the Lean AMM build (c4f6e7e8, at the address of its frozen copy), and the
**Raydium CPMM and Meteora DAMM v2 programs dumped from mainnet**. 1121 checks, among them:

- every instruction and its refusals, for SOL and USDC (a USDC mint with a freeze authority: a frozen contributor
  account is refused and the refund goes to another account of the contributor's; a frozen quote vault stops refunds
  until thawed — the stated assumption);
- pro rata above the hard cap: each claim is exactly `⌊a·t_presale/raised⌋` tokens and `⌊a·(raised−used)/raised⌋`
  back, the same price for everyone, the leftovers below one unit per receipt;
- the soft cap missed and the deadline passed: refunds by anyone, exact; Reclaim and cancel;
- every Finalize sent as a v0 transaction with the cluster's frozen lookup table (728 to 980 bytes);
- Finalize on each venue: the pool opens at the presale price (ratio 1.000000000 on the Lean AMM and CPMM,
  0.9999999 on DAMM v2), the fee is exactly ⌊used/20⌋ split 2.5/2.5, the LP burned or the position locked, the tokens'
  dust within one part in 100,000 and the SOL left by the venue at most 16 lamports (0 in every run), a second
  Finalize and a refund after it refused;
- the allocation table's rules; the protocol handover on each venue (tokens, the raise's share, the mint authority,
  the LP, the whole LP supply) and its refusals (an upgradeable program or other bytes, at Announce and at Finalize;
  another destination);
- attacks: making the pool before Finalize without the token, funding the venue's addresses first, wrong
  treasuries, venue programs, vaults, wSOL accounts, quote mints, signers; unknown tags;
- the red team's attacks (`tests/src/redteam.rs`), each now refused: a fake token program (`tests/evil`) in the token
  program slots of RefundUsdc, ClaimUsdc, ClaimSol, TeamClaim and Reclaim, a loader-v2 account that is no program
  pinned as the protocol, a vault given a delegate, a DAMM v2 pool squatted before Finalize; and a launch with no team
  share naming the launcher, accepted;
- the second red team's (`tests/src/redteam2.rs`), each now refused: a DAMM v2 finalizer leaving 9 parts in a million
  of the SOL in the temporary account (refused; what the venue leaves goes to the buyback address), a presale of 2
  base units (refused at Announce); and the mainnet fee to the owner's two addresses: exactly each part, an empty
  address with a part under the rent-exempt minimum failing the Finalize, and going through once funded;
- Announce's bounds (the window's start and length, the minimums, a protocol of 1 MiB taken and one byte more
  refused); a claim's tokens or quote back to an account of the wrong mint refused;
- the mainnet builds themselves (`lean_launch_{amm,cpmm,damm}.so`, each equal to its `…_main_test.so`): on each
  venue a whole SOL launch above the hard cap (the fee: +2.5 SOL to each of the owner's two addresses on 100 SOL
  used), refunds and Reclaim, a launch with a protocol, and a USDC launch refused;
- the team's schedule at seven points of its vesting;
- the devnet builds of the Lean AMM and DAMM v2: a whole SOL launch with the devnet addresses (60 s notice, 10-minute
  finalize window), the Lean AMM pool opened as `web/launch.js` opens it;
- a random run of 20,000 steps over ~750 launches, checking after every step that each launch's purse covers what it
  owes, its vault the tokens it owes, its receipts add up to its counters, and the team never holds more than vested;
- the cost of the on-chain hash: +27k CU for a 50 KB program, +152k CU for 300 KB (about 0.5 CU a byte); a Finalize
  with a 1 MiB protocol (the largest Announce takes) uses 544k (Lean AMM), 625k (CPMM), 641k (DAMM v2) of the 1.4M.

## What is proven

`standard/FairPresale/Standard.lean` states the **Fair Presale Standard v1** at source level: each slot is a
statement about **every successful run** of the program's Lean source on parsed accounts — any instruction data, any
accounts, any signers — on a machine the runtime could lay out (`Laid`), under one stated rule of Agave's about calls
(`OwnedKept`: a call cannot change an account the program owns or lower its lamports, cannot give the program an
account with data in it, and never rewrites an account's address or flags). Nothing else is assumed of the token
programs, the venues or the protocol in the statements. Two more runtime rules are used only in reading them, and
are stated, not proven: a program signs only for addresses derived from its own id (so the vaults' holder, which
the slots show did not sign, is an address only this program can sign for), and an account not in a step does not
change (so the per-step slots compose over sequences). Otherwise: where a slot says an amount moved exactly, the program measured it before and
after its calls. The formulas (the fee, the shares, the vesting, the dust, the derived address) belong to the
standard, not the adapter.

| Slot | Statement (in short) | Status |
|---|---|---|
| F1 | Announced with notice; no step changes a parameter byte | proven |
| F2 | Frozen, this build | a chain fact (no Lean statement) |
| F3 | Every claim pays the one-price formula, exactly, into accounts of the contributor's of the launch's mint (USDC back: of the quote vault's mint) | proven |
| F4 | The fee is exactly ⌊used/20⌋, split ⌊⌋/2 and the rest; SOL: the buyback address also gets what the venue left of the pool's share, at most 16 lamports (paid by direct lamport moves from the launch account after the last call, so an executable fee address is paid too) | proven |
| F5, T1 | The whole supply in a vault held by an account that did not sign, no delegate, no close authority; the table disclosed and summing to it, team ≤ 10%, mint modes, the derived destination | proven |
| F6 | The vault and the purse paid the pool's share (tokens within the dust; SOL exactly `used`); and the raise reached the pool: the recorded pool is the venue's, and its record names a vault of the quote mint whose amount rose by the pool's share but for 16 lamports (USDC: the dust) | proven |
| F7 | The LP burned, its mint's supply 0, that mint the one the recorded pool's record names, the pool the venue's (Lean AMM, CPMM) / the position locked, of the recorded pool, the venue's (DAMM v2); the LP account or the NFT held by the vault's holder | proven |
| F8a, F8b, F8f | The purse covers what is owed, step by step; receipts and counters move together; Finalize on covering counters | proven |
| F8r | A SOL refund of a refundable launch goes through, whoever sends it (hypotheses: the launch holds the amount, its counters cover it, its open-receipt count is at least 1: that the count matches the open receipts is an invariant over sequences, not proven) | proven |
| F9 | Finalize is anyone's (liveness under the venues' liveness) | stated in DESIGN.md, **not proven** |
| F10 | A launch goes to reclaimed only in a step its launcher signed, before the window or when refundable; no step lowers an open receipt | proven |
| F11, C1 | Custody: every step on a launch that changes a vault leaves it with no delegate and no close authority, held by the same account; Announce leaves both so, held by an account that did not sign (that this is the launch's authority is the runtime's signing rule, above) | proven |
| F12, T2 | The team's schedule | proven |
| H1 | The handover only to the pinned, frozen (upgradeable-loader) program of the pinned bytes; the LP handed over is its mint's whole supply, that mint the one the recorded pool's record names | proven |
| H2 | Nothing leaves the vault before Finalize but as the slots say | proven |

`dispatch_all` (LeanLaunch/Proofs/Slots.lean) shows that every run of the program is one of its instructions on
its accounts; each instruction's theorem is in `LeanLaunch/Proofs/Ix/` (11 of them; Finalize: `finalize_all`, on each
venue, with and without a protocol). 16 slot theorems (`f1` … `f12`, `f7burn`, `f7lock`, `f8r`, `h1`, `h2`, `c1`).
C1 reads: every step on a launch that changes its vault or its quote vault leaves it held by the same account, with
no delegate and no close authority (and Announce leaves both so, held by an account that did not sign); it is stated
of the accounts that are not the program's and of steps that change the launch's record. An instruction that does
not name a vault (RefundUsdc the token vault; Reclaim and TeamClaim the quote vault) requires each of its accounts
not to be one, so that vault is not in the step and does not change. Announce's other bounds (the minimums, the
window's start and length, the protocol's size) are checks, tested, not slot statements. **Witness**
(`Witness.lean`): Agave's rule as a handler that meets `OwnedKept`; a RefundSol run of the CPMM mainnet build
evaluated by Lean's kernel on a machine laid out as the runtime does: so the slots are not statements about nothing.
`make proofs` prints what each theorem rests on: Lean's three standard axioms (`propext`, `Classical.choice`,
`Quot.sound`), for every one.

**Not proven:** the runtime's signing rule and the rule that accounts outside a step do not change (both used to
read the slots, above); the compiled bytes against this source (the bytecode refinement; too heavy for this box); the
account walk in the entrypoint (the slots start from parsed accounts; it is tested); liveness beyond SOL refunds
(F9; USDC refunds and claims succeed in the tests); a Finalize evaluated in the kernel (a witness of its checks on an
18-entry machine did not fit this box's 32 GB build cap, and its venue call would need a model of the venue).

## What is not covered

- **Price.** What the token is worth before, at or after the pool opens. Nothing here is about price.
- **The venues.** Raydium CPMM, Meteora DAMM v2 and the mainnet Lean AMM can be upgraded by their teams. "LP burned"
  and "position locked" mean this program never moves them; a venue's future code could treat them otherwise.
- **The protocol.** A pinned protocol is checked frozen and of the pinned bytes; what it then does with what it
  holds — including minting, when it holds the mint authority — is its own property, proven in the directory or not
  at all.
- **The token programs.** Token-2022 is upgradeable; the proofs need of the token programs only Agave's call rule.
- **USDC's freeze authority.** Circle can freeze the quote vault or a contributor's account; refunds and claims of
  a USDC launch then stop until thawed.
- **DAMM v2 fees on the locked position.** A permanently locked DAMM v2 position still earns the pool's trading fees,
  claimable by the holder of its NFT: the launch's authority. This program has no instruction that claims them, so
  they accrue to the position and are never collected (left as is, by decision).
- **Same-block bots.** Finalize is permissionless on purpose; a bot can finalize and buy in one transaction.
- **Metadata.** The token's name and image, and whoever can update them.
- **Front ends, wallets, keys**, and what contributors do with their tokens.

## Front end

`web/INTERFACE.md` (every byte, every instruction, the formulas a page shows) and `web/launch.js` (builders, decoders,
figures; one dependency, @solana/web3.js 1.x), checked against the LiteSVM run (`make web-test`). Every Finalize is
sent with the cluster's frozen address lookup table; the Lean AMM's pool is opened by a transaction before it.

## Builds

The devnet builds are deployed `--final` (devnet.json, DEPLOY.md §1). The mainnet builds are made and await the
owner's approval to deploy (DEPLOY.md §4); nothing is on mainnet yet.

| File | Bytes | sha256 | Program id |
|---|---|---|---|
| `build/lean_launch_amm.so` (mainnet) | 58,152 | `7ac182947e8949f1ea2f8f216127480bd618b69a1bc6ac9b2c81abdb2cdcb449` | `3n692FrkAEfVgvrX3e9tgFMnrQTu5o6Y44phakKVTbkG` |
| `build/lean_launch_cpmm.so` (mainnet) | 60,160 | `de5d2581a7b1816e5d5343da1327ebc21e0034670775fc2af6e1a46c6284af75` | `AYfyDUMDZ6ByEF2YuneQUdmbvj6BX6cuyd2GJ15JG1Yt` |
| `build/lean_launch_damm.so` (mainnet) | 58,680 | `bc7c0a4f7aadc035fa6aae0e5ebbc8bd7ca1be933b02b151ee2b9914478df344` | `3mYWY2kgxzKf2JuitQReA8i8hXXjfXAmY7JQDj5nchKx` |
| `tests/programs/lean_amm.so` (the frozen Lean AMM copy, mainnet) | 22,408 | `c4f6e7e839035d6678a063f2bd9044472736e1db6e0ce46c183dd3bae0cfb48a` | `BgUcdcjV71LtCFMa8cKqa2EitBgVVuSsffxC9cs57ptN` |
| `build/lean_launch_amm_devnet.so` | 64,584 | `ec6451da2aef7739b85e740a2b9fc3d2ca0863f66df8067c1afd0578557e352c` | `9ZdUWupirbetjYc5FSsuLFE7xBsSc9LEwM1C3uFZGq8J` |
| `build/lean_launch_cpmm_devnet.so` | 66,592 | `c669b135eadc47e1beb1dbcda5dd4f8eef0ea173971512765f91c6e8d8c3b0da` | `6dBM48nuy4M5EbxDro9uXFePVKeywN2McmkV8K2z6abP` |
| `build/lean_launch_damm_devnet.so` | 65,144 | `017b491b01199cebc39f7f1e0c073d0162161513875acee2ca43201ee79cf20c` | `EFen8qeoojRCVpd8VVVK4cGkmTFEVt9TJJV8SG3TDAdg` |

`make check-built` checks that these are the source's, the ones in `build/SHA256SUMS`, and the ones the last `make test`
ran.

## Before devnet, before mainnet

DEPLOY.md has the steps and the SOL each needs. Devnet (done): fund the generated deployer, deploy the frozen Lean
AMM copy and the three launch programs `--final`, make and freeze the lookup table, make the two USDC fee accounts,
run launches through the page. Mainnet, in addition: counsel's review (DESIGN.md §10.1) and the owner's approval;
the fee addresses are in, the builds made, recorded and tested, each address funded (0.002 SOL); all from the owner's
wallet: about 0.5188 SOL stays (four programs and the lookup table), 0.6671 SOL at the worst moment, plus under
0.005 SOL of fees.
DAMM v2's position handover and loader-v4 protocols are staged (DESIGN.md §A.4).
