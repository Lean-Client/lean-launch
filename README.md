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
The vaults stay held by the launch's authority (only the program signs for it), with no delegate and no close
authority, checked before and after every call. DESIGN.md is the design; its §A says what the build changed, what
the owner decided, and what the red team found (§A.7).

**Mainnet:** the 5% fee goes to two configs of the frozen lean-proofs treasury program (2.5% each), and the mainnet
builds take **SOL launches only** (the treasury has no account it could spend USDC from). Devnet takes both.

> **Legal review first.** A token presale is a token sale. Nothing here is advice on that (DESIGN.md §10.1).

## What a launch fixes at Announce

- the window (start ≥ now + notice, end), the deadline (end + 2 days), the soft and hard caps;
- an **allocation table** of up to six entries — presale buyers, pool, team (≤ 10% of supply, vested linearly over
  182.5 days from the pool's opening), protocol — that must make exactly the whole supply; it is stored in the launch
  account, entry by entry, with the totals by kind;
- the pool's share of the raise (95% without a protocol; otherwise a fixed share, the rest after the fee going to the
  protocol) and the pool's tokens in the same ratio to the contributors', so the pool opens at their price;
- optionally a **protocol**: its program id (an upgradeable-loader program with no upgrade authority, checked at
  Announce), the SHA-256 of its bytes, and the destination derived from it with stated seeds (computed on chain);
  whether it receives the mint authority (which the launch then holds from Announce) and the LP (instead of burning
  it). Its share of what is used has no cap (up to 94.99%): the page shows it.

## Builds

`make` writes six programs to `build/`: `lean_launch_{amm,cpmm,damm}.so` (mainnet) and `…_devnet.so`, and three test
builds (`…_test.so`, LiteSVM only, never deployed: the mainnet builds with USDC launches on). The builds of a venue
are the same source; the devnet one has a 60-second notice, a 10-minute finalize window, and the devnet addresses. Lean 4.36 (`lean-toolchain`), lean-solana-kit v0.2.0, compiled to sBPF v3 by lean-svm.

```
make            # the six builds and the three test builds
make venues     # dump Raydium CPMM and Meteora DAMM v2 from mainnet into tests/fixtures/ (not committed)
make test       # LiteSVM: 976 checks (build/test.log)
make check-built  # the .so are build/SHA256SUMS, the proven source rebuilt byte for byte, and the ones tested
make web-test   # web/launch.js against the LiteSVM fixtures
make proofs     # the standard and the program's theorems, and what each rests on
```

The program file is `LeanLaunch/Program.lean` (its header has the record layouts and the 11 instructions); the call
helpers the kit lacked are in `LeanLaunch/Calls.lean` (signed Burn, SyncNative, signed CloseAccount, a System transfer
signed for the authority, SetAuthority, the associated-token-account create, the venue call writer, the 16-byte
argument copy, SHA-256 and address derivation). Nothing was changed in the kit.

## Tests

`tests/` (Rust, LiteSVM 0.18 = Agave 4.3) runs the builds against the real SPL Token, Token-2022 and associated
token account programs, the Lean AMM build (c4f6e7e8, at the address of its frozen copy), and the
**Raydium CPMM and Meteora DAMM v2 programs dumped from mainnet**. 976 checks, among them:

- every instruction and its refusals, for SOL and USDC (a USDC mint with a freeze authority: a frozen contributor
  account is refused and the refund goes to another account of the contributor's; a frozen quote vault stops refunds
  until thawed — the stated assumption);
- pro rata above the hard cap: each claim is exactly `⌊a·t_presale/raised⌋` tokens and `⌊a·(raised−used)/raised⌋`
  back, the same price for everyone, the leftovers below one unit per receipt;
- the soft cap missed and the deadline passed: refunds by anyone, exact; Reclaim and cancel;
- every Finalize sent as a v0 transaction with the cluster's frozen lookup table (728 to 980 bytes);
- Finalize on each venue: the pool opens at the presale price (ratio 1.000000000 on the Lean AMM and CPMM,
  0.9999999 on DAMM v2), the fee is exactly ⌊used/20⌋ split 2.5/2.5, the LP burned or the position locked, the dust
  within one part in 100,000, a second Finalize and a refund after it refused;
- the allocation table's rules; the protocol handover on each venue (tokens, the raise's share, the mint authority,
  the LP, the whole LP supply) and its refusals (an upgradeable program or other bytes, at Announce and at Finalize;
  another destination);
- attacks: making the pool before Finalize without the token, funding the venue's addresses first, wrong
  treasuries, venue programs, vaults, wSOL accounts, quote mints, signers; unknown tags;
- the red team's attacks (`tests/src/redteam.rs`), each now refused: a fake token program (`tests/evil`) in the token
  program slots of RefundUsdc, ClaimUsdc, ClaimSol, TeamClaim and Reclaim, a loader-v2 account that is no program
  pinned as the protocol, a vault given a delegate, a DAMM v2 pool squatted before Finalize; and a launch with no team
  share naming the launcher, accepted;
- the mainnet builds: a SOL launch on each venue, with and without a protocol, and a USDC launch refused;
- the team's schedule at seven points of its vesting;
- the devnet builds of the Lean AMM and DAMM v2: a whole SOL launch with the devnet addresses (60 s notice, 10-minute
  finalize window), the Lean AMM pool opened as `web/launch.js` opens it;
- a random run of 20,000 steps over ~750 launches, checking after every step that each launch's purse covers what it
  owes, its vault the tokens it owes, its receipts add up to its counters, and the team never holds more than vested;
- the cost of the on-chain hash: +27k CU for a 50 KB program, +152k CU for 300 KB (about 0.5 CU a byte).

## What is proven

`standard/FairPresale/Standard.lean` states the **Fair Presale Standard v1** at source level: each slot is a
statement about **every successful run** of the program's Lean source on parsed accounts — any instruction data, any
accounts, any signers — on a machine the runtime could lay out (`Laid`), under one stated rule of Agave's about calls
(`OwnedKept`: a call cannot change an account the program owns or lower its lamports, cannot give the program an
account with data in it, and never rewrites an account's address or flags). Nothing else is assumed of the token
programs, the venues or the protocol: where a slot says an amount moved exactly, the program measured it before and
after its calls. The formulas (the fee, the shares, the vesting, the dust, the derived address) belong to the
standard, not the adapter.

| Slot | Statement (in short) | Status |
|---|---|---|
| F1 | Announced with notice; no step changes a parameter byte | proven |
| F2 | Frozen, this build | a chain fact (no Lean statement) |
| F3 | Every claim pays the one-price formula, exactly | proven |
| F4 | The fee is exactly ⌊used/20⌋, split ⌊⌋/2 and the rest | proven |
| F5, T1 | The whole supply in a sealed vault, the table disclosed and summing to it, team ≤ 10%, mint modes, the derived destination | proven |
| F6 | The raise to the pool, within the dust | proven |
| F7 | The LP burned, its mint's supply 0 (Lean AMM, CPMM) / the position locked (DAMM v2); the LP account or the NFT held by the vault's holder | proven |
| F8a, F8b, F8f | The purse covers what is owed, step by step; receipts and counters move together; Finalize on covering counters | proven |
| F8r | A SOL refund always goes through | proven |
| F9 | Finalize is anyone's (liveness under the venues' liveness) | stated in DESIGN.md, **not proven** |
| F10 | The launcher's powers: Reclaim only, before the window or when refundable | proven |
| F11, C1 | Custody: the vaults held by the launch's authority, no delegate, no close authority, after every step on the launch | proven |
| F12, T2 | The team's schedule | proven |
| H1 | The handover only to the pinned, frozen (upgradeable-loader) program of the pinned bytes; the LP handed over is its mint's whole supply | proven |
| H2 | Nothing leaves the vault before Finalize but as the slots say | proven |

`dispatch_all` (LeanLaunch/Proofs/Slots.lean) shows that every run of the program is one of its instructions on
its accounts; each instruction's theorem is in `LeanLaunch/Proofs/Ix/` (11 of them; Finalize: `finalize_all`, on each
venue, with and without a protocol). 16 slot theorems (`f1` … `f12`, `f7burn`, `f7lock`, `f8r`, `h1`, `h2`, `c1`).
C1 reads: every step on a launch that changes its vault or its quote vault leaves it held by the same account, with
no delegate and no close authority (and Announce leaves both so, held by an account that did not sign); it is stated
of the accounts that are not the program's and of steps that change the launch's record. **Witness**
(`Witness.lean`): Agave's rule as a handler that meets `OwnedKept`; a RefundSol run of the CPMM mainnet build
evaluated by Lean's kernel on a machine laid out as the runtime does: so the slots are not statements about nothing.
`make proofs` prints what each theorem rests on: Lean's three standard axioms (`propext`, `Classical.choice`,
`Quot.sound`), for every one.

**Not proven:** the compiled bytes against this source (the bytecode refinement; too heavy for this box); the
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
- **Same-block bots.** Finalize is permissionless on purpose; a bot can finalize and buy in one transaction.
- **Metadata.** The token's name and image, and whoever can update them.
- **Front ends, wallets, keys**, and what contributors do with their tokens.

## Front end

`web/INTERFACE.md` (every byte, every instruction, the formulas a page shows) and `web/launch.js` (builders, decoders,
figures; one dependency, @solana/web3.js 1.x), checked against the LiteSVM run (`make web-test`). Every Finalize is
sent with the cluster's frozen address lookup table; the Lean AMM's pool is opened by a transaction before it.

## Builds deployed

| File | sha256 |
|---|---|
| `build/lean_launch_amm.so` | `aabed42af412a64f97df66c256e985ba00e2390174a7cd03a4e736429e10f0b2` |
| `build/lean_launch_cpmm.so` | `aedca28bf389bfad8ca0345e6305cf2cd73e956269e2040ee47038f5d4805d31` |
| `build/lean_launch_damm.so` | `093010c2875dd24010a86753508cd89912cf893c3922f56507feb1b10471d339` |
| `build/lean_launch_amm_devnet.so` | `c638cb49634e31d986e0dcfc75f542ea06ce665f8588409c9cf220795c94335d` |
| `build/lean_launch_cpmm_devnet.so` | `defb76c889a70dd24ce8f86db08220dcdb92e1681f8e02f814e13776da63136f` |
| `build/lean_launch_damm_devnet.so` | `48b354d5592a5bc0a3058bad8002a76063858d6f9b6276874005607e5909b31b` |

`make check-built` checks that these are the source's, the ones in `build/SHA256SUMS`, and the ones the last `make test`
ran.

## Before devnet, before mainnet

DEPLOY.md has the steps and the SOL each needs. Devnet: fund the generated deployer (1.95 SOL from the lean-proofs
devnet wallet), deploy the frozen Lean AMM copy and the three launch programs `--final`, make and freeze the lookup
table, make the two USDC fee accounts, run launches through the page. Mainnet, in addition: counsel's review
(DESIGN.md §10.1); the lean-proofs market and its official config on mainnet (the treasury's `Init` requires it);
the treasury deployed `--final` with its two configs initialized and its admin frozen before any launch is announced
(DESIGN.md §A.6); all from the owner's wallet (1.74 SOL at the worst moment, 1.49 SOL left in rent).
DAMM v2's position handover and loader-v4 protocols are staged (DESIGN.md §A.4).
