# Lean Launch design

For new Lean AMM v2 Fair Launches, see [creator settings, wallet limits and the current mainnet releases](CREATOR.md). The earlier programs below retain their original terms.

For the original native Lean AMM sales, see the [native AMM v2 integration](AMM-V2.md). Both wallet modes and both currencies wait for the announced close. For the six earlier scheduled releases, see [scheduled settlement](SCHEDULED.md). The schedule check precedes the original venue handler. Filling the hard cap ends deposits and preserves the recorded close as the earliest possible pool opening. The original v5 design below retains its earlier timing.

[Read the launch guide](README.md) · [Integrate v5](web/INTERFACE.md) · [Verify a build](README.md#replay-v5) · [Review the tests](tests/src/v5.rs)

## Wallet-limited presales

The capped programs use a separate announcement format and one seeded receipt per
wallet and launch. Their [source proofs](CAPPED.md#what-the-capped-proofs-cover)
check the changed funding paths, then follow the stored cap and LP terms through
the same settlement handlers as v5. Use the [capped program IDs and replay](CAPPED.md#mainnet-programs)
when checking a wallet-limited sale.

## Mainnet v5

Lean Launch records the supply, sale window, caps, allocation table, venue and liquidity terms at `Announce`.
Three separate builds call the frozen Lean AMM copy, Raydium CPMM and Meteora DAMM v2. The
[deployment record](DEPLOY.md#49-v5-on-mainnet-2026-12-11) lists their frozen program IDs, hashes,
signatures and lookup table. A change to these programs would require a new deployment.

### Contributions and settlement

Mainnet accepts SOL only. The soft cap sets the minimum needed to finalize. The hard cap limits the SOL
used for the sale. **There is no per-wallet cap in v5.** Contributors can hold multiple receipts, so
clients should look up all their receipts for a launch.

| Announced fill mode | Amount recorded on a receipt | When anyone can finalize |
| --- | --- | --- |
| 0 · Pro rata | The full contribution, with any excess returned pro rata at claim | At the end of the window if the soft cap is met |
| 1 · Stop at cap | At most the unfilled amount, even if this makes the last transfer smaller than the minimum request | As soon as the launch is full, or at the end if the soft cap is met |

The deadline is two days after the scheduled window ends. A missed soft cap at the end or an unfinalized
sale at the deadline opens full refunds. The program pays the owner of each receipt, whoever submits it.

The 5% fee applies only to accepted SOL at finalization. In lamports, `used = min(raised, hard)` and
`fee = ⌊used / 20⌋`. Two owner-controlled addresses receive `⌊fee / 2⌋` and `fee − ⌊fee / 2⌋` respectively.
The second address also receives any venue remainder, capped at 16 lamports. The pool receives all the
post-fee proceeds unless the launch specifies a protocol. In that case the pool receives
`⌊used × poolBps / 10,000⌋` and the protocol receives the balance. The protocol's frozen status and
code hash are checked at Announce and Finalize. Its subsequent behavior needs separate review.

### Pool and liquidity terms

The [v5 interface](web/INTERFACE.md#3-accounts) stores 108 bytes of pool and liquidity terms starting at
offset 600 in the 744-byte launch. The LP destination is independent of any protocol allocation. An unlocked
position lets its holder withdraw liquidity. Locked positions can still confer trading fee rights.

- **Lean AMM.** The finalizer prepares an empty pool. `Finalize` burns the LP tokens or transfers them unlocked.
- **Raydium CPMM.** Announce and Finalize check the specified fee tier. Finalize leaves LP tokens under
  the launch authority. Anyone can then call `LockLp` once to lock them and deliver the fee NFT or transfer
  the LP tokens unlocked. The launch's `lpDone` flag records completion. Another depositor may change total
  LP supply between these instructions, so LockLp measures the authority's balance and the recipient's increase.
- **Meteora DAMM v2.** The terms select the fee schedule and collection mode. Finalize transfers the position
  NFT to the destination with liquidity permanently locked or unlocked as specified.

### Evidence and limits

The [proof replay at `5728a7a`](README.md#replay-v5) uses the same v5 program as deployment commit
[`52ba784`](https://github.com/Lean-Client/lean-launch/commit/52ba78467ac524a54af55450ccb07c3bff165318).
Check the build with `make check-built`, compare the bytes to the selected frozen deployment, then run
`make proofs`. Each step answers a different question about the build, the chain and the Lean source.

[V5Dispatch.lean](LeanLaunch/Proofs/Ix/V5Dispatch.lean) follows the actual instruction byte. It uses
[the restricted dispatcher](LeanLaunch/Proofs/Slots.lean) for the other instructions and walks the real
Finalize and LockLp handlers for opcodes 4 and 11. The following results are in `LeanLaunch.Proofs.Fin.V5`.

- [`dispatch_verified`](LeanLaunch/Proofs/Ix/V5Run.lean) proves F1, F3, F4, F5, F6, F8a, F8b, F8f,
  F8h, F10, F12 and H2 across all opcodes of each named build. [Finalize](LeanLaunch/Proofs/Ix/FinalizeAll.lean)
  ties the amounts at settlement back to the original accounts. The quote funding bound allows up to
  16 lamports for SOL or the pool quote divided by 100,000, rounded down, for USDC.
- [`dispatch_lock`](LeanLaunch/Proofs/Ix/V5Run.lean) shows that the selected launch stays finalized
  and its completion flag moves from zero to one. [`lockParsed_lp`](LeanLaunch/Proofs/Ix/V5Balances.lean)
  measures the increase against the balance before the call, even if other LP was already in the vault.
- [`dispatch_amm_lp` and `dispatch_damm_lp`](LeanLaunch/Proofs/Ix/V5Standard.lean) prove F7 for their
  respective venues. The same file separates the input assumptions for `dispatch_cpmm_lp`,
  `dispatch_handover` and `dispatch_custody`, then combines all per-step properties in `dispatch_slots`.

### Launch histories

[V5History.lean](LeanLaunch/Proofs/Ix/V5History.lean) adds an induction over successful source
executions. `Reachable` starts with an empty ledger of launch records for a fixed build and
program ID. `Loaded` requires the launch records in each instruction to agree with the ledger,
including whether each record exists. `commitRecords` stores each output under the original
account address and leaves every absent address untouched. This compares all 744 data bytes
even if a later instruction presents the account at a different buffer offset.

[Announce](LeanLaunch/Proofs/Ix/AnnounceA.lean) zeros 93 words. Its pool terms occupy bytes 600
through 707, so they leave the completion flag at 708 clear. It checks that the legacy LP mode
at 465 is zero both with and without a declared protocol. CPMM accepts only permanent lock and
unlocked transfer at offset 601. F1 preserves both mode bytes. `dispatch_preserves` follows the
completion flag separately, since it lies outside the frozen terms.

| Result | What follows for a record loaded from a reachable ledger |
| --- | --- |
| `reachable_valid`, `reachable_terms` | The legacy mode stays zero, CPMM excludes burn, and Finalize starts with the completion flag clear. |
| `reachable_handover`, `reachable_cpmm_lp` | H1 and F7cpmm hold without separate assumptions about the three stored bytes. |
| `completed_persists`, `lock_once` | A completed launch remains completed after any finite sequence of successful instructions. Another LockLp for that address cannot succeed. |
| `reachable_single_step` | All per-step properties in `AllSlots` hold on the Lean AMM and DAMM v2 builds. |
| `reachable_slots` | All builds satisfy `AllSlots` with the account-list check below on LockLp. |

The ledger models launch records only. It assumes faithful loading between calls and does
not reconstruct a specific chain history, model forks or prove the behavior of external
programs. The proof gives no promise that the first LockLp call will succeed.

Custody on LockLp has a separate account-list condition. The runtime model protects program-owned
records during external calls. A referenced sale vault is a token account, and LockLp does not check
its delegate or close authority. `SeparateVaults` rules out supplying that external vault in another
role. The condition applies only to LockLp. No assumption about a successful call's output amounts
appears in `RecordConditions`.

See the [coverage table](README.md#proof-coverage) for the precise scope, including the independent
[SOL refund theorem](LeanLaunch/Proofs/Live.lean). The [test suite](tests/src/v5.rs) exercises
instructions against venue programs. The source proofs leave the compiler, entrypoint parser,
external programs and general transaction liveness outside their scope.

## Design history

The notes below preserve earlier choices and reviews. They describe earlier builds and proposals, including
different account layouts, LP policies, treasury designs and proof goals. Use the v5 sections above for
deployed behavior. The draft code and directory proposals are historical.

<details>
<summary>Implementation decisions and three reviews from December 10–11, 2026</summary>

## A. Pre-v5 implementation notes

### A.1 The owner's decisions

| Question (§10) | Decision | Where |
|---|---|---|
| Notice | **1 day** (86,400 s) between Announce and the window, a build constant; the devnet builds use 60 s (and a 10-minute finalize window instead of 2 days). Times are unix seconds from the Clock sysvar, not slots | `Net.notice`, `Net.window` |
| Team allocation | Allowed, **≤ 10% of supply**, vested **linearly over 182.5 days** from the pool's opening (Finalize), paid to a recipient fixed at Announce; visible in the launch account (amount, recipient, vesting length, opened, paid) | `teamClaim`, F5 (T1), F12 (T2) |
| Currencies | The source supports SOL and USDC. Mainnet v5 takes only SOL. Devnet also takes USDC, where an issuer freeze can prevent settlement | F8r covers SOL refunds only |
| Venues | **All three**, one build per venue: a frozen copy of the Lean AMM (build c4f6e7e8), Raydium CPMM, Meteora DAMM v2 | six builds |
| Fee | **Exactly 5% of what is used**: `⌊used/20⌋/2` to the treasury, the rest of `⌊used/20⌋` to the buyback pot | F4 |
| Tokenomics | An **allocation table** (≤ 6 entries: presale, pool, team, protocol) that must make the whole supply; the raise split 5% fee / pool share / rest to a pinned protocol; the **protocol handover** at Finalize after an on-chain frozen-and-hash check | §A.4, F5, H1, H2 |

### A.2 What the build changed in draft 1, and why

- **No bond, no tip.** The finalizer lends the authority the lamports the venue needs for its accounts' rent and
  pool fee (a System transfer in the same transaction); what the venue does not spend goes back to the finalizer at
  the end of Finalize, with the temporary wSOL account's rent. Fewer lamport paths to prove; anyone can still
  finalize. (§1.3, §1.2 `bond`.)
- **Claims are immediate**, one Claim per receipt pays the tokens and the part above the hard cap and closes the
  receipt; no claim schedule for contributors (§10 question 6 was not decided; the team vests).
- **Shares round so the vault always covers them.** A contributor gets `⌊amount·t_presale/raised⌋` tokens and
  `⌊amount·(raised−used)/raised⌋` back. Draft 1's `used_i = ⌊amount·used/raised⌋`, back `amount − used_i`, rounds the
  refund *up*, so the excess owed could exceed `raised − used` by up to one unit per receipt.
- **The opening price is exact, not within ε.** Announce requires the pool's tokens to be `⌊t_presale·bps/10000⌋`
  where `bps` is the pool's share of what is used (9,500 without a protocol, i.e. 19/20): the pool then opens at the
  contributors' price to within rounding (tests: ratio 1.000000000 on the Lean AMM and CPMM, 0.9999999 on DAMM v2).
- **Every movement is measured.** Each instruction reads, before its calls, every balance it will move, and ends by
  requiring that exactly what it asked for moved (tokens and lamports). The proofs then need nothing of the token
  programs or the venues but Agave's rule that a call cannot change an account the program owns.
- **Dust.** At most one part in 100,000 of what the venue is offered may remain (`dust`). SOL: what the venue
  left in the temporary wSOL account goes back with that account's rent to the finalizer, who paid it (draft 1 sent
  it to the buyback pot, which would have broken F4's exactness by the rent). USDC: it stays in the quote vault.
- **Token-2022 allow-list: metadata pointer and token metadata only** (types 18, 19), the extensions all three venues
  accept permissionlessly (CPMM and DAMM v2 refuse group extensions); the farm allows 18–23.
- **Accounts may repeat only where a token program's slot repeats another** (an SPL Token token on an SPL Token
  quote): every other account of every instruction is a distinct entry.
- **Counter checks.** Contributions require that nothing was paid back. A refund or claim never
  pays back more than `raised − paidBack (− used)`; claims require `used ≤ raised`; Finalize requires that nothing
  was paid back; the vault's mint is re-checked after Announce's calls. Each excluded an unreachable state in which a
  slot was false.
- **Earlier interface.** This build used a 600-byte launch, an 80-byte receipt and 11 instructions.
  The [v5 interface](web/INTERFACE.md) adds pool terms and `LockLp`.

### A.3 The venues, re-read from their sources

Draft 1's venue notes were written from memory. From `raydium-io/raydium-cp-swap` (3d69122) and `MeteoraAg/damm-v2`
(bc7c433), and against the program ELFs dumped from mainnet:

- **Raydium CPMM `initialize(init_amount_0, init_amount_1, open_time)`**: 20 accounts; Anchor discriminator
  `afaf6d1f0d989bed`. The `creator` must sign, pays every account's rent **and** the pool fee (`create_pool_fee` of
  the config, a System transfer into a wSOL account plus SyncNative), and is the **token owner** of both deposit
  accounts: so the creator is the launch's authority (signed by seeds), funded by the finalizer. The pool is the PDA
  `["pool", amm_config, token_0_mint, token_1_mint]` with `token_0 < token_1` by bytes; the LP mint
  `["pool_lp_mint", pool]` (SPL Token, 9 decimals); LP `√(a·b) − 100` minted to the creator's **associated** token
  account (created by the call); the 100 are never minted. Token-2022 mints are accepted permissionlessly only with
  transfer-fee, metadata-pointer, metadata, interest-bearing or scaled-UI extensions. A pre-funded pool address is
  handled (`create_or_allocate_account`); tested. The build pins config index 0 (`D4FPEru…`, 0.25%).
- **Meteora DAMM v2**: draft 1's `initialize_pool` needs an admin-made config; the build uses
  **`initialize_customizable_pool`** (no config; 19 accounts plus Anchor's event-CPI pair; discriminator
  `14a1f118bdddb402`). The pool is `["cpool", max(mint_a, mint_b), min(…)]`: one per pair. The **position NFT's mint
  must be a fresh keypair that signs** (not a PDA of ours), its account `["position_nft_account", nft_mint]`. `payer`
  pays every rent and is the token owner of both deposit accounts (so: the authority, funded by the finalizer);
  `creator` (the position's owner) is the authority too. Arguments: Borsh `InitializeCustomizablePoolParameters`
  (fees, price range, liquidity u128, sqrt_price u128 Q64.64, activation, collect-fee mode); the build pins a flat 1%
  base fee, the whole price range, activation now, fees in both tokens, and takes liquidity and sqrt_price from the
  finalizer, measuring that both sides were taken but for the dust. `permanent_lock_position(liquidity u128)`
  (discriminator `a5b07d06e7abbad5`) is signed by the NFT's owner. A circuit breaker sits in the event authority
  account. Permissionless Token-2022 support: metadata, metadata pointer, transfer fee.
- **Lean AMM**: OpenPool (by the finalizer, any time, a fresh keypair pool) then Deposit (by the launch); the first
  deposit takes exactly what it is offered and locks 1,000 shares. The build requires a fresh pool of 1% fee.
- **Program ids**: CPMM devnet is `DRaycpLY…` (not the mainnet id); its fee receiver and authority differ per
  cluster. DAMM v2 has the same id on both.

### A.4 Allocations and the protocol handover (owner's change, this pass)

- **The table.** Announce takes up to six entries (kind, amount): presale buyers (pro rata), pool, team (≤ 10%, vested
  as above), protocol. Amounts must total exactly the supply; every entry is copied into the launch account, and the
  totals by kind are recorded (F5). Without a protocol the pool gets everything after the fee (95%).
- **The raise split.** `fee = ⌊used/20⌋`; the pool's share `⌊used·bps/10000⌋` (`bps ≤ 9500`, fixed at Announce, and
  the pool's tokens `⌊t_presale·bps/10000⌋` so that it opens at the contributors' price); the rest to the protocol.
- **Pinning (Announce).** The launch records the protocol's program id, the SHA-256 of its bytes, the seeds (≤ 32
  bytes) and bump, and computes on chain (`sol_sha256`) the address derived from them (`destination`): what Solana's
  `create_program_address` computes, without its off-curve test (which only refuses some addresses; nobody holds a key
  for either kind). Mint mode 1: the launcher sets the mint authority to the launch's authority before Announce
  (instead of revoking it); Announce checks it is exactly that.
- **The check (Announce and Finalize), before anything moves.** The pinned program is of the upgradeable loader with
  no upgrade authority (its data account's option byte 0), and the SHA-256 of its bytes (the data account after its
  45-byte header) is the pinned one. Announce refuses a launch whose protocol fails it (so a launcher cannot pin a
  program it can still change and use it as a cancel option); Finalize checks it again. Loader v2 is refused (an
  account of it need not be a program: the red team pinned 64 zero bytes). Cost: about 0.5 CU a byte (measured in LiteSVM: +27k CU for 50 KB, +52k for
  100 KB, +102k for 200 KB, +152k for 300 KB; Finalize without a protocol: 14k CU on the Lean AMM build).
- **The handover**, all measured: the protocol's tokens to a token account the destination holds; its share of the
  raise (SOL to the destination's lamports, USDC to a token account it holds); the mint authority (mode 1) by
  `SetAuthority` to the destination; the LP (LP mode 1) to a token account the destination holds instead of being
  burned (Lean AMM: the finalizer makes that account; CPMM: the program makes the destination's associated account
  through the ATA program, since the LP mint is created in the same instruction).
- **Staged.** DAMM v2's position handover: its NFT account cannot exist before the pool, and the DAMM build has no
  slot for the ATA program; that build refuses LP mode 1 at Announce for now. Loader v4 programs are refused.
- **Proof goals.** H1 and H2 described the intended handover and token coverage. The v5 proofs exclude
  Finalize. A protocol that receives mint authority can mint more tokens, so evaluate its behavior separately.

### A.5 Worked example: an elastic-supply protocol

A protocol that holds the mint authority and the LP and rebases the supply (or re-ranges the liquidity) toward a
target price. Launched here with mint mode 1 and LP mode 1, it would be pinned by hash and frozen before Finalize.
What it should prove in the directory, as slots of its own:

1. **Bounded mint per epoch.** No step raises the supply by more than `δ ·` supply (or a fixed curve) per epoch,
   and a mint happens only in the rebase instruction, at most once per epoch. (The analogue of the farm's P5.)
2. **LP only re-deposited, never withdrawn to a wallet.** Every step that removes liquidity from the pool puts all of
   it back into the same pool (or a pool of the same pair) in the same instruction; no token or LP leaves to an
   account the protocol does not hold. (Custody, as Farm Safety's P2.)
3. **No privileged key.** No instruction checks a signature other than for the caller's own funds; the rebase and
   the re-range are anyone's to call, with no input that changes the outcome but the oracle's reading and the time.
4. **Oracle reading bounded and permissionless.** The price it reads is a time-weighted price from a pool it names
   at its deployment, over a window fixed in its build; the rebase acts on it within stated bounds.

What such proofs **do not** cover: oracle manipulation (moving the pool's price over the window, with capital or
in the same block), and economic soundness (whether the rebase converges, whether the target is sensible, reflexive
runs). They are statements about what the code can do, not about what the market will do. The page says so.

### A.6 Treasury (the owner's decision, 2026-12-11; the lean-proofs repository is unchanged)

**Superseded on mainnet (A.8):** the mainnet fee goes to two addresses the owner controls, not to this treasury
program. Devnet is unchanged.

The treasury program (lean-proofs `Treasury/Program.lean`, build `build/treasury.so` sha256 `d8630269…f29ac` at
c1cdd87) has one SOL account per config, the config itself, whose lamports above `base` (its lamports at `Init`)
only its capped `Buyback` spends, by swapping into $LEAN through a pinned Lean AMM pool into the config's $LEAN
account; that $LEAN leaves only through `Fund` (admin-signed, into an open $LEAN bounty of the official market config
whose refund comes back to the treasury). It cannot tell a "treasury" share from a "buyback" share, and holds no
account from which it could spend USDC.

- **Mainnet, as built:** the program deployed frozen with two configs of its own, both made by `Init`: the
  **treasury config** `Fu4BvWbZ…` (the 2.5% treasury share) and the **buyback config** `Fek2ZbB6…` (the 2.5% buyback
  share). Each is a fee vault only its own `Buyback` spends, into its own $LEAN account. This needs no new instruction
  and sends exactly 2.5% + 2.5% to accounts the treasury program alone controls. **The mainnet builds take no USDC
  launch** (AnnounceUsdc fails with 9): a USDC fee could only reach an account no instruction can spend.
- **Devnet:** the buyback pot is the current devnet treasury config `Gj2uVn22…` (program `CBGzvsv8…`), the treasury
  share the treasury admin `9eGyw8gb…`; USDC fees to the admin's and the treasury authority's (`Fx5djnXx…`) associated
  USDC accounts.
- **Keys.** `Init`'s signer becomes the config's `admin`. The admin's `Set` replaces the admin, the buyback
  authority, `max_in` and `interval`, with no delay; `Fund` moves the config's $LEAN into bounties as above. Neither
  can take the fee lamports out: they leave only by `Buyback`, which the buyback authority signs, at most `max_in` per
  `interval`, with a `min_out` it chooses (a low `min_out` on a shallow pool lets the holder of that key, or whoever
  sandwiches the swap, take part of its value). So with no team keys: deploy it `--final` and, after `Init`, `Set` the
  admin to an address nobody can sign for (the config's own authority PDA): `max_in` and `interval` are then fixed for
  ever and `Fund` can never run (the $LEAN bought stays in the configs' accounts for ever). `Buyback` still needs a
  live buyback authority to sign; making that key-free needs a treasury change (below).
- **Before `Init` on mainnet:** it requires the official market config (owned by the lean-proofs market program, magic
  `LPMCONF3`, the same $LEAN mint) and the Lean AMM's SOL/$LEAN pool, both on mainnet; the market is not deployed
  there yet. Fees sent to a config before its `Init` would become part of its `base` and could never be spent, so
  both configs must be initialized before any launch is announced (DEPLOY.md §4).

Gaps that want a treasury change, proposed here and not built:

- **`ReserveInit`/`Reserve`**: a second SOL account of the treasury, not spent by Buyback, whose lamports leave only
  into an open bounty of the official market (as `Fund` does for $LEAN). Then the treasury share goes there instead
  of to a key.
- **`BuybackToken`**: USDC launches pay their fee in USDC; the treasury cannot spend USDC today. Proposed: a USDC
  account of the treasury's authority and a `BuybackToken` with the same caps (`max_in`, `interval`, `min_out`) that
  swaps USDC → SOL → $LEAN (or USDC/$LEAN) through pinned pools, the program checking `min_out` itself. Until then
  the USDC shares go to two token accounts fixed in the build (devnet), and mainnet takes no USDC launch.
- **A key-free buyback**: `Buyback` callable by anyone, with `min_out` computed by the program from the pool's
  reserves and a fixed slippage bound, so that no key is left once the admin is frozen.

### A.7 The red team's findings (2026-12-11) and what changed

- **Critical, fixed:** RefundUsdc and ClaimUsdc took any account as SPL Token and as the USDC mint; a fake token
  program, invoked with the authority signing, approved the quote vault to the attacker. Now every instruction
  requires its token program to be SPL Token or Token-2022 and the mint's owner, its SPL Token slot to be SPL Token,
  and the USDC mint to be the build's; every instruction that signs for the authority checks, before and after its
  calls, that the vault and the quote vault are held by the authority with no delegate and no close authority; an
  instruction that names no vault requires each of its other accounts not to be one. New slot **C1** (custody).
- **Proof statements:** F7burn (the LP mint's supply is 0 after the burn, the LP account held by the vault's
  holder), F7lock (the position NFT held by the vault's holder), H1 (the upgradeable loader only; the LP handed over
  is the LP mint's whole supply, in the destination's account).
- **Medium, fixed:** the protocol is checked frozen and of the pinned bytes at Announce too; loader v2 dropped.
- **Mainnet fee destinations:** no placeholders left (§A.6).
- **Low:** Announce accepts the launcher as the team recipient (a launch with no team share; the site names the
  System program's address instead, which works too); a 0% team is paid nothing. DAMM v2: the finalizer chooses
  liquidity and price, but the program requires the venue to take the whole offer but for one part in 100,000, so the
  leftover (to the finalizer, with the wSOL account's rent) is at most that dust. Small amounts to fresh accounts: a
  SOL fee share or protocol share below the rent-exempt minimum (0.00089 SOL) fails when its destination has no
  lamports yet; the treasury configs and a protocol's destination should exist first (DEPLOY.md). Leftover base unit
  (the site's rule): when the supply does not split exactly between contributors and the pool, the leftover unit goes
  to the protocol's allocation, or, without a protocol, the Announce transaction first burns it so the table equals
  the supply; the program only requires the table to equal the supply. Rounding dust of claims stays in the vault.
- **Owner's decision:** no cap on the protocol's share (poolBps ≥ 1: up to 94.99% of what is used can go to the
  protocol); the site discloses it in full.



> **Legal review first.** A token presale is a token sale. Who may contribute, from where, what the token is
> described as, and Lean Proofs taking a fee from each raise can all raise securities, money-transmission and
> consumer-protection questions in many places. This document gives no advice on that. Counsel should review the
> product before anything reaches mainnet (§10, question 1).

### A.8 The second red team's findings (2026-12-11) and what changed

- **Mainnet fee destinations.** The owner's decision: two addresses he controls (treasury share, buyback share),
  not the treasury program's configs. They are build constants set in one place (`scripts/keys.mjs`, which writes
  `LeanLaunch/Keys.lean` and `tests/keys.json`; `web/launch.js` `NETS.mainnet` is checked against it): treasury
  `5nz2dksxmDg2wwbbTEdQuYsn6KgwWmgMxog4xeYqC61F`, buyback `5PHS2HPbzMHQ5PVWMJMdABqhUNoZdKvLjqDfybHdySk8` (given
  2026-12-11; `make mainnet` refuses to build while they are placeholders). A SOL Finalize pays them by System
  transfers from the authority. An empty address and a part below its rent-exempt minimum make the Finalize fail
  (Agave's rent rule), so each is funded with 0.001 SOL first (DEPLOY.md §4.0). USDC launches stay off on mainnet;
  turning them on needs the two addresses' associated USDC accounts and a flag.
- **L1, DAMM v2 dust to the finalizer.** A SOL Finalize now lets the venue leave at most 16 lamports of the pool's
  share (was 1/100,000), and they go to the buyback address (the wSOL account closes to the authority); F4 says so.
  `dammLiquidity` leaves 0 in every test run.
- **L2, minimums.** Announce requires t_presale ≥ 10^6 and t_pool ≥ 10^4 base units.
- **Protocol size.** At most 1 MiB after the data account's header (checked at Announce and Finalize), so that the
  Finalize's hash fits: 641k compute units on the heaviest venue at the cap.
- **Proof statements.** F6 now says the raise reached the pool's vault (the recorded pool is the venue's, its
  record names the vault, of the quote mint, holding the pool's share but for the slack); F7burn and H1 tie the LP
  mint to the recorded pool's record, F7lock the pool to the venue (the LP mint is read from the venue's record:
  the launch record keeps the pool, and a copy of the LP mint would grow it past 600 bytes); F3 names the
  destinations' mints; C1, F5 and F10 are worded as proven, with the runtime's signing rule stated as an assumption;
  F8r states its open-count hypothesis.
- **Custody.** RefundUsdc does not name the token vault, nor Reclaim and TeamClaim the quote vault; each requires
  every account not to be a vault, so those vaults are not in the step and cannot change. No re-check is needed.
- **Small.** The window opens within 30 days of Announce and lasts at most 30 days. DAMM v2 fees on the locked
  position used to accrue without a claim path. In v5 the position NFT holder can collect them.

### A.9 The third review's findings (2026-12-11) and what changed

- **Blocking: a fee address could brick Finalize.** A SOL Finalize paid the two fee shares by System transfers from
  the authority. Agave does not write back to the caller the lamports of an executable account a call credited, so
  if anyone holding a fee key deployed a program at that address, `finalizeEnd`'s measurement read the old balance
  and every SOL Finalize failed for ever (`E.moved`). Now both shares, and the buyback's share of what the venue
  left (`left`, sent back from the authority to the launch by one System transfer when not 0), are **direct lamport
  moves from the launch account, after the last call**, like the protocol's share; crediting an account the program
  does not own, even an executable one, is allowed and read correctly. The amounts are unchanged. The rent rule
  still applies: an empty address and a share below its rent-exempt minimum fail the Finalize (refunds open after
  the finalize window), hence the 0.001 SOL in each (DEPLOY.md §4.0). Tests: each venue's mainnet build with the
  treasury, or both addresses, executable (paid exactly), owned by another program, or emptied; on devnet, a build
  whose treasury is a deployed program.
- **F6 literal.** Finalize reads the pool's quote vault with `heldOr0` before the venue's call and checks its
  increase, not its balance; F6 says the vault's amount rose (from `held`, 0 if not yet a token account) by the
  pool's share but for the slack.
- **`dammLiquidity`** (web/launch.js and the tests) ignored the range's lower bound and failed at low prices (1B
  tokens at 9 decimals, half for the presale, 0.1 SOL): it now bisects the square-root price so that the position's
  B/A ratio is the offer's with both ends counted, then takes the largest liquidity that fits.
- The review's other tests (the LP handed to a wrong account, extra lamports in the wSOL source, DAMM v2 at extreme
  ratios) pass unchanged and are in the suite (`tests/src/redteam3.rs`).

</details>

<details>
<summary>Original proposal, proof plan, threat model and open questions from December 2026</summary>

## 0. Original proposal

A launch is **announced** with every parameter fixed. After a **notice period** of at least `NOTICE` slots, a
**presale window** opens. Anyone sends SOL. At the end everyone pays **the same price**: a fixed presale allocation
is split pro rata by contribution. Then anyone can call **Finalize**. In one instruction it takes **exactly 5%** of
the raise as the fee (2.5% to the Lean Proofs treasury, 2.5% to a $LEAN buyback pot). It creates a pool on the venue
the launcher chose at announce, deposits **all the rest of the raise** with the pool's token allocation, and
**burns or permanently locks the LP**. If the soft cap is missed, or nobody finalizes before a deadline, **anyone
can refund** any contributor, exactly.

The original proposal aimed to turn specific historical failures into properties that anyone could check.
Its bytecode proof and directory plans were goals. The [current proof scope](README.md#proof-coverage)
describes what was established for v5.

The draft identified these exclusions

- price after launch;
- the venue programs (Raydium, Meteora and the mainnet Lean AMM can all be upgraded by their teams);
- the token programs;
- the runtime beyond the kit's model.

Recommendations, in one table:

| Question | Recommendation |
|---|---|
| Standard | A new **Fair Presale Standard v1** (slots F1 to F12, §2). It is built on `FarmSafety/Chain.lean`, but it is not new slots of the Farm Safety Standard: that standard's P5 and P6 assume no SOL moves and a deposited reward budget, and neither holds here |
| Token supply | The launcher mints the whole supply, revokes the mint authority, sets no freeze authority, and at **Announce** the program takes 100% of the supply into its vault. No MintTo or SetAuthority call is needed. The supply and the absent authorities are then permanent chain facts |
| Oversubscription | No first-come hard cap. Anyone contributes any amount during the window. Above the hard cap, each contributor's *used* amount is scaled pro rata and the excess is refunded. There is no race at open and no early-bird advantage (§1.3) |
| Venues | Lean AMM: a **new frozen deployment** of its build. Raydium: **CPMM**. Meteora: **DAMM v2**. **v1 subset: frozen Lean AMM and Raydium CPMM.** DAMM v2 in v1.1 (§3) |
| LP | CPMM and Lean AMM: the LP tokens are **burned** in Finalize. DAMM v2: the position is **permanently locked** in Finalize. Our program has no other path that touches LP |
| Buyback | Finalize credits 2.5% to a new **buyback pot** of the treasury program. The treasury's existing capped `Buyback` (max per interval, `min_out`) spends it over time. A single swap at finalize into the shallow SOL/$LEAN pool would mostly be lost to slippage (§4) |
| Venue costs | The launcher posts a **finalize bond** at Announce. The bond pays the venue's rent and fees and a tip to whoever finalizes, so the raise itself goes only to the fee and the pool. Whatever is left of the bond returns to the launcher |
| MCP | Read-only facts, plus builders of **unsigned** transactions for the agent's own wallet. It never holds keys, never signs and never sends. It also gives a checklist the agent runs *without trusting the MCP* (§7) |
| Programs | One small core, with one build per venue. Different venues have different Finalize code, so separate builds keep each proof small (§8) |

## 1. The flow and the program

### 1.1 Phases

```
Announce ──NOTICE──▶ start ──window──▶ end ──▶ Finalize (anyone, before deadline) ──▶ Claim (per schedule)
   │  (Cancel: launcher, before start only)  │
   │                                         └─ raised < soft cap ──▶ Refund (anyone, for anyone)
   └──────────────────────────────── now ≥ deadline and not finalized ──▶ Refund (anyone, for anyone)
```

| Phase | What the page shows |
|---|---|
| Announced | All parameters, read from the launch account (§1.2). The token's mint: supply, mint authority **none**, freeze authority **none**, extensions. The vault holding 100% of the supply. The venue. The fee. The countdown to `start`. The program row's properties (frozen, build match, slots proven), inherited by every launch of the program. Not covered: price, the venue program, the metadata authority |
| Presale open | Raised so far, the soft and hard caps, and what one SOL buys **if the window closed now** (it changes as others contribute: say so). The contributor's receipt |
| Ended | The soft cap met or missed. "Finalize" (anyone, earns the tip) or "Refund" (anyone, for anyone) |
| Finalized | The pool address on the venue, the opening price, the LP burn or lock transaction, the fee transfers, and each contributor's claimable tokens and excess refund |
| Refunding | The receipts still open. One button refunds all of them; it is permissionless and a crank also does it |

### 1.2 Accounts (sketch; offsets to be fixed in the build)

The **Launch** account is owned by the program and made by the launcher (a keypair account, as a farm is).
Everything in it from `mint` to `bond` is a parameter, written once at Announce and never changed. The fields are:

| Group | Fields |
|---|---|
| Header | magic, bump |
| Fixed at Announce | `mint`, `vault` (the token account holding 100% of the supply, sealed, owner = authority), `launcher`, `venue` (an enum checked against the build), `start`, `end`, `deadline` (≥ `end` + `FINALIZE_WINDOW`), `soft`, `hard` (lamports), `t_presale`, `t_pool`, `t_team` (+ team recipient and vesting, if allowed: §10), `claim_start`, `claim_len` (the claim schedule), `announced` (the clock slot at Announce), `bond` |
| Running state | `raised` (the sum of receipts), `receipts` (the count still open), `state` (ANNOUNCED, FINALIZED, REFUNDING, CANCELLED), `used` (`min(raised, hard)`, set at Finalize), `pool`, `lp_burned` or `position` |

Other accounts:

- **Authority**: the PDA `["auth", launch, bump]`. It is the token owner of `vault` and of the temporary wSOL and LP accounts.
- **Purse**: the launch account itself holds the raise as lamports above its rent. Debits are the kit's
  `moveLamports` (proven, no call to another program); credits go to any writable account.
- **Receipt** (one per contributor and launch, made by the contributor, about 80 bytes): `launch`, `contributor`,
  `amount`, `claimed` (tokens), `refunded`. It is closed when fully settled, and its rent goes back to the contributor.

### 1.3 Instructions

| # | Instruction | Signer | What it does | Properties |
|---|---|---|---|---|
| 0 | **Announce** `bump, params` | launcher, launch | Checks the mint: authority none, freeze none, `supply = t_presale + t_pool + t_team`, SPL Token or Token-2022 with metadata or group extensions only, the farm's `checkToken` allow-list. Transfers the whole supply from the launcher into `vault` and checks `vault = supply` afterwards. Checks `start ≥ now + NOTICE`, `end > start`, `deadline ≥ end + FINALIZE_WINDOW`, `0 < soft ≤ hard`, and `t_pool` against `t_presale` (§1.4). Takes the bond from the launcher into the purse | F1, F5, F10 |
| 1 | **Contribute** `amount` | contributor | `start ≤ now < end`, `amount ≥ MIN`. System transfer from the signer into the purse; `raised += amount`; creates or tops up the receipt | F3, F8 |
| 2 | **Finalize** | anyone | `now ≥ end`, `raised ≥ soft`, `now < deadline`, state ANNOUNCED. Sets `used = min(raised, hard)` and computes `fee = ⌊used / 20⌋`, `treasury = ⌊fee / 2⌋`, `buyback = fee − treasury`. Credits those two to the build's fixed addresses. Wraps `used − fee` into a wSOL account the authority holds. Calls the venue: create the pool and deposit (`used − fee` SOL, `t_pool` tokens). Burns the LP or locks the position. **Measures** after the call that the wSOL and pool-token remainders are ≤ `DUST` (otherwise the whole transaction fails). SOL dust goes to the buyback pot; token dust stays in `vault` for ever. Pays the venue's rent and fees and `TIP` to the caller from the bond, and the rest of the bond to the launcher | F4, F6, F7, F9 |
| 3 | **Claim** | contributor | After Finalize: tokens up to `vested(now) · ⌊used_i · t_presale / used⌋`, where `used_i = ⌊amount_i · used / raised⌋`; the first Claim also refunds `amount_i − used_i` | F3, F8 |
| 4 | **Refund** | anyone | If (`now ≥ end` and `raised < soft`) or (`now ≥ deadline` and not finalized): pays the receipt's whole `amount` to its contributor and closes it. When no receipt is left, anyone may close the launch: the tokens in `vault` and the bond go back to the launcher | F8 |
| 5 | **Cancel** | launcher | Only before `start` (so there are no receipts). Returns the supply and the bond | F10 |

Nothing else exists: no admin, no pause, no parameter setter, no withdraw of the raise, and no instruction that
moves LP.

### 1.4 Price arithmetic, in u64 (no u128)

- Each contributor's used SOL is `used_i = ⌊amount_i · used / raised⌋`, computed with `mulDiv64`, whose intermediate product is full width. The sum of all `used_i` is at most `used`.
- Each contributor's tokens are `tok_i = ⌊used_i · t_presale / used⌋`. The sum of all `tok_i` is at most `t_presale`.
- What rounding leaves stays in `vault` for ever. It is at most one base unit per receipt, and the page shows it.
- **Equal price:** each contributor's token count is proportional to their used SOL, so everyone pays the same
  `used / t_presale` per token, to within one base unit.
- **Opening price:** the pool gets `(used − fee)` SOL against `t_pool` tokens. Relative to the presale price, the
  pool opens at `price_pool / price_presale = 0.95 · t_presale / t_pool`, *whatever the raise*. Announce requires
  `t_pool` to be within `[0.95 · t_presale · (1 − ε), 0.95 · t_presale · (1 + ε)]` (with ε a build constant, e.g. 1%), so the
  pool opens at the presale price. A launcher cannot set a cheap pool for itself, or a pool far above the
  presale price.

## 2. Fair Presale Standard v1

### 2.1 Why a new standard, and its shape

The Farm Safety Standard's model is reused as it is (`FarmSafety/Chain.lean`: `Chain`, `Account`, `Step`, `Env`,
`Reach`, `Held`, `Sealed`, `IsPda`, `Mint2022Ok`, `ofBuild`/`ofSource`, and the `of_build` transfer). It has
lamports in every account and `Lamports` in every `Step`, so SOL movements can be stated.

Its slots do not fit a presale. P5 is about a deposited reward budget. P6 forbids any lamport change. P3 and P4
are about stake positions. So the new standard keeps the same discipline and adds its own slots:

- slots quantify over EVERY step, with any data, accounts and signers;
- an adapter only says where the bytes are;
- the formulas (the fee, the pro-rata split, the opening ratio) belong to the **standard**, not the adapter, so a
  dishonest adapter cannot loosen them.

The new files are `standard/FairPresale/{Venue,Standard}.lean`, with `Env` extended by `EnvP` (below).

```lean
namespace FairPresale
open FarmSafety

/-- Bytes of a mint (SPL Token layout; Token-2022 the same up to 82). -/
def supply (a : Account) : Nat := (a.u64 36).toNat
def mintAuth (a : Account) : Option Key := if a.u32 0 = 1 then some (a.key 4) else none
def freezeAuth (a : Account) : Option Key := if a.u32 46 = 1 then some (a.key 50) else none

structure Adapter where
  launchTag launchLen receiptTag receiptLen : UInt64
  params : List (UInt64 × UInt64)                -- byte ranges fixed at Announce
  mintAt vaultAt launcherAt : UInt64
  announced start «end» deadline soft hard : Account → Nat
  tPresale tPool tTeam raised used : Account → Nat
  finalized refunding : Account → Prop
  rLaunchAt rOwnerAt : UInt64
  rAmount rClaimed : Account → Nat

/-- Build constants every slot is stated with; shown on the program's page. -/
structure Consts where
  notice finalizeWindow dust : Nat
  treasury buybackPot : Key
  venue : Key                                   -- the venue program this build calls
```

The extra assumption about everything else, `EnvP`, is `Env` plus one clause. A mint with no mint authority keeps
none, so its supply never rises. A mint with no freeze authority keeps none. This is a fact of both token programs:
neither can set an authority that is None again.

```lean
structure EnvP (pid : Key) (c c' : Chain) extends Env pid c c' : Prop where
  mint : ∀ k, IsMint (c k) → (mintAuth (c k) = none → mintAuth (c' k) = none ∧ supply (c' k) ≤ supply (c k)) ∧
    (freezeAuth (c k) = none → freezeAuth (c' k) = none)
```

`ReachP` is `Reach` with `EnvP` in place of `Env`.

### 2.2 The slots

Each slot has a **kind**:

- **I**: per instruction. It is said of every single step.
- **S**: sequence invariant. It is said of every chain `ReachP` produces, and needs the state model.
- **C**: chain fact. The directory reads it from the chain directly; no proof is needed.
- **L**: liveness. A run exists and succeeds, as in Farm Safety's P4.

| Slot | Kind | Statement in English |
|---|---|---|
| **F1 Announced** | I | The step that makes a launch records `announced = slot`, with `start ≥ announced + notice`, `end > start` and `deadline ≥ end + finalizeWindow`. No later step changes any parameter byte |
| **F2 Frozen, this build** | C | The program has no upgrade authority, and its code is the pinned build followed by zeros only (the directory's Facts one and two). Not a Lean statement |
| **F3 Equal price** | I | Every token payment to a contributor is at most `vested · ⌊used_i · tPresale / used⌋`, minus what was claimed before, with `used_i` the standard's `⌊amount · used / raised⌋`. Every lamport paid to a contributor after Finalize is at most `amount − used_i`. No step pays a contributor by any other formula, or pays anyone else from `vault`, except as F6 and F10 allow |
| **F4 Fee exact** | I | A Finalize step raises the lamports of `treasury` by exactly `⌊used/20⌋/2` (floor), and those of `buybackPot` by exactly `⌊used/20⌋ − ⌊used/20⌋/2`, plus the SOL dust of F6, which is ≤ `dust` |
| **F5 Whole supply, no mint path** | C + I | At the step that makes a launch: the mint has no mint authority and no freeze authority, its extensions are on the allow-list, and `vault` holds the **whole supply**, which equals `tPresale + tPool + tTeam`. With `EnvP` the supply never rises afterwards (a chain fact, permanent). The program itself makes no call but TransferChecked, the venue call and the LP burn (I) |
| **F6 Raise to pool** | I, under `VenueSpec` | In a Finalize step, the venue receives from the program's accounts exactly `used − fee − d` lamports of wSOL and `tPool − e` tokens, with `d, e ≤ dust`. `d` goes to `buybackPot`, and `e` stays in `vault`. Afterwards the program's purse holds only its rent, the bond's unspent part (paid out in the same step) and the excess `raised − used` owed to receipts |
| **F7 LP locked** | I + S + C | A Finalize step ends with the program's LP balance burned to 0 (CPMM, Lean AMM), or the position permanently locked (DAMM v2). No step of the program ever transfers, burns or otherwise moves an LP token or position except that one (S). The burn is visible on chain: LP supply and balance (C) |
| **F8 Nobody's SOL stuck** | S + L | *Solvency (S):* on every reachable chain the purse holds at least its rent plus, for each open receipt, the lamports it can still be refunded (`amount` before Finalize, `amount − used_i` after). *Refund (L):* on any reachable chain, if (`slot ≥ end ∧ raised < soft`) or (`slot ≥ deadline ∧ ¬finalized`), a Refund of any open receipt, signed by anyone, succeeds, and the contributor's lamports rise by exactly `amount`. *After Finalize (L):* a Claim by the owner succeeds and pays the excess and the vested tokens. This is the analogue of the farm's exit slot |
| **F9 Finalize is anyone's** | L, under `VenueLive` | When `end ≤ slot < deadline`, `raised ≥ soft` and the launch is not finalized, a Finalize signed by any key with correct accounts succeeds if the venue call succeeds. No input depends on the launcher |
| **F10 Launcher's powers** | I | In every step signed by the launcher, and in every step after `start`, no parameter changes, no receipt is lowered, and nothing leaves `vault` or the purse except by F3, F4, F6, F8 and the end-of-life return. Cancel succeeds only when `slot < start` and there are no receipts |
| **F11 Custody** | I | Farm Safety P2's shape: every token account the program holds stays held and sealed, and whatever leaves one goes to the contributor who signed, to the venue at Finalize, or back to the launcher at the end of a cancelled or refunded launch |
| **F12 Team schedule** (only if allowed, §10) | I + S | What leaves `vault` for the team is ≤ `tTeam · vested_team(slot)`, to the recipient fixed at Announce. `tTeam ≤ TEAM_MAX · supply` is checked at Announce. None of it moves before Finalize |

Sketches in the style of `standard/FarmSafety/Standard.lean` (abbreviated, not compiled):

```lean
def IsLaunch (A) (pid c l) : Prop := (c l).owner = pid ∧ (c l).len = A.launchLen ∧ (c l).u64 0 = A.launchTag

/-- F1. -/
def F1 (K : Consts) (sem : Sem) (A : Adapter) : Prop :=
  ∀ pid c c' sg slot, ReachP sem pid c → Step sem pid sg slot c c' →
    (∀ l, ¬ IsLaunch A pid c l → IsLaunch A pid c' l →
      A.announced (c' l) = slot.toNat ∧ A.announced (c' l) + K.notice ≤ A.start (c' l) ∧
      A.start (c' l) < A.«end» (c' l) ∧ A.«end» (c' l) + K.finalizeWindow ≤ A.deadline (c' l)) ∧
    (∀ l, IsLaunch A pid c l → IsLaunch A pid c' l ∧
      ∀ r ∈ A.params, ∀ i : UInt64, i < r.2 → (c' l).data (r.1 + i) = (c l).data (r.1 + i))

/-- F4: the standard's formula, not the adapter's. -/
def fee (used : Nat) : Nat := used / 20
def F4 (K : Consts) (sem : Sem) (A : Adapter) : Prop :=
  ∀ pid c c' sg slot, ReachP sem pid c → Step sem pid sg slot c c' →
    ∀ l, IsLaunch A pid c l → ¬ A.finalized (c l) → A.finalized (c' l) →
      (c' K.treasury).lamports.toNat = (c K.treasury).lamports.toNat + fee (A.used (c' l)) / 2 ∧
      ∃ d ≤ K.dust, (c' K.buybackPot).lamports.toNat = (c K.buybackPot).lamports.toNat +
        (fee (A.used (c' l)) - fee (A.used (c' l)) / 2) + d

/-- F5, the part at Announce (the rest is EnvP and a read of the mint). -/
def F5 (sem : Sem) (A : Adapter) : Prop :=
  ∀ pid c c' sg slot, ReachP sem pid c → Step sem pid sg slot c c' →
    ∀ l, ¬ IsLaunch A pid c l → IsLaunch A pid c' l →
      let m := c' ((c' l).key A.mintAt); let v := c' ((c' l).key A.vaultAt)
      mintAuth m = none ∧ freezeAuth m = none ∧ Mint2022Ok m.data m.len ∧ Sealed pid v ∧
      tokenAmount v = supply m ∧ supply m = A.tPresale (c' l) + A.tPool (c' l) + A.tTeam (c' l)

/-- F8, solvency. `owedBack` is the standard's: `amount` before Finalize, `amount − used_i` after. -/
def F8s (sem : Sem) (A : Adapter) : Prop :=
  ∀ pid c, ReachP sem pid c → ∀ l (rs : List Key), IsLaunch A pid c l → rs.Nodup →
    (∀ r ∈ rs, IsReceipt A pid c r ∧ launchOf A c r = l) →
    rentOf (c l) + (rs.map (owedBack A c l)).sum ≤ (c l).lamports.toNat

/-- F8, refund liveness: shaped like Farm Safety's P4 (`Machine`, `Loads`, `sem.on`, a `RefundCall` layout). -/
def F8r (sem : Sem) (A : Adapter) : Prop :=
  ∀ pid c, ReachP sem pid c → ∀ s r, Machine s pid → sem.on s → Loads c s → RefundCall A pid c s r →
    RefundOpen A c (launchOf A c r) s.slot →
    ∃ s', sem.run s s' ∧ ∀ c', Stores c s s' c' →
      (c' (ownerOf A c r)).lamports.toNat = (c (ownerOf A c r)).lamports.toNat + A.rAmount (c r)
```

F6 and F9 are stated under an assumption about the venue's call, written like the kit's `TransferCheckedSpec` and `MintToSpec`:

```lean
/-- Assumed of the venue (argued from its source, tested against the mainnet build; not proven). A successful
create-and-deposit call takes from the caller's two token accounts at most the amounts asked, credits LP (or a
position) only to the caller's named account, and writes no other account the caller holds. -/
def VenueSpec (venue : Key) (h : Mem → CpiInvocation → UInt64 × Mem) : Prop := …
/-- Assumed for F9 only: the venue does not refuse a call meeting its documented checks. -/
def VenueLive (venue : Key) (h : Mem → CpiInvocation → UInt64 × Mem) : Prop := …
```

F6 does not rely on the venue's arithmetic. The program measures its own balances after the call and refuses
when the remainders exceed `dust`. So F6 is a statement about *our* accounts and needs only the "writes nothing
else of ours" half of `VenueSpec`.

### 2.3 What the directory reads from the chain, and what needs a proof

| Fact | Read from the chain (anyone, any RPC) | Needs a proof |
|---|---|---|
| Program frozen, code = pinned build | ✔ (programdata authority none; sha256 of the code with zeros trimmed) | |
| Mint: supply, mint authority none, freeze none, extension list | ✔ permanent once read (authorities that are None cannot be set again) | |
| Vault holds the whole supply at Announce | ✔ from the Announce transaction | that no step lets tokens out except as F3, F6, F10, F12 |
| Parameters, notice (`start − announced`) | ✔ from the launch account | that they never change (F1) |
| Fee went to the fixed addresses | ✔ from the Finalize transaction | that it is always exactly 5% and 2.5/2.5 (F4) |
| Raise went to the pool | ✔ the pool's reserves after the Finalize transaction | that this holds for every launch, with dust ≤ `dust` (F6) |
| LP burned or position locked | ✔ LP supply and balance, or the venue's lock flag | that the program has no other LP path (F7) |
| Refunds always possible; nobody's SOL stuck | | F8 |
| Finalize cannot be held hostage | | F9 |
| Equal price | partly, by recomputing from the receipts | F3 |

The proposed directory would distinguish program-level evidence from parameters read from each launch.
A claim about a program would apply only under the assumptions of its proof.

### 2.4 What no slot covers (shown on every launch page)

- **Price.** What the token is worth before, at or after the pool opens.
- **The venue program.** Raydium CPMM, Meteora DAMM v2 and the mainnet Lean AMM (`AMXwyCL9…`) are upgradeable by
  their teams. "LP locked" means *our program never withdraws, transfers or un-burns it*. It cannot mean that a
  venue's future code honours burned LP or a locked position, or keeps the pool's reserves. Our proofs assume
  `VenueSpec` of the build of each venue we tested against. A frozen deployment of the Lean AMM build removes the
  upgrade risk for that venue only (§3).
- **The token programs.** Token-2022 is upgradeable. The farm's README lists the same assumptions (a) to (e) about
  the kit's sBPF model and the call specifications, and they apply here.
- **Sniping and the open** (§5). Metadata (name, image) whose update authority remains. Front ends, wallets, keys.
  The concentration of buyers. What contributors do with their tokens.

## 3. Venues

| Venue | Program (mainnet) | Realistic? | Notes |
|---|---|---|---|
| **Lean AMM**, as deployed | `AMXwyCL9aEBrbEWdMEi1ro89VCwPhNrQPdeRkGCf9n8E` | Not for a lock claim | Upgradeable by its deployer. Its proofs are partial: refinement on finished runs and the arithmetic, not what whole instructions move (memory note of 2026-12-06) |
| **Lean AMM, frozen instance** | a new id, `--final` | **Yes (v1)** | Same build (`c4f6e7e8…`) deployed again with no authority. OpenPool and Deposit with u64 arguments. The LP is an SPL mint whose only minter is the pool authority, and 1,000 shares are locked for ever. Burning our LP leaves the pool unwithdrawable but for those 1,000. It is our own code, so its whole-instruction custody can later be proven in the same model. It has thin routing (aggregators may not list it) |
| Raydium AMM v4 | `675kPX9M…` | No | Needs an OpenBook market (an extra cost and many accounts), has no Token-2022, and is legacy |
| **Raydium CPMM** | `CPMMoo8L3F4NbTegBCKVNunggL7H1ZpdTHKxQB5qKP1C` | **Yes (v1)** | `initialize(init_amount_0, init_amount_1, open_time)`: one call creates the pool and deposits exact u64 amounts. It supports Token-2022 and mints LP to the creator's account, which we burn. The pool-creation fee and rent are read from its config at Finalize and paid from the bond. `open_time` can delay trading (§5). The pool address derives from config and mints. Upgradeable by Raydium |
| Raydium CLMM | `CAMMCzo5…` | Later, if at all | Concentrated ranges, a position NFT, Q64.64 u128 prices, tick arrays. Heavy to call and to prove |
| Meteora DAMM v1 | `Eo7WjKq6…` | No | Legacy. It goes through Meteora's vault program, which means more calls and more assumptions |
| **Meteora DAMM v2** (cp-amm) | `cpamdpZCGKUy5JxQXB4dcpGPiikHawvSWAd6mEn1sGG` | **Yes (v1.1)** | The pool is initialized with a position NFT minted to the creator, and the position can be **permanently locked** in the same transaction (the local `dbc-launcher/lib/dammv2.ts` does this). Its base-fee schedulers can start with a high fee that decays, which helps against sniping. Its arguments are u128 (`sqrt_price` Q64.64, `liquidity`): the finalizer supplies them, and the program checks the measured remainders (F6) rather than computing them. Fees on a locked position remain claimable by its owner, our PDA, and v1.1 has **no** claim path (open question §10). Upgradeable by Meteora |
| Meteora DLMM | `LBUZKhRx…` | No | Bins, bin arrays, strategy deposits across several instructions. It does not fit one atomic Finalize |

**Recommended v1 subset: frozen Lean AMM and Raydium CPMM**, as two builds of the same core. Both take exact u64
deposits in one or two calls and produce a burnable SPL LP token. DAMM v2 follows in v1.1, once the position-NFT
and lock calls have their specs.

**General rule for venue calls.** The finalizer prepares the accounts the venue needs in earlier instructions of
the same transaction: associated token accounts, the venue's PDAs, the position-NFT mint as a PDA of ours. The
program checks the keys it can derive. Then it measures its own balances after the call. It trusts nothing it
did not check or measure.

**Nobody can pre-empt the pool.** Every token is in `vault` until Finalize, and F10 and F12 say none leaves
earlier. So nobody can create the canonical CPMM or DAMM v2 pool for the pair before Finalize, at a bad price or to
make Finalize fail. A team allocation that unlocks before Finalize would reopen this. F12 forbids it.

### 3.1 What the kit lacks for this (lean-solana-kit, checked 2026-12-10)

The kit has:

- `tokenTransferChecked(Signed)`, `transferTokens(Signed)` with specs;
- `tokenMintToSigned` and `tokenBurn` with `MintToSpec` and `BurnSpec`;
- `systemTransfer` (transaction signer only);
- `systemAllocateSigned` and `systemAssignSigned` (with `AllocateZeroSpec`);
- `tokenInitializeAccount3`;
- `moveLamports` (proven);
- `mulDiv64` with its contract;
- the generic `writeMeta`, `writeAccountInfo`, `writeInstruction` and `sysInvokeSignedC`;
- `AgaveSigners` for PDA signatures.

It has no u128. Missing, each needing a helper and a spec in the style of `Kit/TokenMint.lean`:

| Missing | Needed for |
|---|---|
| `tokenBurnSigned` (Burn with a PDA authority) | burning our LP (`tokenBurn` takes a transaction signer only) |
| `SyncNative` helper and spec | wrapping SOL; the treasury hand-writes it today. Note the Agave `UnbalancedInstruction` trap recorded in the treasury design §2.5: move lamports through a System transfer signed by the PDA, not a direct lamport move followed by SyncNative |
| `systemTransferSigned` (from a PDA) | only if the purse is a system-owned PDA. The recommended purse is program-owned, so `moveLamports` suffices |
| `CloseAccount` (signed) | unwrapping the leftover wSOL dust to the buyback pot |
| Lean AMM `OpenPool` + `Deposit` calls, Raydium CPMM `initialize` (Anchor 8-byte discriminator + 3 u64), DAMM v2 `initialize_pool` + `permanent_lock_position` | the venues: builder, `VenueSpec`, `VenueLive` each |
| a 16-byte little-endian argument writer | DAMM v2's u128 arguments. These are bytes passed through, with no u128 arithmetic |

Not needed thanks to the design: `InitializeMint2`, `SetAuthority`, MintTo in the core. The launcher makes and
revokes the mint before Announce. The program only checks the mint.

## 4. Fee and the treasury

- **Exactly 5% of `used`** (not of `raised`: the excess above the hard cap is refunded and pays nothing).
  `fee = ⌊used/20⌋`, `treasury = ⌊fee/2⌋`, `buyback = fee − treasury`. The odd lamport goes to the buyback pot.
  F4 states the formula.
- **No fee on refunds** (recommended; §10). A failed launch costs contributors only the transaction fees and the
  receipt rent, which is returned.
- **Destinations are build constants:** the treasury config account (its lamports above `base` are the fee vault)
  and a new **buyback pot** account. Our program only credits them. Crediting another program's account is
  allowed, and nothing of theirs is written.
- **Proposed Treasury v2**
  - Add a `BuybackPot` account owned by the treasury, with its own `base`.
  - Make `Buyback` draw only from the pot, with the same caps as today (`max_in` per call, `interval`, `min_out`,
    and the program's own `min_out` check after the swap).
  - The bought $LEAN goes where the treasury's $LEAN goes today.
  - Why not swap at Finalize: the SOL/$LEAN pool was about 1.8 SOL deep. 2.5% of even a 100 SOL raise would move
    its price by far more than it is worth, and would be a target for sandwiching.
  - The treasury has an admin and is upgradeable today. Our proofs end at "exactly X lamports arrived at address T".
    The page says so.

## 5. Sniping and the open, honestly

Finalize creates the pool and deposits into it **in one instruction**. That rules out three things:

- a pool created at one price and then filled at another;
- a window where the pool exists but is empty or thin;
- a pre-created pool. Nobody holds the token before Finalize (§3).

The pool opens at the presale price within ε (§1.4), so a buyer right after the open pays at least what
contributors paid.

It does **not** prevent:

- **Bots in the same block.** A bot can bundle Finalize and a buy, since Finalize is permissionless on purpose.
- **Contributors selling** as soon as their claims vest.
- **Large buyers moving the price.**

Options, each a parameter fixed at Announce:

- CPMM `open_time` set to `finalize + DELAY`: trading starts later than the pool exists, which only moves the race;
- DAMM v2's decaying base fee;
- a claim schedule (§10) that releases contributors' tokens over time.

None of these is a property about price. The page will not call the open fair.

## 6. Proposed launchpad and directory

- **Program rows** would show whether a program was frozen, whether its bytes matched a build and which
  standard properties had proofs. The draft proposed a tier requiring bytecode proofs for all slots.
  See [v5 evidence and limits](#evidence-and-limits) for the available source proofs.
- **Launch rows**
  - The indexer finds launch accounts with `getProgramAccounts` (owner = program, data size, magic). Only accounts
    owned by a listed program appear: a token that *says* it launched here does not.
  - A launch page shows three blocks, each labelled with where it comes from:
    - (1) **inherited from the program**: the slots, with links to the statements and the signed check records;
    - (2) **read from this launch's accounts**: parameters, phase, mint facts, vault, receipts, pool, LP burn;
    - (3) **not covered**: §2.4, the venue's upgrade authority read live, the metadata update authority read live.
  - Wording follows the directory's rule (§9.7 there): facts and their sources, never a verdict on the launch.
- **Listers' texts** are cleaned as in §9.1 there. The token's name and symbol come from the metadata, shown as
  "self-described".

## 7. Proposed replication and MCP tools

### 7.1 Independent verification

The proposal called for publishing source commits, program hashes, standard files, adapters, Lean toolchain
versions and theorem exports. It explored independent kernel checks with `leanchecker` and `nanoda`
alongside chain checks of upgrade authority, launch parameters, mint extensions, vault balances, pool
reserves, fee transfers and LP status.

For v5, follow [Replay v5](README.md#replay-v5) to compare the recorded builds and deployed bytes before
checking the source proofs. Read the [interface guide](web/INTERFACE.md) to inspect an individual launch.

### 7.2 Proposed MCP server (read-only facts, unsigned transactions)

**Hard rules.** It holds no key and signs nothing. It sends nothing. It returns unsigned transactions for the
agent's own wallet. It runs locally (stdio) or hosted. Its source is published.

| Tool | Returns |
|---|---|
| `directory_list`, `program_get(address)` | rows, tiers, slots, the statements' text, record hashes |
| `launch_list(program?, phase?)`, `launch_get(launch)` | parameters, phase, mint/vault/pool facts, each with `read_slot` and source |
| `replay_commands(program)` | the exact commands, file URLs and hashes of §7.1 |
| `facts_recheck(launch, rpc?)` | runs the chain-facts reads through an RPC the caller chooses |
| `build_contribute(launch, wallet, lamports)`, `build_claim`, `build_refund(receipt)`, `build_finalize(launch, wallet)` | an unsigned v0 transaction (base64), a decoded summary, and the result of simulating it (expected balance changes) |
| `build_buy(pool, wallet, lamports_in, min_out)` | an unsigned swap on the launch's venue pool, with the venue program id named |

**What the agent should check itself before signing.** These checks do not trust the MCP, and the MCP returns
them as a checklist:

1. **Decode the transaction locally.**
   - The fee payer and the only signer are the agent's own wallet.
   - The program ids are only ComputeBudget, System, SPL Token, Token-2022, ATA, the presale program id and, for
     `build_buy`, the named venue.
   - The instruction data matches the published layout for that instruction.
   - Writable accounts are only the wallet's own, the launch, its receipt and the venue's pool accounts.
   - Lamports leaving the wallet are at most the amount asked plus fees and rent.
2. **Program frozen, build match:** read the programdata account from the agent's own RPC.
3. **Proofs replayed:** either run §7.1, or accept a replay record from a checker the agent's operator chose
   (one honest is enough).
4. **Launch parameters:** read the launch account directly. Check `start ≥ announced + NOTICE`, the soft and hard
   caps, the venue, `t_pool`/`t_presale`, the claim schedule, the phase and the deadline. Check that the mint's
   authorities are none.
5. **Simulate** with the agent's own RPC and compare the balance changes with the summary.
6. **Know what is not covered** (§2.4): price, venue upgrades, metadata. The MCP returns this text with every launch.

The transaction expires with its blockhash (about a minute). The MCP never asks for a key, never takes one, and
refuses no wallet.

## 8. Proof plan and cost

1. **Source first.** Prove F1, F3, F4, F5 (the step part), F8s, F10 and F11 of `ofSource`, and F6/F9 under
   `VenueSpec`/`VenueLive`. Add witness theorems, as `PosWitness` and `ClaimWitness` are for the farm, so that no
   slot is vacuous:
   - a reachable chain where an Announce, two Contributes and a Finalize happen and fees arrive;
   - one where a Refund pays.
2. **Bytecode.** Per tag, refinement as `whole_refines`: Announce, Contribute, Finalize, Claim, Refund, Cancel. Then
   termination (`whole_exits`), needed for the liveness slots F8 and F9. Then `Fn.of_build`.
3. **Cost.** The farm's bytecode proof took about 9.5 hours. Open peaked at 31 GB per case and PosWitness at 27 GB,
   on a shared box. Presale estimates:
   - Contribute, Claim and Refund are each about the size of Stake or Exit;
   - Announce is about Open;
   - **Finalize is the expensive one**: about 5 calls (wSOL transfer, SyncNative, venue, LP burn, close) plus
     lamport moves.

   Estimated total: 20–30 hours, peaks of 30–40 GB per case. This is an estimate, not a measurement. Run it on a
   **dedicated machine with ≥ 64 GB**, never the validator box. Use `scripts/run.sh` caps, one case file at a time.
4. **Keeping it small.**
   - Reuse the farm's code paths as they are: `checkToken`/`mintExts`, `checkVault`, `checkTokenAccount`,
     `parseStrict8`, the eight-account shape, the "authority did not sign" check, and the "signed transfer of 0
     proves the PDA" trick at Announce. Their contracts and the `facts-gen` patterns carry over.
   - No u128.
   - `mulDiv64` only for `used_i` and `tok_i`.
   - No loops.
   - Lamports moved by `moveLamports` (proven) instead of System calls.
   - Each venue call is a `@[noinline]` function with its own `CallDoes` contract, proven once, so that Finalize's
     run crosses it in one step. Cut Finalize in pieces at each call (`TailExits`).
   - **One build per venue** rather than a venue switch, so that each Finalize has one call path.
   - Six instructions; nothing else.

## 9. Threats

The draft linked each historical failure mode to a proposed mitigation. These were design targets.
The [v5 proof table](README.md#proof-coverage) lists the statements that were established.

| # | Threat | Proposed mitigation | Out of scope |
|---|---|---|---|
| 1 | Premine: tokens minted to insiders before or outside the sale | F5 (the whole supply is in the vault at Announce, the mint authority is none, the supply cannot rise) | |
| 2 | Secret or unannounced sale; insiders in before the public knows | F1 (notice ≥ `NOTICE`, parameters fixed); the directory lists the launch at Announce | |
| 3 | Hidden mint authority or a later inflation path | F5 (C: authority none, permanent) | |
| 4 | Freeze authority used to freeze holders or the pool | F5 (C: freeze none, permanent) | |
| 5 | Token-2022 tax or honeypot extensions (transfer fee, hook, permanent delegate, pausable, default frozen, non-transferable, close authority) | F5: the allow-list at Announce, the farm's `checkToken` | |
| 6 | The launcher withdraws the raise ("dev took the SOL") | F10, F6, F8s: no path but the fee, the pool and refunds | |
| 7 | Hidden or excessive fees skimmed from the raise | F4 (exactly 5%, fixed addresses), F6 | |
| 8 | LP pulled after launch; or a "lock" in an upgradeable locker that later releases | F7 tracks LP disposition by venue and mode. Check the chosen mode and the separate CPMM LockLp step. | See the [v5 preconditions](README.md#proof-coverage) and venue upgrade risks (§2.4). |
| 9 | Pool never created; funds stuck because the launcher does not finalize | F9 (anyone finalizes), F8 (refunds after the deadline) | |
| 10 | Refunds blocked or skimmed | F8 (exact, permissionless, liveness) | |
| 11 | Whitelists, tiers, early-bird bonuses, first-come hard caps | F3 (one price; pro-rata oversubscription) | |
| 12 | Pool seeded at a price that favours insiders | the opening-ratio check at Announce (F1 params), F6 | |
| 13 | Pool pre-created by someone at a bad price | nobody holds tokens before Finalize (F10, F12); creation and deposit are atomic | |
| 14 | Team allocation dumped at once | F12 (visible, capped, vested), or no team allocation (§10) | |
| 15 | Admin, pause, migrator or "emergency withdraw" functions | F10 and proposed F11 | The full v5 dispatcher proof includes F10 across all instructions, including Finalize and LockLp. F11 remains a separate proposal. |
| 16 | Program upgraded to a different build after launch | F2 (frozen, build match) | |
| 17 | Arithmetic errors in rounding or overflow | Proposed bytecode proofs for F3, F4, F6 and F8s | No bytecode proof in the v5 replay |
| 18 | Sniping at the open, bots in the same block | partly: atomic Finalize, opening at the presale price (§5) | ordering and MEV are out of scope |
| 19 | Price falls after launch | | **price risk is always out of scope** |
| 20 | Metadata swapped (name, image) after launch | | shown as a chain fact (update authority), not proven |
| 21 | An impostor token or program claiming to be a launch here | directory: launch rows come only from accounts owned by a listed program | the front end and the wallet are out of scope |
| 22 | The MCP or a front end builds a malicious transaction | §7.2: the agent decodes and simulates locally | key compromise is out of scope |
| 23 | Token-2022 or venue maintainers change their programs | | an assumption, stated (§2.4) |
| 24 | Rebase-style supply bugs, emission sniping | n/a to a presale; see §11 | |

## 10. Open questions for the owner

1. **Legal review (first).** A token presale is a token sale, and a launchpad that takes 5% of each raise is a party
   to it. Counsel should advise before mainnet on:
   - who may contribute (jurisdictions, any geo or KYC needs);
   - what launch pages may say;
   - the fee and the buyback;
   - the MCP building transactions for agents.

   This document gives no advice on it.
2. **Names.** The launchpad, the program, and the standard ("Fair Presale Standard" is a placeholder). They must be
   original.
3. **N, the notice.** `NOTICE` is a build constant: a minimum, so a launcher may announce earlier. Suggest
   3 days (about 648,000 slots). Also the window length limits, and `FINALIZE_WINDOW` (suggest 2 days).
4. **Caps.**
   - Is a soft cap required, and is there a minimum?
   - Is the hard cap pro rata with excess refunded (recommended), or first come?
   - Per-wallet limits are pointless without identity (one person, many wallets), so the recommendation is none.
5. **SOL only, or also USDC?** USDC has a freeze authority, and its issuer could freeze the purse or the pool.
   Recommend SOL only for v1.
6. **Claim schedule** for contributors' tokens: all at Finalize, or linear over a period fixed at Announce (it
   softens dumping at the open, and it is one more parameter).
7. **Team allocation.** Allowed or not? If allowed, then only under F12:
   - capped (e.g. ≤ 10% of supply);
   - vested linearly after Finalize, with no cliff before Finalize;
   - to a recipient fixed at Announce;
   - shown on the page.

   Recommend none in v1.
8. **Fee on refunds.** Recommend none.
9. **Fee details.** Is 5% of `used` (not of `raised`) right? Is the odd lamport to the buyback pot right? What are
   the treasury v2 buyback caps?
10. **Venues for v1.** Frozen Lean AMM and CPMM, as recommended? Who pays CPMM's creation fee (recommended: the bond)?
    What do the bond and `TIP` amount to?
11. **DAMM v2 position fees.** Leave them unclaimed for ever, or add a claim path to a fixed address (treasury,
    launcher)? A claim path is one more instruction to prove.
12. **Metadata.** Require metadata whose update authority is none at Announce (Token-2022 metadata extension: the
    program can check it), or only show it?

## 11. Later protocols (after the presale)

Kept short. Each is a separate frozen program with its own standard slots, built from the reference farm
(`3njEVuKy…`, Farm Safety v1.4).

- **Emission farm for a new token.**
  - The reference farm with Claim paying by `tokenMintToSigned` (in the kit, with `MintToSpec`) instead of a
    transfer. The mint authority is the farm's PDA, checked at Open by a signed MintTo of 0.
  - Emission is minted only as claimed, so the supply is 0 until the first claim after `start`.
  - New slots:
    - announced with notice;
    - minted ≤ an explicit warm-up curve (four stages at R/8, R/4, R/2, then R; the curve is defined in the standard);
    - the supply cap;
    - no other mint path;
    - P1, P2, P4, P6 and P7 carried over.
  - Staking opens at announce and emission at `start`, so there is no race at the start.
  - The stake token's own mint authority is a premine in disguise (whoever can mint the stake token farms
    everything), so stake mints should come from a short list fixed in the build.
- **Weighted multi-pool emissions.** Several such farms share one mint. The pool set and weights are fixed at
  announce, and per-pool rates are computed once by `mulDiv64`, rounding down, so their sum is ≤ the total. There
  is no instruction to add a pool or change a weight: the old "owner adds a pool" and "migrator" paths do not exist.
- **Elastic supply.** On SPL, a rebase cannot rewrite holders' balances. Three options:
  - Token-2022 **Scaled UI Amount** (a multiplier whose authority is our PDA). Recommended: display-only, and raw
    balances are untouched.
  - Interest-bearing (rate-driven, display-only).
  - An internal share ledger (not composable with wallets or venues).

  The property that would have prevented the historical rebase bug, a rebase minting a large excess into a reserve,
  is **E1: a rebase step changes no token balance and no supply, only the multiplier, by a factor within [1−δ, 1+δ],
  at most once per interval**. Needed first: an UpdateMultiplier call in the kit (f64 bytes computed exactly from a
  dyadic integer), a price source (the Lean AMM has no time-weighted price today), and the honest note that a
  display-only rebase changes no one's share of anything.

</details>

## References

- [Program and instruction dispatch](LeanLaunch/Program.lean) and [cross-program calls](LeanLaunch/Calls.lean)
- [Fair Presale Standard](standard/FairPresale/Standard.lean), [slot theorems](LeanLaunch/Proofs/Slots.lean)
  and [SOL refund witness](LeanLaunch/Proofs/Witness.lean)
- [Build manifest](build/SHA256SUMS), [test log](build/test.log) and [mainnet v5 record](DEPLOY.md#49-v5-on-mainnet-2026-12-11)
- [Lean Launch](https://launch.leanclient.app) and [Lean Proofs](https://proofs.leanclient.app)
