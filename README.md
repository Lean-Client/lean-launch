# Lean Launch

[Open Lean Launch](https://launch.leanclient.app) · [Explore Lean Proofs](https://proofs.leanclient.app) · [Source on GitHub](https://github.com/Lean-Client/lean-launch)

Lean Launch is a Solana presale program written in Lean. It records a sale's terms before contributions open,
holds the token supply in a vault and settles contributions at one price. If a launch misses its target or
its deadline, contributors can recover their SOL.

**Mainnet v5 is frozen.** Each of the three venue builds has no upgrade authority. Mainnet takes SOL only.
There is no per-wallet cap. The **5% launch fee applies only to SOL accepted at finalization**.
The source proofs exclude `Finalize` and `LockLp`. See [proof coverage](#proof-coverage) for the exact scope.

| I want to | Start here |
| --- | --- |
| Read a launch's terms | [How a launch works](#how-a-launch-works) and [what to check](#what-to-check) |
| Verify a deployed program | [Replay v5](#replay-v5) and [deployment records](DEPLOY.md#49-v5-on-mainnet-2026-12-11) |
| Read the Lean statements | [Fair Presale Standard](standard/FairPresale/Standard.lean) and [proofs](LeanLaunch/Proofs/Slots.lean) |
| Build a client | [Interface guide](web/INTERFACE.md), [JavaScript helpers](web/launch.js) and [tests](#developer-checks) |
| Follow the design decisions | [v5 design and review history](DESIGN.md) |

## How a launch works

1. **Announce.** The launcher deposits the full token supply and fixes the allocations, caps, window,
   venue, pool fees and liquidity terms. Mainnet gives at least one day's notice. The window must start
   within 30 days and last at most 30 days. The finalization deadline is two days after the scheduled end.
2. **Contribute.** The minimum request is 0.01 SOL. The launch chooses one of two ways to handle its
   hard cap. Under **pro rata**, contributions continue until the end and each receipt gets its share of
   the excess back at claim. Under **stop at cap**, the last contribution takes only the remaining room.
   Once full, the launch can finalize immediately. Both caps apply to the whole launch.
3. **Finalize.** Anyone can submit this instruction before the deadline once the soft cap is met and the
   window has ended or a stop-at-cap launch is full. The program takes the fee and supplies liquidity at
   the sale price, subject to integer rounding. A launch may direct some of the proceeds to a named protocol.
4. **Claim or refund.** After finalization, a claim pays the contributor tokens and any excess SOL.
   If the soft cap is missed at the end or the deadline passes without finalization, the receipt becomes
   refundable in full. Anyone can submit the claim or refund. The payment goes to the recorded contributor.

For example, suppose a pro rata launch collects 120 SOL against a 100 SOL hard cap and finalizes.
It uses 100 SOL, charges 5 SOL and leaves 20 SOL for contributors to claim back. A 12 SOL receipt
gets one tenth of the presale tokens and 2 SOL back, subject to rounding.

## What to check

Check the launch address, mint and venue against the [program IDs](web/INTERFACE.md#1-programs-and-builds).
Read the allocation table, pool share and liquidity destination before contributing.

- **Supply.** Up to six entries divide the supply among buyers, the pool, the team and an optional protocol.
  Buyers receive at least 1,000,000 base units and the pool at least 10,000. The team may receive at most 10%,
  vested linearly over 182.5 days from finalization.
- **Proceeds.** The fee is `⌊min(raised, hard) / 20⌋` lamports. Two owner-controlled addresses receive it.
  The treasury receives half rounded down and the buyback address receives the remainder. Up to 16 lamports
  left by the venue also go to the buyback address. Without a protocol, all proceeds after the fee go to the pool.
- **Protocol.** With a protocol the pool share can be as low as one basis point, leaving up to 94.99% of
  accepted SOL for the protocol before rounding. It can also receive tokens and mint authority. The program
  checks the protocol's frozen status and SHA-256 at Announce and Finalize. Review what that code can do with
  the funds and mint authority separately.
- **Liquidity.** Check whether the liquidity provider (LP) tokens or position can be withdrawn and who
  receives trading fees. A recorded destination can receive unlocked liquidity on any venue.

| Venue | Alternatives at launch | When the LP terms take effect |
| --- | --- | --- |
| Frozen Lean AMM copy | Burn LP tokens or send them unlocked | `Finalize` |
| Raydium CPMM | Lock permanently and deliver fee rights, or send LP tokens unlocked | Separate `LockLp` instruction after `Finalize`. Check `lpDone` |
| Meteora DAMM v2 | Lock permanently or leave unlocked, then send the position NFT | `Finalize` |

The launch program has no admin pause or parameter setter. Its checks do not establish a token's value,
market liquidity, metadata accuracy, a protocol's future actions or the behavior of external programs.
Raydium CPMM, Meteora DAMM v2 and Token-2022 are upgradeable. A bot can finalize and buy in one transaction.
For devnet USDC launches, a freeze on the quote vault or recipient account can block settlement.
Seek legal advice before organizing a token sale.

## Replay v5

The [deployment record at `52ba784`](https://github.com/Lean-Client/lean-launch/commit/52ba78467ac524a54af55450ccb07c3bff165318)
identifies the frozen mainnet programs. Use [`2fe9969`](https://github.com/Lean-Client/lean-launch/commit/2fe9969b2af6085ac8b7cfc7d5bf7e39bf8f6475)
to replay the proofs. It updates the proofs and standard for the **same program source and builds**.

Use Git, GNU Make, GNU coreutils, Elan with Lean 4.36.0 from [lean-toolchain](lean-toolchain), and
the Solana CLI for the read-only chain comparison. Lake resolves the pinned dependencies on first build.
The default [build wrapper](scripts/run.sh) uses a systemd user session, four Lean threads, a 32 GiB
memory limit and a large stack. On a host without a systemd user session, set `export RUN=''`,
`export LEAN_NUM_THREADS=4` and `ulimit -s 1048576` in your shell before running Make.

### 1. Check the build

Start from a fresh checkout. Preserve the recorded checksums and test log.

```sh
git -C . clone --no-checkout https://github.com/Lean-Client/lean-launch.git
git -C lean-launch checkout --detach 2fe9969b2af6085ac8b7cfc7d5bf7e39bf8f6475
cd lean-launch
make check-built
```

If you unpacked the historical commit from an archive, Make can treat all six binaries as current before
Lake has compiled the program module. If the pinned check reports `unknown module prefix 'LeanLaunch'`,
run `make check-built -W lakefile.toml` to force the missing build step. This uses the same source,
checksums and test log. Stop on any checksum or byte mismatch.

This checks all six builds against [SHA256SUMS](build/SHA256SUMS), recompiles each entry point, compares
the bytes and matches each hash to the passing [LiteSVM log](build/test.log). It reads the recorded test run.
For a fresh run, see [developer checks](#developer-checks).

### 2. Compare the deployed bytes

Choose the venue that owns the launch. Run the following in the same checkout. For another venue, change
both `venue` and `program` to the corresponding row. Check that the program has no upgrade authority.
A successful `cmp` exits with status zero and prints nothing. Stop if the authority or bytes differ.

| Venue | `venue` | Mainnet v5 program ID | Bytes |
| --- | --- | --- | ---: |
| Lean AMM | `amm` | `FgaGBnR2mw3Yjqifmb78JXBpDXHH2FkxbCxutHBdx44N` | 61,504 |
| Raydium CPMM | `cpmm` | `Hg6wmthzWZcsZAK2iq4kRSxYxVKLpyCgQGsfhbd3XLgd` | 66,944 |
| Meteora DAMM v2 | `damm` | `C6ajA8V37cYSuDwxaiegExSAZ5CZNghs2ToXQwDLYFsj` | 64,224 |

```sh
venue=amm
program=FgaGBnR2mw3Yjqifmb78JXBpDXHH2FkxbCxutHBdx44N
solana program show -u mainnet-beta "$program"
dump_dir=$(mktemp -d)
solana program dump -u mainnet-beta "$program" "$dump_dir/$venue.so" &&
  cmp "build/lean_launch_$venue.so" "$dump_dir/$venue.so"
```

[DEPLOY §4.9](DEPLOY.md#49-v5-on-mainnet-2026-12-11) records the SHA-256 hashes, deployment signatures and
frozen lookup table. Earlier sections cover older programs and deployment procedures.

### 3. Replay the Lean proofs

```sh
make proofs
```

This checks the standard, theorem files and witness. [Axioms.lean](scripts/Axioms.lean) prints the
dependencies of selected theorems. The replay at `2fe9969` reports only `propext`, `Classical.choice`
and `Quot.sound`. An unexpected dependency such as `sorryAx` needs investigation.

## Proof coverage

The [Fair Presale Standard](standard/FairPresale/Standard.lean) defines properties of the Lean source on
parsed accounts. [Slots.lean](LeanLaunch/Proofs/Slots.lean) proves properties for `dispatchNF`, which
rejects **Finalize (4) and LockLp (11)**. The reviewed paths cover Announce, Contribute, Claim, Refund,
Reclaim and TeamClaim. [Live.lean](LeanLaunch/Proofs/Live.lean) proves a separate SOL refund theorem
for the full `dispatch`.

| Property | Scope at `2fe9969` |
| --- | --- |
| F1, F5, `announce_terms` | Notice, fixed terms, supply allocation and recording the pool and LP terms on the covered instructions |
| F3, F12 | Claim formulas, recipient accounts and team vesting on those instructions |
| F8a, F8b, F8h | Per-step accounting, changes to receipts and counters, and preserving `raised ≤ hard` in stop-at-cap mode |
| F10, H2, C1 | Reclaim conditions, token coverage and vault custody on the covered instructions |
| F8r | A correctly formed, eligible SOL refund succeeds and pays the receipt owner under the theorem's assumptions |
| F4, F6, F7amm, F7cpmm, F7damm, F8f, H1 | The restricted dispatcher cannot execute the relevant steps. These statements give no proof of fee transfers, pool funding, LP disposition, finalization counters or protocol handover in v5 |
| F2, F9 | Deployment identity is a chain check. Finalization liveness remains unproved |

The source model assumes a valid runtime layout (`Laid`) and Agave's constraints on changes by called
programs (`OwnedKept`). Interpreting custody across steps also relies on the runtime's signing rules and
accounts outside a step staying unchanged. F8r requires valid writable accounts, sufficient funds, counters
covering the refund, at least one open receipt and room for the credit. The theorem does not establish the
open-receipt count across every sequence. [Witness.lean](LeanLaunch/Proofs/Witness.lean) evaluates one
SOL refund through Lean's kernel.

The byte comparison establishes build identity. The proofs do not cover compilation to sBPF, entrypoint
account parsing, external programs or general transaction liveness. The older `Finalize*.lean` files under
[Proofs/Ix](LeanLaunch/Proofs/Ix/) belong to v4 and are outside the v5 proof build.

## Developer checks

[Program.lean](LeanLaunch/Program.lean) defines the records, instructions and venue paths.
[Calls.lean](LeanLaunch/Calls.lean) implements cross-program calls, hashing and address derivation.
The [interface guide](web/INTERFACE.md) maps the 744-byte launch and 80-byte receipt to
[launch.js](web/launch.js). To check the JavaScript helpers against the committed fixtures, use Node.js
and npm from the repository root.

```sh
npm install --prefix web
make web-test
```

For program work, `make` builds devnet and LiteSVM variants. `make mainnet` builds the mainnet files
locally. Both use lean-solana-kit v0.2.0 and lean-svm for sBPF v3. Devnet supports SOL and USDC, gives
60 seconds of notice and allows ten minutes to finalize after the window. The `*_main_test.so` and
`*_test.so` variants are for LiteSVM only.

Use a separate checkout for `make test`, which rewrites `build/test.log`. It needs Rust and Cargo,
the [test fixtures](tests/programs/) and a Solana CLI with read access to mainnet to fetch any missing
venue fixtures. Set `SOLANA` to the CLI path and `RPC` to the mainnet endpoint for that target.
The [Makefile](Makefile) lists the programs it reads. The test harness uses the
[recorded cluster features](tests/features.txt).

The [recorded run](build/test.log) reports **1,398 checks passed, 0 failed**. Coverage includes

- [v5 tests](tests/src/v5.rs) for both fill modes, CPMM tiers, locking or sending LP after another deposit,
  DAMM v2 fee schedules and fee collection after swaps.
- [Instruction tests](tests/src/main.rs) for pro rata claims, exact refunds, vesting, token metadata,
  protocol handover and rejection of USDC by mainnet builds. The recorded 1 MiB protocol cases used
  541,643 compute units on the Lean AMM, 772,610 on CPMM and 670,561 on DAMM v2.
- [First](tests/src/redteam.rs), [second](tests/src/redteam2.rs) and [third](tests/src/redteam3.rs)
  review cases for substituted token programs, vault delegates, venue rounding and fee recipients.
- A 20,000-step simulation across 751 launches that checked coverage of amounts owed after each step.
