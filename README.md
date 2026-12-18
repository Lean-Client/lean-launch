# Lean Launch

**[Create a Fair Launch](https://leanclient.app/presales/new)** · [Review a sale](REVIEW.md) · [Build a client](web/INTERFACE.md) · [Explore Lean Proofs](https://proofs.leanclient.app)

Lean Launch is a set of Solana programs written in Lean. A creator announces the terms and deposits the tokens. Contributors pay one sale price in the selected currency. If the launch misses its target or settlement deadline, contributors can request a refund in the original currency.

## Planning a Fair Launch

- **Raise currency.** Choose SOL, USDC or [another SPL mint](QUOTE.md) on all four venues. Lean AMM v2 also accepts plain and metadata-only Token-2022 mints and has a [separate release for transfer fees and hooks](EXTENDED-QUOTE.md). Check the full mint address and any freeze authority. Liquidity, fees and refunds use the selected currency.
- **Opening time.** The [instant programs](INSTANT.md) let a sale open when Announce executes or at a scheduled time up to 30 days ahead. The funding window lasts 24 hours to 30 days. Immediate launches have no pre-opening cancellation period.
- **Participation.** Choose a soft cap, hard cap and wallet limit. Pro-rata sales accept deposits through the window. First-come sales stop taking deposits at the hard cap, which can happen well before the close. On the instant and quote programs, settlement waits for the close in either case.
- **Allocation.** [Choose the token split](SPLIT.md) between contributors and liquidity. [Compare prices at both caps](https://leanclient.app/presales/new#price). The opening pool price can differ from what contributors pay. The 5% launch fee comes from the accepted raise.
- **Pool.** Review [Lean AMM v2 creator settings](CREATOR.md), [Raydium CPMM and Meteora DAMM v2](SCHEDULED.md) or [Meteora DLMM](DLMM.md). Check fees, token permissions, who can withdraw liquidity and how external program upgrades affect settlement. Anyone can submit the settlement transaction when eligible.

Each sale keeps the timing, venue and wallet rules of the program that owns its account. [Identify the release](INSTANT.md#release-selection) before building an instruction. Older first-come sales on v5 and the [original wallet-limit programs](CAPPED.md) can settle early when full.

## Original v5 release

**Mainnet v5 is frozen.** Each of the three venue builds has no upgrade authority. The original v5 mainnet programs take SOL only.
The original v5 programs have no per-wallet cap. Their **5% launch fee applies only to SOL accepted at finalization**.
The [source proofs](#proof-coverage) include `Finalize` and `LockLp`. They track launch records by
address across instructions, including why CPMM LP completion can succeed only once.

| I want to | Start here |
| --- | --- |
| Read a launch's terms | [How a launch works](#how-a-launch-works) and [what to check](#what-to-check) |
| Verify a deployed program | [Replay by sale address](REVIEW.md) or [replay v5](#replay-v5) |
| Read the Lean statements | [Fair Presale Standard](standard/FairPresale/Standard.lean) and [proofs](LeanLaunch/Proofs/Ix/V5History.lean) |
| Build a client | [Interface guide](web/INTERFACE.md), [JavaScript helpers](web/launch.js) and [tests](#developer-checks) |
| Follow the design decisions | [v5 design and review history](DESIGN.md) |

## How a launch works

This section describes the original v5 SOL release. For immediate openings, use the [timing guide](INSTANT.md).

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

For one mainnet sale, ask Lean MCP to run `review_fair_launch`. [Reproduce the build and the applicable Lean proofs locally](REVIEW.md) using only public addresses.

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
identifies the frozen mainnet programs. Use [`5728a7a`](https://github.com/Lean-Client/lean-launch/commit/5728a7aa479b0895e82adfc83d286be288858d75)
to replay the dispatcher and history proofs. The proof pin uses the **same program source and builds**.

Use Git, GNU Make, GNU coreutils, Elan with Lean 4.36.0 from [lean-toolchain](lean-toolchain), and
the Solana CLI for the read-only chain comparison. Lake resolves the pinned dependencies on first build.
The default [build wrapper](scripts/run.sh) uses a systemd user session, four Lean threads, a 32 GiB
memory limit and a large stack. On a host without a systemd user session, set `export RUN=''`,
`export LEAN_NUM_THREADS=4` and `ulimit -s 1048576` in your shell before running Make.

### 1. Check the build

Start from a fresh checkout. Preserve the recorded checksums and test log.

```sh
git -C . clone --no-checkout https://github.com/Lean-Client/lean-launch.git
git -C lean-launch checkout --detach 5728a7aa479b0895e82adfc83d286be288858d75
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
dependencies of selected theorems. The replay at `5728a7a` reports only `propext`, `Classical.choice`
and `Quot.sound`. An unexpected dependency such as `sorryAx` needs investigation.

## Proof coverage

This section describes the original v5 programs. For the capped family, see the
[separate replay and scope](CAPPED.md#what-the-capped-proofs-cover), including the
312-byte announcement, wallet limits and settlement across capped launch histories.

The [Fair Presale Standard](standard/FairPresale/Standard.lean) defines properties of the Lean source
on parsed accounts. The proofs cover the actual dispatcher, including **Finalize (4)** and **LockLp (11)**.
They describe what holds when an instruction succeeds.

| Property | What the proof checks |
| --- | --- |
| F1, F5, `announce_terms` | Notice, fixed terms, supply allocation and recording the pool and LP terms |
| F3, F10, F12 | Claim formulas, recipient accounts, reclaim conditions and team vesting |
| F4, F6 | Fee split and recipients, token and quote debits, and quote funding at the venue pool within the permitted rounding bounds |
| F8a, F8b, F8f, F8h, H2 | Per-step accounting, receipts, finalization counters, token coverage and preservation of `raised ≤ hard` in stop-at-cap mode |
| F7amm, F7damm | Lean AMM burn or transfer of the full LP supply, and DAMM position liquidity and NFT ownership |
| F7cpmm | LP held by the authority after Finalize, then locked or transferred with the exact balance increase at LockLp. Completion can succeed only once per launch address. |
| H1 | Protocol code hash, frozen status, allocations and mint authority handover under the recorded terms |
| C1 | Vault custody, with the account-list condition below for LockLp |
| F8r | A properly formed, eligible SOL refund succeeds and pays the receipt owner under its own preconditions |
| F2, F9 | Deployment identity needs a chain check. Finalization liveness remains open. |

### What a launch history establishes

[The dispatcher](LeanLaunch/Proofs/Ix/V5Run.lean) proves twelve properties across all six builds.
[The individual LP proofs](LeanLaunch/Proofs/Ix/V5Standard.lean) also cover Lean AMM and DAMM v2
without needing a history. On arbitrary account data, the CPMM and protocol handover proofs require
three checks on the stored bytes.

[The history proof](LeanLaunch/Proofs/Ix/V5History.lean) establishes all three checks. It starts with
no launch records, runs successful v5 instructions for one fixed build and program ID, and requires
each input to supply the latest launch record for its account address.

- Announce clears the legacy LP mode byte and excludes burn mode on CPMM. Later instructions preserve
  those choices. This supplies the stored terms needed for **H1** and **F7cpmm**.
- The CPMM completion flag is zero at Finalize. Once LockLp succeeds, that address cannot complete
  LockLp again, even after intervening instructions or changes in account order.

**One account-list check remains for C1.** When calling LockLp, exclude the external sale vault
and, for a USDC sale, the external quote vault. LockLp uses the pool and LP vaults. A launch's
history cannot determine which other accounts a caller supplies. The [SDK](web/launch.js),
website and MCP check the LockLp account list before constructing a transaction. Other clients
must check this instruction too. Finalize may use the original vaults in the same transaction. See the
[model and exact theorem names](DESIGN.md#launch-histories).

The source model assumes a valid runtime layout (`Laid`) and Agave's constraints on changes by called
programs (`OwnedKept`). Interpreting custody across steps also relies on the runtime's signing rules and
accounts outside a step staying unchanged. F8r requires valid writable accounts, sufficient funds, counters
covering the refund, at least one open receipt and room for the credit. The theorem does not establish the
open-receipt count across every sequence. [Witness.lean](LeanLaunch/Proofs/Witness.lean) evaluates one
SOL refund through Lean's kernel.

[RefundHistory.lean](LeanLaunch/Proofs/RefundHistory.lean) models one SOL launch from an empty receipt
book. Deposits, top-ups and refunds in arbitrary order preserve unique receipt keys, the open count,
outstanding principal and its backing. External credits are allowed. Given loaded records matching that
book, `refund_of_history` derives the balance and counter premises of F8r and applies the v5 dispatcher
theorem. This leaves the connection from every possible runtime history to the modeled transitions,
eligibility, valid account layout, credit headroom and transaction inclusion as separate obligations.

The byte comparison establishes build identity. The proofs do not cover compilation to sBPF, entrypoint
account parsing, external programs or general transaction liveness. [LeanLaunch.lean](LeanLaunch.lean)
lists the proof imports for this replay.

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
