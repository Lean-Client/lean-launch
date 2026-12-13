# Per-wallet presale limit

[Scheduled Fair Launch](SCHEDULED.md) adds three wallet-limit programs with SOL and USDC support. These use the same receipt derivation and limit accounting. A full sale waits until the scheduled close to finalize. The original capped releases below keep their own timing and proof scope.

## Release status

The [devnet rehearsal](#devnet-records-2026-12-13) used separate test builds. The three
frozen mainnet v5 programs continue to accept multiple independent receipts. Their source,
recorded hashes and proof scope are separate. A client must have
a separate program ID, executable size and hash for each capped venue
before it offers a wallet-limited sale. If any check fails, stop before
minting or announcing. Never drop the creator's limit.

Use `check_programs` on [Lean MCP](https://leanclient.app/agents) to identify a release.
For a capped sale, check that the program for your venue has `wallet_caps`,
`frozen` and `bytes_match_build` set to true. Match its program address to the
owner of the presale account. If the venue has no such entry, keep the sale in preview.

## Mainnet programs

On 2026-12-13 all three per-wallet programs were deployed and frozen. Each executable
matched its [recorded SHA-256](build/CAPPED-SHA256SUMS) at finalized slot 480879218.
All three have no upgrade authority. The Lean AMM venue uses the original frozen
presale pool program. It does not seed a Lean AMM v2 pool.

| Venue | Mainnet program | Bytes | Deployment slot | Upgrade authority removed |
| --- | --- | ---: | ---: | ---: |
| Lean AMM | [`3dpY9YvXzBcJSJyd5WVVZTuGb62JAx8jrzeEXh5gjzsx`](https://explorer.solana.com/address/3dpY9YvXzBcJSJyd5WVVZTuGb62JAx8jrzeEXh5gjzsx) | 60,400 | [480878791](https://explorer.solana.com/tx/2XhSu7X4LzSDb6SbyMb5Pe4nKhmRiffJ1Sthg9DGL2uDmU5cw4s6ogJ2Gs2WxPdSzrKMw8escXKdzjJSykiDU1WR) | [480878795](https://explorer.solana.com/tx/PLXuhPgPGepEF7shs8dTHkPvW7kr3W4UEptyWXojECXRRd9kppmvUvaqwaYx7X3h6t4nGbF8XezaQq8D14LuB2t) |
| Raydium CPMM | [`8tuBuzJUJmZJoio3ABmb72hK3BqtiVwoVkZbaADjWQZk`](https://explorer.solana.com/address/8tuBuzJUJmZJoio3ABmb72hK3BqtiVwoVkZbaADjWQZk) | 65,832 | [480878878](https://explorer.solana.com/tx/3xJZGhLYZ4ahwMByD4ZS1Xh1P5ZzbqjzdUZKZPG6fRdTrKNvUCwXnptZAKZY9mqVKGmDMYv4Yjy7HpaRSDiq3j43) | [480878881](https://explorer.solana.com/tx/5SUrL4cdX2WL5YVdyJmDe7Q3xtuQpxYRVExvGnYKBELjJSwB1su2d77yfh3Hn6ob3f31rF9F5LDytckL9wpp16xH) |
| Meteora DAMM v2 | [`DgQE5a31dfH57LTQhQQqRSfbTtoeCdmGPw3cWPXBiQL7`](https://explorer.solana.com/address/DgQE5a31dfH57LTQhQQqRSfbTtoeCdmGPw3cWPXBiQL7) | 63,120 | [480879085](https://explorer.solana.com/tx/zBvTNwSChiWZqjF3L7zfXqK6x3X24RwPAGXfeDD4pijMtCZm6YbM8eC2Dpjr3GkeP1H6Vvn1SjWzYixdFQvhwv1) | [480879089](https://explorer.solana.com/tx/2Z1HaaP6bvodXrwrArFNHDCpNgGpd81HqBDGrGiPtrVWroGyTn3XaKv2dsZ7i1Yih2NCbHHU4GH2eLhhdRykFint) |

The loader recorded deployment and authority removal in separate transactions. The last column links the instruction that set the upgrade authority to none for each program data account.

To reproduce the mainnet checks, start from a fresh checkout of this repository. Use the
mainnet cluster and your own RPC for the Solana CLI. The three dumps below are public program bytes.
The checks stop at the first mismatch.

```sh
set -eu
git -C . checkout --detach 3c52029cf1d559b90bc4f4bd186dff4fc678d1c4
make check-capped-built
tmp=$(mktemp -d)
solana program dump 3dpY9YvXzBcJSJyd5WVVZTuGb62JAx8jrzeEXh5gjzsx "$tmp/amm.so"
cmp build/lean_launch_amm_capped.so "$tmp/amm.so"
solana program dump 8tuBuzJUJmZJoio3ABmb72hK3BqtiVwoVkZbaADjWQZk "$tmp/cpmm.so"
cmp build/lean_launch_cpmm_capped.so "$tmp/cpmm.so"
solana program dump DgQE5a31dfH57LTQhQQqRSfbTtoeCdmGPw3cWPXBiQL7 "$tmp/damm.so"
cmp build/lean_launch_damm_capped.so "$tmp/damm.so"
make capped-proofs
```

The proof revision above includes the extended settlement checks. Its program source and
six executable hashes are unchanged from deployment revision `d52ce35`. The earlier replay
at that revision covers the original deposit helpers. In Lean MCP, request `replay_proofs`
with `family` set to `wallet_caps` and check the revision against the one above.
The default family covers the original v5 programs.

## What a cap means

A 0.5 SOL cap limits the total deposited by one contributing wallet into
one sale. Two deposits of 0.3 and 0.2 SOL exhaust it. A later pro-rata
refund does not reopen the window. Different wallets can belong to one
person. Each wallet has its own allowance.

For a 10 SOL hard cap and a 0.5 SOL wallet limit, the sale needs at least
20 wallets to fill. If the accepted raise is 10 SOL, the platform fee is
0.5 SOL. No sale tokens are taken as a platform fee. With the standard
pool split, 9.5 SOL goes toward liquidity, subject to venue rounding.
The team allocation, any explicitly pinned protocol share and token
rounding are distinct from the fee.

## Program interface

The implementation lives in `LeanLaunch/Capped.lean`. It reuses the v5
handlers for settlement and the venue-specific pool and LP actions. Each
build has exactly one venue. The mainnet variants accept SOL. Devnet and
test configurations also exercise USDC.

* Announce uses the [v5 layout](web/INTERFACE.md) followed by a little-endian
  u64 at byte 304. The total length is 312 bytes. The cap must lie between
  the minimum contribution and the hard cap, inclusive. An uncapped
  announcement is 304 bytes and goes to v5.
* The launch stays 744 bytes. Offsets 356 and 372 hold the low and high
  u32 halves in existing allocation padding. Read both before displaying
  terms. A client checks the program identity as well as the layout.
* A receipt stays 80 bytes. The seed has one ASCII byte per launch key
  byte, `48 + (byte & 63)`. The address is
  `PublicKey.createWithSeed(contributor, seed, launchProgram)`. The
  contributor signs. The receipt itself never needs a private key.
* On first use, transfer just the rent shortfall and run AllocateWithSeed
  before Contribute in the same transaction. A prefunded empty System
  account requires only the missing lamports. Subsequent deposits reuse
  the same receipt. Claim and Refund return its rent to the contributor.
* For strict fill the program first limits the accepted amount to the sale
  space remaining. For pro-rata fill it takes the request as given. The
  accepted amount must fit the wallet allowance or the instruction fails
  with error 23. A subminimum request is allowed only to fill the exact
  remaining allowance. Arithmetic is in base units.

The client helpers are `walletSeed`, `walletReceipt`, `prepareWalletReceipt`,
`contribution` and `announce` in `web/launch.js`. Always re-read the
receipt and sale after a competing deposit or an expired transaction.

## Reproduce locally

Run from the repository root with the pinned Lean toolchain and the
existing Rust and venue fixtures.

```sh
make check-built
make check-capped-built
make capped-proofs
make capped-test
node scripts/test-capped-devnet.mjs
make web-test
```

`check-built` checks v5 against `build/SHA256SUMS`. The separate
`check-capped-built` target verifies the full list in
`build/CAPPED-SHA256SUMS` and recompiles all six capped entry points
into a temporary directory for byte comparison. Test-only builds stay
out of both lists.

## What the capped proofs cover

A successful capped announcement fixes a limit for that sale. The limit remains the same
when contributors deposit, the sale finalizes, users claim tokens or receive refunds,
and the venue processes the LP position. The proof follows the launch by address, even
when later instructions reorder accounts or omit the launch.

| Question | Source result |
| --- | --- |
| Can the capped program accept a legacy 304-byte announcement? | [`dispatch_outcome`](LeanLaunch/Proofs/CappedFunding.lean) requires 312 bytes for either currency and checks the appended limit against the minimum and hard cap. Credits require 9 bytes. |
| Could writing the limit change the allocations? | [`writeCap_table`](LeanLaunch/Proofs/CappedSettlement.lean) shows the two writes preserve the standard's token allocation totals for every kind. [`announced_limit`](LeanLaunch/Proofs/CappedHistory.lean) binds the initial request to all later launch records. |
| What is charged? | [`creditSol_frame` and `creditUsdc_frame`](LeanLaunch/Proofs/Capped.lean) trace the signer, seeded receipt, prior amount, accepted fill, cumulative amount on the receipt, amount raised and actual transfer. The gross credit fits the stored allowance. |
| What happens at settlement? | [`Settled.verified`](LeanLaunch/Proofs/CappedSettlement.lean) covers successful parsed instructions 4–11. The applicable [standard properties](README.md#proof-coverage) cover fees, venue funding, claims, refund accounting, reclaim and vesting. |
| Who gets the LP? | [`trace_slots`](LeanLaunch/Proofs/CappedHistory.lean) covers venue-specific LP handling, protocol handover and custody under the conditions below. `trace_lock_once` rules out a second successful CPMM LockLp for the same launch. |
| Will an eligible refund go through? | [`refundSol_live`](LeanLaunch/Proofs/CappedSettlement.lean) proves SOL refund success, payment to the receipt owner including rent, and receipt closure. It requires a valid open receipt, writable accounts, refund timing, sufficient funds and counters, and room for the credit. |

### Assumptions and limits

* [`entrypoints_eq`](LeanLaunch/Proofs/CappedSettlement.lean) compares the actual six capped
  Lean entry points with their v5 counterparts after instruction parsing succeeds and selects
  a tag from 4 through 11. Their results agree on the **same input and machine state**,
  including account-walk failures. This comparison excludes tags 0–3 and unknown tags.
* The property proofs operate on parsed accounts under `Laid` and the runtime ownership
  rules in `OwnedKept`. The correspondence between raw account parsing and the parsed list
  remains a test boundary. The source proofs do not establish compiler correctness or
  equivalence to deployed bytecode. Compare the executable bytes separately.
* A history starts with no launch records and uses one fixed capped build and program ID.
  Each successful parsed step loads the latest 744-byte launch record for every included
  address. This discharges the LP mode and completion assumptions for F7 and H1. The
  history tracks launch data only. Receipt continuity, aggregate solvency across all
  transactions and the identity of people behind wallets are outside that model.
* For **LockLp only**, C1 requires that its foreign accounts exclude the original sale
  vault and any USDC quote vault. Check the account list when building that instruction.
  The one-time completion theorem is independent of this condition.
* The funding proofs address cap enforcement and record preservation. The full set of
  per-step settlement properties applies to tags 4–11. Finalization liveness and USDC
  refund liveness remain open.

At the pinned revision, `make capped-proofs` checks 254 theorem declarations, including
48 named results, across [four proof modules](scripts/check-capped-proofs.sh). It checks
transitive dependencies against `propext`, `Classical.choice` and `Quot.sound`, prints
the axioms for six key results, checks opcode boundaries and legacy-length rejection,
and runs the parsed SOL refund against the standard's concrete witness.

### Runtime tests

The local LiteSVM tests cover all three venues, receipt setup, top-ups,
limits, fee and refund accounting, profile bytes and ordinary v5
compatibility. The devnet CPMM test stops before the venue CPI because
the local Raydium fixture has the mainnet identity. The separate devnet
rehearsal exercises the real venue CPI.

## Rehearse on devnet

`node scripts/test-capped-devnet.mjs` runs offline. It exercises cluster,
program and fee checks, seeded receipt instructions and transaction sizes.

The following commands send **devnet transactions** and consume devnet SOL.
Use the devnet payer and environment described in [DEPLOY.md](DEPLOY.md).
Set `VENUE` to `amm`, `cpmm` or `damm` and `PROGRAM` to the corresponding
capped devnet program. Run one scenario at a time.

```sh
node scripts/e2e-devnet.mjs "capped-${VENUE}=${PROGRAM}"
node scripts/e2e-devnet.mjs "capped-refund-${VENUE}=${PROGRAM}"
```

Before minting, the runner checks the devnet genesis hash, payer, loader,
ProgramData address, executable bytes, upgrade authority, venue and frozen
lookup table. Each scenario creates a new test sale with a 0.03 SOL limit.
The first wallet contributes 0.01 SOL and adds 0.02 SOL to its existing
receipt. A further funded 0.01 SOL deposit must return error 23 during
simulation. The second wallet contributes 0.02 SOL independently.

The success case uses a 0.04 SOL hard cap and checks the pro-rata excess,
fee split, LP destination and claims. The refund case misses its 0.06 SOL
soft cap and checks both refunds and token recovery. Devnet CPMM charges a
1 SOL pool fee and the finalizer temporarily lends 1.2 SOL. Keep the public
signatures printed by the runner for reconciliation. After an interruption,
check the existing sale and signatures before starting another run.

### Devnet records, 2026-12-13

These are test deployments. Each matches its entry in
[the capped checksums](build/CAPPED-SHA256SUMS). The devnet deployer retains
upgrade authority. The website requires a frozen program and pinned bytes
before enabling a capped sale.

| Venue | Devnet program | Bytes | Soft cap met | Soft cap missed |
| --- | --- | ---: | --- | --- |
| Lean AMM | [`4zVjC5y2gbwCwyHGy4kJGDukTEESamkP32VuMpjmn1iS`](https://explorer.solana.com/address/4zVjC5y2gbwCwyHGy4kJGDukTEESamkP32VuMpjmn1iS?cluster=devnet) | 64800 | [Claims](https://explorer.solana.com/address/4G1ZXsDarffFr5S5zVjr62suuYNh1HuGhiPB3bkUqM44?cluster=devnet) | [Refunds](https://explorer.solana.com/address/FA7dQzr3XpTf2JPZxkNgopg3VRztcFxm6YFkurtCSg86?cluster=devnet) |
| Meteora DAMM v2 | [`GcjWPtSBpLWBph5GFQpapMBezkcbRC8YcJLQpGyyKkT2`](https://explorer.solana.com/address/GcjWPtSBpLWBph5GFQpapMBezkcbRC8YcJLQpGyyKkT2?cluster=devnet) | 67520 | [Claims](https://explorer.solana.com/address/EJYx5zoXf4MRGNHap7G5i8C4jtihKHquSfMLeAF7nzNX?cluster=devnet) | [Refunds](https://explorer.solana.com/address/AzyYRhw36JdpPCUWaZ7PBYzN4GwPMDj28YwDN7xYDpa3?cluster=devnet) |
| Raydium CPMM | [`E98hfKoLumrvvVwJjdnCs3iKJRkTbJgtsd1JaquS9EqN`](https://explorer.solana.com/address/E98hfKoLumrvvVwJjdnCs3iKJRkTbJgtsd1JaquS9EqN?cluster=devnet) | 70488 | [Claims](https://explorer.solana.com/address/93Wn3aUngX8pk4JkEtJVXd72MZJkCm8gFyvruZbFU2BR?cluster=devnet) | [Refunds](https://explorer.solana.com/address/hmVAQ3XXHwNgPbpddsbxxkKPnc2mmPp6veJcp2tkS1U?cluster=devnet) |

All six test sales collected 0.05 devnet SOL across two receipts. Each
successful sale used 0.04 SOL, charged 0.002 SOL in fees and returned
0.01 SOL to contributors. Each failed sale returned all 0.05 SOL. Every
sale ended with zero open receipts. The devnet tests exercised Raydium
Finalize and LockLp with the devnet CPMM and locking programs.

The first Raydium run stopped on a payer balance comparison after Finalize
and LockLp. Another transaction had used the same payer. We checked the
landed transaction’s pre and post balances, pool and LP accounts, then
completed the outstanding claims. The runner now compares the payer’s
balance at that transaction boundary.
