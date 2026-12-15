# Fair Launch opening times

The `instant` family lets a creator open contributions as soon as the announcement executes or choose a time up to 30 days ahead. In both modes the scheduled contribution window lasts **at least 24 hours and at most 30 days**. The announcement fixes the closing time.

For example, if a one-day immediate launch lands on Monday at 10:15 UTC, its close is Tuesday at 10:15 UTC. If the soft cap is met, anyone can submit Finalize from that moment until Thursday at 10:15 UTC, exclusive. A transaction must execute to create the pool.

## Before announcing

- **Immediate opening** uses the Solana Clock timestamp when Announce executes. Time spent reviewing and signing leaves the whole requested duration available. There is no pre-opening cancellation period.
- **Scheduled opening** uses absolute UTC timestamps. The creator can cancel before the start. If the opening time has passed by execution, Announce fails. Allow time to sign and submit.
- **First come** stops deposits as soon as the hard cap fills, even in the first minute. A 24-hour window does not reserve space for later buyers. Settlement still waits for the announced close.
- **Pro rata** accepts contributions throughout the window. At settlement each receipt receives its share of the contributor tokens and any excess quote, subject to integer rounding.

If the soft cap is missed, a contributor can request a refund at the close. If the soft cap is met but settlement fails, refunds become available at the deadline. Refunds require a transaction. Check recipient accounts and token restrictions.

The [token split](SPLIT.md) and the opening schedule are independent. Check the amounts going to buyers, liquidity, team and protocol, and compare the sale and estimated pool prices. The launch fee remains 5% of accepted SOL or USDC, rounded down in base units. Review any retained authorities, transfer taxes, hooks, pool fees and liquidity withdrawal rights. An external venue upgrade can prevent settlement.

## Agents and clients

In Lean Core MCP, use `opens_immediately: true` with `plan_presale` or `build_announce` and omit `opens_at`. To schedule, use `opens_at` with an ISO timestamp or Unix seconds and allow at least two minutes for signing. Set `duration_days` from 1 to 30. The planner defaults to three days. Confirm the selected program and duration before signing. A longer-notice plan can select an earlier program.

The two time fields in Announce are little-endian unsigned 64-bit words. Only the instant programs accept the zero sentinel.

| Mode | Offset 2 | Offset 10 |
|---|---|---|
| Immediate | `0` | Duration in seconds, 86,400 through 2,592,000 |
| Scheduled | Absolute start, from chain time through 2,592,000 seconds ahead | Absolute close, 86,400 through 2,592,000 seconds after start |

For a one-day immediate launch the two words are `0` and `86400`. The program checks additions for overflow. It stores **absolute Unix seconds** at offsets 176 (announcement), 184 (start), 192 (close) and 200 (exclusive settlement deadline, close plus 172,800 seconds). Contributions require `start ≤ now < close`. Read these fields back after confirmation. See the [client interface](web/INTERFACE.md#instant-openings) for validation and receipt handling.

## Release selection

Use the sale account owner and the [release registry](scripts/fair-launch-releases.json) to identify the exact program. Verify the frozen executable and its bytes against the pinned release before relying on its timing rules. A venue number alone cannot identify a release. If the expected owner has no matching entry, stop.

| Venue | Byte | Build | Bytes |
|---|---:|---|---:|
| Lean AMM v2 | 4 | [lean_launch_instant_creator.so](build/lean_launch_instant_creator.so) | 77,616 |
| Raydium CPMM | 2 | [lean_launch_instant_cpmm.so](build/lean_launch_instant_cpmm.so) | 71,704 |
| Meteora DAMM v2 | 3 | [lean_launch_instant_damm.so](build/lean_launch_instant_damm.so) | 69,032 |
| Meteora DLMM | 5 | [lean_launch_instant_dlmm.so](build/lean_launch_instant_dlmm.so) | 87,424 |

Existing launches retain their original terms. On mainnet, [split](SPLIT.md), [creator](CREATOR.md), [native v2](AMM-V2.md), [DLMM](DLMM.md) and [scheduled](SCHEDULED.md) releases require at least 24 hours of advance notice and wait until close to settle. The original [v5](README.md#how-a-launch-works) and [capped](CAPPED.md) releases also require notice and can finalize a first-come sale early when full.

## Mainnet programs

The four deployments below have no upgrade authority. Their executable bytes matched the [source release](https://github.com/Lean-Client/lean-launch/tree/c4f6958c0fa75a9cee4a66bb05bd69863a24c5ce) and its [build manifest](build/INSTANT-SHA256SUMS) at verification. Check the separate pool program before settlement.

| Venue | Program | Deployment slot |
|---|---|---:|
| Lean AMM v2 | [`FpnV6qn7CRAUhQc4Fg5mQD3yUMQtfFF12tQz1FUuynuy`](https://explorer.solana.com/address/FpnV6qn7CRAUhQc4Fg5mQD3yUMQtfFF12tQz1FUuynuy) | 481694404 |
| Raydium CPMM | [`GxWQ4FTw6kgvrz159aeK3MEf7wHmUPyn3WEp2ffZTG6C`](https://explorer.solana.com/address/GxWQ4FTw6kgvrz159aeK3MEf7wHmUPyn3WEp2ffZTG6C) | 481694452 |
| Meteora DAMM v2 | [`5QF8ShqABQuYEyA1WESXtKYKVmvAVTD1cBgQtJAUbyDq`](https://explorer.solana.com/address/5QF8ShqABQuYEyA1WESXtKYKVmvAVTD1cBgQtJAUbyDq) | 481694665 |
| Meteora DLMM | [`ArnRnxywPpBsQSKDJK2qZ7R9N4ejL7A3aASnNGfPwnAQ`](https://explorer.solana.com/address/ArnRnxywPpBsQSKDJK2qZ7R9N4ejL7A3aASnNGfPwnAQ) | 481694713 |

## Reproduce the checks

Use a clean checkout at the source revision pinned for the program in the release registry. Use the [pinned Lean toolchain](lean-toolchain), Lake dependencies, GNU Make and a systemd user session for [the build wrapper](scripts/run.sh).

```sh
make -j1 check-instant-built
make -j1 instant-proofs
```

The first target compares the four builds with [INSTANT-SHA256SUMS](build/INSTANT-SHA256SUMS) and independently rebuilds each for byte comparison. For an actual sale, follow the [review procedure](REVIEW.md) from a runner revision containing its program ID. Compare the program, mint, binary hash and `funding_window` in the report to the finalized sale. The local build alone cannot confirm a deployment.

The [Lean proofs](LeanLaunch/Proofs/Instant.lean) cover successful runs of [the timing helper](LeanLaunch/Split.lean) used by the [four entry points](LeanLaunch/Instant.lean). `dates_ok` proves how the two encodings resolve against the supplied clock, the delay and duration bounds, and the full settlement interval. `allocation_ok` proves conservation of the supplied allocation amount, the contributor and pool floors, the team ceiling and quote-share bounds. The proof target checks transitive dependencies for standard Lean axioms only. The results exclude complete instruction execution, bytecode equivalence, future account history, external programs and settlement liveness.

For offline LiteSVM tests, prepare the locked Cargo dependencies, [venue fixtures](SPLIT.md#reproduction-and-proof-scope) and [pinned DLMM payload](DLMM.md#reproduction). Set `DLMM_ELF` to its absolute path.

```sh
DLMM_ELF="$PWD/dlmm.chain" make -j1 instant-test
```

The simulator exercises timing boundaries, overflow, contributions, limits, refunds, venue settlement and rejection of the zero sentinel by earlier split programs.
