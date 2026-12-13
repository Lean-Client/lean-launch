# Scheduled Fair Launch

This release adds six separate Solana programs. Each venue has a regular program and a program with a cumulative contribution limit per wallet. Existing launches continue to use their original program.

## Timing and amounts

Creators can adjust the soft and hard caps until Announce. The transaction records the currency, limits, fill policy, window and pool terms. The soft cap must be positive and cannot exceed the hard cap. An optional wallet limit counts gross deposits across one wallet's contributions before refunds. It must be at least the minimum contribution and cannot exceed the hard cap.

- **First come, first served.** A request for 12 USDC with 9 USDC of space takes 9. The other 3 stay with the contributor. The next deposit is refused. Even if the hard cap is reached on day one, nobody can finalize before the recorded close.
- **Pro rata.** Deposits stay open until the close. If demand exceeds the hard cap, claims include each contributor's share of the excess, subject to integer rounding.
- **Settlement.** When the minimum is met, anyone can submit Finalize from the close until the exclusive deadline 48 hours later. A transaction must open the pool. The clock alone does not send it. The fee is 5% of the accepted quote, rounded down to whole base units. No sale token fee is taken. Below the minimum or past an unfinalized deadline, contributors can claim refunds.

The supported quotes are native SOL and mainnet SPL USDC. One SOL is 1,000,000,000 lamports. One USDC is 1,000,000 base units. Use integers throughout and keep a separate SOL balance for network and account fees. The issuer can freeze USDC accounts, which can prevent settlement, claims or refunds.

## Mainnet releases

All six program accounts use the upgradeable loader with the authority removed. The receipt links open the transactions on Solana Explorer. These programs are separate from the devnet-only venue 4 integration.

| Venue | Wallet limit | Program | Deploy slot | Freeze slot |
|---|---|---|---:|---:|
| Lean AMM | No | `AAkKydMUJ2yYQ2dp2Tog4rjFzFVUokvDeZCBgZC2XHBM` | [481068472](https://explorer.solana.com/tx/5Sn3MARmLTggqSEmw9hABgWf8HKsegqqnBAZHoWfYrDetFGG7kmq1rsh6SNLzxSUUpTMwaaGbUhXiW8mHtvFKZqW) | [481069194](https://explorer.solana.com/tx/4kA5HXcTr367813yx5EmZkkTJJR6ZWyCHvYZEoe45no5Vr6jPhyBDkY9VrjM1T9rP3U3mESt9RUAyxnPnMd7dWgS) |
| Lean AMM | Yes | `H8dEFBTsKrrSBcxUwi41XUKaMnm4DYvmTsinxtRX6xZe` | [481068526](https://explorer.solana.com/tx/2JorjCaw8TZhrb4vLk27fTKhHtF2FHR2ssTAHS2MmeLnoT5kPtQK3TytMVhp85aL3YpMNuJzVs3VPw19p6SvqQey) | [481069225](https://explorer.solana.com/tx/5uSMgCFS7ZLdYnvPmieiRwjdNRNTB76wKa2gNm9HLia2gRw1QQhxHv6pVNoQCNcogLmZJ2MGw7G7Dkm7uMoji9zt) |
| Raydium CPMM | No | `Dux8qZcmKKnuwZ2Jkvo9Q11Qzm9HLVopgmUzUiqDGX87` | [481068545](https://explorer.solana.com/tx/5UTF6BUGUfA5te1BcNdhpLBq4Y3uYHku1CFmr3V5YxW8KhfFGReHNToxfEbr1JjEKS92HiNWTgywGNCYURCB1yU4) | [481069236](https://explorer.solana.com/tx/5XcFPWsaeQgNZXoyQryCNfcfPwivAJuQh41iJkmy4QTUGK9ynwm5Y1hR9jBQkuimcK7uDxJsgjSw5b33ELENbzv7) |
| Raydium CPMM | Yes | `8KDmVqCoA5XdPvr47KvAuLNkKk5mBjAQ7PCrYRj5aas9` | [481068567](https://explorer.solana.com/tx/62ZG95eXTZyJxdHWSWwqT2h4V9h5UhMsFGeUKdoAmvdzNUr9cY9Y4nqqU6rebxrT9LksMjNuWedNknUjrZawmaEQ) | [481069248](https://explorer.solana.com/tx/4uK7m6rqc7FmKfo51Vor2XsBxiJiERgeza8tHQ7kwwT6CUC5V8cWCnisVLQPhTwfTW4G229ejRQZePp5jWebq7Q2) |
| Meteora DAMM v2 | No | `72djvBXHUyKVocCWVBXY1FXheruWignF3tUD9NDVyWcV` | [481068585](https://explorer.solana.com/tx/42vNVoTfy5Br5Z76prpgf2B5YDgEfVpEwk4pGSFQ8sd2HujsobuETtYD3r5CHnZST87sDUPvCcbkreYQ1iWKvUio) | [481069261](https://explorer.solana.com/tx/eg8EvBu8sfdaroMjotWgPaw1n6D6j9p4cVjYu78CMkTYqnBCgBU2vk8DzkpwRFUxkwWjtP2rvGX6Ud92PzVhmdM) |
| Meteora DAMM v2 | Yes | `2VVacvTkd2up2KryCvdzcv4PVgnVgqnF3ZFvYukR94Y7` | [481068604](https://explorer.solana.com/tx/4L4oSHhnQHvFkuQgTxvjmv1ug3sscF6TNDJnfPwCwt2EBAiuZXQAWLDvMSvwxmK6L7M2jiS2BsqHmkC6rn4XURE2) | [481069274](https://explorer.solana.com/tx/4FSjZxpUo7mGxmag8oCkQg3MCSdGtFyWUKsBiQACxUpervUFcexptqHeU622LkxAUBxRQApNLn5RcBfbeXuQ6UaH) |

## Integrating

Use the program address to distinguish release families. The account layout and instruction tags are unchanged. Scheduled programs add a check at the entrance to Finalize, before forwarding to the original venue handler. Pass the verified release flag as `scheduled: true` when using `phase` in [the SDK](web/launch.js). A full first-come sale reports `filled` before the close. Its next state is `finalize` if eligible. A legacy first-come sale can go straight to `finalize` when full.

Use `scheduledNet()` for the scheduled program's instructions and the existing `NETS.mainnet` for the frozen lookup table. The USDC fee accounts are the canonical SPL associated accounts of the existing SOL recipients. They are sent as two static addresses. The wallet and USDC mint must match the intended currency. Validate the exact program, authority status, fee accounts and chain time before signing.

## Reproduce and review

Start from the pinned release commit. Use the repository's pinned Lean dependencies, the SDK dependencies in `web`, the venue binaries verified by the original test suite, and the locked Rust dependencies. On a prepared checkout run these commands.

```sh
make -j1 check-scheduled
make -j1 scheduled-proofs
make -j1 scheduled-test
```

The build check recompiles [all six entry points](LeanLaunch/Scheduled.lean), checks the [manifest](build/SCHEDULED-SHA256SUMS) and derives the USDC accounts. To compare with a live deployment, read the Program account from the upgradeable loader, follow its ProgramData pointer, check the authority option is empty, then compare bytes after the 45-byte ProgramData header with the matching binary. The recorded deployments use exact-sized allocations.

The [Lean proofs](LeanLaunch/Proofs/Scheduled.lean) cover the schedule gate and the shared deposit check. For a parsed Finalize instruction and the stated stack conditions, success at any of the six source entry points requires the chain clock to be at or beyond the recorded close at instruction entry. Equality passes the schedule gate. The other finalizer checks still apply. This does not prove that every account history preserves the original announcement, equivalence of the deployed machine code to the source, successful external calls or timely execution.

The LiteSVM cases use the exact scheduled binaries and local venue fixtures. They exercise both quote currencies, SPL and Token-2022 sale mints, capped and regular deposits, the final partial fill, refusal of further deposits, attempted settlement before close, settlement at equality, the quote fee split, claims, refunds and recipient checks. Legacy artifacts keep their own checksums.
