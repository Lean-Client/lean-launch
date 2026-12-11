# Deploying Lean Launch

Nothing here has been sent to any cluster. These are the exact steps, for devnet first and then mainnet. Every
program is deployed **`--final`**: no upgrade authority, nobody can change it afterwards. Use the 4.3.0 CLI (the
older one cannot parse sBPF v3):

```sh
SOL=/home/ubuntu/.local/share/solana/install/releases/4.3.0/solana-release/bin/solana
SPL=/home/ubuntu/.local/share/solana/install/releases/4.3.0/solana-release/bin/spl-token
cd /home/ubuntu/lean-launch
```

## 0. Before either cluster

```sh
make check-built      # the six .so are build/SHA256SUMS, rebuilt byte for byte from the proven source, and the
                      # ones the last `make test` ran (build/test.log, 0 failed)
make proofs           # every slot rests on propext, Classical.choice, Quot.sound only
```

The builds (`build/SHA256SUMS`):

| File | Bytes | sha256 |
|---|---|---|
| `build/lean_launch_amm.so` | 52,072 | see `build/SHA256SUMS` |
| `build/lean_launch_cpmm.so` | 54,112 | ″ |
| `build/lean_launch_damm.so` | 53,184 | ″ |
| `build/lean_launch_amm_devnet.so` | 52,072 | ″ |
| `build/lean_launch_cpmm_devnet.so` | 54,112 | ″ |
| `build/lean_launch_damm_devnet.so` | 53,184 | ″ |
| `tests/programs/lean_amm.so` (the Lean AMM build to deploy frozen) | 22,408 | `c4f6e7e839035d6678a063f2bd9044472736e1db6e0ce46c183dd3bae0cfb48a` |

The Lean AMM file is `/home/ubuntu/lean-amm/build/lean_amm.so` (the same sha256), the build the tests run.

## 1. Keys

All are in `/home/ubuntu/.config/lean-launch/{devnet,mainnet}/` (directories mode 700, files mode 600), made fresh for
this project; no other wallet on the box is used. The program ids are compiled into nothing but the Lean AMM's
(`LeanLaunch/Keys.lean`), and are in `web/launch.js` (`PROGRAM_IDS`, `NETS`).

| File | devnet address | mainnet address |
|---|---|---|
| `deployer.json` (fee payer) | `GS9oLBwqu8FQg6Jcq3EVHYUfXRspguijXy2m8bpYPHq8` | not used: see below |
| `lean_launch_amm.json` | `5pMfKjV4JTk4PiAzFWwRqmcPpQN7izn3rvMFXT1tNJEw` | `3n692FrkAEfVgvrX3e9tgFMnrQTu5o6Y44phakKVTbkG` |
| `lean_launch_cpmm.json` | `3me9A7nv77QEQtc5YKvgWXYvYFtV1Hc3JCM4ZS6PvRKk` | `AYfyDUMDZ6ByEF2YuneQUdmbvj6BX6cuyd2GJ15JG1Yt` |
| `lean_launch_damm.json` | `H789TidyLHEkgfiDaJXMXmwj73uTtGdrGK1K7khaQedB` | `3mYWY2kgxzKf2JuitQReA8i8hXXjfXAmY7JQDj5nchKx` |
| `lean_amm.json` (the frozen Lean AMM copy) | `HahrVLi2i6VpjhdfxMPhgbMTrfZqcosMGmov3YQ5qTLQ` | `BgUcdcjV71LtCFMa8cKqa2EitBgVVuSsffxC9cs57ptN` |

**Mainnet fee payer and deployer: the owner's wallet `/home/ubuntu/.config/lean-launch/mainnet/owner-deployer.json`**
(`FPgQsNzM9kyPYP9bVM5513mDJNbqKGLkAtirSGC9h37F`). The generated `mainnet/deployer.json` is not used.

## 2. What each step costs

Rent is `(128 + bytes) × 6,960` lamports. A `--final` deploy writes the program into a buffer account (ELF + 37
bytes), then makes the program-data account (ELF + 45 bytes, the default `--max-len`, which is the program's length)
and the program account (36 bytes), and gives the buffer's rent back. So a deploy needs the buffer's rent too while
it runs. Fees are about 5,000 lamports per write transaction, roughly one per kilobyte.

| Program | ELF bytes | Program data | Program account | Fees | **Stays (rent)** | **Needed while it deploys** |
|---|---|---|---|---|---|---|
| frozen Lean AMM | 22,408 | 0.1572 | 0.0011 | 0.0001 | **0.1584** | **0.3155** |
| `lean_launch_amm` | 52,072 | 0.3636 | 0.0011 | 0.0003 | **0.3650** | **0.7286** |
| `lean_launch_cpmm` | 54,112 | 0.3778 | 0.0011 | 0.0003 | **0.3793** | **0.7570** |
| `lean_launch_damm` | 53,184 | 0.3714 | 0.0011 | 0.0003 | **0.3728** | **0.7441** |

Also: the lookup table (19 addresses, 664 bytes) 0.0055 SOL; each USDC fee account an owner wants made (an
associated token account) 0.0020 SOL.

Per cluster, the four programs leave **1.2755 SOL** of rent, and need **1.4807 SOL** at the worst moment. That is
the best order, in the order of §3: CPMM, DAMM v2, Lean AMM launch build, then the AMM copy, whose buffer is the
smallest. With the table and a margin for fees and retries, **fund 1.50 SOL per cluster**.

**The owner's mainnet wallet holds about 0.868 SOL: not enough.** It covers exactly one launch build (CPMM or
DAMM v2, which need no AMM copy; 0.757 SOL at most while deploying), not two. For the three venues and the AMM copy
it needs **about 0.63 SOL more** (1.50 − 0.868). With only CPMM and DAMM v2 (no Lean AMM venue on mainnet) it needs
0.3793 + 0.7441 = 1.1234 SOL, **0.26 SOL more**.

## 3. Devnet

The devnet builds pin devnet USDC (`4zMMC9…`), devnet Raydium CPMM, DAMM v2, the frozen Lean AMM copy above, and
the lean-proofs devnet treasury: SOL fees to its treasury admin `9eGyw8gb…` (treasury share) and its treasury
config `G58N9r1a…` (buyback pot: the lamports its `Buyback` spends); USDC fees to the associated USDC accounts of the
treasury admin (`GuQycsetax8ZkewGsTfa2dUegAJV98uj7ZwUQTdzSSFL`) and of the treasury authority `8aAhqKyf…`
(`93sUcuGFrTuEQsWTm6ScvmtXxqYKj9EKwCBJoCqRH3pC`). Notice 60 s, finalize window 10 minutes.

1. Fund the deployer with 1.50 SOL (the owner, from a devnet faucet):
   `GS9oLBwqu8FQg6Jcq3EVHYUfXRspguijXy2m8bpYPHq8`. Check: `$SOL balance -u devnet GS9oLBwqu8FQg6Jcq3EVHYUfXRspguijXy2m8bpYPHq8`.
2. Deploy, each frozen:

   ```sh
   K=/home/ubuntu/.config/lean-launch/devnet
   $SOL program deploy -u devnet --final --keypair $K/deployer.json --program-id $K/lean_launch_cpmm.json build/lean_launch_cpmm_devnet.so
   $SOL program deploy -u devnet --final --keypair $K/deployer.json --program-id $K/lean_launch_damm.json build/lean_launch_damm_devnet.so
   $SOL program deploy -u devnet --final --keypair $K/deployer.json --program-id $K/lean_launch_amm.json build/lean_launch_amm_devnet.so
   $SOL program deploy -u devnet --final --keypair $K/deployer.json --program-id $K/lean_amm.json tests/programs/lean_amm.so
   ```

   If a deploy stops part way, `$SOL program show -u devnet --buffers --keypair $K/deployer.json` lists the buffer;
   resume with `--buffer <address>` or `$SOL program close -u devnet --buffers --keypair $K/deployer.json` to recover its rent.
3. Check each: `$SOL program show -u devnet <id>` says `Authority: none`, and the bytes are the file's:

   ```sh
   for p in 5pMfKjV4JTk4PiAzFWwRqmcPpQN7izn3rvMFXT1tNJEw:build/lean_launch_amm_devnet.so \
            3me9A7nv77QEQtc5YKvgWXYvYFtV1Hc3JCM4ZS6PvRKk:build/lean_launch_cpmm_devnet.so \
            H789TidyLHEkgfiDaJXMXmwj73uTtGdrGK1K7khaQedB:build/lean_launch_damm_devnet.so \
            HahrVLi2i6VpjhdfxMPhgbMTrfZqcosMGmov3YQ5qTLQ:tests/programs/lean_amm.so; do
     $SOL program dump -u devnet ${p%%:*} /tmp/dump.so && cmp /tmp/dump.so ${p#*:} && echo "${p%%:*} ok"
   done
   ```
4. The lookup table (web/INTERFACE.md §4.2), made by the deployer and frozen:

   ```sh
   $SOL address-lookup-table create -u devnet --keypair $K/deployer.json        # prints the table's address: T
   $SOL address-lookup-table extend -u devnet --keypair $K/deployer.json T --addresses TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA,TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb,11111111111111111111111111111111,ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL,SysvarRent111111111111111111111111111111111,So11111111111111111111111111111111111111112,4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU,9eGyw8gbxfdL4fCcoWZp5GpQ6Ls2QjEPk6ixqGj9msQ4,G58N9r1aAZ1AWPPFdGGL85aAaqmAgWLazMHnrGwEG65,GuQycsetax8ZkewGsTfa2dUegAJV98uj7ZwUQTdzSSFL,93sUcuGFrTuEQsWTm6ScvmtXxqYKj9EKwCBJoCqRH3pC,HahrVLi2i6VpjhdfxMPhgbMTrfZqcosMGmov3YQ5qTLQ,DRaycpLY18LhpbydsBWbVJtxpNv9oXPgjRSfpF2bWpYb,5MxLgy9oPdTC3YgkiePHqr3EoCRD9uLVYRQS2ANAs7wy,CXniRufdq5xL8t8jZAPxsPZDpuudwuJSPWnbcD5Y5Nxq,3oE58BKVt8KuYkGxx8zBojugnymWmBiyafWgMrnb6eYy,cpamdpZCGKUy5JxQXB4dcpGPiikHawvSWAd6mEn1sGG,HLnpSz9h2S4hiLQ43rnSD9XkcUThA7B8hQMKmDaiTLcC,3rmHSu74h1ZcmAisVcWerTCiRDQbUrBKmcwptYGjHfet
   # a slot later:
   $SOL address-lookup-table freeze -u devnet --keypair $K/deployer.json T --bypass-warning
   $SOL address-lookup-table get -u devnet T     # 19 addresses, no authority
   ```

   The list is `altAddresses(NETS.devnet)` (`node -e "import('./web/launch.js').then(L => console.log(L.altAddresses(L.NETS.devnet).map(String).join()))"`).
   Put `T` in `web/launch.js` `ALTS.devnet`.
5. The devnet USDC fee accounts, so USDC launches can finalize (anyone may make them):

   ```sh
   $SPL create-account -u devnet --fee-payer $K/deployer.json --owner 9eGyw8gbxfdL4fCcoWZp5GpQ6Ls2QjEPk6ixqGj9msQ4 4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU
   $SPL create-account -u devnet --fee-payer $K/deployer.json --owner 8aAhqKyfBSSQPjJ1cGDetsVbXaab7qAe5aj3rRm7SCf 4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU
   ```
6. Run a launch end to end on each build through the page (web/launch.js): Announce (60 s notice), contribute SOL and
   USDC, Finalize (the Lean AMM build: `ammPrepare` first), claims, TeamClaim; and a missed soft cap: refunds and
   Reclaim. CPMM's devnet program could not be run in LiteSVM (it checks its own id): its devnet Finalize is tested
   here first.

## 4. Mainnet

**Not before:** (a) counsel's review of the product (DESIGN.md §10.1); (b) devnet §3 done; (c) **the four mainnet fee
destinations decided**. The mainnet builds still carry placeholders for them (`LeanLaunch/Keys.lean`: treasury and
buyback for SOL, two USDC token accounts). They are hashes of labels that nobody holds a key for, so fees sent there
would be lost. lean-proofs has no mainnet treasury yet (its repository describes only the devnet one). The owner
chooses the four addresses (DESIGN.md §A.6). Then:

```sh
# set treasuryMain, buybackMain, treasuryUsdcMain, buybackUsdcMain in scripts/keys.mjs, and the same four in
# tests/src/chain.rs (TREASURY, BUYBACK, TREASURY_USDC, BUYBACK_USDC) and web/launch.js (NETS.mainnet)
node scripts/keys.mjs
make && make test && make sums && make check-built && make proofs && make web-fixtures && make web-test
git commit -am "Mainnet fee destinations"     # the new mainnet sha256 are in build/SHA256SUMS
```

Then, with the owner's wallet as fee payer (fund it to 1.50 SOL first, §2):

```sh
K=/home/ubuntu/.config/lean-launch/mainnet
O=$K/owner-deployer.json
$SOL program deploy -u mainnet-beta --final --keypair $O --program-id $K/lean_launch_cpmm.json build/lean_launch_cpmm.so
$SOL program deploy -u mainnet-beta --final --keypair $O --program-id $K/lean_launch_damm.json build/lean_launch_damm.so
$SOL program deploy -u mainnet-beta --final --keypair $O --program-id $K/lean_launch_amm.json build/lean_launch_amm.so
$SOL program deploy -u mainnet-beta --final --keypair $O --program-id $K/lean_amm.json tests/programs/lean_amm.so
```

(`--with-compute-unit-price <micro-lamports>` helps when mainnet is busy; at 10,000 it adds well under 0.01 SOL.)
Check as in §3.3 with `-u mainnet-beta` and the mainnet ids. Make and freeze the lookup table as in §3.4 with
`altAddresses(NETS.mainnet)` (after the fee destinations are set), and put it in `ALTS.mainnet`. Make the two USDC fee
accounts if they are associated accounts that do not exist yet.

If the wallet stays at 0.868 SOL, deploy only one launch build (CPMM or DAMM v2), and the others when it is funded.
