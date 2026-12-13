# Deploying Lean Launch

For new Lean AMM v2 Fair Launches, see [creator settings, wallet limits and the current mainnet releases](CREATOR.md). The earlier programs below retain their original terms.

The six [scheduled SOL and USDC programs](SCHEDULED.md#mainnet-releases) have already been deployed and frozen. That guide includes the receipts, fee destinations and verification steps. The deployment instructions below describe earlier releases.

These are the exact steps, devnet first, then mainnet. Every program is deployed **`--final`**: no upgrade
authority, nobody can change it afterwards. Use the 4.3.0 CLI (the older one cannot parse sBPF v3). Every command
goes through our Helius RPC, read from the environment (never written down, echoed or logged). Run from the
repository:

```sh
SOL=/home/ubuntu/.local/share/solana/install/releases/4.3.0/solana-release/bin/solana
SPL=/home/ubuntu/.local/share/solana/install/releases/4.3.0/solana-release/bin/spl-token
eval "$(grep -E '^HELIUS_(DEVNET_)?RPC_URL=' /home/ubuntu/dbc-launcher/.env.local | sed 's/^/export /')"
: "${HELIUS_RPC_URL:?unset}" "${HELIUS_DEVNET_RPC_URL:?unset}"
cd /home/ubuntu/lean-launch
```

## 0. Before either cluster

```sh
make check-built      # the recorded .so (build/SHA256SUMS: the devnet and the mainnet builds) are
                      # rebuilt byte for byte from the proven source, and the ones the last `make test` ran
make proofs           # every slot rests on propext, Classical.choice, Quot.sound only
make web-test         # web/launch.js against the LiteSVM fixtures
make features test    # first, so that LiteSVM runs with the features both clusters have active now (tests/features.txt):
                      # its own list lags them (it lacked SIMD-0219, under which a read past an account's data faults)
```

| File | Bytes | sha256 |
|---|---|---|
| `build/lean_launch_amm_devnet.so` | 64,584 | `ec6451da2aef7739b85e740a2b9fc3d2ca0863f66df8067c1afd0578557e352c` |
| `build/lean_launch_cpmm_devnet.so` | 66,592 | `c669b135eadc47e1beb1dbcda5dd4f8eef0ea173971512765f91c6e8d8c3b0da` |
| `build/lean_launch_damm_devnet.so` | 65,144 | `017b491b01199cebc39f7f1e0c073d0162161513875acee2ca43201ee79cf20c` |
| `build/lean_launch_amm.so` (mainnet) | 58,152 | `7ac182947e8949f1ea2f8f216127480bd618b69a1bc6ac9b2c81abdb2cdcb449` |
| `build/lean_launch_cpmm.so` (mainnet) | 60,160 | `de5d2581a7b1816e5d5343da1327ebc21e0034670775fc2af6e1a46c6284af75` |
| `build/lean_launch_damm.so` (mainnet) | 58,680 | `bc7c0a4f7aadc035fa6aae0e5ebbc8bd7ca1be933b02b151ee2b9914478df344` |
| `tests/programs/lean_amm.so` (the Lean AMM build to deploy frozen; = `/home/ubuntu/lean-amm/build/lean_amm.so`) | 22,408 | `c4f6e7e839035d6678a063f2bd9044472736e1db6e0ce46c183dd3bae0cfb48a` |

Check a file before deploying it: `sha256sum <file>` must print the hash above.

## 1. Keys

The deployer's local key directory (`$KEYS`) is kept outside this repository. Use separate directories for devnet and mainnet, with mode 700 for directories and 600 for files. The program keypairs were made fresh for this project. The program ids are in `web/launch.js` (`PROGRAM_IDS`, `NETS`); the frozen Lean AMM's ids and the fee
destinations are compiled into the builds (`LeanLaunch/Keys.lean`, written by `scripts/keys.mjs`).

| Role | devnet address | mainnet address |
|---|---|---|
| Devnet fee payer | `GS9oLBwqu8FQg6Jcq3EVHYUfXRspguijXy2m8bpYPHq8` | not used (the owner's wallet pays) |
| Frozen Lean AMM copy | `HahrVLi2i6VpjhdfxMPhgbMTrfZqcosMGmov3YQ5qTLQ` | `BgUcdcjV71LtCFMa8cKqa2EitBgVVuSsffxC9cs57ptN` |
| Launch on Lean AMM (v4) | `9ZdUWupirbetjYc5FSsuLFE7xBsSc9LEwM1C3uFZGq8J` | `3n692FrkAEfVgvrX3e9tgFMnrQTu5o6Y44phakKVTbkG` |
| Launch on Raydium CPMM (v4) | `6dBM48nuy4M5EbxDro9uXFePVKeywN2McmkV8K2z6abP` | `AYfyDUMDZ6ByEF2YuneQUdmbvj6BX6cuyd2GJ15JG1Yt` |
| Launch on Meteora DAMM (v4) | `EFen8qeoojRCVpd8VVVK4cGkmTFEVt9TJJV8SG3TDAdg` | `3mYWY2kgxzKf2JuitQReA8i8hXXjfXAmY7JQDj5nchKx` |

The mainnet fee destinations are not keys of this project: two addresses the owner controls (§4.0), treasury
`5nz2dksxmDg2wwbbTEdQuYsn6KgwWmgMxog4xeYqC61F` and buyback `5PHS2HPbzMHQ5PVWMJMdABqhUNoZdKvLjqDfybHdySk8` (their
keypairs are the owner's; nothing here reads them).

**Mainnet fee payer and deployer: the owner's wallet**
(`FPgQsNzM9kyPYP9bVM5513mDJNbqKGLkAtirSGC9h37F`; 4.93 SOL when read on 2026-12-11).

## 2. What each program costs

Rent is `(128 + bytes) × 2,575` lamports (devnet and mainnet since SIMD-0437's third step; `solana rent`). A `--final` deploy writes the ELF into a buffer account (ELF + 37 bytes),
then makes the program-data account (ELF + 45 bytes) and the program account (36 bytes, 0.0011 SOL) and gives the
buffer's rent back: while it runs it needs the buffer's rent too. Fees: about 5,000 lamports per write transaction,
one per kilobyte or so.

| Program | ELF bytes | Program data | Buffer (returned) | **Stays** | **Needed while it deploys** |
|---|---|---|---|---|---|
| frozen Lean AMM copy (each cluster) | 22,408 | 0.0581 | 0.0581 | **0.0586** | **0.1167** |
| `lean_launch_cpmm_devnet` | 66,592 | 0.1719 | 0.1719 | **0.1723** | **0.3442** |
| `lean_launch_damm_devnet` | 65,144 | 0.1682 | 0.1682 | **0.1686** | **0.3368** |
| `lean_launch_amm_devnet` | 64,584 | 0.1667 | 0.1667 | **0.1672** | **0.3339** |
| `lean_launch_cpmm` (mainnet) | 60,160 | 0.1554 | 0.1553 | **0.1558** | **0.3111** |
| `lean_launch_damm` (mainnet) | 58,680 | 0.1515 | 0.1515 | **0.1520** | **0.3035** |
| `lean_launch_amm` (mainnet) | 58,152 | 0.1502 | 0.1502 | **0.1506** | **0.3008** |

Also: the lookup table 0.0020 SOL (devnet, 19 addresses) / 0.0019 SOL (mainnet, 17); an associated SPL
token account 0.00075 SOL; a Token-2022 associated account with the immutable-owner extension 0.00077 SOL.

## 3. Devnet

The devnet builds pin devnet USDC (`4zMMC9…`), devnet Raydium CPMM, DAMM v2, the frozen Lean AMM copy above, and the
lean-proofs devnet treasury: SOL fees to its treasury admin `9eGyw8gb…` (treasury share) and its current treasury
config `Gj2uVn22iZsiAUf5iB9LFg98xn8UWcyJ9VBeAZJit1QG` (program `CBGzvsv8…`; buyback pot: the lamports its `Buyback`
spends); USDC fees to the associated USDC accounts of the treasury admin
(`GuQycsetax8ZkewGsTfa2dUegAJV98uj7ZwUQTdzSSFL`) and of that treasury's authority `Fx5djnXx…`
(`AACH4Mm9BAiGWY6QmGNd6bwYQH2WqHWSsDnti1eKGMPD`). Notice 60 s, finalize window 10 minutes.

**SOL needed:** the programs leave 0.5667 SOL of rent and need **0.7334 SOL** at the worst moment (the last launch
build's buffer on top of everything deployed before it, in the order below); the table and the two USDC accounts
add 0.0035. **Transfer 0.7600 SOL** to the devnet deployer (a 0.025 SOL margin for fees and retries), and about
0.8 SOL more for the end-to-end runs (§3.6: each CPMM pool costs its 0.15 SOL fee). (A `--final` program cannot be
replaced: new builds get new program ids; the devnet deployments of older builds are in devnet.json.)

```sh
# Set LEAN_LAUNCH_KEYS to the external devnet directory for scripts/e2e-devnet.mjs.
export LEAN_LAUNCH_KEYS="${LEAN_LAUNCH_KEYS:?Set the devnet key directory}"
KEYS="$LEAN_LAUNCH_KEYS"
D="${DEVNET_DEPLOYER:?Set the devnet fee payer keypair}"
RPC=$HELIUS_DEVNET_RPC_URL
```

**3.1 Fund the deployer** from the lean-proofs devnet wallet
(`APZHcFXNkypZEsgUDoR2G7BGNtjjFy98HBeaBpRRnv5B`, the lean-proofs devnet upgrade authority: 6.49 devnet SOL on
2026-12-11; the other devnet role wallets hold at most 0.32 SOL each, too little):

```sh
$SOL transfer -u "$RPC" --keypair "${PROOFS_DEVNET_DEPLOYER:?Set the lean-proofs devnet signer}" \
  --allow-unfunded-recipient GS9oLBwqu8FQg6Jcq3EVHYUfXRspguijXy2m8bpYPHq8 2.0200
$SOL balance -u "$RPC" GS9oLBwqu8FQg6Jcq3EVHYUfXRspguijXy2m8bpYPHq8     # 2.0200 SOL
```

**3.2 The frozen Lean AMM copy** (0.3155 SOL while deploying):

```sh
sha256sum tests/programs/lean_amm.so      # c4f6e7e839035d6678a063f2bd9044472736e1db6e0ce46c183dd3bae0cfb48a
$SOL program deploy -u "$RPC" --final --keypair $D --program-id $KEYS/lean_amm.json tests/programs/lean_amm.so
```

Verify (after every deploy, with that program's id and file):

```sh
check() { $SOL program show -u "$1" "$2" | grep -E 'Authority: none' && $SOL program dump -u "$1" "$2" /tmp/dump.so \
  && cmp /tmp/dump.so "$3" && echo "$2: frozen, bytes = $3"; }
check "$RPC" HahrVLi2i6VpjhdfxMPhgbMTrfZqcosMGmov3YQ5qTLQ tests/programs/lean_amm.so
```

**3.3 The launch programs**, each `--final`, largest first so that the smallest buffer comes last:

```sh
$SOL program deploy -u "$RPC" --final --keypair $D --program-id $KEYS/v4/lean_launch_cpmm.json build/lean_launch_cpmm_devnet.so
check "$RPC" 6dBM48nuy4M5EbxDro9uXFePVKeywN2McmkV8K2z6abP build/lean_launch_cpmm_devnet.so
$SOL program deploy -u "$RPC" --final --keypair $D --program-id $KEYS/v4/lean_launch_damm.json build/lean_launch_damm_devnet.so
check "$RPC" EFen8qeoojRCVpd8VVVK4cGkmTFEVt9TJJV8SG3TDAdg build/lean_launch_damm_devnet.so
$SOL program deploy -u "$RPC" --final --keypair $D --program-id $KEYS/v4/lean_launch_amm.json build/lean_launch_amm_devnet.so
check "$RPC" 9ZdUWupirbetjYc5FSsuLFE7xBsSc9LEwM1C3uFZGq8J build/lean_launch_amm_devnet.so
```

If a deploy stops part way: `$SOL program show -u "$RPC" --buffers --keypair $D` lists the buffer; resume with
`--buffer <keypair of the buffer>` or close it (`$SOL program close -u "$RPC" --buffers --keypair $D`) to get its rent back.

**3.4 The lookup table** (web/INTERFACE.md §4.2), made by the deployer and frozen (0.0055 SOL):

```sh
$SOL address-lookup-table create -u "$RPC" --keypair $D --authority GS9oLBwqu8FQg6Jcq3EVHYUfXRspguijXy2m8bpYPHq8 --payer $D
# prints the table's address: T
$SOL address-lookup-table extend -u "$RPC" --keypair $D --authority $D --payer $D T --addresses $(node -e "import('./web/launch.js').then(L => console.log(L.altAddresses(L.NETS.devnet).map(String).join()))")
# a slot later:
$SOL address-lookup-table freeze -u "$RPC" --keypair $D --authority $D T --bypass-warning
$SOL address-lookup-table get -u "$RPC" T     # 19 addresses in altAddresses' order, "Lookup Table Authority: None"
```

Put `T` in `web/launch.js` `ALTS.devnet` (the page checks it with `altOk`).

**3.5 The treasury and buyback accounts.** The SOL destinations exist (the admin wallet; the config). Make the two
USDC fee accounts, so that USDC launches can finalize (0.0041 SOL; anyone may make them):

```sh
$SPL create-account -u "$RPC" --fee-payer $D --owner 9eGyw8gbxfdL4fCcoWZp5GpQ6Ls2QjEPk6ixqGj9msQ4 4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU
$SPL create-account -u "$RPC" --fee-payer $D --owner Fx5djnXxfGUJ5AjFsnVdJtTPENosFXevH4FmkB8bnH9 4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU
$SOL account -u "$RPC" GuQycsetax8ZkewGsTfa2dUegAJV98uj7ZwUQTdzSSFL   # owner TokenkegQ…, 165 bytes
$SOL account -u "$RPC" AACH4Mm9BAiGWY6QmGNd6bwYQH2WqHWSsDnti1eKGMPD
$SOL account -u "$RPC" Gj2uVn22iZsiAUf5iB9LFg98xn8UWcyJ9VBeAZJit1QG   # owner CBGzvsv8…, 336 bytes
```

(`spl-token create-account --owner X MINT` makes X's associated account; the associated token account program
allows an owner off the curve, as both treasury owners here are or may be.)

**3.6 Run launches end to end** through the page (web/launch.js) on each build: Announce (60 s notice), contribute
SOL and USDC, Finalize (the Lean AMM build: `ammPrepare` first), claims, TeamClaim; a missed soft cap: refunds and
Reclaim. CPMM's devnet program checks its own id, so LiteSVM ran only the mainnet CPMM: its devnet Finalize is first
tried here.

## 4. Mainnet

**Not before:** (a) counsel's review of the product (DESIGN.md §10.1); (b) devnet §3 done (done: devnet.json, the
fourth deployment); (c) the owner's approval of the builds below. Done 2026-12-11 on the owner's approval: see §4.8.

**4.0 The fee addresses and the builds (done 2026-12-11).** The owner's two addresses, compiled into the mainnet
builds (`scripts/keys.mjs` `MAINNET`, `LeanLaunch/Keys.lean`, `tests/keys.json`, `web/launch.js` `NETS.mainnet`):

| Share | Address | Balance (2026-12-11) |
|---|---|---|
| treasury (2.5%) | `5nz2dksxmDg2wwbbTEdQuYsn6KgwWmgMxog4xeYqC61F` | 0.002 SOL |
| buyback (2.5%, and a SOL Finalize's venue rounding, at most 16 lamports) | `5PHS2HPbzMHQ5PVWMJMdABqhUNoZdKvLjqDfybHdySk8` | 0.002 SOL |

Each must hold at least 0.001 SOL before the first Finalize (the fee arrives as a direct lamport move from the launch account, after
the last call, so a program deployed at an address does not stop it; but an empty address receiving less than its
rent-exempt minimum, 329,600 lamports, makes the Finalize fail, and its contributors wait out the finalize window to
be refunded): both do. If the owner ever
empties one, fund it again (`$SOL transfer $U --keypair $O --allow-unfunded-recipient <address> 0.001`).

The builds were made and checked with:

```sh
node scripts/keys.mjs                    # writes LeanLaunch/Keys.lean and tests/keys.json
make mainnet test sums check-built proofs web-test web-fixtures   # web-fixtures, then web-test again
```

| File | Bytes | sha256 |
|---|---|---|
| `build/lean_launch_amm.so` | 58,152 | `7ac182947e8949f1ea2f8f216127480bd618b69a1bc6ac9b2c81abdb2cdcb449` |
| `build/lean_launch_cpmm.so` | 60,160 | `de5d2581a7b1816e5d5343da1327ebc21e0034670775fc2af6e1a46c6284af75` |
| `build/lean_launch_damm.so` | 58,680 | `bc7c0a4f7aadc035fa6aae0e5ebbc8bd7ca1be933b02b151ee2b9914478df344` |
| `tests/programs/lean_amm.so` (the frozen Lean AMM copy; rebuilt from lean-amm 80794fa: the same bytes) | 22,408 | `c4f6e7e839035d6678a063f2bd9044472736e1db6e0ce46c183dd3bae0cfb48a` |

`make test` (1121 passed, 0 failed, with the clusters' features, `tests/features.txt` as refreshed for eba9d2d) runs these
very files (each also equal, byte for byte, to its `…_main_test.so`): on each venue a whole SOL launch (Announce;
four contributions, 152 SOL against a 100 SOL hard cap; Finalize by a stranger as a v0 transaction with the lookup
table; each claim's tokens and excess back; the team's vesting to its end), refunds by anyone and Reclaim on a missed
soft cap, a launch past its deadline refunded, a cancel, a protocol handover (Lean AMM and CPMM: the LP to the
protocol; DAMM v2: the position stays locked, the handover staged), a USDC launch refused, and a program deployed
at a fee address (or both), an address owned by another program, an emptied one: each paid exactly. The fee of each
Finalize: used 100 SOL, **+2.5 SOL to `5nz2dk…` and +2.5 SOL to `5PHS2H…`**, the venue leaving 0 lamports. USDC
launches are off on mainnet; turning them on later needs the two addresses' associated USDC accounts in
`MAINNET.treasuryUsdc` / `.buybackUsdc` with `usdc: true` (and `NETS.mainnet`), and new builds at new program ids.

**Program ids** (keypairs kept outside this repository, none of the four held an account at slot
480,111,141, read through Helius on 2026-12-11):

| Keypair | Program id | File to deploy |
|---|---|---|
| `lean_amm.json` | `BgUcdcjV71LtCFMa8cKqa2EitBgVVuSsffxC9cs57ptN` | `tests/programs/lean_amm.so` |
| `lean_launch_cpmm.json` | `AYfyDUMDZ6ByEF2YuneQUdmbvj6BX6cuyd2GJ15JG1Yt` | `build/lean_launch_cpmm.so` |
| `lean_launch_damm.json` | `3mYWY2kgxzKf2JuitQReA8i8hXXjfXAmY7JQDj5nchKx` | `build/lean_launch_damm.so` |
| `lean_launch_amm.json` | `3n692FrkAEfVgvrX3e9tgFMnrQTu5o6Y44phakKVTbkG` | `build/lean_launch_amm.so` |

**SOL needed** (the owner's wallet `FPgQsNzM…h37F`, pays everything; 4.9309 SOL on 2026-12-11).
Rent `(128 + bytes) × 2,575` lamports, as above:

| Step | Stays | Needed while it runs |
|---|---|---|
| 4.2 frozen Lean AMM copy | 0.0586 | 0.1167 |
| 4.3 `lean_launch_cpmm` | 0.1558 | 0.3111 |
| 4.3 `lean_launch_damm` | 0.1520 | 0.3035 |
| 4.3 `lean_launch_amm` | 0.1506 | 0.3008 |
| 4.4 lookup table (17 addresses: create 0.000474 + extend 0.001401) | 0.0019 | 0.0019 |
| fees (about 200 write transactions at 5,000 lamports, priority 20,000 µlamports/CU) | under 0.005 | |
| **In all** | **0.5188 + fees** | **0.6671 at the worst moment** (the last program's buffer on top of all before it) |

The wallet is left with about 4.41 SOL. A deploy that stops part way leaves its buffer (the "needed" minus "stays"
column) until resumed or closed (below).

**4.1 Set up and check before sending anything:**

```sh
KEYS="${MAINNET_KEYS:?Set the external mainnet key directory}"
O="${MAINNET_DEPLOYER:?Set the owner fee payer keypair}"
U="-u $HELIUS_RPC_URL --with-compute-unit-price 20000 --use-rpc"     # never `set -x`: it would print the URL
$SOL address -k $O                        # FPgQsNzM9kyPYP9bVM5513mDJNbqKGLkAtirSGC9h37F
$SOL balance -u "$HELIUS_RPC_URL" -k $O   # at least 0.70 SOL
for f in lean_amm lean_launch_cpmm lean_launch_damm lean_launch_amm; do echo "$f $($SOL address -k $KEYS/$f.json)"; done
                                          # the four program ids above
sha256sum -c build/SHA256SUMS && sha256sum tests/programs/lean_amm.so   # c4f6e7e8… as above
make check-built                          # the builds are the proven source's, recorded, and tested
for p in BgUcdcjV71LtCFMa8cKqa2EitBgVVuSsffxC9cs57ptN AYfyDUMDZ6ByEF2YuneQUdmbvj6BX6cuyd2GJ15JG1Yt \
  3mYWY2kgxzKf2JuitQReA8i8hXXjfXAmY7JQDj5nchKx 3n692FrkAEfVgvrX3e9tgFMnrQTu5o6Y44phakKVTbkG; do
  $SOL account -u "$HELIUS_RPC_URL" $p 2>&1 | grep -q AccountNotFound && echo "$p: free" || echo "$p: EXISTS, stop"; done
check() { $SOL program show -u "$1" "$2" | grep -E 'Authority: none' && $SOL program dump -u "$1" "$2" /tmp/dump.so \
  && cmp /tmp/dump.so "$3" && sha256sum /tmp/dump.so && echo "$2: frozen, bytes = $3"; }
```

`check` is the post-deploy verification of each program: `solana program show` must print `Authority: none` (frozen;
also the owner `BPFLoaderUpgradeab1e…` and a data length equal to the file's bytes), and the dumped program data must
equal the file byte for byte (so its sha256 is the one recorded above).

**4.2 The frozen Lean AMM copy** (0.1167 SOL while it runs, 0.0586 stays):

```sh
$SOL program deploy $U --final --keypair $O --program-id $KEYS/lean_amm.json tests/programs/lean_amm.so
check "$HELIUS_RPC_URL" BgUcdcjV71LtCFMa8cKqa2EitBgVVuSsffxC9cs57ptN tests/programs/lean_amm.so
```

**4.3 The launch programs**, largest first, each verified before the next:

```sh
$SOL program deploy $U --final --keypair $O --program-id $KEYS/lean_launch_cpmm.json build/lean_launch_cpmm.so   # 0.3100 / 0.1552
check "$HELIUS_RPC_URL" AYfyDUMDZ6ByEF2YuneQUdmbvj6BX6cuyd2GJ15JG1Yt build/lean_launch_cpmm.so
$SOL program deploy $U --final --keypair $O --program-id $KEYS/lean_launch_damm.json build/lean_launch_damm.so   # 0.3022 / 0.1513
check "$HELIUS_RPC_URL" 3mYWY2kgxzKf2JuitQReA8i8hXXjfXAmY7JQDj5nchKx build/lean_launch_damm.so
$SOL program deploy $U --final --keypair $O --program-id $KEYS/lean_launch_amm.json build/lean_launch_amm.so     # 0.2994 / 0.1499
check "$HELIUS_RPC_URL" 3n692FrkAEfVgvrX3e9tgFMnrQTu5o6Y44phakKVTbkG build/lean_launch_amm.so
```

If a deploy stops part way: `$SOL program show $U --buffers --keypair $O` lists the buffer; resume the same command
with `--buffer <the buffer's keypair>` (the CLI prints its seed phrase when it stops: recover it with
`solana-keygen recover`), or close it with `$SOL program close $U --buffers --keypair $O` to get its rent back.

**4.4 The lookup table** (web/INTERFACE.md §4.2), made by the owner's wallet and frozen (0.0019 SOL):

```sh
$SOL address-lookup-table create $U --keypair $O --authority FPgQsNzM9kyPYP9bVM5513mDJNbqKGLkAtirSGC9h37F --payer $O
# prints the table's address: T=<that address>
$SOL address-lookup-table extend $U --keypair $O --authority $O --payer $O $T --addresses $(node -e "import('./web/launch.js').then(L => console.log(L.altAddresses(L.NETS.mainnet).map(String).join()))")
# a slot later:
$SOL address-lookup-table freeze $U --keypair $O --authority $O $T --bypass-warning
$SOL address-lookup-table get -u "$HELIUS_RPC_URL" $T   # "Lookup Table Authority: None", the 17 addresses in this order:
```

`TokenkegQ…`, `TokenzQd…`, `11111111…`, `ATokenGP…`, `SysvarRent…`, `So111…112`, `EPjFWdd5…` (USDC), `5nz2dksx…`
(treasury), `5PHS2HPb…` (buyback), `BgUcdcjV…` (Lean AMM copy), `CPMMoo8L…`, `D4FPEruK…`, `GpMZbSM2…`, `DNXgeM9E…`,
`cpamdpZC…`, `HLnpSz9h…`, `3rmHSu74…` (the zero key of the unused USDC fee slots is the System program's, already
listed).

**4.5 The fee addresses:** `$SOL balance -u "$HELIUS_RPC_URL" 5nz2dksxmDg2wwbbTEdQuYsn6KgwWmgMxog4xeYqC61F` and the same
for `5PHS2HPbzMHQ5PVWMJMdABqhUNoZdKvLjqDfybHdySk8`: at least 0.001 SOL each (0.002 now).

**4.6 Publish:** put `T` in `web/launch.js` `ALTS.mainnet` (the page checks it with `altOk`), commit, recopy
`web/launch.js` into the site with the values of §4.7, and only then open mainnet launches on the page.

### 4.8 Done (2026-12-11, from `owner-deployer.json`, through Helius)

| Program | Id | Deploy signature | Check |
|---|---|---|---|
| Lean AMM copy | `BgUcdcjV71LtCFMa8cKqa2EitBgVVuSsffxC9cs57ptN` | `64kNCfNfTogodyrboX62qsAHr65CBe9dJmrLWGvVxQvNjoBw1ybyfuYYjq88JJk9FVztusTNKr5rCLYupyBzBNrP` | Authority none, 22,408 bytes, dump = build (c4f6e7e8…) |
| cpmm | `AYfyDUMDZ6ByEF2YuneQUdmbvj6BX6cuyd2GJ15JG1Yt` | `2fMi1mmKnrFXofwedvp2xbjAzyLpK8o8Ez6wYHa5ZJ1ccDuYTauc7BVyB6yomDPpQzbjpChPyHy5XNcfA7T9Gimu` | Authority none, 60,160 bytes, dump = build (de5d2581…) |
| damm | `3mYWY2kgxzKf2JuitQReA8i8hXXjfXAmY7JQDj5nchKx` | `5yaB9u9DmXk9uCtpXcu1mBiP7UiEJFyKmPeJxb1ZXjALgH95cjcoGJNLuKFm3cip7y1SR713Sk3cYzsQ8q6tHxNz` | Authority none, 58,680 bytes, dump = build (bc7c0a4f…) |
| amm | `3n692FrkAEfVgvrX3e9tgFMnrQTu5o6Y44phakKVTbkG` | `2mmGJKzY5tSZbqHAMmrmfjiTApXYypFkviDEHExJMpzdCif7RM7AgkwxQt7zjkYKXshQvi3U6K2L7BdMTYnQ3erK` | Authority none, 58,152 bytes, dump = build (7ac18294…) |

Lookup table `AJEm4911Hhezf2i7rL9jGZp4gGdG8nP2QdyWmhbfVXzX`: created (`5MuY267N…`), extended with the 17 addresses
(`NkNq56Xa…`), frozen (`r79ffyMb…`); authority none; `altOk` true against mainnet.

Two things that differ from §4.2–4.4 as written:
- `program deploy --use-rpc` lost buffer writes once on mainnet (the first cpmm buffer differed from the build in
  24,768 bytes and the deploy failed; the buffer was closed, its rent back). The launch programs were then each written
  with `program write-buffer --buffer <a keypair kept in mainnet/buffers/>`, the buffer dumped and compared with the
  build byte for byte (rewritten until equal), and only then `program deploy --final --buffer <it>`.
- `address-lookup-table create` from the CLI fails under Alpenglow: processed, confirmed and finalized are the same
  slot, which the SlotHashes sysvar does not list yet ("is not a recent slot"). The table was made with web3.js and a
  slot read from SlotHashes itself.

### 4.7 Site config (for the site agent)

`web/config.js` `launches["mainnet-beta"]` (proofs.leanclient.app), to set once §4.2–4.4 pass; `alt` is the table
`T` of §4.4, to be filled after it is created and frozen:

```js
    "mainnet-beta": { amm: { program: "3n692FrkAEfVgvrX3e9tgFMnrQTu5o6Y44phakKVTbkG", build: "7ac182947e8949f1ea2f8f216127480bd618b69a1bc6ac9b2c81abdb2cdcb449", size: 58152 },
      cpmm: { program: "AYfyDUMDZ6ByEF2YuneQUdmbvj6BX6cuyd2GJ15JG1Yt", build: "de5d2581a7b1816e5d5343da1327ebc21e0034670775fc2af6e1a46c6284af75", size: 60160 },
      damm: { program: "3mYWY2kgxzKf2JuitQReA8i8hXXjfXAmY7JQDj5nchKx", build: "bc7c0a4f7aadc035fa6aae0e5ebbc8bd7ca1be933b02b151ee2b9914478df344", size: 58680 },
      alt: "AJEm4911Hhezf2i7rL9jGZp4gGdG8nP2QdyWmhbfVXzX" },
```

With it, the frozen Lean AMM copy the AMM build pins: `BgUcdcjV71LtCFMa8cKqa2EitBgVVuSsffxC9cs57ptN` (sha256
`c4f6e7e839035d6678a063f2bd9044472736e1db6e0ce46c183dd3bae0cfb48a`, 22,408 bytes), and the fee addresses the page
shows: treasury `5nz2dksxmDg2wwbbTEdQuYsn6KgwWmgMxog4xeYqC61F`, buyback `5PHS2HPbzMHQ5PVWMJMdABqhUNoZdKvLjqDfybHdySk8`.
The site's `src/launch.js` is this repository's `web/launch.js` (with `ALTS.mainnet` = `T`).

## 4.9 v5 on mainnet (2026-12-11)

The pool and LP terms (stop at the hard cap; the LP locked for ever with its fee rights at a recorded destination,
through Raydium's locking program on CPMM and a permanently locked position on DAMM v2, or sent unlocked, or burned
on the Lean AMM; CPMM fee tiers; DAMM v2 fees), with the two fixes of the independent review (LockLp measures what it
moves; Announce checks the CPMM fee tier). Deployed from the owner's wallet `FPgQsNzM…` (1.4839 → 0.9841 SOL), the
same method as §4.8: each buffer written with a kept keypair and dumped and compared with the build before
`deploy --final --buffer` (the Lean AMM's first buffer came back short of the build and was written again), then
each program dumped and compared again. The deployer keeps the v5 program keypairs outside this repository.

| Build | Program | SHA-256 | Bytes | Deploy |
|---|---|---|---|---|
| `lean_launch_amm.so` | `FgaGBnR2mw3Yjqifmb78JXBpDXHH2FkxbCxutHBdx44N` | `9b2d5ff0a40747543fd9380296e3cb45cded508f801785404eb10b2d1b8d17c0` | 61,504 | `35gQE9XqZdEvTNQjD7zkNz8DyNmVyyscZezPwirwhDSyu7jwgMxziAzS4CnUcuHivVe4zyFHC3ckoYMaEeFHaQKQ` |
| `lean_launch_cpmm.so` | `Hg6wmthzWZcsZAK2iq4kRSxYxVKLpyCgQGsfhbd3XLgd` | `be58b16362b15034f0a4074f912dc78ea515f6b10da5941ce5bcb5a7f761f4cd` | 66,944 | `35moyk4ZJCTbDzEZ6sJMkg5fXQo6k4frYf7Ji3uZ8fJDdHkW8eaHLHsjzVtYgympA8xoahWPod5qFDSXu1KHAokm` |
| `lean_launch_damm.so` | `C6ajA8V37cYSuDwxaiegExSAZ5CZNghs2ToXQwDLYFsj` | `e3b35b3a75470bad4724b370adc174881e33608768071b57c24c6e1085ef3028` | 64,224 | `4bCyMLGV7C6EFJtC9aTjw5CsRac3qv1byX9g9TPMpAucTAe4zvfJ86YXZ8PiYQFcoXjTNQ5yZa1EKg4xHEA9wTT` |

All three: Authority none; dump equal to the build. The lookup table `zUuxR62oX9oAEewDyX8ZgkwCcWsBt5o4hZR5Ch9BXqR`
(`altAddresses(NETS.mainnet)`, 20 addresses: v4's 17 and Raydium's locking program, its authority, Metaplex): create
`2HVL1KNb…`, extend `3xmmBi2S…`, freeze `3Y2yXMcs…`. The fee addresses hold 0.002 SOL each. The v4 programs of §4.8
stay on chain, frozen, unused (no launch was announced on them).

## 4.10 Wallet limits on mainnet (2026-12-13)

The [three additional frozen deployments](CAPPED.md#mainnet-programs) accept a cumulative limit per wallet for a SOL presale. Each program uses a different address from its uncapped v5 counterpart. See the linked slots, executable sizes, checksums and replay commands there. The existing sales keep their original owner program and terms.
