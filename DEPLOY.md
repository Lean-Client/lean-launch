# Deploying Lean Launch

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
| `build/lean_launch_amm_devnet.so` | 64,320 | `b309b63b95a5e816f460644b3d7be0c9fb274be66243a582b91ba990488a7a85` |
| `build/lean_launch_cpmm_devnet.so` | 66,376 | `5b005a5aca493305faf74505a99505fe8986de2428eae66c09bfd580ce5e1915` |
| `build/lean_launch_damm_devnet.so` | 64,888 | `1b066081bb0706c794fc52b39b640db600f5700d497416ce126f623ead2cdcd5` |
| `build/lean_launch_amm.so` (mainnet) | 57,888 | `a4b4e61ca460d81db0bcc27b95aa2269f6e3ea64184a3ee16cc1012f63c658a0` |
| `build/lean_launch_cpmm.so` (mainnet) | 59,944 | `2212482699797212b2901b4b5c502bce7cecc73fde1ab8934addb6f84c589ffa` |
| `build/lean_launch_damm.so` (mainnet) | 58,424 | `912ffca6cd28f00fd2900456c76df11276821b3bd40d4554a9070ce3dd7ac9a3` |
| `tests/programs/lean_amm.so` (the Lean AMM build to deploy frozen; = `/home/ubuntu/lean-amm/build/lean_amm.so`) | 22,408 | `c4f6e7e839035d6678a063f2bd9044472736e1db6e0ce46c183dd3bae0cfb48a` |

Check a file before deploying it: `sha256sum <file>` must print the hash above.

## 1. Keys

All in `/home/ubuntu/.config/lean-launch/{devnet,mainnet}/` (directories mode 700, files mode 600), made fresh for
this project. The program ids are in `web/launch.js` (`PROGRAM_IDS`, `NETS`); the frozen Lean AMM's ids and the fee
destinations are compiled into the builds (`LeanLaunch/Keys.lean`, written by `scripts/keys.mjs`).

| File | devnet address | mainnet address |
|---|---|---|
| `deployer.json` (fee payer) | `GS9oLBwqu8FQg6Jcq3EVHYUfXRspguijXy2m8bpYPHq8` | not used (the owner's wallet pays) |
| `lean_amm.json` (the frozen Lean AMM copy) | `HahrVLi2i6VpjhdfxMPhgbMTrfZqcosMGmov3YQ5qTLQ` | `BgUcdcjV71LtCFMa8cKqa2EitBgVVuSsffxC9cs57ptN` |
| `lean_launch_amm.json` (devnet: `v3/lean_launch_amm.json`) | `2hBNXjjw1A2WoL18oXvrNCxm7LvEAqZ9BR6fSS9nLLKg` | `3n692FrkAEfVgvrX3e9tgFMnrQTu5o6Y44phakKVTbkG` |
| `lean_launch_cpmm.json` (devnet: `v3/lean_launch_cpmm.json`) | `BrshD1zxda84WwEufn99r9z4JqvEazM9ngfy4cJYTvWD` | `AYfyDUMDZ6ByEF2YuneQUdmbvj6BX6cuyd2GJ15JG1Yt` |
| `lean_launch_damm.json` (devnet: `v3/lean_launch_damm.json`) | `GufiF1SkXDVYNboDWGXY2pkThueobWAc27AacM3SZBGd` | `3mYWY2kgxzKf2JuitQReA8i8hXXjfXAmY7JQDj5nchKx` |

The mainnet fee destinations are not keys of this project: two addresses the owner controls (§4.0), treasury
`5nz2dksxmDg2wwbbTEdQuYsn6KgwWmgMxog4xeYqC61F` and buyback `5PHS2HPbzMHQ5PVWMJMdABqhUNoZdKvLjqDfybHdySk8` (their
keypairs are the owner's, in `mainnet/fees/`; nothing here reads them).

**Mainnet fee payer and deployer: the owner's wallet `/home/ubuntu/.config/lean-launch/mainnet/owner-deployer.json`**
(`FPgQsNzM9kyPYP9bVM5513mDJNbqKGLkAtirSGC9h37F`; 4.93 SOL when read on 2026-12-11). Refer to it by path only.

## 2. What each program costs

Rent is `(128 + bytes) × 2,575` lamports (devnet and mainnet since SIMD-0437's third step; `solana rent`). A `--final` deploy writes the ELF into a buffer account (ELF + 37 bytes),
then makes the program-data account (ELF + 45 bytes) and the program account (36 bytes, 0.0011 SOL) and gives the
buffer's rent back: while it runs it needs the buffer's rent too. Fees: about 5,000 lamports per write transaction,
one per kilobyte or so.

| Program | ELF bytes | Program data | Buffer (returned) | **Stays** | **Needed while it deploys** |
|---|---|---|---|---|---|
| frozen Lean AMM copy (each cluster) | 22,408 | 0.0581 | 0.0581 | **0.0586** | **0.1167** |
| `lean_launch_cpmm_devnet` | 66,376 | 0.1714 | 0.1713 | **0.1718** | **0.3431** |
| `lean_launch_damm_devnet` | 64,888 | 0.1675 | 0.1675 | **0.1680** | **0.3355** |
| `lean_launch_amm_devnet` | 64,320 | 0.1661 | 0.1660 | **0.1665** | **0.3325** |
| `lean_launch_cpmm` (mainnet) | 59,944 | 0.1548 | 0.1548 | **0.1552** | **0.3100** |
| `lean_launch_damm` (mainnet) | 58,424 | 0.1509 | 0.1509 | **0.1513** | **0.3022** |
| `lean_launch_amm` (mainnet) | 57,888 | 0.1495 | 0.1495 | **0.1499** | **0.2994** |

Also: the lookup table 0.0020 SOL (devnet, 19 addresses) / 0.0019 SOL (mainnet, 17); an associated SPL
token account 0.00075 SOL; a Token-2022 associated account with the immutable-owner extension 0.00077 SOL.

## 3. Devnet

The devnet builds pin devnet USDC (`4zMMC9…`), devnet Raydium CPMM, DAMM v2, the frozen Lean AMM copy above, and the
lean-proofs devnet treasury: SOL fees to its treasury admin `9eGyw8gb…` (treasury share) and its current treasury
config `Gj2uVn22iZsiAUf5iB9LFg98xn8UWcyJ9VBeAZJit1QG` (program `CBGzvsv8…`; buyback pot: the lamports its `Buyback`
spends); USDC fees to the associated USDC accounts of the treasury admin
(`GuQycsetax8ZkewGsTfa2dUegAJV98uj7ZwUQTdzSSFL`) and of that treasury's authority `Fx5djnXx…`
(`AACH4Mm9BAiGWY6QmGNd6bwYQH2WqHWSsDnti1eKGMPD`). Notice 60 s, finalize window 10 minutes.

**SOL needed:** the programs leave 0.5648 SOL of rent and need **0.7309 SOL** at the worst moment (the last launch
build's buffer on top of everything deployed before it, in the order below); the table and the two USDC accounts
add 0.0035. **Transfer 0.7600 SOL** to the devnet deployer (a 0.025 SOL margin for fees and retries), and about
0.8 SOL more for the end-to-end runs (§3.6: each CPMM pool costs its 0.15 SOL fee). (A `--final` program cannot be
replaced: new builds get new program ids; the devnet deployments of older builds are in devnet.json.)

```sh
K=/home/ubuntu/.config/lean-launch/devnet
D=$K/deployer.json
RPC=$HELIUS_DEVNET_RPC_URL
```

**3.1 Fund the deployer** from the lean-proofs devnet wallet `/home/ubuntu/.config/lean-proof-market/devnet-deployer.json`
(`APZHcFXNkypZEsgUDoR2G7BGNtjjFy98HBeaBpRRnv5B`, the lean-proofs devnet upgrade authority: 6.49 devnet SOL on
2026-12-11; the role keys in `/home/ubuntu/.config/lean-proof-market/devnet/` hold at most 0.32 SOL each, too little):

```sh
$SOL transfer -u "$RPC" --keypair /home/ubuntu/.config/lean-proof-market/devnet-deployer.json \
  --allow-unfunded-recipient GS9oLBwqu8FQg6Jcq3EVHYUfXRspguijXy2m8bpYPHq8 2.0200
$SOL balance -u "$RPC" GS9oLBwqu8FQg6Jcq3EVHYUfXRspguijXy2m8bpYPHq8     # 2.0200 SOL
```

**3.2 The frozen Lean AMM copy** (0.3155 SOL while deploying):

```sh
sha256sum tests/programs/lean_amm.so      # c4f6e7e839035d6678a063f2bd9044472736e1db6e0ce46c183dd3bae0cfb48a
$SOL program deploy -u "$RPC" --final --keypair $D --program-id $K/lean_amm.json tests/programs/lean_amm.so
```

Verify (after every deploy, with that program's id and file):

```sh
check() { $SOL program show -u "$1" "$2" | grep -E 'Authority: none' && $SOL program dump -u "$1" "$2" /tmp/dump.so \
  && cmp /tmp/dump.so "$3" && echo "$2: frozen, bytes = $3"; }
check "$RPC" HahrVLi2i6VpjhdfxMPhgbMTrfZqcosMGmov3YQ5qTLQ tests/programs/lean_amm.so
```

**3.3 The launch programs**, each `--final`, largest first so that the smallest buffer comes last:

```sh
$SOL program deploy -u "$RPC" --final --keypair $D --program-id $K/v3/lean_launch_cpmm.json build/lean_launch_cpmm_devnet.so
check "$RPC" BrshD1zxda84WwEufn99r9z4JqvEazM9ngfy4cJYTvWD build/lean_launch_cpmm_devnet.so
$SOL program deploy -u "$RPC" --final --keypair $D --program-id $K/v3/lean_launch_damm.json build/lean_launch_damm_devnet.so
check "$RPC" GufiF1SkXDVYNboDWGXY2pkThueobWAc27AacM3SZBGd build/lean_launch_damm_devnet.so
$SOL program deploy -u "$RPC" --final --keypair $D --program-id $K/v3/lean_launch_amm.json build/lean_launch_amm_devnet.so
check "$RPC" 2hBNXjjw1A2WoL18oXvrNCxm7LvEAqZ9BR6fSS9nLLKg build/lean_launch_amm_devnet.so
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
third deployment); (c) the owner's approval of the builds below. Nothing in this section has been run: no mainnet
transaction has been sent.

**4.0 The fee addresses and the builds (done 2026-12-11).** The owner's two addresses, compiled into the mainnet
builds (`scripts/keys.mjs` `MAINNET`, `LeanLaunch/Keys.lean`, `tests/keys.json`, `web/launch.js` `NETS.mainnet`):

| Share | Address | Balance (2026-12-11) |
|---|---|---|
| treasury (2.5%) | `5nz2dksxmDg2wwbbTEdQuYsn6KgwWmgMxog4xeYqC61F` | 0.002 SOL |
| buyback (2.5%, and a SOL Finalize's venue rounding, at most 16 lamports) | `5PHS2HPbzMHQ5PVWMJMdABqhUNoZdKvLjqDfybHdySk8` | 0.002 SOL |

Each must hold at least 0.001 SOL before the first Finalize (the fee arrives as a System transfer; an empty address
receiving less than its rent-exempt minimum, 329,600 lamports, makes the Finalize fail): both do. If the owner ever
empties one, fund it again (`$SOL transfer $U --keypair $O --allow-unfunded-recipient <address> 0.001`).

The builds were made and checked with:

```sh
node scripts/keys.mjs                    # writes LeanLaunch/Keys.lean and tests/keys.json
make mainnet test sums check-built proofs web-test web-fixtures   # web-fixtures, then web-test again
```

| File | Bytes | sha256 |
|---|---|---|
| `build/lean_launch_amm.so` | 57,888 | `a4b4e61ca460d81db0bcc27b95aa2269f6e3ea64184a3ee16cc1012f63c658a0` |
| `build/lean_launch_cpmm.so` | 59,944 | `2212482699797212b2901b4b5c502bce7cecc73fde1ab8934addb6f84c589ffa` |
| `build/lean_launch_damm.so` | 58,424 | `912ffca6cd28f00fd2900456c76df11276821b3bd40d4554a9070ce3dd7ac9a3` |
| `tests/programs/lean_amm.so` (the frozen Lean AMM copy; rebuilt from lean-amm 80794fa: the same bytes) | 22,408 | `c4f6e7e839035d6678a063f2bd9044472736e1db6e0ce46c183dd3bae0cfb48a` |

`make test` (1092 passed, 0 failed, with the clusters' features, `tests/features.txt` refreshed: unchanged) runs these
very files (each also equal, byte for byte, to its `…_main_test.so`): on each venue a whole SOL launch (Announce;
four contributions, 152 SOL against a 100 SOL hard cap; Finalize by a stranger as a v0 transaction with the lookup
table; each claim's tokens and excess back; the team's vesting to its end), refunds by anyone and Reclaim on a missed
soft cap, a launch past its deadline refunded, a cancel, a protocol handover (Lean AMM and CPMM: the LP to the
protocol; DAMM v2: the position stays locked, the handover staged), and a USDC launch refused. The fee of each
Finalize: used 100 SOL, **+2.5 SOL to `5nz2dk…` and +2.5 SOL to `5PHS2H…`**, the venue leaving 0 lamports. USDC
launches are off on mainnet; turning them on later needs the two addresses' associated USDC accounts in
`MAINNET.treasuryUsdc` / `.buybackUsdc` with `usdc: true` (and `NETS.mainnet`), and new builds at new program ids.

**Program ids** (keypairs in `/home/ubuntu/.config/lean-launch/mainnet/`; none of the four held an account at slot
480,111,141, read through Helius on 2026-12-11):

| Keypair | Program id | File to deploy |
|---|---|---|
| `lean_amm.json` | `BgUcdcjV71LtCFMa8cKqa2EitBgVVuSsffxC9cs57ptN` | `tests/programs/lean_amm.so` |
| `lean_launch_cpmm.json` | `AYfyDUMDZ6ByEF2YuneQUdmbvj6BX6cuyd2GJ15JG1Yt` | `build/lean_launch_cpmm.so` |
| `lean_launch_damm.json` | `3mYWY2kgxzKf2JuitQReA8i8hXXjfXAmY7JQDj5nchKx` | `build/lean_launch_damm.so` |
| `lean_launch_amm.json` | `3n692FrkAEfVgvrX3e9tgFMnrQTu5o6Y44phakKVTbkG` | `build/lean_launch_amm.so` |

**SOL needed** (the owner's wallet `owner-deployer.json`, `FPgQsNzM…`, pays everything; 4.9309 SOL on 2026-12-11).
Rent `(128 + bytes) × 2,575` lamports, as above:

| Step | Stays | Needed while it runs |
|---|---|---|
| 4.2 frozen Lean AMM copy | 0.0586 | 0.1167 |
| 4.3 `lean_launch_cpmm` | 0.1552 | 0.3100 |
| 4.3 `lean_launch_damm` | 0.1513 | 0.3022 |
| 4.3 `lean_launch_amm` | 0.1499 | 0.2994 |
| 4.4 lookup table (17 addresses: create 0.000474 + extend 0.001401) | 0.0019 | 0.0019 |
| fees (about 200 write transactions at 5,000 lamports, priority 20,000 µlamports/CU) | under 0.005 | |
| **In all** | **0.5169 + fees** | **0.6645 at the worst moment** (the last program's buffer on top of all before it) |

The wallet is left with about 4.41 SOL. A deploy that stops part way leaves its buffer (the "needed" minus "stays"
column) until resumed or closed (below).

**4.1 Set up and check before sending anything:**

```sh
K=/home/ubuntu/.config/lean-launch/mainnet
O=$K/owner-deployer.json
U="-u $HELIUS_RPC_URL --with-compute-unit-price 20000 --use-rpc"     # never `set -x`: it would print the URL
$SOL address -k $O                        # FPgQsNzM9kyPYP9bVM5513mDJNbqKGLkAtirSGC9h37F
$SOL balance -u "$HELIUS_RPC_URL" -k $O   # at least 0.70 SOL
for f in lean_amm lean_launch_cpmm lean_launch_damm lean_launch_amm; do echo "$f $($SOL address -k $K/$f.json)"; done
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
$SOL program deploy $U --final --keypair $O --program-id $K/lean_amm.json tests/programs/lean_amm.so
check "$HELIUS_RPC_URL" BgUcdcjV71LtCFMa8cKqa2EitBgVVuSsffxC9cs57ptN tests/programs/lean_amm.so
```

**4.3 The launch programs**, largest first, each verified before the next:

```sh
$SOL program deploy $U --final --keypair $O --program-id $K/lean_launch_cpmm.json build/lean_launch_cpmm.so   # 0.3100 / 0.1552
check "$HELIUS_RPC_URL" AYfyDUMDZ6ByEF2YuneQUdmbvj6BX6cuyd2GJ15JG1Yt build/lean_launch_cpmm.so
$SOL program deploy $U --final --keypair $O --program-id $K/lean_launch_damm.json build/lean_launch_damm.so   # 0.3022 / 0.1513
check "$HELIUS_RPC_URL" 3mYWY2kgxzKf2JuitQReA8i8hXXjfXAmY7JQDj5nchKx build/lean_launch_damm.so
$SOL program deploy $U --final --keypair $O --program-id $K/lean_launch_amm.json build/lean_launch_amm.so     # 0.2994 / 0.1499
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

### 4.7 Site config (for the site agent)

`web/config.js` `launches["mainnet-beta"]` (proofs.leanclient.app), to set once §4.2–4.4 pass; `alt` is the table
`T` of §4.4, to be filled after it is created and frozen:

```js
    "mainnet-beta": { amm: { program: "3n692FrkAEfVgvrX3e9tgFMnrQTu5o6Y44phakKVTbkG", build: "a4b4e61ca460d81db0bcc27b95aa2269f6e3ea64184a3ee16cc1012f63c658a0", size: 57888 },
      cpmm: { program: "AYfyDUMDZ6ByEF2YuneQUdmbvj6BX6cuyd2GJ15JG1Yt", build: "2212482699797212b2901b4b5c502bce7cecc73fde1ab8934addb6f84c589ffa", size: 59944 },
      damm: { program: "3mYWY2kgxzKf2JuitQReA8i8hXXjfXAmY7JQDj5nchKx", build: "912ffca6cd28f00fd2900456c76df11276821b3bd40d4554a9070ce3dd7ac9a3", size: 58424 },
      alt: "<T: the frozen mainnet lookup table, §4.4>" },
```

With it, the frozen Lean AMM copy the AMM build pins: `BgUcdcjV71LtCFMa8cKqa2EitBgVVuSsffxC9cs57ptN` (sha256
`c4f6e7e839035d6678a063f2bd9044472736e1db6e0ce46c183dd3bae0cfb48a`, 22,408 bytes), and the fee addresses the page
shows: treasury `5nz2dksxmDg2wwbbTEdQuYsn6KgwWmgMxog4xeYqC61F`, buyback `5PHS2HPbzMHQ5PVWMJMdABqhUNoZdKvLjqDfybHdySk8`.
The site's `src/launch.js` is this repository's `web/launch.js` (with `ALTS.mainnet` = `T`).
