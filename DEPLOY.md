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
make check-built      # the recorded .so (build/SHA256SUMS: the devnet builds, and the mainnet ones once made) are
                      # rebuilt byte for byte from the proven source, and the ones the last `make test` ran
make proofs           # every slot rests on propext, Classical.choice, Quot.sound only
make web-test         # web/launch.js against the LiteSVM fixtures
```

| File | Bytes | sha256 |
|---|---|---|
| `build/lean_launch_amm_devnet.so` | 64,496 | `ea25324bcf15ff37645b65821a36bc95a41aed5ff6c0b4846cfd250d6426bfcf` |
| `build/lean_launch_cpmm_devnet.so` | 66,528 | `ead7deaff951668e1bb591d0bf912ba6885ec73e7dc0a2b0982a48c387a538be` |
| `build/lean_launch_damm_devnet.so` | 64,976 | `cb24c843089e39325c4c543018347b16a5faae2e3f8ae9f9fd1f4768d84ae229` |
| `build/lean_launch_{amm,cpmm,damm}.so` (mainnet) | about 58,064 / 60,096 / 58,512 | made by `make mainnet` once the owner's fee addresses are in (§4.0) |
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
| `lean_launch_amm.json` (devnet: `v2/lean_launch_amm.json`) | `314qcC1KmGxwJzGJCB4hHPBrr7dduhAQfJdzXy6VnMcZ` | `3n692FrkAEfVgvrX3e9tgFMnrQTu5o6Y44phakKVTbkG` |
| `lean_launch_cpmm.json` (devnet: `v2/lean_launch_cpmm.json`) | `BFyMVQn36bGYAhTytk9n3f2pESxKvwCZxuvQ6Jzyx6xT` | `AYfyDUMDZ6ByEF2YuneQUdmbvj6BX6cuyd2GJ15JG1Yt` |
| `lean_launch_damm.json` (devnet: `v2/lean_launch_damm.json`) | `7TtHHThvFdrsmyzSu7kz9U6hCazxJp5KnCVCx36iMb8s` | `3mYWY2kgxzKf2JuitQReA8i8hXXjfXAmY7JQDj5nchKx` |

The mainnet fee destinations are not keys of this project: two addresses the owner controls (§4.0).

**Mainnet fee payer and deployer: the owner's wallet `/home/ubuntu/.config/lean-launch/mainnet/owner-deployer.json`**
(`FPgQsNzM9kyPYP9bVM5513mDJNbqKGLkAtirSGC9h37F`; 4.93 SOL when read on 2026-12-11). Refer to it by path only.

## 2. What each program costs

Rent is `(128 + bytes) × 6,960` lamports. A `--final` deploy writes the ELF into a buffer account (ELF + 37 bytes),
then makes the program-data account (ELF + 45 bytes) and the program account (36 bytes, 0.0011 SOL) and gives the
buffer's rent back: while it runs it needs the buffer's rent too. Fees: about 5,000 lamports per write transaction,
one per kilobyte or so.

| Program | ELF bytes | Program data | Buffer (returned) | **Stays** | **Needed while it deploys** |
|---|---|---|---|---|---|
| frozen Lean AMM copy (each cluster) | 22,408 | 0.1572 | 0.1571 | **0.1583** | **0.3155** |
| `lean_launch_cpmm_devnet` | 66,528 | 0.4642 | 0.4642 | **0.4654** | **0.9296** |
| `lean_launch_damm_devnet` | 64,976 | 0.4534 | 0.4534 | **0.4546** | **0.9080** |
| `lean_launch_amm_devnet` | 64,496 | 0.4501 | 0.4500 | **0.4512** | **0.9013** |
| `lean_launch_cpmm` (mainnet, about) | 60,096 | 0.4195 | 0.4194 | **0.4206** | **0.8400** |
| `lean_launch_damm` (mainnet, about) | 58,512 | 0.4084 | 0.4084 | **0.4096** | **0.8180** |
| `lean_launch_amm` (mainnet, about) | 58,064 | 0.4053 | 0.4053 | **0.4065** | **0.8117** |

Also: the lookup table 0.0055 SOL (devnet, 19 addresses) / 0.0051 SOL (mainnet, 17); an associated SPL
token account 0.0020 SOL; a Token-2022 associated account with the immutable-owner extension 0.0021 SOL.

## 3. Devnet

The devnet builds pin devnet USDC (`4zMMC9…`), devnet Raydium CPMM, DAMM v2, the frozen Lean AMM copy above, and the
lean-proofs devnet treasury: SOL fees to its treasury admin `9eGyw8gb…` (treasury share) and its current treasury
config `Gj2uVn22iZsiAUf5iB9LFg98xn8UWcyJ9VBeAZJit1QG` (program `CBGzvsv8…`; buyback pot: the lamports its `Buyback`
spends); USDC fees to the associated USDC accounts of the treasury admin
(`GuQycsetax8ZkewGsTfa2dUegAJV98uj7ZwUQTdzSSFL`) and of that treasury's authority `Fx5djnXx…`
(`AACH4Mm9BAiGWY6QmGNd6bwYQH2WqHWSsDnti1eKGMPD`). Notice 60 s, finalize window 10 minutes.

**SOL needed:** the programs leave 1.5295 SOL of rent and need **1.9796 SOL** at the worst moment (the last launch
build's buffer on top of everything deployed before it, in the order below); the table and the two USDC accounts
add 0.0096. **Transfer 2.0200 SOL** to the devnet deployer (a 0.03 SOL margin for fees and retries). (These builds
differ from the ones of 7111bef: a devnet deployment of those is of the older code, and the new builds need new
program ids, since a `--final` program cannot be replaced.)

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
$SOL program deploy -u "$RPC" --final --keypair $D --program-id $K/v2/lean_launch_cpmm.json build/lean_launch_cpmm_devnet.so
check "$RPC" BFyMVQn36bGYAhTytk9n3f2pESxKvwCZxuvQ6Jzyx6xT build/lean_launch_cpmm_devnet.so
$SOL program deploy -u "$RPC" --final --keypair $D --program-id $K/v2/lean_launch_damm.json build/lean_launch_damm_devnet.so
check "$RPC" 7TtHHThvFdrsmyzSu7kz9U6hCazxJp5KnCVCx36iMb8s build/lean_launch_damm_devnet.so
$SOL program deploy -u "$RPC" --final --keypair $D --program-id $K/v2/lean_launch_amm.json build/lean_launch_amm_devnet.so
check "$RPC" 314qcC1KmGxwJzGJCB4hHPBrr7dduhAQfJdzXy6VnMcZ build/lean_launch_amm_devnet.so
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

**Not before:** (a) counsel's review of the product (DESIGN.md §10.1); (b) devnet §3 done; (c) the owner's two fee
addresses (§4.0).

**4.0 The fee addresses, then the builds.** The owner gives two addresses he controls (wallets or multisig vaults,
e.g. Squads): the treasury share's and the buyback share's (the buyback one also receives a SOL Finalize's venue
rounding, at most 16 lamports). Put them in `scripts/keys.mjs` (`MAINNET.treasury`, `MAINNET.buyback`; they must
differ), then:

```sh
node scripts/keys.mjs                    # writes LeanLaunch/Keys.lean and tests/keys.json
# web/launch.js NETS.mainnet.treasury / .buyback: the same two addresses (make web-test checks it)
make mainnet test sums check-built proofs web-test   # make mainnet refuses while the addresses are placeholders
```

Record the three new sha256 (`build/SHA256SUMS`) here and in README, and commit. The mainnet builds take **no USDC
launch**; to turn USDC on later, create the two addresses' associated USDC accounts, put them in
`MAINNET.treasuryUsdc` / `MAINNET.buybackUsdc` with `usdc: true` (and `NETS.mainnet` likewise), and make new builds
(new program ids).

**Fund each fee address with 0.001 SOL before the first Finalize.** The fee arrives as a System transfer; an empty
address that receives less than its rent-exempt minimum (890,880 lamports for a wallet) makes the Finalize fail, and
a launch using less than 0.0357 SOL pays each address less than that. Funded, nothing can fail on that account (if
the owner ever empties one, any finalizer can fund it again in the Finalize transaction). From the owner's wallet
(`$U`, `$O` as set below):

```sh
$SOL transfer $U --keypair $O --allow-unfunded-recipient <treasury address> 0.001
$SOL transfer $U --keypair $O --allow-unfunded-recipient <buyback address> 0.001
```

(A Squads vault is a plain System address: it receives the transfer as any wallet does.)

**SOL needed** (the owner's wallet pays everything): the four programs leave about 1.3950 SOL and need **about
1.8002 SOL** at the worst moment; the table 0.0051; the two fee addresses 0.002. **In all about 1.4021 SOL stays,
1.8002 SOL at the worst moment**, against 4.93 SOL in the wallet (2026-12-11). With
`--with-compute-unit-price 20000 --use-rpc` (as for the farm deploy) add well under 0.01 SOL.

```sh
K=/home/ubuntu/.config/lean-launch/mainnet
O=$K/owner-deployer.json
U="-u $HELIUS_RPC_URL --with-compute-unit-price 20000 --use-rpc"
```

**4.1 The frozen Lean AMM copy:**

```sh
sha256sum tests/programs/lean_amm.so      # c4f6e7e839035d6678a063f2bd9044472736e1db6e0ce46c183dd3bae0cfb48a
$SOL program deploy $U --final --keypair $O --program-id $K/lean_amm.json tests/programs/lean_amm.so
check "$HELIUS_RPC_URL" BgUcdcjV71LtCFMa8cKqa2EitBgVVuSsffxC9cs57ptN tests/programs/lean_amm.so
```

**4.2 The launch programs:**

```sh
$SOL program deploy $U --final --keypair $O --program-id $K/lean_launch_cpmm.json build/lean_launch_cpmm.so
check "$HELIUS_RPC_URL" AYfyDUMDZ6ByEF2YuneQUdmbvj6BX6cuyd2GJ15JG1Yt build/lean_launch_cpmm.so
$SOL program deploy $U --final --keypair $O --program-id $K/lean_launch_damm.json build/lean_launch_damm.so
check "$HELIUS_RPC_URL" 3mYWY2kgxzKf2JuitQReA8i8hXXjfXAmY7JQDj5nchKx build/lean_launch_damm.so
$SOL program deploy $U --final --keypair $O --program-id $K/lean_launch_amm.json build/lean_launch_amm.so
check "$HELIUS_RPC_URL" 3n692FrkAEfVgvrX3e9tgFMnrQTu5o6Y44phakKVTbkG build/lean_launch_amm.so
```

**4.3 The lookup table**, as §3.4 with `$U`, `--keypair $O --authority $O --payer $O` (create: `--authority
FPgQsNzM9kyPYP9bVM5513mDJNbqKGLkAtirSGC9h37F`) and `altAddresses(L.NETS.mainnet)` (17 addresses: the zero key of the
unused USDC fee slots is the System program's, already listed); freeze it, check "Authority: None", put it in
`ALTS.mainnet`.

**4.4 The fee addresses:** funded (§4.0): `$SOL balance $U <address>` shows at least 0.001 SOL for each.

**4.5 Publish:** put the table in `ALTS.mainnet`, recopy `web/launch.js` into the site, and only then open mainnet
launches on the page.
