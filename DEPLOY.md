# Deploying Lean Launch

Nothing here has been sent to any cluster. These are the exact steps, devnet first, then mainnet. Every program is
deployed **`--final`**: no upgrade authority, nobody can change it afterwards. Use the 4.3.0 CLI (the older one
cannot parse sBPF v3). Run from the repository:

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
make web-test         # web/launch.js against the LiteSVM fixtures
```

| File | Bytes | sha256 |
|---|---|---|
| `build/lean_launch_amm.so` | 55,928 | `aabed42af412a64f97df66c256e985ba00e2390174a7cd03a4e736429e10f0b2` |
| `build/lean_launch_cpmm.so` | 58,096 | `aedca28bf389bfad8ca0345e6305cf2cd73e956269e2040ee47038f5d4805d31` |
| `build/lean_launch_damm.so` | 56,576 | `093010c2875dd24010a86753508cd89912cf893c3922f56507feb1b10471d339` |
| `build/lean_launch_amm_devnet.so` | 62,360 | `c638cb49634e31d986e0dcfc75f542ea06ce665f8588409c9cf220795c94335d` |
| `build/lean_launch_cpmm_devnet.so` | 64,528 | `defb76c889a70dd24ce8f86db08220dcdb92e1681f8e02f814e13776da63136f` |
| `build/lean_launch_damm_devnet.so` | 63,040 | `48b354d5592a5bc0a3058bad8002a76063858d6f9b6276874005607e5909b31b` |
| `tests/programs/lean_amm.so` (the Lean AMM build to deploy frozen; = `/home/ubuntu/lean-amm/build/lean_amm.so`) | 22,408 | `c4f6e7e839035d6678a063f2bd9044472736e1db6e0ce46c183dd3bae0cfb48a` |
| `/home/ubuntu/lpm-wt/vaults/build/treasury.so` (the lean-proofs treasury, commit c1cdd87; mainnet only) | 16,032 | `d86302697e4ca30308cb6a1c2e4441a8c21b6a4d3056a728a1ab3714236f29ac` |

Check a file before deploying it: `sha256sum <file>` must print the hash above.

## 1. Keys

All in `/home/ubuntu/.config/lean-launch/{devnet,mainnet}/` (directories mode 700, files mode 600), made fresh for
this project. The program ids are in `web/launch.js` (`PROGRAM_IDS`, `NETS`); the frozen Lean AMM's ids and the
mainnet treasury configs are compiled into the builds (`LeanLaunch/Keys.lean`).

| File | devnet address | mainnet address |
|---|---|---|
| `deployer.json` (fee payer) | `GS9oLBwqu8FQg6Jcq3EVHYUfXRspguijXy2m8bpYPHq8` | not used (the owner's wallet pays) |
| `lean_amm.json` (the frozen Lean AMM copy) | `HahrVLi2i6VpjhdfxMPhgbMTrfZqcosMGmov3YQ5qTLQ` | `BgUcdcjV71LtCFMa8cKqa2EitBgVVuSsffxC9cs57ptN` |
| `lean_launch_amm.json` | `5pMfKjV4JTk4PiAzFWwRqmcPpQN7izn3rvMFXT1tNJEw` | `3n692FrkAEfVgvrX3e9tgFMnrQTu5o6Y44phakKVTbkG` |
| `lean_launch_cpmm.json` | `3me9A7nv77QEQtc5YKvgWXYvYFtV1Hc3JCM4ZS6PvRKk` | `AYfyDUMDZ6ByEF2YuneQUdmbvj6BX6cuyd2GJ15JG1Yt` |
| `lean_launch_damm.json` | `H789TidyLHEkgfiDaJXMXmwj73uTtGdrGK1K7khaQedB` | `3mYWY2kgxzKf2JuitQReA8i8hXXjfXAmY7JQDj5nchKx` |
| `treasury.json` (the treasury program) | — (devnet uses lean-proofs' own) | `Hmzuui9pQhq8AfcaxFsm4u9Au5BntFBYhdhjaLCE6HbB` |
| `treasury-config.json` (the treasury share's config) | — | `Fu4BvWbZkxcsr11QLNoKBNQmj1d12TKJxzzUf3Aegb4M` |
| `buyback-config.json` (the buyback share's config) | — | `Fek2ZbB6ch4fCX9WSpKZPyX9Z1zbRZnKow8o1NvdZwSi` |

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
| `lean_launch_cpmm_devnet` | 64,528 | 0.4503 | 0.4503 | **0.4515** | **0.9021** |
| `lean_launch_damm_devnet` | 63,040 | 0.4400 | 0.4399 | **0.4411** | **0.8813** |
| `lean_launch_amm_devnet` | 62,360 | 0.4352 | 0.4352 | **0.4364** | **0.8719** |
| `lean_launch_cpmm` (mainnet) | 58,096 | 0.4056 | 0.4055 | **0.4067** | **0.8125** |
| `lean_launch_damm` (mainnet) | 56,576 | 0.3950 | 0.3949 | **0.3961** | **0.7913** |
| `lean_launch_amm` (mainnet) | 55,928 | 0.3905 | 0.3904 | **0.3916** | **0.7823** |
| treasury (mainnet) | 16,032 | 0.1128 | 0.1127 | **0.1139** | **0.2268** |

Also: the lookup table 0.0055 SOL (devnet, 19 addresses) / 0.0051 SOL (mainnet, 17); an associated SPL
token account 0.0020 SOL; a Token-2022 associated account with the immutable-owner extension 0.0021 SOL; a
treasury config (336 bytes) 0.0032 SOL.

## 3. Devnet

The devnet builds pin devnet USDC (`4zMMC9…`), devnet Raydium CPMM, DAMM v2, the frozen Lean AMM copy above, and the
lean-proofs devnet treasury: SOL fees to its treasury admin `9eGyw8gb…` (treasury share) and its current treasury
config `Gj2uVn22iZsiAUf5iB9LFg98xn8UWcyJ9VBeAZJit1QG` (program `CBGzvsv8…`; buyback pot: the lamports its `Buyback`
spends); USDC fees to the associated USDC accounts of the treasury admin
(`GuQycsetax8ZkewGsTfa2dUegAJV98uj7ZwUQTdzSSFL`) and of that treasury's authority `Fx5djnXx…`
(`AACH4Mm9BAiGWY6QmGNd6bwYQH2WqHWSsDnti1eKGMPD`). Notice 60 s, finalize window 10 minutes.

**SOL needed:** the programs leave 1.4872 SOL of rent and need **1.9227 SOL** at the worst moment (the last launch
build's buffer on top of everything deployed before it, in the order below); the table and the two USDC accounts
add 0.0096. **Transfer 1.9500 SOL** to the devnet deployer (a 0.02 SOL margin for fees and retries).

```sh
K=/home/ubuntu/.config/lean-launch/devnet
D=$K/deployer.json
```

**3.1 Fund the deployer** from the lean-proofs devnet wallet `/home/ubuntu/.config/lean-proof-market/devnet-deployer.json`
(`APZHcFXNkypZEsgUDoR2G7BGNtjjFy98HBeaBpRRnv5B`, the lean-proofs devnet upgrade authority: 6.49 devnet SOL on
2026-12-11; the role keys in `/home/ubuntu/.config/lean-proof-market/devnet/` hold at most 0.32 SOL each, too little):

```sh
$SOL transfer -u devnet --keypair /home/ubuntu/.config/lean-proof-market/devnet-deployer.json \
  --allow-unfunded-recipient GS9oLBwqu8FQg6Jcq3EVHYUfXRspguijXy2m8bpYPHq8 1.9500
$SOL balance -u devnet GS9oLBwqu8FQg6Jcq3EVHYUfXRspguijXy2m8bpYPHq8     # 1.9500 SOL
```

**3.2 The frozen Lean AMM copy** (0.3155 SOL while deploying):

```sh
sha256sum tests/programs/lean_amm.so      # c4f6e7e839035d6678a063f2bd9044472736e1db6e0ce46c183dd3bae0cfb48a
$SOL program deploy -u devnet --final --keypair $D --program-id $K/lean_amm.json tests/programs/lean_amm.so
```

Verify (after every deploy, with that program's id and file):

```sh
check() { $SOL program show -u "$1" "$2" | grep -E 'Authority: none' && $SOL program dump -u "$1" "$2" /tmp/dump.so \
  && cmp /tmp/dump.so "$3" && echo "$2: frozen, bytes = $3"; }
check devnet HahrVLi2i6VpjhdfxMPhgbMTrfZqcosMGmov3YQ5qTLQ tests/programs/lean_amm.so
```

**3.3 The launch programs**, each `--final`, largest first so that the smallest buffer comes last:

```sh
$SOL program deploy -u devnet --final --keypair $D --program-id $K/lean_launch_cpmm.json build/lean_launch_cpmm_devnet.so
check devnet 3me9A7nv77QEQtc5YKvgWXYvYFtV1Hc3JCM4ZS6PvRKk build/lean_launch_cpmm_devnet.so
$SOL program deploy -u devnet --final --keypair $D --program-id $K/lean_launch_damm.json build/lean_launch_damm_devnet.so
check devnet H789TidyLHEkgfiDaJXMXmwj73uTtGdrGK1K7khaQedB build/lean_launch_damm_devnet.so
$SOL program deploy -u devnet --final --keypair $D --program-id $K/lean_launch_amm.json build/lean_launch_amm_devnet.so
check devnet 5pMfKjV4JTk4PiAzFWwRqmcPpQN7izn3rvMFXT1tNJEw build/lean_launch_amm_devnet.so
```

If a deploy stops part way: `$SOL program show -u devnet --buffers --keypair $D` lists the buffer; resume with
`--buffer <keypair of the buffer>` or close it (`$SOL program close -u devnet --buffers --keypair $D`) to get its rent back.

**3.4 The lookup table** (web/INTERFACE.md §4.2), made by the deployer and frozen (0.0055 SOL):

```sh
$SOL address-lookup-table create -u devnet --keypair $D --authority GS9oLBwqu8FQg6Jcq3EVHYUfXRspguijXy2m8bpYPHq8 --payer $D
# prints the table's address: T
$SOL address-lookup-table extend -u devnet --keypair $D --authority $D --payer $D T --addresses $(node -e "import('./web/launch.js').then(L => console.log(L.altAddresses(L.NETS.devnet).map(String).join()))")
# a slot later:
$SOL address-lookup-table freeze -u devnet --keypair $D --authority $D T --bypass-warning
$SOL address-lookup-table get -u devnet T     # 19 addresses in altAddresses' order, "Lookup Table Authority: None"
```

Put `T` in `web/launch.js` `ALTS.devnet` (the page checks it with `altOk`).

**3.5 The treasury and buyback accounts.** The SOL destinations exist (the admin wallet; the config). Make the two
USDC fee accounts, so that USDC launches can finalize (0.0041 SOL; anyone may make them):

```sh
$SPL create-account -u devnet --fee-payer $D --owner 9eGyw8gbxfdL4fCcoWZp5GpQ6Ls2QjEPk6ixqGj9msQ4 4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU
$SPL create-account -u devnet --fee-payer $D --owner Fx5djnXxfGUJ5AjFsnVdJtTPENosFXevH4FmkB8bnH9 4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU
$SOL account -u devnet GuQycsetax8ZkewGsTfa2dUegAJV98uj7ZwUQTdzSSFL   # owner TokenkegQ…, 165 bytes
$SOL account -u devnet AACH4Mm9BAiGWY6QmGNd6bwYQH2WqHWSsDnti1eKGMPD
$SOL account -u devnet Gj2uVn22iZsiAUf5iB9LFg98xn8UWcyJ9VBeAZJit1QG   # owner CBGzvsv8…, 336 bytes
```

(`spl-token create-account --owner X MINT` makes X's associated account; the associated token account program
allows an owner off the curve, as both treasury owners here are or may be.)

**3.6 Run launches end to end** through the page (web/launch.js) on each build: Announce (60 s notice), contribute
SOL and USDC, Finalize (the Lean AMM build: `ammPrepare` first), claims, TeamClaim; a missed soft cap: refunds and
Reclaim. CPMM's devnet program checks its own id, so LiteSVM ran only the mainnet CPMM: its devnet Finalize is first
tried here.

## 4. Mainnet

**Not before:** (a) counsel's review of the product (DESIGN.md §10.1); (b) devnet §3 done; (c) the lean-proofs
**market program and its official config on mainnet** (the treasury's `Init` requires that config: DESIGN.md §A.6),
and the Lean AMM's mainnet SOL/$LEAN pool chosen (program `AMXwyCL9aEBrbEWdMEi1ro89VCwPhNrQPdeRkGCf9n8E`, an
upgradeable program, A = the native mint, B = $LEAN `B2HU7PEkoKmhkMhfZa5tFN3YJdwLeLq6Fg85saoo111`); (d) the owner's
choice of the buyback authority key and of `max_in` / `interval` (fixed for ever once the admin is frozen).

The mainnet builds' fee destinations are the two treasury configs (§1); they take **no USDC launch**.

**SOL needed** (the owner's wallet pays everything): the four programs leave 1.3527 SOL and need **1.7434 SOL** at
the worst moment; the table 0.0051; the treasury program 0.1139 (needs 0.2268 while it
deploys) and its two configs with their wSOL and $LEAN accounts 0.0147. **In all 1.4864 SOL stays,
1.7434 SOL at the worst moment**, against 4.93 SOL in the wallet (2026-12-11). With
`--with-compute-unit-price 20000 --use-rpc` (as for the farm deploy) add well under 0.01 SOL.

```sh
K=/home/ubuntu/.config/lean-launch/mainnet
O=$K/owner-deployer.json
U="-u mainnet-beta --with-compute-unit-price 20000 --use-rpc"
```

**4.1 The frozen Lean AMM copy:**

```sh
sha256sum tests/programs/lean_amm.so      # c4f6e7e839035d6678a063f2bd9044472736e1db6e0ce46c183dd3bae0cfb48a
$SOL program deploy $U --final --keypair $O --program-id $K/lean_amm.json tests/programs/lean_amm.so
check mainnet-beta BgUcdcjV71LtCFMa8cKqa2EitBgVVuSsffxC9cs57ptN tests/programs/lean_amm.so
```

**4.2 The launch programs:**

```sh
$SOL program deploy $U --final --keypair $O --program-id $K/lean_launch_cpmm.json build/lean_launch_cpmm.so
check mainnet-beta AYfyDUMDZ6ByEF2YuneQUdmbvj6BX6cuyd2GJ15JG1Yt build/lean_launch_cpmm.so
$SOL program deploy $U --final --keypair $O --program-id $K/lean_launch_damm.json build/lean_launch_damm.so
check mainnet-beta 3mYWY2kgxzKf2JuitQReA8i8hXXjfXAmY7JQDj5nchKx build/lean_launch_damm.so
$SOL program deploy $U --final --keypair $O --program-id $K/lean_launch_amm.json build/lean_launch_amm.so
check mainnet-beta 3n692FrkAEfVgvrX3e9tgFMnrQTu5o6Y44phakKVTbkG build/lean_launch_amm.so
```

**4.3 The lookup table**, as §3.4 with `$U`, `--keypair $O --authority $O --payer $O` (create: `--authority
FPgQsNzM9kyPYP9bVM5513mDJNbqKGLkAtirSGC9h37F`) and `altAddresses(L.NETS.mainnet)` (17 addresses: the zero key of the
unused USDC fee slots is the System program's, already listed); freeze it, check "Authority: None", put it in
`ALTS.mainnet`.

**4.4 The treasury and buyback accounts: the treasury program and its two configs.** Do this before any launch is
announced: a fee that reaches a config before its `Init` becomes part of its `base` and can never be spent.

```sh
sha256sum /home/ubuntu/lpm-wt/vaults/build/treasury.so      # d86302697e4ca30308cb6a1c2e4441a8c21b6a4d3056a728a1ab3714236f29ac
$SOL program deploy $U --final --keypair $O --program-id $K/treasury.json /home/ubuntu/lpm-wt/vaults/build/treasury.so
check mainnet-beta Hmzuui9pQhq8AfcaxFsm4u9Au5BntFBYhdhjaLCE6HbB /home/ubuntu/lpm-wt/vaults/build/treasury.so
```

Then, for each config (treasury `Fu4BvWbZ…`, authority PDA `3XzGESE3t4UNAxTJeCTzgt2MiJ58zd9fF7zV2fyCbebN` bump 255,
wSOL `AJ8kvdUUAP8GDzA1tU4igzbpjRbGEyMKNKeyWfxN5NMw`, $LEAN `7X4FvZCqS5cngLaYrvrBGmDn2VV7n5JE4Tqn3gShh4Eh`; buyback
`Fek2ZbB6…`, authority `FzJMMaD43P2qkaVu79LvN1E928syiRXN1Kb73Dg9ekdc` bump 251, wSOL
`7U4eTeizDR9tnBdLoWR8eWeaUEWvG22bsrUPZXwPBAiP`, $LEAN `FjMhHZbaxdnWcgok8368uGg5HtoVQ5jd7ZvLftaNfVhA`; the authority is
`findProgramAddress(["trs1", config], treasury)`):

1. the authority's associated wSOL account (SPL Token) and $LEAN account (Token-2022): `$SPL create-account $U
   --fee-payer $O --owner <authority> So11111111111111111111111111111111111111112` and `$SPL create-account $U
   --fee-payer $O --program-id TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb --owner <authority>
   B2HU7PEkoKmhkMhfZa5tFN3YJdwLeLq6Fg85saoo111`;
2. one transaction, signed by the owner's wallet and the config's keypair: System `CreateAccount(config, 336 bytes,
   owner = Hmzuui9p…, 0.0032 SOL)` then the treasury's `Init` (`treasuryInit` in lean-proofs `web/src/market.js`:
   `[0, bump, max_in u64, interval u64]`; accounts admin = the owner's wallet (S), config (S, W), authority (W),
   wSOL, $LEAN, $LEAN mint, the market program, the official market config, the Lean AMM program, the SOL/$LEAN pool,
   the buyback authority, System) — lean-proofs `scripts/devnet-setup.mjs` (`configs`) does this for devnet;
3. freeze the admin: the treasury's `Set` (`treasurySet`: `[1, max_in, interval]`, accounts admin (S), config (W),
   new admin = the config's authority PDA (nobody can sign for it), buyback authority);
4. verify: `$SOL account mainnet-beta <config>` (owner `Hmzuui9p…`, 336 bytes, magic `LPMTRSY1`, admin at [8..40] =
   the authority PDA, base at [272..280] = its rent).

What the keys can do (DESIGN.md §A.6): no key can take the fees out; they leave only by `Buyback` into $LEAN, signed
by the buyback authority, at most `max_in` per `interval`, with a `min_out` it chooses. With the admin frozen,
`max_in`, `interval` and the buyback authority are fixed for ever, and the $LEAN bought can never be used for
bounties (`Fund` needs the admin). The buyback authority is the one key left.

**4.5 Publish:** put the table in `ALTS.mainnet`, recopy `web/launch.js` into the site, and only then open mainnet
launches on the page.
