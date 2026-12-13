// With LEAN_LAUNCH_KEYS and HELIUS_DEVNET_RPC_URL set, run node scripts/e2e-devnet.mjs <scenario>...   (run from the repository; web/node_modules)
// Lean Launch end to end on devnet through web/launch.js, with test tokens and fresh test wallets the devnet deployer
// funds. Scenarios: amm, cpmm, damm (a SOL launch over its hard cap, finalized by a third party: the fee, the pool at
// the presale price, the LP burned or the position locked, claims with the excess back, a team claim during the vest;
// `team=0` for no team share), refund-<venue> (soft cap missed: refunds, then Reclaim), proto-amm, proto-cpmm (a
// protocol pinned: a frozen devnet program gets its tokens, quote, the mint authority and the LP; on CPMM the LP account
// is made inside the Finalize), usdc-<venue> (AnnounceUsdc, then
// Reclaim before the window), usdcfull-<venue> (a USDC launch over its hard cap), bounds (Announce refuses t_presale <
// 10^6, t_pool < 10^4, a window opening or lasting over 30 days, on each build; at the bounds it passes, simulated),
// damm-low (DAMM v2 at an extreme low price), exec=<venue>:<id>:<program> (a build whose treasury is a program account).
// The RPC is HELIUS_DEVNET_RPC_URL (it holds a key: never printed or logged; every line written is scrubbed of it).
// For capped-<venue>=<program> and capped-refund-<venue>=<program>, see CAPPED.md.
// Capped runs report signatures on stdout and leave the tracked v5 log untouched.
import { readFileSync, appendFileSync, writeFileSync, mkdirSync, existsSync, readdirSync } from 'fs';
import { createHash } from 'crypto';
import { Connection, Keypair, PublicKey, SystemProgram, TransactionMessage, VersionedTransaction, TransactionInstruction } from '../web/node_modules/@solana/web3.js/lib/index.cjs.js'; // the copy web/launch.js loads
import * as L from '../web/launch.js';
import { DEVNET_PAYER, parseCapped, verifyCappedDevnet, cappedDeposit, transactionLamports } from './capped-devnet.mjs';

const KEYS = process.env.LEAN_LAUNCH_KEYS;
if (!KEYS?.trim()) { console.error('Set LEAN_LAUNCH_KEYS to the external devnet key directory (DEPLOY.md)'); process.exit(1); }
const RPC = process.env.HELIUS_DEVNET_RPC_URL;
if (!RPC) { console.error('set HELIUS_DEVNET_RPC_URL (DEPLOY.md)'); process.exit(1); }
const scrub = (x) => String(x).split(RPC).join('<rpc>').replace(/api-key=[^&\s"']+/gi, 'api-key=<scrubbed>');
for (const m of ['log', 'error', 'warn', 'info']) { const f = console[m].bind(console); console[m] = (...a) => f(...a.map((x) => (typeof x === 'string' ? scrub(x) : x instanceof Error ? scrub(x.stack ?? x.message) : x))); }
process.on('uncaughtException', (e) => { console.error(scrub(e?.stack ?? e)); process.exit(1); });
process.on('unhandledRejection', (e) => { console.error(scrub(e?.stack ?? e)); process.exit(1); });
const LOG = new URL('../devnet-e2e.log', import.meta.url);
const net = L.NETS.devnet, ids = L.PROGRAM_IDS.devnet;
const c = new Connection(RPC, 'confirmed');
const capped = parseCapped(process.argv.slice(2));
const verified = capped && await verifyCappedDevnet(c, capped);
const load = (f) => Keypair.fromSecretKey(Uint8Array.from(JSON.parse(readFileSync(f, 'utf8'))));
const deployer = load(`${KEYS}/deployer.json`);
if (capped && deployer.publicKey.toBase58() !== DEVNET_PAYER) throw new Error('Expected the launch devnet payer.');
const log = (s) => { s = scrub(s); console.log(s); if (!capped) appendFileSync(LOG, s + '\n'); };
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const B = BigInt;
let fails = 0;
const check = (what, ok, detail = '') => { if (!ok) fails++; log(`  ${ok ? 'ok  ' : 'FAIL'} ${what}${detail ? ` (${detail})` : ''}`); if (!ok) throw new Error(`check failed: ${what}`); };

// test wallets: fresh keypairs kept (mode 600) so that what is left can be swept back to the deployer
const WDIR = `${KEYS}/e2e`;
if (!existsSync(WDIR)) mkdirSync(WDIR, { mode: 0o700 });
const wallet = (name) => { const kp = Keypair.generate(); writeFileSync(`${WDIR}/${name}-${kp.publicKey.toBase58().slice(0, 8)}.json`, JSON.stringify([...kp.secretKey]), { mode: 0o600 }); return kp; };

const retry = async (f, n = 25) => { for (let i = 0; ; i++) { try { return await f(); } catch (e) { if (i >= n || (/simulation failed|custom program error|Signature verification|insufficient/i.test(String(e)) && !/Blockhash not found/i.test(String(e)))) throw e; await sleep(Math.min(10000, 1500 * (i + 1))); } } };
let ALT = null;
/** Send a v0 transaction (fee payer the deployer unless `payer`), with the cluster's lookup table; logs the signature. */
async function send(label, ixs, signers = [], payer = deployer) {
  const all = [payer, ...signers.filter((s) => !s.publicKey.equals(payer.publicKey))];
  for (let attempt = 0; ; attempt++) {
    const { blockhash, lastValidBlockHeight } = await retry(() => c.getLatestBlockhash('confirmed'));
    const msg = new TransactionMessage({ payerKey: payer.publicKey, recentBlockhash: blockhash, instructions: ixs }).compileToV0Message(ALT ? [ALT] : []);
    const tx = new VersionedTransaction(msg); tx.sign(all);
    let sig;
    try {
      sig = await retry(() => c.sendRawTransaction(tx.serialize(), { skipPreflight: false, maxRetries: 5 }));
    } catch (e) {
      log(`[${label}] FAILED before landing: ${e.message}`); if (e.logs) log(e.logs.map((x) => '    ' + x).join('\n')); throw e;
    }
    let res;
    try { res = await retry(() => c.confirmTransaction({ signature: sig, blockhash, lastValidBlockHeight }, 'confirmed')); }
    catch (e) { if (!capped && attempt < 3 && /expired|block height/i.test(String(e))) { log(`[${label}] ${sig} expired, resending`); continue; } throw e; }
    if (res.value.err) {
      const t = await txOf(sig);
      log(`[${label}] ${sig} FAILED ${JSON.stringify(res.value.err)}`); log((t?.meta?.logMessages ?? []).map((x) => '    ' + x).join('\n'));
      throw new Error(`${label} failed: ${sig}`);
    }
    log(`[${label}] ${sig} (${tx.serialize().length} bytes)`);
    return sig;
  }
}

// ---------------------------------------------------------------- chain reads
/** A landed transaction (the RPC may answer null for a moment after confirming it). */
const txOf = async (sig) => { for (let i = 0; ; i++) { const t = await retry(() => c.getTransaction(sig, { maxSupportedTransactionVersion: 0, commitment: 'confirmed' })); if (t || i >= 20) return t; await sleep(1500); } };
const info = (k) => retry(() => c.getAccountInfo(new PublicKey(k), 'confirmed'));
const lamports = async (k) => B((await info(k))?.lamports ?? 0);
const tokenAmount = async (k) => { const a = await info(k); return a ? Buffer.from(a.data).readBigUInt64LE(64) : 0n; };
const mintSupply = async (k) => Buffer.from((await info(k)).data).readBigUInt64LE(36);
const mintAuthority = async (k) => { const d = Buffer.from((await info(k)).data); return d.readUInt32LE(0) ? new PublicKey(d.subarray(4, 36)).toBase58() : null; };
const launchOf = async (k) => L.decodeLaunch((await info(k)).data, k);
const now = async () => { const s = await retry(() => c.getSlot('confirmed')); return B(await retry(() => c.getBlockTime(s))); };
const waitUntil = async (t, what) => { log(`  waiting for ${what} (cluster time ${t})`); for (;;) { const n = await now(); if (n >= t) return n; await sleep(Math.min(10000, Math.max(2000, Number(t - n) * 500))); } };
const rentCache = {};
const rent = async (n) => (rentCache[n] ??= B(await retry(() => c.getMinimumBalanceForRentExemption(n))));

// ---------------------------------------------------------------- instruction helpers
const u64 = (v) => { const b = Buffer.alloc(8); b.writeBigUInt64LE(B(v)); return b; };
const tix = (keys, data) => new TransactionInstruction({ programId: L.TOKEN, keys: keys.map(([k, s, w]) => ({ pubkey: new PublicKey(k), isSigner: !!s, isWritable: !!w })), data: Buffer.from(data) });
const ataIx = (owner, mint, tp = L.TOKEN) => new TransactionInstruction({ programId: L.ATA, data: Buffer.from([1]), keys: [[deployer.publicKey, 1, 1], [L.ata(owner, mint, tp), 0, 1], [owner, 0, 0], [mint, 0, 0], [L.SYSTEM, 0, 0], [tp, 0, 0]]
  .map(([k, s, w]) => ({ pubkey: new PublicKey(k), isSigner: !!s, isWritable: !!w })) });
const transfer = (from, to, n) => SystemProgram.transfer({ fromPubkey: new PublicKey(from), toPubkey: new PublicKey(to), lamports: B(n) });

/** A test mint (SPL Token, `dec` decimals) of `supply`, all to the launcher's associated account; its mint authority then
 * revoked, or handed to `newAuth` (mintMode 1). */
async function makeMint(tag, launcher, supply, newAuth = null, dec = 6) {
  const mint = Keypair.generate(), la = L.ata(launcher.publicKey, mint.publicKey);
  await send(`${tag} mint ${mint.publicKey.toBase58()}`, [
    L.createAccount({ from: deployer.publicKey, account: mint.publicKey, space: 82, program: L.TOKEN, lamports: await rent(82) }),
    tix([[mint.publicKey, 0, 1]], [20, dec, ...launcher.publicKey.toBytes(), 0]),
    ataIx(launcher.publicKey, mint.publicKey),
    tix([[mint.publicKey, 0, 1], [la, 0, 1], [launcher.publicKey, 1, 0]], [7, ...u64(supply)]),
    tix([[mint.publicKey, 0, 1], [launcher.publicKey, 1, 0]], [6, 0, ...(newAuth ? [1, ...new PublicKey(newAuth).toBytes()] : [0])]),
  ], [mint, launcher]);
  return mint.publicKey;
}

/** Announce a SOL (or USDC) launch from a new launcher wallet. */
async function announce(tag, venue, { soft, hard, presale, team = 0n, protocol = null, poolBps = 9500n, quote = 0, window = 40n, dec = 6, terms = null, walletCap = 0n }) {
  if (!!walletCap !== !!capped || (capped && capped.venue !== venue)) throw new Error('Mismatched capped launch.');
  const program = capped?.program ?? ids[venue], launcher = wallet(`${tag}-launcher`), teamW = team ? wallet(`${tag}-team`) : null, launch = Keypair.generate();
  const [auth] = L.authority(launch.publicKey, program);
  const pool = (B(presale) * B(poolBps)) / 10000n;
  const tProto = protocol ? protocol.tokens : 0n;
  const table = [[1, presale], [2, pool], ...(team ? [[3, team]] : []), ...(protocol ? [[4, tProto]] : [])];
  const supply = B(presale) + pool + B(team) + tProto;
  const mint = await makeMint(tag, launcher, supply, protocol?.mintMode === 1 ? auth : null, dec);
  const t = await now(), start = t + net.notice + 20n, end = start + window;
  const args = { program, launch: launch.publicKey, launcher: launcher.publicKey, launcherToken: L.ata(launcher.publicKey, mint), mint, team: teamW ? teamW.publicKey : launcher.publicKey,
    quote, usdc: net.usdc, start, end, soft, hard, poolBps, table, protocol, walletCap };
  // the pool and LP terms: as given, else the venue's usual ones (a protocol that takes the LP gets it unlocked)
  const dest = protocol ? L.destination(protocol.seed, protocol.bump, protocol.program) : null;
  args.terms = terms ?? (protocol?.lpMode === 1 ? { lpLock: 1, lpDest: dest } : venue === 'amm' ? { lpLock: 2 } : { lpLock: 0, lpDest: launcher.publicKey });
  if (venue === 'cpmm' && !args.terms.config) args.terms.config = net.cpmmConfig;
  if (venue === 'damm' && !args.terms.cliff) args.terms.cliff = 10000000n;
  check(`${tag}: launch.js checkPoolTerms passes the pool and LP terms`, L.checkPoolTerms(L.VENUE[venue], args.terms) === null);
  check(`${tag}: launch.js checkTerms passes the terms`, L.checkTerms({ ...args, now: t, notice: net.notice, supply }) === null);
  const ixs = [L.createAccount({ from: deployer.publicKey, account: launch.publicKey, space: L.LAUNCH_SIZE, program, lamports: await rent(L.LAUNCH_SIZE) }), ataIx(auth, mint)];
  if (quote) ixs.push(ataIx(auth, net.usdc));
  ixs.push(L.announce(args));
  log(`${tag}: launch ${launch.publicKey.toBase58()} on ${program} (${venue}), mint ${mint.toBase58()}, launcher ${launcher.publicKey.toBase58()}, team ${args.team.toBase58()}, supply ${supply}, presale ${presale}, pool ${pool}, team ${team}, protocol ${tProto}`);
  await send(`${tag} Announce${quote ? 'Usdc' : 'Sol'}`, ixs, [launch, launcher]);
  const Lr = await launchOf(launch.publicKey);
  check(`${tag}: the record is the terms (state 1, caps, times, totals, the vault holds the supply)`, Lr.state === 1 && Lr.soft === B(soft) && Lr.hard === B(hard) && Lr.start === start && Lr.end === end
    && Lr.deadline === end + net.window && Lr.tPresale === B(presale) && Lr.tPool === pool && Lr.tTeam === B(team) && Lr.tProtocol === tProto && Lr.venue === L.VENUE[venue]
    && Lr.walletCap === walletCap && (await tokenAmount(Lr.vault)) === supply && (await tokenAmount(args.launcherToken)) === 0n);
  return { tag, venue, program, launch: launch.publicKey, launcher, teamW, mint, auth, start, end, supply, quote };
}

/** Contributions (lamports, or USDC base units from the deployer's USDC account) from new wallets the deployer
 * funds; each makes its receipt. */
async function contribute(S, amounts) {
  await waitUntil(S.start + 1n, `${S.tag} window`);
  const rr = await rent(L.RECEIPT_SIZE), out = [];
  for (const [i, amt] of amounts.entries()) {
    const w = wallet(`${S.tag}-c${i}`), receipt = Keypair.generate();
    const Lr = await launchOf(S.launch);
    const cu = L.ata(w.publicKey, net.usdc);
    const fund = S.quote ? [transfer(deployer.publicKey, w.publicKey, rr), ataIx(w.publicKey, net.usdc),
      tix([[L.ata(deployer.publicKey, net.usdc), 0, 1], [cu, 0, 1], [deployer.publicKey, 1, 0]], [3, ...u64(amt)])] : [transfer(deployer.publicKey, w.publicKey, B(amt) + rr)];
    await send(`${S.tag} Contribute${S.quote ? 'Usdc' : 'Sol'} ${amt} from ${w.publicKey.toBase58()}`, [...fund,
      L.createAccount({ from: w.publicKey, account: receipt.publicKey, space: L.RECEIPT_SIZE, program: S.program, lamports: rr }),
      L.contribute({ program: S.program, L: Lr, receipt: receipt.publicKey, contributor: w.publicKey, amount: amt, newReceipt: true, contributorUsdc: cu, usdc: net.usdc })], [w, receipt]);
    out.push({ w, receipt: receipt.publicKey, amount: B(amt) });
  }
  const Lr = await launchOf(S.launch);
  // (a launch that stops at its hard cap takes each contribution only up to it)
  const want = amounts.reduce((s, a) => s + (Lr.terms.fill ? (B(a) < Lr.hard - s ? B(a) : Lr.hard - s) : B(a)), 0n);
  check(`${S.tag}: raised = the contributions${Lr.terms.fill ? ', each taken only up to the hard cap' : ''}`, Lr.raised === want, `${Lr.raised}`);
  for (const [i, x] of out.entries()) x.amount = i === out.length - 1 && Lr.terms.fill ? want - out.slice(0, -1).reduce((s, y) => s + y.amount, 0n) : x.amount;
  return out;
}

/** Finalize by the deployer (a third party): the fee, the pool, the LP; answers the venue's accounts. */
async function finalize(S, { lend = 0n } = {}) {
  let Lr = await launchOf(S.launch);
  if (!L.full(Lr)) await waitUntil(Lr.end + 3n, `${S.tag} end`); // a few seconds on: the Clock sysvar may lag the block time
  const wsol = Keypair.generate(), extra = [], qm = Lr.quote ? net.usdc : L.NATIVE_MINT;
  // SOL: lamports of the fee addresses and the launch; USDC: tokens of the fee accounts and the quote vault
  const bal = (k) => (Lr.quote ? tokenAmount(k) : lamports(k)), unit = Lr.quote ? 'USDC base units' : 'lamports';
  const [tk, bk, purse] = Lr.quote ? [net.treasuryUsdc, net.buybackUsdc, Lr.quoteVault] : [net.treasury, net.buyback, S.launch];
  let venue;
  if (S.venue === 'amm') {
    const pool = Keypair.generate(), lpMint = Keypair.generate();
    const r282 = { 256: await rent(256), 82: await rent(82), 165: await rent(165) };
    const p = L.ammPrepare({ program: S.program, net, L: Lr, payer: deployer.publicKey, pool: pool.publicKey, lpMint: lpMint.publicKey, rent: (n) => r282[n] });
    await send(`${S.tag} ammPrepare (pool ${pool.publicKey.toBase58()})`, p.instructions, [pool, lpMint]);
    venue = p.venue; venue.pool = pool.publicKey;
  } else if (S.venue === 'cpmm') venue = L.cpmmVenue({ net, L: Lr, program: S.program, quoteMint: qm });
  else { const nft = Keypair.generate(); extra.push(nft); venue = L.dammVenue({ net, L: Lr, quoteMint: qm, nftMint: nft.publicKey }); venue.nft = nft.publicKey; }
  // CPMM: LockLp follows Finalize (the same transaction when it fits)
  let lock = null;
  if (S.venue === 'cpmm') { const nft = Keypair.generate(); lock = L.lockLp({ program: S.program, net, L: Lr, payer: deployer.publicKey, nftMint: nft.publicKey }); lock.kp = nft; venue.feeKey = lock.feeKey; }
  if (!Lr.quote) extra.push(wsol);
  const prelude = L.finalizePrelude({ program: S.program, L: Lr, finalizer: deployer.publicKey, wsol: wsol.publicKey, rent165: await rent(165) });
  // the lend: launch.js lends 1 SOL; what the venue needs is less (CPMM's pool fee and rent, DAMM v2's rent), all but that comes back
  if (S.venue !== 'amm') prelude[prelude.length - 1] = transfer(deployer.publicKey, S.auth, lend);
  let protocol;
  if (Lr.protocol) protocol = { programData: L.programData(Lr.protocol.program), token: L.ata(Lr.protocol.destination, Lr.mint), quote: Keypair.generate().publicKey };
  const used = L.usedOf(Lr), fee = L.fee(used), tc = L.treasuryCut(used), bc = L.buybackCut(used), poolQ = L.poolQuote(Lr, used), protoQ = L.protocolQuote(Lr, used);
  const t0 = Lr.quote ? await bal(tk) : 0n, b0 = Lr.quote ? await bal(bk) : 0n, dest0 = Lr.protocol ? await lamports(Lr.protocol.destination) : 0n;
  const purse0 = await bal(purse);
  const ix = L.finalize({ program: S.program, net, L: Lr, finalizer: deployer.publicKey, quoteSource: wsol.publicKey, venue, protocol });
  let all = [...L.computeBudget(), ...prelude, ix];
  const fits = (ixs) => { try { return new VersionedTransaction(new TransactionMessage({ payerKey: deployer.publicKey, recentBlockhash: PublicKey.default.toBase58(), instructions: ixs }).compileToV0Message([ALT])).serialize().length <= 1232; } catch { return false; } };
  const together = lock && fits([...all, ...lock.instructions]);
  if (together) { all = [...all, ...lock.instructions]; if (lock.signers.length) extra.push(lock.kp); }
  const sig = await send(`${S.tag} Finalize (third party ${deployer.publicKey.toBase58()})${together ? ' and LockLp' : ''}`, all, extra);
  Lr = await launchOf(S.launch);
  const tx = await txOf(sig);
  const { keys: txKeys, delta, spent } = transactionLamports(tx, deployer.publicKey);
  const t1 = Lr.quote ? await bal(tk) : delta(tk), b1 = Lr.quote ? await bal(bk) : delta(bk);
  // the pool's reserves (read now: what the venue left of the pool's quote goes, on SOL, to the buyback address)
  let resT, resQ;
  if (S.venue === 'amm') { resT = await tokenAmount(venue.keys[2][0]); resQ = await tokenAmount(venue.keys[3][0]); }
  else if (S.venue === 'cpmm') { const [v0, v1] = [venue.keys[5][0], venue.keys[6][0]]; [resQ, resT] = venue.quoteFirst ? [await tokenAmount(v0), await tokenAmount(v1)] : [await tokenAmount(v1), await tokenAmount(v0)]; }
  else { resT = await tokenAmount(venue.keys[5][0]); resQ = await tokenAmount(venue.keys[6][0]); }
  const left = Lr.quote ? 0n : poolQ - resQ;
  log(`  used ${used} ${unit}, fee ${fee}: treasury +${t1 - t0} (${tk}), buyback +${b1 - b0} (${bk}); pool quote ${poolQ}, the venue took ${resQ}${Lr.quote ? '' : `, left ${left}`}; finalizer spent ${spent} lamports (fees, venue rent${S.venue === 'cpmm' ? ', CPMM pool fee' : ''})`);
  check(`${S.tag}: state FINALIZED, used = min(raised, hard), pool recorded`, Lr.state === L.FINALIZED && Lr.used === used && Lr.pool?.toBase58() === venue.pool.toBase58());
  if (!Lr.quote) check(`${S.tag}: the venue left at most SOL_DUST (${L.SOL_DUST}) lamports of the pool's share: ${left}`, left >= 0n && left <= L.SOL_DUST);
  check(`${S.tag}: the fee is exactly 5% of used, split 2.5% / 2.5% to the treasury and the buyback pot${Lr.quote ? '' : ' (which also gets what the venue left)'}`,
    fee === used / 20n && t1 - t0 === tc && b1 - b0 === bc + left && tc + bc === fee, `${tc} + ${bc}${Lr.quote ? '' : ` + ${left}`}`);
  // the finalizer: what it sent (the transaction fee, the wSOL account's rent, the lend) came back but for the venue's
  // rent and pool fee (the lamports the venue's accounts and its fee receiver gained); it gained nothing, the dust
  // included; the authority and the wSOL account are left with nothing
  {
    const known = new Set([deployer.publicKey, S.launch, tk, bk, S.auth, wsol.publicKey, ...(Lr.protocol ? [Lr.protocol.destination] : [])].map(String));
    const quoteVault = S.venue === 'amm' ? venue.keys[3][0] : S.venue === 'cpmm' ? (venue.quoteFirst ? venue.keys[5][0] : venue.keys[6][0]) : venue.keys[6][0];
    // the venue's take: every other account's gain, less the pool's quote (lamports into the wSOL vault, SOL launches)
    const venueTake = txKeys.filter((k) => !known.has(k)).reduce((s, k) => s + delta(k), 0n) - (Lr.quote ? 0n : resQ);
    const txFee = B(tx.meta.fee), lent = (Lr.quote ? 0n : await rent(165)) + (S.venue === 'amm' ? 0n : lend), back = txFee + lent - spent;
    log(`  finalizer: tx fee ${txFee}, lent ${lent} (wSOL rent${S.venue === 'amm' ? '' : ' + lend'}), back ${back}; the venue took ${venueTake} lamports (rent${S.venue === 'cpmm' ? ', pool fee' : ''}); quote vault ${quoteVault}`);
    check(`${S.tag}: the finalizer gained nothing beyond the return of its lend: spent = tx fee + the venue's rent and fee, back ≤ lent; the authority and the wSOL account hold nothing`,
      spent === txFee + venueTake && back >= 0n && back <= lent && back === lent - venueTake && (await lamports(S.auth)) === 0n && (await lamports(wsol.publicKey)) === 0n, `spent ${spent}`);
  }
  const paid = purse0 - (await bal(purse));
  if (!Lr.quote) check(`${S.tag}: the launch account paid exactly used`, paid === used);
  else check(`${S.tag}: the quote vault paid used, but for the venue's dust (${used - paid})`, paid <= used && paid * 100000n >= used * 99999n);
  // the pool's reserves at the presale price
  const [pn, pd] = L.price(Lr).presale; // quote per token: used / tPresale
  const dev = Number(resQ * pd - pn * resT) / Number(pn * resT);
  log(`  pool reserves: ${resT} tokens, ${resQ} ${unit}; presale price ${pn}/${pd}; pool price ${resQ}/${resT} (relative difference ${dev.toExponential(3)})`);
  check(`${S.tag}: the pool holds the pool's tokens and quote (but for the venue's dust) at the presale price`, Math.abs(dev) < 1e-4 && resT <= Lr.tPool && resT * 100000n >= Lr.tPool * 99999n && resQ <= poolQ && resQ * 100000n >= poolQ * 99999n);
  // (sent after the finalizer's accounting above, which is of Finalize's own transaction)
  if (lock && !together) await send(`${S.tag} LockLp (its own transaction)`, [...L.computeBudget(300000), ...lock.instructions], lock.signers.length ? [lock.kp] : []);
  Lr = await launchOf(S.launch);
  const T = Lr.terms, dest = T.lpDest;
  if (S.venue === 'damm') {
    const d = Buffer.from((await info(venue.position)).data);
    const rd128 = (o) => d.readBigUInt64LE(o) + (d.readBigUInt64LE(o + 8) << 64n);
    const unlocked = rd128(152), vestedL = rd128(168), perm = rd128(184);
    log(`  DAMM v2 position ${venue.position.toBase58()}: unlocked ${unlocked}, vesting ${vestedL}, permanently locked ${perm}; its NFT ${venue.nft.toBase58()} to ${dest.toBase58()}`);
    check(`${S.tag}: the position is ${T.lpLock === 0 ? 'permanently locked' : 'unlocked'}, its NFT alone in the destination's account, recorded in the launch`, vestedL === 0n
      && (T.lpLock === 0 ? unlocked === 0n && perm > 0n : unlocked > 0n && perm === 0n) && (await tokenAmount(L.ata(dest, venue.nft, L.TOKEN_2022))) === 1n && Lr.lpKey?.equals(venue.nft));
  } else if (T.lpLock === 2) {
    const sup = await mintSupply(venue.lpMint), held = await tokenAmount(L.ata(S.auth, venue.lpMint));
    check(`${S.tag}: the LP is burned (the LP mint's supply 0, the authority's LP account empty)`, sup === 0n && held === 0n, `supply ${sup}`);
  } else if (T.lpLock === 1) {
    const sup = await mintSupply(venue.lpMint), held = await tokenAmount(L.ata(dest, venue.lpMint));
    check(`${S.tag}: the LP sent unlocked to ${dest.toBase58()}: its account holds the whole LP supply`, sup > 0n && held === sup, `${held} of ${sup}`);
  } else {
    const sup = await mintSupply(venue.lpMint), held = await tokenAmount(L.ata(new PublicKey(net.lockAuth), venue.lpMint));
    check(`${S.tag}: the LP locked in Raydium's locking program (its vault holds the whole supply), the fee key ${venue.feeKey.toBase58()} in ${dest.toBase58()}'s account, recorded in the launch`,
      sup > 0n && held === sup && (await tokenAmount(L.ata(dest, venue.feeKey))) === 1n && Lr.lpKey?.equals(venue.feeKey) && Lr.lpDone === 1, `${held} of ${sup}`);
  }
  if (Lr.protocol) {
    const dest = Lr.protocol.destination;
    check(`${S.tag}: the protocol's destination got its tokens, its share of the raise, and the mint authority`,
      (await tokenAmount(protocol.token)) === Lr.tProtocol && (await lamports(dest)) - dest0 === protoQ && (await mintAuthority(Lr.mint)) === dest.toBase58(),
      `${Lr.tProtocol} tokens, ${protoQ} lamports to ${dest.toBase58()}`);
  } else check(`${S.tag}: the mint has no mint authority`, (await mintAuthority(Lr.mint)) === null);
  return { sig, venue, Lr };
}

/** Claims by the deployer for each contributor: tokens and the excess. */
async function claims(S, cs) {
  for (const x of cs) {
    const Lr = await launchOf(S.launch), ta = L.ata(x.w.publicKey, Lr.mint), sh = L.shares(Lr, x.amount);
    const cu = L.ata(x.w.publicKey, net.usdc), l0 = await lamports(x.w.publicKey), rl = await lamports(x.receipt), u0 = Lr.quote ? await tokenAmount(cu) : 0n;
    await send(`${S.tag} Claim${Lr.quote ? 'Usdc' : 'Sol'} for ${x.w.publicKey.toBase58()}`, [ataIx(x.w.publicKey, Lr.mint), L.claim({ program: S.program, L: Lr, receipt: x.receipt, contributor: x.w.publicKey, tokenAccount: ta, contributorUsdc: cu, usdc: net.usdc })]);
    const got = await tokenAmount(ta), lback = (await lamports(x.w.publicKey)) - l0 - rl, back = Lr.quote ? (await tokenAmount(cu)) - u0 : lback;
    check(`${S.tag}: claim of ${x.amount}: ${sh.tokens} tokens and ${sh.back} ${Lr.quote ? 'USDC base units' : 'lamports'} back (pro rata), receipt closed (its rent to the contributor)`, got === sh.tokens && back === sh.back && (await info(x.receipt)) === null && (!Lr.quote || lback === 0n), `got ${got}, back ${back}`);
  }
  const Lr = await launchOf(S.launch), backs = cs.reduce((s, x) => s + L.shares(Lr, x.amount).back, 0n);
  const dust = Lr.quote ? await tokenAmount(Lr.quoteVault) : (await lamports(S.launch)) - Lr.base, owed = Lr.raised - Lr.used - Lr.paidBack;
  check(`${S.tag}: every receipt settled (open 0), paid back = the sum of the pro-rata excesses; left: ${dust} (rounding ${owed}${Lr.quote ? ', the rest the venue\'s dust' : ''})`,
    Lr.open === 0n && Lr.paidBack === backs && owed < BigInt(cs.length) && (Lr.quote ? dust >= owed : dust === owed));
}

async function teamClaim(S, wait = 20n) {
  let Lr = await launchOf(S.launch);
  await waitUntil(Lr.opened + wait, `${S.tag} part of the vest`);
  const tt = L.ata(S.teamW.publicKey, Lr.mint);
  const sig = await send(`${S.tag} TeamClaim`, [ataIx(S.teamW.publicKey, Lr.mint), L.teamClaim({ program: S.program, L: Lr, teamToken: tt })]);
  const bt = B((await txOf(sig)).blockTime);
  Lr = await launchOf(S.launch);
  const got = await tokenAmount(tt);
  // what vests at the transaction's time, give or take the gap between its block time and the Clock sysvar
  const near = [-3n, -2n, -1n, 0n, 1n, 2n, 3n].map((e) => L.vested(Lr, bt + e).vested);
  check(`${S.tag}: team claim ${bt - Lr.opened}s into the ${L.VEST}s vest: ${got} of ${Lr.tTeam} tokens = launch.js vested()`, got === Lr.teamClaimed && got > 0n && got < Lr.tTeam && near.includes(got));
}

/** Close the launcher's (empty) associated account, its rent back to the deployer. */
const closeLauncherAta = (S) => send(`${S.tag} close the launcher's empty token account`, [tix([[L.ata(S.launcher.publicKey, S.mint), 0, 1], [deployer.publicKey, 0, 1], [S.launcher.publicKey, 1, 0]], [9])], [S.launcher]);

/** Every test wallet's devnet USDC (its associated account then closed) and lamports back to the deployer. */
async function sweep(ws) {
  for (const w of ws) {
    const cu = L.ata(w.publicKey, net.usdc);
    if (await info(cu)) {
      const u = await tokenAmount(cu);
      await send(`sweep ${u} USDC base units from ${w.publicKey.toBase58()}`, [...(u ? [tix([[cu, 0, 1], [L.ata(deployer.publicKey, net.usdc), 0, 1], [w.publicKey, 1, 0]], [3, ...u64(u)])] : []),
        tix([[cu, 0, 1], [w.publicKey, 0, 1], [w.publicKey, 1, 0]], [9])], [w]);
    }
    const n = await lamports(w.publicKey); if (n > 0n) await send(`sweep ${w.publicKey.toBase58()}`, [transfer(w.publicKey, deployer.publicKey, n)], [w]);
  }
}

/** Send a transaction the program must refuse with `code` (no preflight, so that it lands and has a signature). */
async function sendRefused(label, ixs, signers, code) {
  const { blockhash, lastValidBlockHeight } = await retry(() => c.getLatestBlockhash('confirmed'));
  const tx = new VersionedTransaction(new TransactionMessage({ payerKey: deployer.publicKey, recentBlockhash: blockhash, instructions: ixs }).compileToV0Message(ALT ? [ALT] : []));
  tx.sign([deployer, ...signers]);
  const sig = await retry(() => c.sendRawTransaction(tx.serialize(), { skipPreflight: true, maxRetries: 5 }));
  const res = await retry(() => c.confirmTransaction({ signature: sig, blockhash, lastValidBlockHeight }, 'confirmed'));
  const e = res.value.err, got = e?.InstructionError?.[1]?.Custom;
  log(`[${label}] ${sig} refused ${JSON.stringify(e)}`);
  return { sig, got, ix: e?.InstructionError?.[0] };
}
/** Simulate a transaction (signed, so that the signatures are real); answers the error or null. */
async function simulate(ixs, signers) {
  const { blockhash } = await retry(() => c.getLatestBlockhash('confirmed'));
  const tx = new VersionedTransaction(new TransactionMessage({ payerKey: deployer.publicKey, recentBlockhash: blockhash, instructions: ixs }).compileToV0Message(ALT ? [ALT] : []));
  tx.sign([deployer, ...signers]);
  const r = await retry(() => c.simulateTransaction(tx, { sigVerify: true, commitment: 'confirmed' }));
  return { err: r.value.err, logs: r.value.logs ?? [] };
}

/** Devnet USDC for the USDC launch: swap `lamports` of devnet SOL on a devnet Raydium CPMM wSOL/USDC pool (input
 * wSOL, mint0 = the native mint) into the deployer's associated USDC account. */
async function swapForUsdc(poolKey, amountIn) {
  const pool = new PublicKey(poolKey), d = Buffer.from((await info(pool)).data), k = (o) => new PublicKey(d.subarray(o, o + 32));
  const [config, v0, v1, m0, m1, obs] = [k(8), k(72), k(104), k(168), k(200), k(296)];
  if (!m0.equals(L.NATIVE_MINT) || m1.toBase58() !== net.usdc) throw new Error('not a wSOL/USDC pool');
  const r0 = await tokenAmount(v0), r1 = await tokenAmount(v1), out = (r1 * B(amountIn)) / (r0 + B(amountIn));
  const ws = L.ata(deployer.publicKey, L.NATIVE_MINT), us = L.ata(deployer.publicKey, net.usdc);
  const disc = createHash('sha256').update('global:swap_base_input').digest().subarray(0, 8);
  const swap = new TransactionInstruction({ programId: new PublicKey(net.cpmm), data: Buffer.concat([disc, u64(amountIn), u64((out * 90n) / 100n)]),
    keys: [[deployer.publicKey, 1, 0], [net.cpmmAuth, 0, 0], [config, 0, 0], [pool, 0, 1], [ws, 0, 1], [us, 0, 1], [v0, 0, 1], [v1, 0, 1], [L.TOKEN, 0, 0], [L.TOKEN, 0, 0], [m0, 0, 0], [m1, 0, 0], [obs, 0, 1]]
      .map(([x, s, w]) => ({ pubkey: new PublicKey(x), isSigner: !!s, isWritable: !!w })) });
  const u0 = await tokenAmount(us);
  await send(`swap ${amountIn} lamports for devnet USDC on CPMM pool ${poolKey} (expect ~${out})`, [ataIx(deployer.publicKey, L.NATIVE_MINT), ataIx(deployer.publicKey, net.usdc),
    transfer(deployer.publicKey, ws, amountIn), tix([[ws, 0, 1]], [17]), swap, tix([[ws, 0, 1], [deployer.publicKey, 0, 1], [deployer.publicKey, 1, 0]], [9])]);
  log(`  the deployer's USDC account ${us.toBase58()}: ${u0} -> ${await tokenAmount(us)}`);
}

// ---------------------------------------------------------------- scenarios
const M = 1000000n; // token base units per token (6 decimals)
const SOLx = (x) => B(Math.round(x * 1e9));

/** Announce's new bounds on each build: refused below t_presale 10^6, t_pool 10^4, with a window opening more than
 * 30 days ahead or lasting more than 30 days (the transactions land, refused); passing at the bounds (simulated). */
async function bounds() {
  log(`\n== bounds: Announce refuses t_presale < 10^6, t_pool < 10^4, a window opening or lasting over 30 days; at the bounds it passes (${new Date().toISOString()})`);
  const launcher = wallet('bounds-launcher');
  const proto = { program: ids.damm, hash: createHash('sha256').update(readFileSync(new URL('../build/lean_launch_damm_devnet.so', import.meta.url))).digest(),
    seed: new TextEncoder().encode('lean-launch-e2e'), mintMode: 0, lpMode: 0 };
  proto.bump = PublicKey.findProgramAddressSync([proto.seed], new PublicKey(ids.damm))[1];
  // [name, presale, poolBps, protocol tokens, start offset from now (null: notice + 20), window length, expected code (null: passes)]
  const cases = [
    ['t_presale = 10^6 - 1', 999999n, 9500n, 0n, null, 40n, 16], ['t_presale = 10^6', 1000000n, 9500n, 0n, null, 40n, null],
    ['t_pool = 9,800 < 10^4 (poolBps 49, a protocol)', 2000000n, 49n, 1000000n, null, 40n, 16], ['t_pool = 10^4 (poolBps 50, a protocol)', 2000000n, 50n, 1000000n, null, 40n, null],
    ['the window lasts 30 days + 1 s', 400000000n * M, 9500n, 0n, null, L.MAX_LEN + 1n, 3], ['the window lasts 30 days', 400000000n * M, 9500n, 0n, null, L.MAX_LEN, null],
    ['the window opens 30 days + 100 s ahead', 400000000n * M, 9500n, 0n, L.MAX_DELAY + 100n, 40n, 3], ['the window opens 30 days - 100 s ahead', 400000000n * M, 9500n, 0n, L.MAX_DELAY - 100n, 40n, null],
  ];
  const mints = {};
  for (const [name, presale, poolBps, tProto, delay, len, want] of cases) {
    const pool = (presale * poolBps) / 10000n, table = [[1, presale], [2, pool], ...(tProto ? [[4, tProto]] : [])], supply = presale + pool + tProto;
    mints[supply] ??= await makeMint(`bounds ${supply}`, launcher, supply);
    const mint = mints[supply];
    for (const venue of ['amm', 'cpmm', 'damm']) {
      const program = ids[venue], launch = Keypair.generate(), [auth] = L.authority(launch.publicKey, program);
      const t = await now(), start = t + (delay ?? net.notice + 20n), end = start + len;
      const protocol = tProto ? proto : null;
      const args = { program, launch: launch.publicKey, launcher: launcher.publicKey, launcherToken: L.ata(launcher.publicKey, mint), mint, team: launcher.publicKey,
        quote: 0, usdc: net.usdc, start, end, soft: SOLx(0.01), hard: SOLx(0.01), poolBps, table, protocol };
      const js = L.checkTerms({ ...args, now: t, notice: net.notice, supply });
      const ixs = [L.createAccount({ from: deployer.publicKey, account: launch.publicKey, space: L.LAUNCH_SIZE, program, lamports: await rent(L.LAUNCH_SIZE) }), ataIx(auth, mint), L.announce(args)];
      if (want === null) {
        const r = await simulate(ixs, [launch, launcher]);
        check(`bounds ${venue}: ${name}: Announce passes (simulated), launch.js checkTerms agrees`, r.err === null && js === null, r.err ? `${JSON.stringify(r.err)} ${r.logs.slice(-3).join(' | ')}` : '');
      } else {
        const r = await sendRefused(`bounds ${venue}: ${name}: Announce`, ixs, [launch, launcher], want);
        check(`bounds ${venue}: ${name}: refused with ${want} (${L.ERRORS[want]}) by the Announce instruction, launch.js checkTerms says ${js}`, r.got === want && r.ix === 2 && js === want, `got ${r.got} at instruction ${r.ix}`);
      }
    }
  }
}

async function launchA(venue, { team, quote = 0 }) {
  const tag = `${venue}-a${team ? '' : '-team0'}${quote ? '-usdc' : ''}`;
  log(`\n== ${tag}: ${quote ? 'USDC' : 'SOL'} launch, ${team ? 'team share 9.3% vesting' : 'no team share'}, over the hard cap, finalized by a third party (${new Date().toISOString()})`);
  const cap = quote ? 1000000n : SOLx(0.01);
  const S = await announce(tag, venue, { soft: cap, hard: cap, presale: 400000000n * M, team: team ? 80000000n * M : 0n, quote });
  await closeLauncherAta(S);
  const cs = await contribute(S, quote ? [cap, cap] : venue === 'amm' ? [cap, cap, cap] : [cap, (cap * 3n) / 2n]);
  await finalize(S, { lend: venue === 'cpmm' ? SOLx(0.25) : SOLx(0.08) });
  await claims(S, cs);
  if (team) await teamClaim(S);
  await sweep(cs.map((x) => x.w));
}

/** DAMM v2 at an extreme low price: 1B tokens at 9 decimals (half for the presale, 2.5% team), 0.1 SOL raised;
 * dammLiquidity must still leave at most 16 lamports of the pool's share. */
async function dammLow() {
  const tag = 'damm-low', G = 10n ** 9n;
  log(`\n== ${tag}: DAMM v2 at an extreme low price: 1B tokens at 9 decimals, half for the presale, 0.1 SOL raised (${new Date().toISOString()})`);
  const S = await announce(tag, 'damm', { soft: SOLx(0.1), hard: SOLx(0.1), presale: 500000000n * G, team: 25000000n * G, dec: 9 });
  await closeLauncherAta(S);
  const cs = await contribute(S, [SOLx(0.1)]);
  await finalize(S, { lend: SOLx(0.08) });
  await claims(S, cs);
  await sweep(cs.map((x) => x.w));
}

/** A build whose treasury address is an executable program account (`exec=<venue>:<build's id>:<that program>`,
 * the build made with that address as its devnet treasury): a SOL launch finalizes and pays it exactly. */
async function execTreasury(venue, program, treasury) {
  const a = await info(treasury);
  log(`\n== exec-${venue}: the build at ${program}, whose treasury address ${treasury} is a program account (executable ${a?.executable}, owner ${a?.owner}) (${new Date().toISOString()})`);
  check(`exec-${venue}: the treasury address is executable`, a?.executable === true);
  ids[venue] = program; net.treasury = treasury;
  await launchA(venue, { team: false });
}

/** Refund every receipt of a launch left unfinalized (by a run that stopped), once it is refundable; the
 * contributors' wallets (kept by this script) are then swept. */
async function refundAll(venue, launch) {
  log(`\n== refundall: the receipts of ${launch} (${venue}) (${new Date().toISOString()})`);
  let Lr = await launchOf(launch);
  if (!L.refundable(Lr, await now())) await waitUntil(Lr.deadline, `${launch} deadline`);
  const rs = await retry(() => c.getProgramAccounts(new PublicKey(ids[venue]), { filters: L.receiptFilters(launch) }));
  const ws = [];
  for (const { pubkey, account } of rs) {
    const r = L.decodeReceipt(account.data, pubkey);
    await send(`refundall Refund${Lr.quote ? 'Usdc' : 'Sol'} ${r.amount} for ${r.contributor.toBase58()}`, [L.refund({ program: ids[venue], L: await launchOf(launch), receipt: pubkey,
      contributor: r.contributor, contributorUsdc: L.ata(r.contributor, net.usdc), usdc: net.usdc })]);
    const f = readdirSync(WDIR).find((x) => x.endsWith(`-${r.contributor.toBase58().slice(0, 8)}.json`));
    if (f) ws.push(load(`${WDIR}/${f}`));
  }
  Lr = await launchOf(launch);
  check(`refundall: every receipt refunded (open 0, paid back = raised)`, Lr.open === 0n && Lr.paidBack === Lr.raised);
  await sweep(ws);
}

/** Finalize a launch whose run stopped before its Finalize, then its claims (`resume=<venue>:<launch>:<lend>`). */
async function resume(venue, launch, lend) {
  const program = ids[venue], tag = `resume-${venue}`, [auth] = L.authority(launch, program);
  log(`\n== ${tag}: Finalize and claims of ${launch} (${new Date().toISOString()})`);
  const rs = await retry(() => c.getProgramAccounts(new PublicKey(program), { filters: L.receiptFilters(launch) }));
  const cs = rs.map(({ pubkey, account }) => { const r = L.decodeReceipt(account.data, pubkey), f = readdirSync(WDIR).find((x) => x.endsWith(`-${r.contributor.toBase58().slice(0, 8)}.json`));
    return { w: load(`${WDIR}/${f}`), receipt: pubkey, amount: r.amount }; });
  const S = { tag, venue, program, launch, auth };
  await finalize(S, { lend });
  await claims(S, cs);
  await sweep(cs.map((x) => x.w));
}

async function refundCase(venue) {
  const tag = `${venue}-refund`;
  log(`\n== ${tag}: soft cap missed, permissionless refunds, then Reclaim (${new Date().toISOString()})`);
  const S = await announce(tag, venue, { soft: SOLx(0.05), hard: SOLx(0.1), presale: 400000000n * M, window: 30n });
  const cs = await contribute(S, [SOLx(0.01), SOLx(0.01)]);
  await settleRefund(S, cs);
}

async function settleRefund(S, cs) {
  const { tag } = S;
  let Lr = await launchOf(S.launch);
  await waitUntil(Lr.end + 3n, `${tag} end`);
  Lr = await launchOf(S.launch);
  check(`${tag}: launch.js says refund (raised ${Lr.raised} < soft ${Lr.soft})`, L.phase(Lr, await now()) === 'refund');
  for (const x of cs) {
    const l0 = await lamports(x.w.publicKey), rl = await lamports(x.receipt);
    await send(`${tag} RefundSol for ${x.w.publicKey.toBase58()} (third party)`, [L.refund({ program: S.program, L: await launchOf(S.launch), receipt: x.receipt, contributor: x.w.publicKey })]);
    check(`${tag}: refund of ${x.amount} in full, receipt closed`, (await lamports(x.w.publicKey)) - l0 - rl === x.amount && (await info(x.receipt)) === null);
  }
  Lr = await launchOf(S.launch);
  await send(`${tag} Reclaim`, [L.reclaim({ program: S.program, L: Lr, launcherToken: L.ata(S.launcher.publicKey, S.mint) })], [S.launcher]);
  Lr = await launchOf(S.launch);
  check(`${tag}: RECLAIMED, the supply back to the launcher, the vault empty, nothing owed`, Lr.state === L.RECLAIMED && (await tokenAmount(L.ata(S.launcher.publicKey, S.mint))) === S.supply
    && (await tokenAmount(Lr.vault)) === 0n && Lr.open === 0n && Lr.paidBack === Lr.raised);
  await sweep(cs.map((x) => x.w));
}

async function cappedCase({ venue, refund }, { lend, build, size, frozen }) {
  const tag = 'capped-' + (refund ? 'refund-' : '') + venue;
  log(`${tag} devnet candidate ${build}, ${size} bytes, frozen=${frozen}`);
  const min = L.MIN_SOL, walletCap = 3n * min;
  const S = await announce(tag, venue, { soft: (refund ? 6n : 2n) * min, hard: (refund ? 8n : 4n) * min,
    presale: 400000000n * M, walletCap, window: 90n });
  const a = wallet(tag + '-a'), b = wallet(tag + '-b');
  const rr = await rent(L.RECEIPT_SIZE);
  await waitUntil(S.start + 3n, tag + ' window');
  const deposit = async (w, amount, total) => {
    const sale = await launchOf(S.launch);
    const address = await L.walletReceipt(sale.key, w.publicKey, S.program);
    const plan = await cappedDeposit({ program: S.program, sale, contributor: w.publicKey, payer: deployer.publicKey,
      rent: rr, receiptAccount: await info(address), amount });
    check(tag + ' quoted cumulative amount', plan.total === total);
    await send(tag + ' contribute ' + amount, plan.ixs, [w]);
    const r = await info(address), held = r && L.decodeReceipt(r.data);
    check(tag + ' canonical balance', r?.owner.equals(S.program) && held?.launch.equals(S.launch) &&
      held.contributor.equals(w.publicKey) && held.amount === total);
    return { w, receipt: address, amount: total };
  };
  const first = await deposit(a, min, min);
  const full = await deposit(a, 2n * min, walletCap);
  let state = await launchOf(S.launch);
  check(tag + ' top-up reused one receipt', first.receipt.equals(full.receipt) && state.raised === walletCap && state.open === 1n);
  const over = L.contribute({ program: S.program, L: state, receipt: full.receipt, contributor: a.publicKey, amount: min });
  const { err } = await simulate([transfer(deployer.publicKey, a.publicKey, min), over], [a]);
  check(tag + ' cap refusal on funded excess deposit (simulation)', err?.InstructionError?.[0] === 1 && err.InstructionError[1]?.Custom === 23);
  const second = await deposit(b, 2n * min, 2n * min);
  state = await launchOf(S.launch);
  check(tag + ' independent wallet totals', state.raised === 5n * min && state.open === 2n && state.walletCap === walletCap);
  if (refund) return settleRefund(S, [full, second]);
  await finalize(S, { lend });
  await claims(S, [full, second]);
  await sweep([a, b]);
}

async function protoCase(venue, programKey, file) {
  const tag = `${venue}-proto`;
  log(`\n== ${tag}: SOL launch pinning a protocol (frozen devnet program ${programKey}), mint authority and LP handed over, no team share (${new Date().toISOString()})`);
  const hash = createHash('sha256').update(readFileSync(file)).digest();
  const seed = new TextEncoder().encode('lean-launch-e2e');
  const [dest, bump] = PublicKey.findProgramAddressSync([seed], new PublicKey(programKey));
  const protocol = { program: programKey, hash, seed, bump, mintMode: 1, lpMode: 1, tokens: 100000000n * M }; // lpMode 1: announce() sends the LP unlocked to it
  const S = await announce(tag, venue, { soft: SOLx(0.01), hard: SOLx(0.01), presale: 400000000n * M, poolBps: 5000n, protocol });
  const Lr = await launchOf(S.launch);
  check(`${tag}: the destination is createProgramAddress([seed, [bump]], protocol) = ${dest.toBase58()}`, Lr.protocol.destination.equals(dest) && L.destination(seed, bump, programKey).equals(dest));
  await closeLauncherAta(S);
  await send(`${tag} the destination's token account`, [ataIx(dest, S.mint)]);
  const cs = await contribute(S, [SOLx(0.01), SOLx(0.01)]);
  await finalize(S, { lend: venue === 'cpmm' ? (net.lend ?? SOLx(0.25)) : 0n });
  await claims(S, cs);
  await sweep(cs.map((x) => x.w));
}

async function usdcCase(venue) {
  const tag = `${venue}-usdc`;
  log(`\n== ${tag}: AnnounceUsdc (devnet USDC ${net.usdc}), then Reclaim during the notice (${new Date().toISOString()})`);
  const S = await announce(tag, venue, { soft: 1000000n, hard: 2000000n, presale: 400000000n * M, quote: 1 });
  let Lr = await launchOf(S.launch);
  check(`${tag}: quote USDC, quote vault the authority's USDC account`, Lr.quote === 1 && Lr.quoteVault.equals(L.ata(S.auth, net.usdc)) && Lr.quoteDecimals === 6);
  await send(`${tag} Reclaim (notice)`, [L.reclaim({ program: S.program, L: Lr, launcherToken: L.ata(S.launcher.publicKey, S.mint) })], [S.launcher]);
  Lr = await launchOf(S.launch);
  check(`${tag}: RECLAIMED, the supply back to the launcher`, Lr.state === L.RECLAIMED && (await tokenAmount(L.ata(S.launcher.publicKey, S.mint))) === S.supply);
}

/** v5: a SOL launch that stops at its hard cap, its LP locked with the fees to a fresh wallet (DAMM v2 with an
 * anti-sniper schedule, the dynamic fee and fees in SOL only; CPMM at the build's fee tier): filled to the cap, finalized
 * before its end, then swaps through the new pool, and the fee owner claims with the venue's own instruction. */
async function feesCase(venue) {
  const tag = `${venue}-fees`, owner = wallet(`${tag}-owner`);
  log(`\n== ${tag}: stop at the hard cap, LP locked with its fees to ${owner.publicKey.toBase58()}, swaps, the owner claims (${new Date().toISOString()})`);
  const terms = { fill: 1, lpLock: 0, lpDest: owner.publicKey, ...(venue === 'damm' ? { cliff: 250000000n, periods: 5, period: 60n, reduction: 48000000n, collect: 1, dynamicFee: 1, ...L.dynamicFeeTerms(10000000n) } : { config: net.cpmmConfig }) };
  const cap = SOLx(0.02);
  const S = await announce(tag, venue, { soft: cap / 2n, hard: cap, presale: 400000000n * M, window: 3600n, terms });
  await closeLauncherAta(S);
  const cs = await contribute(S, [SOLx(0.015), SOLx(0.01)]).catch(async (e) => { throw e; });
  let Lr = await launchOf(S.launch);
  check(`${tag}: the second contribution was taken only up to the cap: raised ${Lr.raised} = hard ${Lr.hard}; L.phase says finalize before the end`, Lr.raised === Lr.hard && L.full(Lr) && L.phase(Lr, await now()) === 'finalize');
  Lr = await launchOf(S.launch);
  const fin = await finalize({ ...S, end: 0n }, { lend: venue === 'cpmm' ? (net.lend ?? SOLx(0.25)) : SOLx(0.08) });
  await claims(S, cs);
  // swaps: a contributor sells half its tokens for SOL and buys back
  const u = cs[0].w, ta = L.ata(u.publicKey, Lr.mint), ws = L.ata(u.publicKey, L.NATIVE_MINT), pool = fin.Lr.pool;
  await send(`${tag} fund the trader`, [transfer(deployer.publicKey, u.publicKey, SOLx(0.03)), ataIx(u.publicKey, L.NATIVE_MINT), transfer(deployer.publicKey, ws, SOLx(0.02)), tix([[ws, 0, 1]], [17])]);
  await sleep(3000);
  const disc = (n) => createHash('sha256').update(`global:${n}`).digest().subarray(0, 8), K = (x) => new PublicKey(x);
  const meta = (ks) => ks.map(([x, sg, w]) => ({ pubkey: K(x), isSigner: !!sg, isWritable: !!w }));
  for (const [dir, amt] of [['sell', (await tokenAmount(ta)) / 2n], ['buy', SOLx(0.005)], ['sell', (await tokenAmount(ta)) / 4n]]) {
    const [inA, outA, inM, outM] = dir === 'sell' ? [ta, ws, Lr.mint, L.NATIVE_MINT] : [ws, ta, L.NATIVE_MINT, Lr.mint];
    let ix;
    if (venue === 'cpmm') {
      const cp = K(net.cpmm), vin = PublicKey.findProgramAddressSync([Buffer.from('pool_vault'), pool.toBytes(), K(inM).toBytes()], cp)[0], vout = PublicKey.findProgramAddressSync([Buffer.from('pool_vault'), pool.toBytes(), K(outM).toBytes()], cp)[0];
      ix = new TransactionInstruction({ programId: cp, data: Buffer.concat([disc('swap_base_input'), u64(amt), u64(0)]), keys: meta([[u.publicKey, 1, 0], [net.cpmmAuth, 0, 0], [Lr.terms.config, 0, 0], [pool, 0, 1], [inA, 0, 1], [outA, 0, 1], [vin, 0, 1], [vout, 0, 1],
        [L.TOKEN, 0, 0], [L.TOKEN, 0, 0], [inM, 0, 0], [outM, 0, 0], [PublicKey.findProgramAddressSync([Buffer.from('observation'), pool.toBytes()], cp)[0], 0, 1]]) });
    } else {
      const dm = K(net.damm), va = PublicKey.findProgramAddressSync([Buffer.from('token_vault'), Lr.mint.toBytes(), pool.toBytes()], dm)[0], vb = PublicKey.findProgramAddressSync([Buffer.from('token_vault'), L.NATIVE_MINT.toBytes(), pool.toBytes()], dm)[0];
      ix = new TransactionInstruction({ programId: dm, data: Buffer.concat([disc('swap'), u64(amt), u64(0)]), keys: meta([[net.dammAuth, 0, 0], [pool, 0, 1], [inA, 0, 1], [outA, 0, 1], [va, 0, 1], [vb, 0, 1], [Lr.mint, 0, 0], [L.NATIVE_MINT, 0, 0],
        [u.publicKey, 1, 0], [L.TOKEN, 0, 0], [L.TOKEN, 0, 0], [dm, 0, 0], [net.dammEvent, 0, 0], [dm, 0, 0]]) });
    }
    await send(`${tag} swap (${dir} ${amt})`, [ix], [u], u);
  }
  // the owner claims; a stranger cannot
  const Lf = await launchOf(S.launch);
  const claimIxs = (who) => (venue === 'cpmm' ? L.cpmmCollectFees({ net, L: Lf, program: S.program, owner: who, feeKey: Lf.lpKey }) : L.dammClaimFees({ net, L: Lf, owner: who, nftMint: Lf.lpKey }));
  const stranger = wallet(`${tag}-stranger`);
  await send(`${tag} fund the owner and a stranger`, [transfer(deployer.publicKey, owner.publicKey, SOLx(0.02)), transfer(deployer.publicKey, stranger.publicKey, SOLx(0.02))]);
  const sim = await simulate(claimIxs(stranger.publicKey).map((i, n, a) => (n === a.length - 1 ? i : i)), [stranger]);
  check(`${tag}: a stranger's claim of the fees is refused (simulated)`, !!sim.err);
  const qa = L.ata(owner.publicKey, L.NATIVE_MINT), tka = L.ata(owner.publicKey, Lr.mint);
  await send(`${tag} the owner claims the fees`, [...L.computeBudget(400000), ...claimIxs(owner.publicKey)], [owner], owner);
  const gotQ = await tokenAmount(qa), gotT = await tokenAmount(tka);
  log(`  the owner got ${gotQ} lamports of wSOL and ${gotT} tokens in fees`);
  check(`${tag}: the owner's claim went through${venue === 'damm' ? ', in SOL only (no tokens), and some SOL' : ' (Raydium settles the locked LP\'s fees an epoch at a time: it may be 0 within the epoch)'}`, venue === 'damm' ? gotQ > 0n && gotT === 0n : true);
  await sweep([...cs.map((x) => x.w), stranger]);
}

// ---------------------------------------------------------------- main
if (!L.ALTS.devnet) throw new Error('ALTS.devnet is not set');
ALT = (await retry(() => c.getAddressLookupTable(new PublicKey(L.ALTS.devnet)))).value;
if (!L.altOk(ALT, net)) throw new Error('the devnet lookup table is not frozen with altAddresses(devnet)');
const startBal = await lamports(deployer.publicKey);
for (const s of process.argv.slice(2)) {
  const [name, arg] = s.split('=');
  if (capped) await cappedCase(capped, verified);
  else if (['amm', 'cpmm', 'damm'].includes(name)) await launchA(name, { team: arg !== '0' });
  else if (name.startsWith('usdcfull-')) await launchA(name.slice(9), { team: true, quote: 1 });
  else if (name === 'swap') { const [pool, n] = arg.split(':'); await swapForUsdc(pool, B(n)); }
  else if (name.startsWith('refund-')) await refundCase(name.slice(7));
  else if (name === 'bounds') await bounds();
  else if (name === 'damm-low') await dammLow();
  else if (name === 'resume') { const [venue, launch, lend] = arg.split(':'); await resume(venue, new PublicKey(launch), B(lend ?? 0)); }
  else if (name === 'refundall') { const [venue, launch] = arg.split(':'); await refundAll(venue, new PublicKey(launch)); }
  else if (name === 'exec') { const [venue, program, t] = arg.split(':'); await execTreasury(venue, program, t); }
  else if (name === 'proto-amm' || name === 'proto-cpmm') await protoCase(name.slice(6), ids.damm, new URL('../build/lean_launch_damm_devnet.so', import.meta.url));
  else if (name.startsWith('usdc-')) await usdcCase(name.slice(5));
  else if (name.startsWith('fees-')) await feesCase(name.slice(5));
  else if (name === 'teamclaim') { const [launch, venue, team] = arg.split(':'); await teamClaim({ tag: `${venue}-a`, launch: new PublicKey(launch), program: ids[venue], teamW: { publicKey: new PublicKey(team) } }); }
  else if (name === 'sweep') await sweep(readdirSync(WDIR).filter((f) => f.endsWith('.json')).map((f) => load(`${WDIR}/${f}`)));
  else throw new Error(`unknown scenario ${s}`);
}
const endBal = await lamports(deployer.publicKey);
log(`deployer ${deployer.publicKey.toBase58()}: ${Number(startBal) / 1e9} -> ${Number(endBal) / 1e9} SOL (${process.argv.slice(2).join(' ')}: ${Number(startBal - endBal) / 1e9} SOL spent); ${fails} failed checks`);
process.exit(fails ? 1 : 0);
