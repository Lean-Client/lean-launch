// node web/test/launch.mjs [web/test/fixtures.json]
// web/launch.js against the LiteSVM run of the builds that wrote the fixtures (`make web-fixtures`): every program
// instruction that went through is built again from what a page has (the launch record, the user's accounts) and must
// be the same accounts, flags and bytes; and every figure launch.js computes (the phase, the shares, the fee, the
// vesting, the record after Announce) must be what the program did.
import { readFileSync } from 'fs';
import { PublicKey, Keypair, TransactionMessage, VersionedTransaction, AddressLookupTableAccount, TransactionInstruction } from '@solana/web3.js';
import * as L from '../launch.js';

const fx = JSON.parse(readFileSync(process.argv[2] ?? new URL('./fixtures.json', import.meta.url), 'utf8'));
const keysJson = JSON.parse(readFileSync(new URL('../../tests/keys.json', import.meta.url), 'utf8'));
let passed = 0, failed = 0;
const check = (what, ok, detail = '') => { ok ? passed++ : failed++; if (!ok || !process.env.QUIET) console.log(`${ok ? 'ok  ' : 'FAIL'}  ${what}${!ok && detail ? ` (${detail})` : ''}`); };
const unhex = (h) => Uint8Array.from(h.match(/../g) ?? [], (x) => parseInt(x, 16));
const hex = (b) => Array.from(b, (x) => x.toString(16).padStart(2, '0')).join('');
const rd = (d, o, n = 8) => { let x = 0n; for (let i = n - 1; i >= 0; i--) x = (x << 8n) | BigInt(d[o + i]); return x; };
const same = (i, e) => i.programId.toBase58() === e.program && hex(i.data) === e.data && i.keys.length === e.keys.length
  && i.keys.every((k, n) => k.pubkey.toBase58() === e.keys[n][0] && k.isSigner === e.keys[n][1] && k.isWritable === e.keys[n][2]);
const NAMES = ['AnnounceSol', 'AnnounceUsdc', 'ContributeSol', 'ContributeUsdc', 'Finalize', 'ClaimSol', 'ClaimUsdc', 'RefundSol', 'RefundUsdc', 'Reclaim', 'TeamClaim', 'LockLp'];
const FIN_ACCOUNTS = { Amm: 21, Cpmm: 24, Damm: 25 };

// the build's addresses in launch.js are Keys.lean's
const pairs = { usdc: 'usdcMain', treasury: 'treasuryMain', buyback: 'buybackMain', treasuryUsdc: 'treasuryUsdcMain', buybackUsdc: 'buybackUsdcMain', amm: 'ammMain',
  cpmm: 'cpmmMain', lock: 'lockMain', lockAuth: 'lockAuthMain', cpmmAuth: 'cpmmAuthMain', cpmmFee: 'cpmmFeeMain', damm: 'damm', dammAuth: 'dammAuth', dammEvent: 'dammEvent' };
for (const [net, sfx] of [['mainnet', 'Main'], ['devnet', 'Dev']])
  for (const [k, v] of Object.entries(pairs)) { const kk = v.endsWith('Main') ? v.replace('Main', sfx) : v; check(`NETS.${net}.${k} is Keys.lean's ${kk}`, L.NETS[net][k] === keysJson[kk]); }

// the LiteSVM run's builds: the mainnet ones, the test ones (the mainnet builds with USDC launches on, their USDC fees
// to two test accounts) and the devnet ones (told apart by their finalize window)
const net = { ...L.NETS.mainnet, treasuryUsdc: keysJson.treasuryUsdcTest, buybackUsdc: keysJson.buybackUsdcTest };
const netOf = (Lx) => (Lx.deadline - Lx.end === L.NETS.devnet.window ? L.NETS.devnet : net);
const seen = {};
// the transaction size of a Finalize (the compute budget, its prelude, the instruction), with and without the
// cluster's lookup table
const alt = new AddressLookupTableAccount({ key: Keypair.generate().publicKey, state: { deactivationSlot: 2n ** 64n - 1n,
  lastExtendedSlot: 0, lastExtendedSlotStartIndex: 0, authority: undefined, addresses: L.altAddresses(net) } });
// (past what a transaction may be, web3.js refuses to serialize: Infinity)
const txSize = (payer, ixs, alts) => { try { return new VersionedTransaction(new TransactionMessage({ payerKey: new PublicKey(payer),
  recentBlockhash: PublicKey.default.toBase58(), instructions: ixs }).compileToV0Message(alts)).serialize().length; } catch { return Infinity; } };
const sizes = {};
for (const e of fx.filter((e) => e.program !== e.launchProgram)) {
  // the Lean AMM's OpenPool, as ammPrepare writes it, from the launch it was for (mint A the token)
  const k = e.keys.map((x) => x[0]);
  const Lf = { key: Keypair.generate().publicKey, mint: new PublicKey(k[2]), quote: k[3] === net.usdc ? 1 : 0, protocol: null };
  Lf.bump = L.authority(Lf.key, e.launchProgram)[1];
  const r = L.ammPrepare({ program: e.launchProgram, net, L: Lf, payer: Keypair.generate().publicKey, pool: k[0], lpMint: k[6],
    rent: () => 1, tokenProgram: k[9] });
  check(`Amm OpenPool (${Lf.quote ? 'USDC' : 'SOL'}): ammPrepare writes the instruction the LiteSVM run sent, and the venue's vaults`,
    same(r.instructions[5], e) && r.venue.keys[2][0].toBase58() === k[4] && r.venue.keys[3][0].toBase58() === k[5]);
}
for (const e of fx) {
  if (e.program !== e.launchProgram) continue;
  e.program = e.launchProgram;
  const k = e.keys.map((x) => x[0]), d = unhex(e.data), tag = d[0], now = BigInt(e.now), name = `${e.venue} ${NAMES[tag]}${tag === 4 && k.length > FIN_ACCOUNTS[e.venue] ? ' (protocol)' : ''}`;
  const b = e.before, a = e.after, L0 = L.decodeLaunch(unhex(b[0].data), k[0]), L1 = L.decodeLaunch(unhex(a[0].data), k[0]);
  const tok = (s, i) => BigInt(s[i].token), lam = (s, i) => BigInt(s[i].lamports);
  const n = (seen[name] = (seen[name] ?? 0) + 1);
  const label = `${name} #${n}`;
  if (tag <= 1) {
    const table = []; for (let i = 0; i < 6; i++) table.push([d[46 + 9 * i], rd(d, 47 + 9 * i)]);
    const proto = !d.slice(100, 132).every((x) => x === 0) ? { program: new PublicKey(d.slice(100, 132)), hash: d.slice(132, 164), seed: d.slice(164, 164 + d[44]), bump: d[45], mintMode: d[42] } : null;
    const terms = L.decodeTerms(d.slice(196, 304));
    const args = { program: e.program, launch: k[0], launcher: k[1], launcherToken: k[2], mint: k[4], tokenProgram: k[6], team: k[7], quote: tag, usdc: k[9],
      start: rd(d, 2), end: rd(d, 10), soft: rd(d, 18), hard: rd(d, 26), poolBps: rd(d, 34), table: table.filter(([kk]) => kk), protocol: proto, terms };
    check(`${label}: the same instruction`, same(L.announce(args), e));
    const window = L1.deadline - L1.end, nt = window === 600n ? L.NETS.devnet : net;
    const supply = table.reduce((s, [, x]) => s + x, 0n);
    check(`${label}: the record is the terms (state, caps, window, totals by kind, the table) and launch.js's checkTerms passes them`,
      L1.state === 1 && L1.quote === tag && L1.start === args.start && L1.end === args.end && L1.soft === args.soft && L1.hard === args.hard && window === nt.window
      && L1.announced === now && L1.vest === L.VEST && L1.poolBps === args.poolBps && L1.mint.toBase58() === k[4] && L1.vault.toBase58() === k[3]
      && JSON.stringify(L1.table.map((x) => [x.kind, String(x.amount)])) === JSON.stringify(args.table.map(([x, y]) => [x, String(y)]))
      && L.allocations(L1).supply === supply && L.checkTerms({ ...args, now, notice: nt.notice, supply }) === null
      && L.checkPoolTerms(L1.venue, terms) === null && JSON.stringify(L1.terms, (_, x) => (typeof x === 'bigint' ? String(x) : x)) === JSON.stringify(terms, (_, x) => (typeof x === 'bigint' ? String(x) : x)));
    if (proto) check(`${label}: the destination is createProgramAddress([seed, [bump]], protocol)`, L.destination(proto.seed, proto.bump, proto.program)?.toBase58() === L1.protocol.destination.toBase58());
  } else if (tag <= 3) {
    const amount = rd(d, 1), R0 = L.decodeReceipt(unhex(b[1].data)), R1 = L.decodeReceipt(unhex(a[1].data));
    check(`${label}: the same instruction`, same(L.contribute({ program: e.program, L: L0, receipt: k[1], contributor: k[2], amount, newReceipt: e.keys[1][1], contributorUsdc: k[3], usdc: k[5] }), e));
    check(`${label}: phase open, raised and the receipt grow by the amount`, L.phase(L0, now) === 'open' && L1.raised === L0.raised + amount && R1.amount === (R0 ? R0.amount : 0n) + amount
      && R1.contributor.toBase58() === k[2] && amount >= (tag === 2 ? L.MIN_SOL : L.MIN_USDC));
  } else if (tag === 4) {
    const net = netOf(L0);
    const quoteMint = L0.quote ? net.usdc : L.NATIVE_MINT;
    const venue = L0.venue === 1 ? L.ammVenue({ pool: k[13], ammAuthority: k[14], vaultA: k[15], vaultB: k[16], lpMint: k[17], lpAccount: k[18], quoteFirst: d[1] === 1, lpDest: k[19], lpOut: k[20] })
      : L0.venue === 2 ? L.cpmmVenue({ net, L: L0, program: e.program, quoteMint }) : L.dammVenue({ net, L: L0, quoteMint, nftMint: k[13], lpDest: k[22] });
    const m = k.length - 5, protocol = L0.protocol && { programData: k[m + 1], token: k[m + 3], quote: k[m + 4] };
    const fixIx = new TransactionInstruction({ programId: new PublicKey(e.program), keys: e.keys.map(([k, a, b]) => ({ pubkey: new PublicKey(k), isSigner: a, isWritable: b })), data: Buffer.from(d) });
    // on CPMM, LockLp goes in the same transaction
    const lock = L0.venue === 2 ? L.lockLp({ program: e.program, net, L: L0, payer: k[1], nftMint: Keypair.generate().publicKey }).instructions : [];
    const all = [...L.computeBudget(), ...L.finalizePrelude({ program: e.program, L: L0, finalizer: k[1], wsol: k[6], rent165: 2039280 }), fixIx, ...lock];
    const [n0, n1] = [txSize(k[1], all, []), txSize(k[1], all, [alt])];
    sizes[name] = Math.max(sizes[name] ?? 0, n1);
    if (n1 <= 1232 || !lock.length) check(`${label}: with its prelude and the compute budget${lock.length ? ' and LockLp' : ''}, ${n1} bytes with the lookup table (${n0} without): within 1232`, n1 <= 1232);
    else {
      // too large with LockLp (CPMM with a protocol): Finalize goes alone, LockLp in a second transaction
      const [f1, l1] = [txSize(k[1], all.slice(0, -lock.length), [alt]), txSize(k[1], [...L.computeBudget(200000), ...lock], [alt])];
      check(`${label}: ${n1} bytes with LockLp, so two transactions: Finalize ${f1} bytes, then LockLp ${l1}: each within 1232`, f1 <= 1232 && l1 <= 1232);
    }
    check(`${label}: the same instruction${L0.venue === 3 ? ' (liquidity and price from dammLiquidity)' : ''}`,
      same(L.finalize({ program: e.program, net, L: L0, finalizer: k[1], tokenProgram: k[5], quoteSource: k[6], venue, protocol }), e));
    const used = L.usedOf(L0), cut = (i) => (L0.quote ? tok(a, i) - tok(b, i) : lam(a, i) - lam(b, i));
    const left = cut(11) - L.buybackCut(used);
    check(`${label}: phase finalize; used, state, opened, pool recorded; treasury and buyback got exactly ⌊used/20⌋/2 and the rest (SOL: and the venue's ${left} lamports left, at most ${L.SOL_DUST})`,
      L.phase(L0, now) === 'finalize' && L1.state === 2 && L1.used === used && L1.opened === now && L1.pool.toBase58() === (venue.pool ?? k[13]).toString()
      && cut(10) === L.treasuryCut(used) && left >= 0n && left <= (L0.quote ? 0n : L.SOL_DUST) && L.treasuryCut(used) + L.buybackCut(used) === used / 20n);
    if (L0.protocol) {
      const pq = L0.quote ? tok(a, m + 4) - tok(b, m + 4) : lam(a, m + 2) - lam(b, m + 2);
      check(`${label}: the protocol got its tokens and its share of the raise (used − fee − pool's)`, tok(a, m + 3) - tok(b, m + 3) === L0.tProtocol && pq === L.protocolQuote(L0, used));
    }
  } else if (tag === 11) {
    const r = L.lockLp({ program: e.program, net: netOf(L0), L: L0, payer: k[1], nftMint: k[17], unused: k.slice(17, 21) });
    // A valid combined settlement can include the sale vault in Finalize.
    // In LockLp, even a read-only overlap with either original vault fails.
    const rejected = record => {
      try {
        L.lockLp({ program: e.program, net: netOf(L0), L: record, payer: k[1], nftMint: k[17], unused: k.slice(17, 21) });
        return false;
      } catch (err) { return /LockLp cannot include/.test(err.message); }
    };
    check(`${label}: exclude sale vault from LockLp`, rejected({ ...L0, vault: k[9] }));
    if (L0.quote) check(`${label}: exclude quote vault from LockLp`, rejected({ ...L0, quoteVault: k[9] }));
    check(`${label}: the same instruction (the LP ${L0.terms.lpLock === 0 ? 'locked, its fee key to the destination' : 'sent unlocked'})`, same(r.instructions.at(-1), e));
    check(`${label}: once, after Finalize (its transaction's or an earlier one): lpDone 0 → 1`, L1.state === 2 && L0.lpDone === 0 && L1.lpDone === 1);
  } else if (tag <= 6) {
    const R0 = L.decodeReceipt(unhex(b[1].data)), s = L.shares(L0, R0.amount);
    check(`${label}: the same instruction`, same(L.claim({ program: e.program, L: L0, receipt: k[1], contributor: k[2], tokenAccount: k[3], tokenProgram: k[7], contributorUsdc: k[8], usdc: k[10] }), e));
    const back = tag === 5 ? lam(a, 2) - lam(b, 2) - lam(b, 1) : tok(a, 8) - tok(b, 8);
    check(`${label}: phase claim; paid ⌊a·t_presale/raised⌋ tokens and ⌊a·(raised−used)/raised⌋ back (${s.tokens}, ${s.back})`,
      L.phase(L0, now) === 'claim' && tok(a, 3) - tok(b, 3) === s.tokens && back === s.back && L1.claimed - L0.claimed === s.tokens && L1.paidBack - L0.paidBack === s.back
      && unhex(a[1].data).every((x) => x === 0));
  } else if (tag <= 8) {
    const R0 = L.decodeReceipt(unhex(b[1].data));
    check(`${label}: the same instruction`, same(L.refund({ program: e.program, L: L0, receipt: k[1], contributor: k[2], contributorUsdc: k[3], usdc: k[5] }), e));
    const got = tag === 7 ? lam(a, 2) - lam(b, 2) - lam(b, 1) : tok(a, 3) - tok(b, 3);
    check(`${label}: refundable at that time (phase ${L.phase(L0, now)}); the whole amount back`, L.refundable(L0, now) && got === R0.amount && L1.paidBack - L0.paidBack === R0.amount);
  } else if (tag === 9) {
    check(`${label}: the same instruction`, same(L.reclaim({ program: e.program, L: L0, launcherToken: k[2], tokenProgram: k[6] }), e));
    check(`${label}: before the window or refundable; the vault's whole balance to the launcher`, (L.phase(L0, now) === 'notice' || L.refundable(L0, now)) && L1.state === 3
      && tok(a, 2) - tok(b, 2) === tok(b, 3) && tok(a, 3) === 0n);
  } else if (tag === 10) {
    const v = L.vested(L0, now);
    check(`${label}: the same instruction`, same(L.teamClaim({ program: e.program, L: L0, teamToken: k[1], tokenProgram: k[5] }), e));
    check(`${label}: paid what vested and was not paid (${v.claimable} of ${L0.tTeam})`, tok(a, 1) - tok(b, 1) === v.claimable && L1.teamClaimed === v.vested);
  }
}
for (const [quote, proto] of [[0, false], [1, false], [0, true], [1, true]]) {
  const Lf = { key: Keypair.generate().publicKey, mint: Keypair.generate().publicKey, quote, protocol: proto ? { lpMode: 1, destination: Keypair.generate().publicKey } : null };
  const prog = Keypair.generate().publicKey;
  Lf.bump = L.authority(Lf.key, prog)[1];
  const r = L.ammPrepare({ program: prog, net, L: Lf, payer: Keypair.generate().publicKey, pool: Keypair.generate().publicKey, lpMint: Keypair.generate().publicKey,
    rent: () => 1 });
  const n = txSize(Keypair.generate().publicKey, r.instructions, [alt]);
  check(`ammPrepare (${quote ? 'USDC' : 'SOL'}${proto ? ', LP handed over' : ''}): ${n} bytes with the lookup table, within 1232`, n <= 1232);
}
// dammLiquidity at extreme prices (as tests/src/redteam3.rs runs them on the program): what it puts in fits, and leaves
// at most 16 lamports of the quote and the dust (1/100,000) of the tokens
{
  const SMIN = 4295048016n, SMAX = 79226673521066979257578248091n, cd = (a, b) => (a + b - 1n) / b;
  for (const [tp, raise] of [[10n ** 6n, 500n * 10n ** 9n], [9n * 10n ** 18n, 10n ** 7n], [10n ** 6n, 10n ** 7n], [9n * 10n ** 18n, 500n * 10n ** 9n], [5n * 10n ** 17n, 10n ** 8n]]) {
    const xa = tp * 19n / 20n, xb = raise - raise / 20n, { liquidity: l, sqrtPrice: sp } = L.dammLiquidity(xa, xb);
    const ua = cd(l * (SMAX - sp), sp * SMAX), ub = cd(l * (sp - SMIN), 1n << 128n);
    check(`dammLiquidity: presale ${tp} units, raise ${raise} lamports: fits, at most 16 lamports and the dust of the tokens left (${xb - ub}, ${xa - ua})`,
      l < 1n << 128n && ua <= xa && ub <= xb && xb - ub <= 16n && xa - ua <= xa / 100000n);
  }
}
console.log('largest Finalize transactions (bytes, with the table):', JSON.stringify(sizes));
for (const t of NAMES) check(`the fixtures exercise ${t}`, Object.keys(seen).some((x) => x.includes(` ${t}`)));
check('the fixtures exercise a Finalize with a protocol on every venue', ['Amm', 'Cpmm', 'Damm'].every((v) => seen[`${v} Finalize (protocol)`]));
console.log(`\n${passed} passed, ${failed} failed`);
process.exit(failed ? 1 : 0);
