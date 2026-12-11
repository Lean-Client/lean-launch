// Lean Launch for a front end: the program's instructions, its two records, and every figure a page shows, as the
// program computes them (LeanLaunch/Program.lean; web/INTERFACE.md says the same in prose). One dependency,
// @solana/web3.js 1.x (PublicKey, TransactionInstruction). Amounts are BigInt in what the decoders return; builders
// take numbers, BigInts or decimal strings. web/test/launch.mjs checks this file against the LiteSVM run of the builds.
import { PublicKey, TransactionInstruction, AddressLookupTableProgram } from '@solana/web3.js';
import { Buffer } from 'buffer';

const P = (k) => (k instanceof PublicKey ? k : new PublicKey(k));
export const TOKEN = P('TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA');
export const TOKEN_2022 = P('TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb');
export const SYSTEM = P('11111111111111111111111111111111');
export const ATA = P('ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL');
export const NATIVE_MINT = P('So11111111111111111111111111111111111111112');
export const RENT_SYSVAR = P('SysvarRent111111111111111111111111111111111');
export const COMPUTE_BUDGET = P('ComputeBudget111111111111111111111111111111');
export const LOADER_UPG = P('BPFLoaderUpgradeab1e11111111111111111111111');

export const LAUNCH_SIZE = 600, RECEIPT_SIZE = 80, VEST = 15768000n, MIN_SOL = 10000000n, MIN_USDC = 1000000n;
/** Announce's bounds: least tokens for the contributors and the pool; the window opens within MAX_DELAY seconds and
 * lasts at most MAX_LEN; the protocol's data account has at most MAX_PROTO bytes after its 45-byte header. */
export const MIN_PRESALE = 1000000n, MIN_POOL = 10000n, MAX_DELAY = 2592000n, MAX_LEN = 2592000n, MAX_PROTO = 1048576;
/** What a SOL Finalize lets the venue leave of the pool's share (lamports); it goes to the buyback address. */
export const SOL_DUST = 16n;
/** What each mainnet fee address must hold before the first Finalize (a part below the rent-exempt minimum to an
 * empty address fails). */
export const FEE_PREFUND = 1000000n;
export const ANNOUNCED = 1, FINALIZED = 2, RECLAIMED = 3;
export const KIND = { presale: 1, pool: 2, team: 3, protocol: 4 };
export const VENUE = { amm: 1, cpmm: 2, damm: 3 };
/** The lamports a CPMM or DAMM v2 Finalize lends the authority for the venue's rent and pool fee (the rest comes back). */
export const LEND = 1000000000n;

/** Each build's addresses (LeanLaunch/Keys.lean, written from scripts/keys.mjs; make web-test checks they agree). */
export const NETS = {
  mainnet: {
    notice: 86400n, window: 172800n, usdc: 'EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v',
    // the fee: two addresses the owner controls (PLACEHOLDERS until he gives them: no mainnet build exists before);
    // no USDC launches yet (turning them on: the two addresses' associated USDC accounts, and usdcLaunches true)
    treasury: '8J8hBo1wnkVfCBqattyMrTesvQXfHjiK1BjExsmhxAf2', buyback: '8J8hBo1wnkVfCBqattyMrTesvQXfHjiK18ijd2bxqohh',
    treasuryUsdc: '11111111111111111111111111111111', buybackUsdc: '11111111111111111111111111111111', usdcLaunches: false,
    amm: 'BgUcdcjV71LtCFMa8cKqa2EitBgVVuSsffxC9cs57ptN', cpmm: 'CPMMoo8L3F4NbTegBCKVNunggL7H1ZpdTHKxQB5qKP1C',
    cpmmConfig: 'D4FPEruKEHrG5TenZ2mpDGEfu1iUvTiqBxvpU8HLBvC2', cpmmAuth: 'GpMZbSM2GgvTKHJirzeGfMFoaZ8UR2X7F4v8vHTvxFbL',
    cpmmFee: 'DNXgeM9EiiaAbaWvwjHj9fQQLAX5ZsfHyvmYUNRAdNC8', damm: 'cpamdpZCGKUy5JxQXB4dcpGPiikHawvSWAd6mEn1sGG',
    dammAuth: 'HLnpSz9h2S4hiLQ43rnSD9XkcUThA7B8hQMKmDaiTLcC', dammEvent: '3rmHSu74h1ZcmAisVcWerTCiRDQbUrBKmcwptYGjHfet',
  },
  devnet: {
    notice: 60n, window: 600n, usdc: '4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU',
    treasury: '9eGyw8gbxfdL4fCcoWZp5GpQ6Ls2QjEPk6ixqGj9msQ4', buyback: 'Gj2uVn22iZsiAUf5iB9LFg98xn8UWcyJ9VBeAZJit1QG',
    treasuryUsdc: 'GuQycsetax8ZkewGsTfa2dUegAJV98uj7ZwUQTdzSSFL', buybackUsdc: 'AACH4Mm9BAiGWY6QmGNd6bwYQH2WqHWSsDnti1eKGMPD', usdcLaunches: true,
    amm: 'HahrVLi2i6VpjhdfxMPhgbMTrfZqcosMGmov3YQ5qTLQ', cpmm: 'DRaycpLY18LhpbydsBWbVJtxpNv9oXPgjRSfpF2bWpYb',
    cpmmConfig: '5MxLgy9oPdTC3YgkiePHqr3EoCRD9uLVYRQS2ANAs7wy', cpmmAuth: 'CXniRufdq5xL8t8jZAPxsPZDpuudwuJSPWnbcD5Y5Nxq',
    cpmmFee: '3oE58BKVt8KuYkGxx8zBojugnymWmBiyafWgMrnb6eYy', damm: 'cpamdpZCGKUy5JxQXB4dcpGPiikHawvSWAd6mEn1sGG',
    dammAuth: 'HLnpSz9h2S4hiLQ43rnSD9XkcUThA7B8hQMKmDaiTLcC', dammEvent: '3rmHSu74h1ZcmAisVcWerTCiRDQbUrBKmcwptYGjHfet',
  },
};
/** The six program ids (the keypairs DEPLOY.md generated; deployed per DEPLOY.md). */
export const PROGRAM_IDS = {
  mainnet: { amm: '3n692FrkAEfVgvrX3e9tgFMnrQTu5o6Y44phakKVTbkG', cpmm: 'AYfyDUMDZ6ByEF2YuneQUdmbvj6BX6cuyd2GJ15JG1Yt', damm: '3mYWY2kgxzKf2JuitQReA8i8hXXjfXAmY7JQDj5nchKx' },
  devnet: { amm: '314qcC1KmGxwJzGJCB4hHPBrr7dduhAQfJdzXy6VnMcZ', cpmm: 'BFyMVQn36bGYAhTytk9n3f2pESxKvwCZxuvQ6Jzyx6xT', damm: '7TtHHThvFdrsmyzSu7kz9U6hCazxJp5KnCVCx36iMb8s' },
};
/** The cluster's address lookup table of `altAddresses(net)`, made and frozen once (DEPLOY.md); null until then. */
export const ALTS = { mainnet: null, devnet: '9T4ks5mBhimsvxxCbdUH2eNWRszN9zQW3o5qErxHHDmU' };

/** The program's custom errors. */
export const ERRORS = {
  1: 'an account is not this launch\'s', 2: 'the receipt is another contributor\'s, or not open',
  3: 'the terms are out of the rules', 4: 'the mint has a mint or freeze authority, or an extension other than metadata',
  5: 'a token account the launch must hold is not plain, empty or its own, or (after the calls) a vault has a delegate or close authority', 6: 'the launch\'s authority signed',
  7: 'not open at this time or in this state', 8: 'under the minimum contribution (0.01 SOL, 1 USDC)',
  9: 'the other quote currency, or a USDC launch on a build that takes none (mainnet)', 10: 'the token account is not the payee\'s', 11: 'a venue account or fee destination is not the build\'s, or the pool is not fresh',
  12: 'the venue took less than offered (SOL: beyond 16 lamports)', 13: 'the LP is not burned or the position not locked', 14: 'the vault does not hold the whole supply',
  15: 'a call did not move exactly what was asked', 16: 'the allocation table is not the whole supply, the team gets over 10%, or the contributors get under 10^6 base units or the pool under 10^4',
  17: 'the protocol program is not the upgradeable loader\'s, can still be upgraded, is over 1 MiB, or is not the pinned one', 18: 'the protocol program\'s bytes are not the pinned ones',
  19: 'a protocol account is not its destination\'s', 20: 'the counters would pay back more than the launch holds',
};

// ---------------------------------------------------------------- bytes

const enc = new TextEncoder();
const concat = (...ps) => { const o = new Uint8Array(ps.reduce((n, p) => n + p.length, 0)); let i = 0; for (const p of ps) { o.set(p, i); i += p.length; } return o; };
const u8 = (v) => Uint8Array.of(Number(v));
const uN = (v, n) => { const b = new Uint8Array(n); let x = BigInt(v); for (let i = 0; i < n; i++) { b[i] = Number(x & 255n); x >>= 8n; } if (x) throw new RangeError(`${v} does not fit ${n} bytes`); return b; };
const u64 = (v) => uN(v, 8);
const rd = (d, o, n = 8) => { let x = 0n; for (let i = n - 1; i >= 0; i--) x = (x << 8n) | BigInt(d[o + i]); return x; };
const key = (d, o) => new PublicKey(d.slice(o, o + 32));
const cmp = (a, b) => { for (let i = 0; i < 32; i++) if (a[i] !== b[i]) return a[i] - b[i]; return 0; };
const zero = (d, o) => d.slice(o, o + 32).every((x) => x === 0);
const ix = (programId, keys, ...data) => new TransactionInstruction({ programId: P(programId),
  keys: keys.map(([k, isSigner, isWritable]) => ({ pubkey: P(k), isSigner: !!isSigner, isWritable: !!isWritable })), data: Buffer.from(concat(...data)) });

// ---------------------------------------------------------------- addresses

/** The launch's authority ["auth", launch] and its bump. */
export const authority = (launch, program) => PublicKey.findProgramAddressSync([enc.encode('auth'), P(launch).toBytes()], P(program));
/** The associated token account of `owner` for `mint` under `tokenProgram`. */
export const ata = (owner, mint, tokenProgram = TOKEN) => PublicKey.findProgramAddressSync([P(owner).toBytes(), P(tokenProgram).toBytes(), P(mint).toBytes()], ATA)[0];
/** A protocol's destination: [seed, [bump]] under the protocol program (null if those seeds give a point on the curve,
 * which the program does not test; read it from the record then). */
export const destination = (seed, bump, protocolProgram) => {
  try { return PublicKey.createProgramAddressSync([Uint8Array.from(seed), Uint8Array.of(bump)], P(protocolProgram)); } catch { return null; }
};
// a seed is a label (a short string) or a key
const pda = (seeds, prog) => PublicKey.findProgramAddressSync(seeds.map((s) => (typeof s === 'string' && s.length < 32 ? enc.encode(s) : P(s).toBytes())), P(prog))[0];

// ---------------------------------------------------------------- records

const MAGIC_L = 0x3148434e55414c4cn, MAGIC_R = 0x3130545043524c4cn;
/** A launch record (600 bytes), or null. `key` (optional) is kept as `key`. */
export function decodeLaunch(data, k = null) {
  const d = Uint8Array.from(data);
  if (d.length !== LAUNCH_SIZE || rd(d, 0) !== MAGIC_L) return null;
  const table = [];
  for (let i = 0; i < 6; i++) { const kind = d[352 + 16 * i]; if (kind) table.push({ kind, amount: rd(d, 360 + 16 * i) }); }
  const hasProto = !zero(d, 472);
  return {
    key: k && P(k), bump: d[8], quote: d[9], venue: d[10], state: d[11], decimals: d[12], quoteDecimals: d[13],
    mint: key(d, 16), vault: key(d, 48), quoteVault: d[9] ? key(d, 80) : null, launcher: key(d, 112), team: key(d, 144),
    announced: rd(d, 176), start: rd(d, 184), end: rd(d, 192), deadline: rd(d, 200), soft: rd(d, 208), hard: rd(d, 216),
    tPresale: rd(d, 224), tPool: rd(d, 232), tTeam: rd(d, 240), vest: rd(d, 248), raised: rd(d, 256), open: rd(d, 264),
    used: rd(d, 272), opened: rd(d, 280), paidBack: rd(d, 288), claimed: rd(d, 296), teamClaimed: rd(d, 304), base: rd(d, 312),
    pool: zero(d, 320) ? null : key(d, 320), table, poolBps: rd(d, 448), tProtocol: rd(d, 456),
    protocol: hasProto ? { program: key(d, 472), hash: d.slice(504, 536), destination: key(d, 536), seed: d.slice(568, 568 + d[466]),
      destBump: d[467], mintMode: d[464], lpMode: d[465] } : null,
  };
}
/** A receipt (80 bytes), or null. */
export function decodeReceipt(data, k = null) {
  const d = Uint8Array.from(data);
  if (d.length !== RECEIPT_SIZE || rd(d, 0) !== MAGIC_R) return null;
  return { key: k && P(k), launch: key(d, 8), contributor: key(d, 40), amount: rd(d, 72) };
}
/** Filters for getProgramAccounts: every announced launch, and a contributor's receipts of a launch. */
export const launchFilters = () => [{ dataSize: LAUNCH_SIZE }, { memcmp: { offset: 0, bytes: 'DmBj7UCX2BA' /* base58 "LLAUNCH1" */ } }];
export const receiptFilters = (launch, contributor) => [{ dataSize: RECEIPT_SIZE }, { memcmp: { offset: 8, bytes: P(launch).toBase58() } },
  ...(contributor ? [{ memcmp: { offset: 40, bytes: P(contributor).toBase58() } }] : [])];

// ---------------------------------------------------------------- figures

const B = (v) => BigInt(v);
const min = (a, b) => (a < b ? a : b);
export const usedOf = (L) => (L.state === FINALIZED ? L.used : min(L.raised, L.hard));
export const fee = (used) => B(used) / 20n;
export const treasuryCut = (used) => fee(used) / 2n;
export const buybackCut = (used) => fee(used) - treasuryCut(used);
/** The pool's quote, and the protocol's, from `used`. */
export const poolQuote = (L, used = usedOf(L)) => (L.protocol ? (B(used) * L.poolBps) / 10000n : B(used) - fee(used));
export const protocolQuote = (L, used = usedOf(L)) => B(used) - fee(used) - poolQuote(L, used);
/** What a receipt of `amount` gets at Claim: tokens and quote back (the part above the hard cap, pro rata). */
export function shares(L, amount, used = usedOf(L)) {
  const a = B(amount);
  if (L.raised === 0n) return { tokens: 0n, back: 0n, used: 0n };
  const tokens = (a * L.tPresale) / L.raised, back = (a * (L.raised - B(used))) / L.raised;
  return { tokens, back, used: a - back };
}
/** The team's vested tokens at `now`, and what is claimable. */
export function vested(L, now) {
  const el = B(now) <= L.opened ? 0n : B(now) - L.opened;
  const v = L.state === FINALIZED ? (L.tTeam * min(el, L.vest)) / L.vest : 0n;
  return { vested: v, claimable: v > L.teamClaimed ? v - L.teamClaimed : 0n, fullAt: L.opened + L.vest };
}
export const refundable = (L, now) => L.state !== FINALIZED && ((B(now) >= L.end && L.raised < L.soft) || B(now) >= L.deadline);
/** The launch's phase at `now`: notice, open, finalize, refund, claim or reclaimed. */
export function phase(L, now) {
  const t = B(now);
  if (L.state === FINALIZED) return 'claim';
  if (L.state === RECLAIMED) return 'reclaimed';
  if (t < L.start) return 'notice';
  if (t < L.end) return 'open';
  return refundable(L, t) ? 'refund' : 'finalize';
}
/** The contributors' price, in quote base units per token base unit, as [numerator, denominator]; and the pool's. */
export const price = (L, used = usedOf(L)) => ({ presale: [B(used), L.tPresale], pool: [poolQuote(L, used), L.tPool] });
/** The supply and each allocation's share of it, in basis points (rounded down). */
export function allocations(L) {
  const supply = L.tPresale + L.tPool + L.tTeam + L.tProtocol;
  return { supply, entries: L.table.map((e) => ({ ...e, bps: supply ? (e.amount * 10000n) / supply : 0n })) };
}
/** Announce's rules on the terms, as the program checks them (null when they pass, else the error code). */
export function checkTerms({ now, notice, start, end, soft, hard, poolBps, table, supply, protocol, protocolDataLen }) {
  const t = { 1: 0n, 2: 0n, 3: 0n, 4: 0n };
  for (const [k, n] of table) { if (k === 0) { if (B(n) !== 0n) return 16; } else if (k > 4) return 16; else t[k] += B(n); }
  if (protocol && protocolDataLen !== undefined && (protocolDataLen < 45 || protocolDataLen - 45 > MAX_PROTO)) return 17;
  if (!(B(start) >= B(now) + B(notice) && B(end) > B(start) && B(start) - B(now) <= MAX_DELAY && B(end) - B(start) <= MAX_LEN)
    || !(B(soft) > 0n && B(soft) <= B(hard))) return 3;
  if (!(t[1] >= MIN_PRESALE && t[2] >= MIN_POOL) || t[1] + t[2] + t[3] + t[4] !== B(supply) || t[3] > B(supply) / 10n) return 16;
  if (!(B(poolBps) > 0n && B(poolBps) <= 9500n && t[2] === (t[1] * B(poolBps)) / 10000n)) return 3;
  if (!protocol && (t[4] !== 0n || B(poolBps) !== 9500n)) return 16;
  return null;
}

// ---------------------------------------------------------------- instructions

/** SystemProgram.createAccount for the launch (600 bytes) or a receipt (80), owned by the program. */
export const createAccount = ({ from, account, space, program, lamports }) =>
  ix(SYSTEM, [[from, 1, 1], [account, 1, 1]], Uint8Array.of(0, 0, 0, 0), u64(lamports), u64(space), P(program).toBytes());
/** ComputeBudget: a heap frame and a unit limit (Finalize wants 256 KB and 1,400,000). */
export const computeBudget = (units = 1400000, heap = 262144) => [ix(COMPUTE_BUDGET, [], u8(1), uN(heap, 4)), ix(COMPUTE_BUDGET, [], u8(2), uN(units, 4))];

/** Announce. `table`: up to six [kind, amount]; `protocol`: { program, hash (32 bytes), seed (≤ 32 bytes), bump,
 * mintMode, lpMode, programData? } or null (the program must be the upgradeable loader's, frozen, of those bytes:
 * Announce checks it). The vault and the USDC quote vault default to the authority's associated accounts. A launch
 * with no team share may name the launcher as `team`. */
export function announce(a) {
  const [auth, bump] = authority(a.launch, a.program);
  const tp = P(a.tokenProgram ?? TOKEN), x = a.protocol;
  const vault = a.vault ?? ata(auth, a.mint, tp);
  const table = [...a.table]; while (table.length < 6) table.push([0, 0]);
  if (table.length > 6) throw new RangeError('six allocations at most');
  const seed = new Uint8Array(32); if (x) seed.set(x.seed);
  const data = concat(u8(a.quote ? 1 : 0), u8(a.bump ?? bump), u64(a.start), u64(a.end), u64(a.soft), u64(a.hard), u64(a.poolBps ?? 9500),
    u8(x ? x.mintMode ?? 0 : 0), u8(x ? x.lpMode ?? 0 : 0), u8(x ? x.seed.length : 0), u8(x ? x.bump : 0),
    ...table.map(([k, n]) => concat(u8(k), u64(n))), x ? P(x.program).toBytes() : new Uint8Array(32), x ? Uint8Array.from(x.hash) : new Uint8Array(32), seed);
  const keys = [[a.launch, 1, 1], [a.launcher, 1, 0], [a.launcherToken, 0, 1], [vault, 0, 1], [a.mint, 0, 0], [auth, 0, 0], [tp, 0, 0], [a.team, 0, 0]];
  if (a.quote) keys.push([a.quoteVault ?? ata(auth, a.usdc), 0, 1], [a.usdc, 0, 0]);
  if (x) keys.push([x.program, 0, 0], [x.programData ?? programData(x.program), 0, 0]);
  return ix(a.program, keys, data);
}
/** The program-data account of an upgradeable program. */
export const programData = (program) => pda([program], LOADER_UPG);
const authOf = (L, program) => PublicKey.createProgramAddressSync([enc.encode('auth'), L.key.toBytes(), Uint8Array.of(L.bump)], P(program));
/** Contribute `amount` (SOL: lamports; USDC: base units from `contributorUsdc`). A new receipt signs. */
export const contribute = ({ program, L, receipt, contributor, amount, newReceipt = false, contributorUsdc, usdc }) =>
  L.quote === 0 ? ix(program, [[L.key, 0, 1], [receipt, newReceipt, 1], [contributor, 1, 1], [SYSTEM, 0, 0]], u8(2), u64(amount))
    : ix(program, [[L.key, 0, 1], [receipt, newReceipt, 1], [contributor, 1, 0], [contributorUsdc, 0, 1], [L.quoteVault, 0, 1], [usdc, 0, 0], [TOKEN, 0, 0]], u8(3), u64(amount));
/** Claim a receipt's tokens (to `tokenAccount`, the contributor's) and the quote above the hard cap. */
export function claim({ program, L, receipt, contributor, tokenAccount, tokenProgram = TOKEN, contributorUsdc, usdc }) {
  const keys = [[L.key, 0, 1], [receipt, 0, 1], [contributor, 0, 1], [tokenAccount, 0, 1], [L.vault, 0, 1], [L.mint, 0, 0], [authOf(L, program), 0, 0], [tokenProgram, 0, 0]];
  if (L.quote) keys.push([contributorUsdc, 0, 1], [L.quoteVault, 0, 1], [usdc, 0, 0], [TOKEN, 0, 0]);
  return ix(program, keys, u8(L.quote ? 6 : 5));
}
/** Refund a receipt in full (refundable launches). */
export const refund = ({ program, L, receipt, contributor, contributorUsdc, usdc }) =>
  L.quote === 0 ? ix(program, [[L.key, 0, 1], [receipt, 0, 1], [contributor, 0, 1]], u8(7))
    : ix(program, [[L.key, 0, 1], [receipt, 0, 1], [contributor, 0, 1], [contributorUsdc, 0, 1], [L.quoteVault, 0, 1], [usdc, 0, 0], [authOf(L, program), 0, 0], [TOKEN, 0, 0]], u8(8));
/** The launcher takes the supply back (before the window, or when refundable). */
export const reclaim = ({ program, L, launcherToken, tokenProgram = TOKEN }) =>
  ix(program, [[L.key, 0, 1], [L.launcher, 1, 0], [launcherToken, 0, 1], [L.vault, 0, 1], [L.mint, 0, 0], [authOf(L, program), 0, 0], [tokenProgram, 0, 0]], u8(9));
/** Pays the team what has vested, to `teamToken` (a token account of the team recipient). */
export const teamClaim = ({ program, L, teamToken, tokenProgram = TOKEN }) =>
  ix(program, [[L.key, 0, 1], [teamToken, 0, 1], [L.vault, 0, 1], [L.mint, 0, 0], [authOf(L, program), 0, 0], [tokenProgram, 0, 0]], u8(10));

// ---------------------------------------------------------------- Finalize

/** The Lean AMM's six accounts of a pool its OpenPool made; `quoteFirst` when the pool's mint A is the quote. */
export const ammVenue = ({ pool, ammAuthority, vaultA, vaultB, lpMint, lpAccount, quoteFirst }) =>
  ({ quoteFirst, lpMint, keys: [[pool, 0, 1], [ammAuthority, 0, 0], [vaultA, 0, 1], [vaultB, 0, 1], [lpMint, 0, 1], [lpAccount, 0, 1]] });
/** Raydium CPMM's eleven accounts, all derived. */
export function cpmmVenue({ net, L, program, quoteMint }) {
  const prog = P(net.cpmm), q = P(quoteMint), auth = authOf(L, program);
  const quoteFirst = cmp(q.toBytes(), L.mint.toBytes()) < 0;
  const [m0, m1] = quoteFirst ? [q, L.mint] : [L.mint, q];
  const pool = pda(['pool', net.cpmmConfig, m0, m1], prog), lpMint = pda(['pool_lp_mint', pool], prog);
  return { quoteFirst, lpMint, pool, keys: [[net.cpmmConfig, 0, 0], [net.cpmmAuth, 0, 0], [pool, 0, 1], [lpMint, 0, 1], [ata(auth, lpMint), 0, 1],
    [pda(['pool_vault', pool, m0], prog), 0, 1], [pda(['pool_vault', pool, m1], prog), 0, 1], [net.cpmmFee, 0, 1], [pda(['observation', pool], prog), 0, 1], [ATA, 0, 0], [RENT_SYSVAR, 0, 0]] };
}
/** Meteora DAMM v2's nine accounts for a fresh position NFT mint (a keypair that signs); A = the token, B = the quote. */
export function dammVenue({ net, L, quoteMint, nftMint }) {
  const prog = P(net.damm), q = P(quoteMint), nft = P(nftMint);
  const [hi, lo] = cmp(L.mint.toBytes(), q.toBytes()) > 0 ? [L.mint, q] : [q, L.mint];
  const pool = pda(['cpool', hi, lo], prog), position = pda(['position', nft], prog);
  return { quoteFirst: false, pool, position, keys: [[nft, 1, 1], [pda(['position_nft_account', nft], prog), 0, 1], [net.dammAuth, 0, 0], [pool, 0, 1],
    [position, 0, 1], [pda(['token_vault', L.mint, pool], prog), 0, 1], [pda(['token_vault', q, pool], prog), 0, 1], [TOKEN_2022, 0, 0], [net.dammEvent, 0, 0]] };
}
/** Finalize: the common accounts, the venue's (`venue` from ammVenue / cpmmVenue / dammVenue), and with a protocol
 * its six (`protocol`: { programData, token, quote, lp }; unused ones any distinct accounts). `quoteSource`: SOL, the
 * fresh wSOL account of the authority; USDC, omitted (the quote vault). */
export function finalize({ program, net, L, finalizer, tokenProgram = TOKEN, quoteSource, venue, protocol, liquidity, sqrtPrice }) {
  const auth = authOf(L, program), q = L.quote ? P(net.usdc) : NATIVE_MINT;
  const mm = L.protocol?.mintMode === 1;
  const vprog = L.venue === 1 ? net.amm : L.venue === 2 ? net.cpmm : net.damm;
  const keys = [[L.key, 0, 1], [finalizer, 1, 1], [auth, 0, 1], [L.vault, 0, 1], [L.mint, 0, mm], [tokenProgram, 0, 0], [L.quote ? L.quoteVault : quoteSource, 0, 1],
    [q, 0, 0], [TOKEN, 0, 0], [SYSTEM, 0, 0], [L.quote ? net.treasuryUsdc : net.treasury, 0, 1], [L.quote ? net.buybackUsdc : net.buyback, 0, 1], [vprog, 0, 0], ...venue.keys];
  if (L.protocol) keys.push([L.protocol.program, 0, 0], [protocol.programData, 0, 0], [L.protocol.destination, 0, 1], [protocol.token, 0, 1], [protocol.quote, 0, 1], [protocol.lp, 0, 1]);
  let data = concat(u8(4), u8(venue.quoteFirst ? 1 : 0));
  if (L.venue === 3) {
    if (liquidity === undefined) ({ liquidity, sqrtPrice } = dammLiquidity(L.tPool, poolQuote(L)));
    data = concat(data, uN(liquidity, 16), uN(sqrtPrice, 16));
  }
  return ix(program, keys, data);
}
/** What a SOL Finalize sends before it: the authority's empty wSOL account (`wsol`, a new keypair), and on CPMM and
 * DAMM v2 the lent lamports. `rent165`: the rent-exempt minimum of 165 bytes. */
export function finalizePrelude({ program, L, finalizer, wsol, rent165 }) {
  const auth = authOf(L, program), out = [];
  if (L.quote === 0) out.push(createAccount({ from: finalizer, account: wsol, space: 165, program: TOKEN, lamports: rent165 }),
    ix(TOKEN, [[wsol, 0, 1], [NATIVE_MINT, 0, 0]], u8(18), auth.toBytes()));
  if (L.venue !== 1) out.push(ix(SYSTEM, [[finalizer, 1, 1], [auth, 0, 1]], uN(2, 4), u64(LEND)));
  return out;
}

// ---------------------------------------------------------------- the Lean AMM's pool, opened before Finalize

const AMM_FEE = 100, POOL_SIZE = 256, MINT_SIZE = 82;
/** The transaction before a Lean AMM Finalize: a fresh pool (`pool`, a new keypair) of fee 1% opened for the token
 * (mint A) and the quote (mint B), its two vaults (the AMM pool authority's associated accounts), its LP mint
 * (`lpMint`, a new keypair; mint authority the AMM pool authority), the launch authority's associated LP account and,
 * when the launch hands its LP over, the destination's. Signers: `payer`, `pool`, `lpMint`. `rent(n)`: the rent-exempt minimum of n bytes. Answers the instructions and the venue
 * (for `finalize`). Nobody can deposit into the pool before Finalize (the whole supply is in the vault) and Finalize
 * requires it empty, so the two transactions need not be one. */
export function ammPrepare({ program, net, L, payer, pool, lpMint, rent, tokenProgram = TOKEN }) {
  const amm = P(net.amm), q = L.quote ? P(net.usdc) : NATIVE_MINT;
  const [ammAuth, bump] = PublicKey.findProgramAddressSync([enc.encode('auth'), P(pool).toBytes()], amm);
  const vA = ata(ammAuth, L.mint, tokenProgram), vB = ata(ammAuth, q, TOKEN);
  const ataIx = (owner, mint, tp) => ix(ATA, [[payer, 1, 1], [ata(owner, mint, tp), 0, 1], [owner, 0, 0], [mint, 0, 0], [SYSTEM, 0, 0], [tp, 0, 0]], u8(1));
  const lpAccount = ata(authOf(L, program), lpMint);
  const instructions = [
    createAccount({ from: payer, account: pool, space: POOL_SIZE, program: amm, lamports: rent(POOL_SIZE) }),
    ataIx(ammAuth, L.mint, tokenProgram), ataIx(ammAuth, q, TOKEN),
    createAccount({ from: payer, account: lpMint, space: MINT_SIZE, program: TOKEN, lamports: rent(MINT_SIZE) }),
    ix(TOKEN, [[lpMint, 0, 1]], u8(20), u8(9), ammAuth.toBytes(), u8(0)),
    ix(amm, [[pool, 1, 1], [ammAuth, 0, 1], [L.mint, 0, 0], [q, 0, 0], [vA, 0, 0], [vB, 0, 0], [lpMint, 0, 0], [SYSTEM, 0, 0], [TOKEN, 0, 0],
      [tokenProgram, 0, 0], [TOKEN, 0, 0]], u8(0), u8(bump), uN(AMM_FEE, 2)),
    ataIx(authOf(L, program), lpMint, TOKEN),
    ...(L.protocol?.lpMode === 1 ? [ataIx(L.protocol.destination, lpMint, TOKEN)] : []),
  ];
  return { instructions, venue: ammVenue({ pool, ammAuthority: ammAuth, vaultA: vA, vaultB: vB, lpMint, lpAccount, quoteFirst: false }) };
}

// ---------------------------------------------------------------- the address lookup table

/** The fixed addresses of the cluster's builds, which a Finalize names: with them in a lookup table, every venue's
 * Finalize (with a protocol, its prelude and the compute budget) fits a transaction. */
export const altAddresses = (net) => [...new Set([TOKEN, TOKEN_2022, SYSTEM, ATA, RENT_SYSVAR, NATIVE_MINT, net.usdc, net.treasury, net.buyback,
  net.treasuryUsdc, net.buybackUsdc, net.amm, net.cpmm, net.cpmmConfig, net.cpmmAuth, net.cpmmFee, net.damm, net.dammAuth, net.dammEvent].map(String))].map(P);
/** Make, fill and freeze the lookup table (three transactions: create, extend, freeze one slot later). Anyone may
 * make one; a page uses the cluster's (`ALTS`) after checking it holds exactly `altAddresses(net)` and is frozen.
 * A table only shortens the message: the accounts are the same, and the program checks each of them. */
export function altInstructions({ authority, payer, recentSlot, net }) {
  const [create, address] = AddressLookupTableProgram.createLookupTable({ authority: P(authority), payer: P(payer), recentSlot });
  const extend = AddressLookupTableProgram.extendLookupTable({ lookupTable: address, authority: P(authority), payer: P(payer), addresses: altAddresses(net) });
  const freeze = AddressLookupTableProgram.freezeLookupTable({ lookupTable: address, authority: P(authority) });
  return { address, create, extend, freeze };
}
/** A fetched table (`getAddressLookupTable(...).value`) is the cluster's: frozen, and exactly the fixed addresses. */
export const altOk = (table, net) => !!table && table.state.authority === undefined &&
  table.state.addresses.map((k) => k.toBase58()).join() === altAddresses(net).map((k) => k.toBase58()).join();

// ---------------------------------------------------------------- DAMM v2's liquidity (as tests/src/venues.rs)

const SMIN = 4295048016n, SMAX = 79226673521066979257578248091n, TWO128 = 1n << 128n;
const ceilDiv = (a, b) => (a + b - 1n) / b;
const amountA = (l, sp) => ceilDiv(l * (SMAX - sp), sp * SMAX);
const amountB = (l, sp) => ceilDiv(l * (sp - SMIN), TWO128);
/** The liquidity and Q64.64 square-root price that put `xa` tokens and `xb` quote in a whole-range position, leaving
 * as little as the integers allow (both u128). */
export function dammLiquidity(xa, xb) {
  const two64 = 18446744073709551616, a = B(xa), b = B(xb);
  const sp = BigInt(Math.floor(Math.sqrt(Number(b) / Number(a)) * two64));
  const spf = Number(sp), smaxf = Number(SMAX), sminf = Number(SMIN);
  const la = Number(a) * spf * smaxf / (smaxf - spf), lb = Number(b) * two64 * two64 / (spf - sminf);
  let l = BigInt(Math.floor(Math.min(la, lb) * (1 - 1e-12)));
  while (amountA(l, sp) > a || amountB(l, sp) > b) l -= l / 1000000000000n + 1n;
  // then the highest price at which B (the quote) still fits: a SOL Finalize lets the venue leave at most 16 lamports
  let lo = sp, hi = SMAX;
  while (hi - lo > 1n) { const m = lo + (hi - lo) / 2n; if (amountB(l, m) <= b) lo = m; else hi = m; }
  return { liquidity: l, sqrtPrice: lo };
}
