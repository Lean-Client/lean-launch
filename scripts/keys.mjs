// node scripts/keys.mjs: writes LeanLaunch/Keys.lean, the addresses the builds pin, as the four little-endian
// words lean-svm compares, and tests/keys.json (which web/launch.js's NETS must equal: make web-test).
import { writeFileSync } from 'node:fs';

// The mainnet fee destinations, the one place they are set: two addresses the owner controls (wallets or multisig
// vaults), each funded with at least 0.001 SOL before the first Finalize (DEPLOY.md); given 2026-12-11. Left null,
// they are placeholders, which `make mainnet` refuses to build. USDC launches on mainnet are off; to turn them on, give the
// two addresses' associated USDC accounts (created first) and set usdc to true.
const MAINNET = { treasury: '5nz2dksxmDg2wwbbTEdQuYsn6KgwWmgMxog4xeYqC61F', buyback: '5PHS2HPbzMHQ5PVWMJMdABqhUNoZdKvLjqDfybHdySk8', treasuryUsdc: null, buybackUsdc: null, usdc: false };
const A = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz';
function b58(s) {
  let n = 0n; for (const c of s) { const i = A.indexOf(c); if (i < 0) throw new Error(s); n = n * 58n + BigInt(i); }
  const out = []; while (n > 0n) { out.unshift(Number(n & 255n)); n >>= 8n; }
  for (const c of s) { if (c === '1') out.unshift(0); else break; }
  if (out.length !== 32) throw new Error(`${s}: ${out.length} bytes`); return Buffer.from(out);
}
const ZERO = '11111111111111111111111111111111';
// a placeholder: 32 recognizable bytes, a valid address for the LiteSVM tests, never a real one
const placeholder = (what) => Buffer.from(`lean-launch placeholder ${what}`.padEnd(32));
if (MAINNET.usdc && !(MAINNET.treasury && MAINNET.buyback && MAINNET.treasuryUsdc && MAINNET.buybackUsdc))
  throw new Error('mainnet USDC launches need the two addresses and their associated USDC accounts');
if (MAINNET.treasury && MAINNET.treasury === MAINNET.buyback) throw new Error('the two mainnet fee addresses must differ');
const enc = (b) => { let n = 0n; for (const x of b) n = n * 256n + BigInt(x); let s = ''; while (n > 0n) { s = A[Number(n % 58n)] + s; n /= 58n; } for (const x of b) { if (x === 0) s = '1' + s; else break; } return s; };
const K = {
  // [name, address or Buffer, comment]
  nativeMint: ['So11111111111111111111111111111111111111112', 'the native mint (wrapped SOL)'],
  ataProg: ['ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL', 'the associated token account program'],
  rentSysvar: ['SysvarRent111111111111111111111111111111111', 'the Rent sysvar'],
  usdcMain: ['EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v', 'USDC, mainnet'],
  usdcDev: ['4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU', 'USDC, devnet (Circle)'],
  cpmmMain: ['CPMMoo8L3F4NbTegBCKVNunggL7H1ZpdTHKxQB5qKP1C', 'Raydium CPMM, mainnet'],
  cpmmDev: ['CPMDWBwJDtYax9qW7AyRuVC19Cc4L4Vcy4n2BHAbHkCW', 'Raydium CPMM, devnet (the one Raydium\'s devnet locking program and SDK use; not DRaycpLY…)'],
  cpmmAuthMain: ['GpMZbSM2GgvTKHJirzeGfMFoaZ8UR2X7F4v8vHTvxFbL', 'CPMM authority ["vault_and_lp_mint_auth_seed"], mainnet'],
  cpmmAuthDev: ['7rQ1QFNosMkUCuh7Z7fPbTHvh73b68sQYdirycEzJVuw', 'CPMM authority, devnet'],
  lockMain: ['LockrWmn6K5twhz3y9w1dQERbmgSaRkfnTeTKbpofwE', 'Raydium liquidity locking (Burn & Earn), mainnet'],
  lockAuthMain: ['3f7GcQFG397GAaEnv51zR6tsTVihYRydnydDD1cXekxH', 'its authority ["lock_cp_authority_seed"], mainnet'],
  lockDev: ['DLockwT7X7sxtLmGH9g5kmfcjaBtncdbUmi738m5bvQC', 'Raydium liquidity locking, devnet'],
  lockAuthDev: ['7AFUeLVRjBfzqK3tTGw8hN48KLQWSk6DTE8xprWdPqix', 'its authority ["lock_cp_authority_seed"], devnet'],
  metaplex: ['metaqbxxUerdq28cj1RbAWkYQm3ybzjb6a8bt518x1s', 'Metaplex token metadata (the fee key NFT\'s metadata)'],
  cpmmFeeMain: ['DNXgeM9EiiaAbaWvwjHj9fQQLAX5ZsfHyvmYUNRAdNC8', 'CPMM create_pool_fee receiver, mainnet'],
  cpmmFeeDev: ['G11FKBRaAkHAKuLCgLM6K6NUc9rTjPAznRCjZifrTQe2', 'CPMM create_pool_fee receiver, devnet'],
  loaderUpg: ['BPFLoaderUpgradeab1e11111111111111111111111', 'the upgradeable BPF loader'],
  loader2: ['BPFLoader2111111111111111111111111111111111', 'the non-upgradeable BPF loader (v2)'],
  damm: ['cpamdpZCGKUy5JxQXB4dcpGPiikHawvSWAd6mEn1sGG', 'Meteora DAMM v2 (mainnet and devnet)'],
  dammAuth: ['HLnpSz9h2S4hiLQ43rnSD9XkcUThA7B8hQMKmDaiTLcC', 'DAMM v2 pool authority ["pool_authority"]'],
  dammEvent: ['3rmHSu74h1ZcmAisVcWerTCiRDQbUrBKmcwptYGjHfet', 'DAMM v2 event authority ["__event_authority"]'],
  ammMain: ['BgUcdcjV71LtCFMa8cKqa2EitBgVVuSsffxC9cs57ptN', 'the frozen Lean AMM, mainnet (its program keypair: ~/.config/lean-launch/mainnet/lean_amm.json; DEPLOY.md)'],
  ammDev: ['HahrVLi2i6VpjhdfxMPhgbMTrfZqcosMGmov3YQ5qTLQ', 'the frozen Lean AMM, devnet (its program keypair: ~/.config/lean-launch/devnet/lean_amm.json; DEPLOY.md)'],
  treasuryMain: [MAINNET.treasury ?? placeholder('treasury'), `the treasury share of SOL fees, mainnet: the owner's treasury address${MAINNET.treasury ? '' : ' (PLACEHOLDER)'}`],
  buybackMain: [MAINNET.buyback ?? placeholder('buyback'), `the buyback share of SOL fees and a SOL Finalize's rounding, mainnet: the owner's buyback address${MAINNET.buyback ? '' : ' (PLACEHOLDER)'}`],
  treasuryUsdcMain: [MAINNET.usdc ? MAINNET.treasuryUsdc : ZERO, MAINNET.usdc ? 'the treasury share of USDC fees, mainnet: the treasury address\'s associated USDC account' : 'none: the mainnet builds take no USDC launch'],
  buybackUsdcMain: [MAINNET.usdc ? MAINNET.buybackUsdc : ZERO, MAINNET.usdc ? 'the buyback share of USDC fees, mainnet: the buyback address\'s associated USDC account' : 'none: the mainnet builds take no USDC launch'],
  treasuryUsdcTest: ['zxAevPvzFQNvoCX6cDjKdw13fF28qMBmZo2hE7RLh6k', 'the test builds\' (LiteSVM only) treasury share of USDC fees'],
  buybackUsdcTest: ['APP64wD4AWRcSwKfCg8NCcYz8QzbDMhXBkrsMybZ6GSf', 'the test builds\' buyback share of USDC fees'],
  treasuryDev: ['9eGyw8gbxfdL4fCcoWZp5GpQ6Ls2QjEPk6ixqGj9msQ4', 'the treasury admin, devnet (lean-proofs devnet.json)'],
  buybackDev: ['Gj2uVn22iZsiAUf5iB9LFg98xn8UWcyJ9VBeAZJit1QG', 'the treasury config (fee vault), devnet (the lean-proofs devnet treasury CBGzvsv8…)'],
  treasuryUsdcDev: ['GuQycsetax8ZkewGsTfa2dUegAJV98uj7ZwUQTdzSSFL', 'the treasury share of USDC fees, devnet: the treasury admin\'s associated USDC account'],
  buybackUsdcDev: ['AACH4Mm9BAiGWY6QmGNd6bwYQH2WqHWSsDnti1eKGMPD', 'the buyback share of USDC fees, devnet: the treasury authority\'s (Fx5djnXx…) associated USDC account'],
};
let out = `/-! The addresses the builds pin, as the four little-endian words a key is compared by (written by
\`node scripts/keys.mjs\`; do not edit). -/

namespace LeanLaunch.Keys

/-- Four words of a key. -/
abbrev W := UInt64 × UInt64 × UInt64 × UInt64

`;
const json = {};
for (const [name, [v, c]] of Object.entries(K)) {
  const b = typeof v === 'string' ? b58(v) : v;
  const w = [0, 8, 16, 24].map((o) => '0x' + b.readBigUInt64LE(o).toString(16).padStart(16, '0'));
  out += `/-- ${c}: \`${enc(b)}\` -/\nabbrev ${name} : W := (${w.join(', ')})\n`;
  json[name] = enc(b);
}
out += `/-- Do the mainnet builds take USDC launches? (Their USDC fee accounts above are then the two addresses'.) -/
abbrev usdcOnMain : Bool := ${MAINNET.usdc}
`;
json.usdcOnMain = MAINNET.usdc;
out += '\nend LeanLaunch.Keys\n';
writeFileSync(new URL('../LeanLaunch/Keys.lean', import.meta.url), out);
writeFileSync(new URL('../tests/keys.json', import.meta.url), JSON.stringify(json, null, 1) + '\n');
console.log(json);
