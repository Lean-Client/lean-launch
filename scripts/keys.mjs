// node scripts/keys.mjs: writes LeanLaunch/Keys.lean, the addresses the builds pin, as the four little-endian
// words lean-svm compares. Placeholders (fee destinations not yet made, the frozen Lean AMM not yet deployed) are
// sha256 of a label: nobody holds a key for them, so they must be replaced before a build is deployed.
import { createHash } from 'node:crypto';
import { writeFileSync } from 'node:fs';
const A = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz';
function b58(s) {
  let n = 0n; for (const c of s) { const i = A.indexOf(c); if (i < 0) throw new Error(s); n = n * 58n + BigInt(i); }
  const out = []; while (n > 0n) { out.unshift(Number(n & 255n)); n >>= 8n; }
  for (const c of s) { if (c === '1') out.unshift(0); else break; }
  if (out.length !== 32) throw new Error(`${s}: ${out.length} bytes`); return Buffer.from(out);
}
const enc = (b) => { let n = 0n; for (const x of b) n = n * 256n + BigInt(x); let s = ''; while (n > 0n) { s = A[Number(n % 58n)] + s; n /= 58n; } for (const x of b) { if (x === 0) s = '1' + s; else break; } return s; };
const ph = (label) => createHash('sha256').update('lean-launch placeholder: ' + label).digest();
const K = {
  // [name, address or Buffer, comment]
  nativeMint: ['So11111111111111111111111111111111111111112', 'the native mint (wrapped SOL)'],
  ataProg: ['ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL', 'the associated token account program'],
  rentSysvar: ['SysvarRent111111111111111111111111111111111', 'the Rent sysvar'],
  usdcMain: ['EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v', 'USDC, mainnet'],
  usdcDev: ['4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU', 'USDC, devnet (Circle)'],
  cpmmMain: ['CPMMoo8L3F4NbTegBCKVNunggL7H1ZpdTHKxQB5qKP1C', 'Raydium CPMM, mainnet'],
  cpmmDev: ['DRaycpLY18LhpbydsBWbVJtxpNv9oXPgjRSfpF2bWpYb', 'Raydium CPMM, devnet'],
  cpmmAuthMain: ['GpMZbSM2GgvTKHJirzeGfMFoaZ8UR2X7F4v8vHTvxFbL', 'CPMM authority ["vault_and_lp_mint_auth_seed"], mainnet'],
  cpmmAuthDev: ['CXniRufdq5xL8t8jZAPxsPZDpuudwuJSPWnbcD5Y5Nxq', 'CPMM authority, devnet'],
  cpmmConfigMain: ['D4FPEruKEHrG5TenZ2mpDGEfu1iUvTiqBxvpU8HLBvC2', 'CPMM AmmConfig index 0 ["amm_config", 0u16 BE], mainnet'],
  cpmmConfigDev: ['5MxLgy9oPdTC3YgkiePHqr3EoCRD9uLVYRQS2ANAs7wy', 'CPMM AmmConfig index 0, devnet'],
  cpmmFeeMain: ['DNXgeM9EiiaAbaWvwjHj9fQQLAX5ZsfHyvmYUNRAdNC8', 'CPMM create_pool_fee receiver, mainnet'],
  cpmmFeeDev: ['3oE58BKVt8KuYkGxx8zBojugnymWmBiyafWgMrnb6eYy', 'CPMM create_pool_fee receiver, devnet'],
  loaderUpg: ['BPFLoaderUpgradeab1e11111111111111111111111', 'the upgradeable BPF loader'],
  loader2: ['BPFLoader2111111111111111111111111111111111', 'the non-upgradeable BPF loader (v2)'],
  damm: ['cpamdpZCGKUy5JxQXB4dcpGPiikHawvSWAd6mEn1sGG', 'Meteora DAMM v2 (mainnet and devnet)'],
  dammAuth: ['HLnpSz9h2S4hiLQ43rnSD9XkcUThA7B8hQMKmDaiTLcC', 'DAMM v2 pool authority ["pool_authority"]'],
  dammEvent: ['3rmHSu74h1ZcmAisVcWerTCiRDQbUrBKmcwptYGjHfet', 'DAMM v2 event authority ["__event_authority"]'],
  ammMain: ['BgUcdcjV71LtCFMa8cKqa2EitBgVVuSsffxC9cs57ptN', 'the frozen Lean AMM, mainnet (its program keypair: ~/.config/lean-launch/mainnet/lean_amm.json; DEPLOY.md)'],
  ammDev: ['HahrVLi2i6VpjhdfxMPhgbMTrfZqcosMGmov3YQ5qTLQ', 'the frozen Lean AMM, devnet (its program keypair: ~/.config/lean-launch/devnet/lean_amm.json; DEPLOY.md)'],
  treasuryMain: [ph('treasury sol, mainnet'), 'PLACEHOLDER: the treasury share of SOL fees, mainnet'],
  buybackMain: [ph('buyback pot, mainnet'), 'PLACEHOLDER: the treasury config (fee vault its Buyback spends), mainnet'],
  treasuryUsdcMain: [ph('treasury usdc, mainnet'), 'PLACEHOLDER: the treasury share of USDC fees (token account), mainnet'],
  buybackUsdcMain: [ph('buyback usdc, mainnet'), 'PLACEHOLDER: the buyback share of USDC fees (token account), mainnet'],
  treasuryDev: ['9eGyw8gbxfdL4fCcoWZp5GpQ6Ls2QjEPk6ixqGj9msQ4', 'the treasury admin, devnet (lean-proofs devnet.json)'],
  buybackDev: ['G58N9r1aAZ1AWPPFdGGL85aAaqmAgWLazMHnrGwEG65', 'the treasury config (fee vault), devnet'],
  treasuryUsdcDev: ['GuQycsetax8ZkewGsTfa2dUegAJV98uj7ZwUQTdzSSFL', 'the treasury share of USDC fees, devnet: the treasury admin\'s associated USDC account'],
  buybackUsdcDev: ['93sUcuGFrTuEQsWTm6ScvmtXxqYKj9EKwCBJoCqRH3pC', 'the buyback share of USDC fees, devnet: the treasury authority\'s (8aAhqKyf…) associated USDC account'],
};
let out = `/-! The addresses the builds pin, as the four little-endian words a key is compared by (written by
\`node scripts/keys.mjs\`; do not edit). PLACEHOLDER entries are sha256 of a label: they must be replaced before a
build is deployed (README, "Before devnet"). -/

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
out += '\nend LeanLaunch.Keys\n';
writeFileSync(new URL('../LeanLaunch/Keys.lean', import.meta.url), out);
writeFileSync(new URL('../tests/keys.json', import.meta.url), JSON.stringify(json, null, 1) + '\n');
console.log(json);
