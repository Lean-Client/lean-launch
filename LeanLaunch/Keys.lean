/-! The addresses the builds pin, as the four little-endian words a key is compared by (written by
`node scripts/keys.mjs`; do not edit). -/

namespace LeanLaunch.Keys

/-- Four words of a key. -/
abbrev W := UInt64 × UInt64 × UInt64 × UInt64

/-- the native mint (wrapped SOL): `So11111111111111111111111111111111111111112` -/
abbrev nativeMint : W := (0x8481abfe57889b06, 0x35c01846637f68fb, 0x553beb1adc39c4da, 0x0100000000f0a098)
/-- the associated token account program: `ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL` -/
abbrev ataProg : W := (0xf189244e8f25978c, 0x830d8e1429103dbb, 0x8410ffda99135a0b, 0x59f8e9dbd87b8e04)
/-- the Rent sysvar: `SysvarRent111111111111111111111111111111111` -/
abbrev rentSysvar : W := (0x515c2c1917d5a706, 0x7ff14a3d4cc98c21, 0x44fda19b08eeda58, 0x000000008ad9dbe3)
/-- USDC, mainnet: `EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v` -/
abbrev usdcMain : W := (0x3aaddbbef37afac6, 0x3174c9ab6af3653d, 0xe4e0f6d2c2e4bbb1, 0x615d2f450302a67c)
/-- USDC, devnet (Circle): `4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU` -/
abbrev usdcDev : W := (0xf1572191b32c443b, 0x032d2834013d933a, 0xf1dba201cdfe5f2b, 0xa72e00df080679b7)
/-- Raydium CPMM, mainnet: `CPMMoo8L3F4NbTegBCKVNunggL7H1ZpdTHKxQB5qKP1C` -/
abbrev cpmmMain : W := (0x5259294f8b5a2aa9, 0x955bfd93aa502584, 0x930c92eba8e6acb5, 0x73ec200c69432e94)
/-- Raydium CPMM, devnet: `DRaycpLY18LhpbydsBWbVJtxpNv9oXPgjRSfpF2bWpYb` -/
abbrev cpmmDev : W := (0x3452ca2d799998b8, 0xdf31b06274e76f79, 0x5c7c36aefe5f3f46, 0x0cceb71c6e24fb0f)
/-- CPMM authority ["vault_and_lp_mint_auth_seed"], mainnet: `GpMZbSM2GgvTKHJirzeGfMFoaZ8UR2X7F4v8vHTvxFbL` -/
abbrev cpmmAuthMain : W := (0x21b492b2f5d900eb, 0x64f0d6b437d0c74a, 0x0573f30d6064b950, 0x679a8e2f4fe8b52b)
/-- CPMM authority, devnet: `CXniRufdq5xL8t8jZAPxsPZDpuudwuJSPWnbcD5Y5Nxq` -/
abbrev cpmmAuthDev : W := (0xf0ca242777ab53ab, 0xcfc8e25cd550a1b6, 0xc5caafaea1512e30, 0x2af7d933749a8c42)
/-- CPMM AmmConfig index 0 ["amm_config", 0u16 BE], mainnet: `D4FPEruKEHrG5TenZ2mpDGEfu1iUvTiqBxvpU8HLBvC2` -/
abbrev cpmmConfigMain : W := (0x7fc8f98bba3f21b3, 0x83c3289681471ea9, 0x3ea0c7987eea0be0, 0xf3f6c3cf6910ba03)
/-- CPMM AmmConfig index 0, devnet: `5MxLgy9oPdTC3YgkiePHqr3EoCRD9uLVYRQS2ANAs7wy` -/
abbrev cpmmConfigDev : W := (0x76291e5cb9efcc40, 0xb8a0598516036e7b, 0x094719b678d829f8, 0x8c3c76484a8aee33)
/-- CPMM create_pool_fee receiver, mainnet: `DNXgeM9EiiaAbaWvwjHj9fQQLAX5ZsfHyvmYUNRAdNC8` -/
abbrev cpmmFeeMain : W := (0xe307ac545222d0b7, 0x10f1f0c1863fbdb2, 0x14ef5ac18c70c03f, 0x69ea553f45a63a07)
/-- CPMM create_pool_fee receiver, devnet: `3oE58BKVt8KuYkGxx8zBojugnymWmBiyafWgMrnb6eYy` -/
abbrev cpmmFeeDev : W := (0xd62bbe3ee0de8e29, 0x617ab748ad8c9842, 0x149bd3189cebcf17, 0xba560d57e4f591e1)
/-- the upgradeable BPF loader: `BPFLoaderUpgradeab1e11111111111111111111111` -/
abbrev loaderUpg : W := (0xb0a1884e91f6a802, 0x2bae63f73e1510e2, 0xd224c1163db9c200, 0x00008004107a53c0)
/-- the non-upgradeable BPF loader (v2): `BPFLoader2111111111111111111111111111111111` -/
abbrev loader2 : W := (0x6ea1884e91f6a802, 0x69fa8f9428e15a39, 0x4347dd1868379356, 0x00000000c6f32152)
/-- Meteora DAMM v2 (mainnet and devnet): `cpamdpZCGKUy5JxQXB4dcpGPiikHawvSWAd6mEn1sGG` -/
abbrev damm : W := (0x9c157a6535212d09, 0x8edb706ab6d4872b, 0x20af6af79f385297, 0xed5af9383a06ed6c)
/-- DAMM v2 pool authority ["pool_authority"]: `HLnpSz9h2S4hiLQ43rnSD9XkcUThA7B8hQMKmDaiTLcC` -/
abbrev dammAuth : W := (0x73f1a5ac35d5ccf2, 0xd9e47307dd22c86a, 0x500394b2598abd2f, 0xe5a9731c01a99502)
/-- DAMM v2 event authority ["__event_authority"]: `3rmHSu74h1ZcmAisVcWerTCiRDQbUrBKmcwptYGjHfet` -/
abbrev dammEvent : W := (0x1c0a6444b3e7762a, 0x91a0d0ca8b4c59fc, 0x83bf56d17dac1c01, 0xad77eb0822fb33a8)
/-- the frozen Lean AMM, mainnet (its program keypair: ~/.config/lean-launch/mainnet/lean_amm.json; DEPLOY.md): `BgUcdcjV71LtCFMa8cKqa2EitBgVVuSsffxC9cs57ptN` -/
abbrev ammMain : W := (0x05bb8dd593beb19e, 0x0cddb5bbe239ce53, 0xb79462a9838ae9fe, 0x6f379c4287b212af)
/-- the frozen Lean AMM, devnet (its program keypair: ~/.config/lean-launch/devnet/lean_amm.json; DEPLOY.md): `HahrVLi2i6VpjhdfxMPhgbMTrfZqcosMGmov3YQ5qTLQ` -/
abbrev ammDev : W := (0xc7f3dd76b6595df6, 0x853f75368635bb81, 0xe6042fb9679438d7, 0xed0607919f5c430c)
/-- the treasury share of SOL fees, mainnet: the lean-proofs treasury program's "treasury" config (its fee vault; keypair ~/.config/lean-launch/mainnet/treasury-config.json; DEPLOY.md): `Fu4BvWbZkxcsr11QLNoKBNQmj1d12TKJxzzUf3Aegb4M` -/
abbrev treasuryMain : W := (0xeab264ec906c59dd, 0x3c98eda4b91dcfd6, 0x9d9e8d148b2f1e6c, 0x12eebe45f57fe0ff)
/-- the buyback share of SOL fees, mainnet: the treasury program's "buyback" config (its fee vault; keypair ~/.config/lean-launch/mainnet/buyback-config.json): `Fek2ZbB6ch4fCX9WSpKZPyX9Z1zbRZnKow8o1NvdZwSi` -/
abbrev buybackMain : W := (0x071f96a0f2c1aed9, 0xc359ecc797541fd7, 0x9a38cd04cb6d387d, 0x0bf0a763eac44bcb)
/-- none: the mainnet builds take no USDC launch (the treasury program has no USDC account it can spend): `11111111111111111111111111111111` -/
abbrev treasuryUsdcMain : W := (0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000)
/-- none: the mainnet builds take no USDC launch: `11111111111111111111111111111111` -/
abbrev buybackUsdcMain : W := (0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000)
/-- the test builds' (LiteSVM only) treasury share of USDC fees: `zxAevPvzFQNvoCX6cDjKdw13fF28qMBmZo2hE7RLh6k` -/
abbrev treasuryUsdcTest : W := (0xa9c047e5a67bd80e, 0x10a03fe9a7b050d7, 0x5a50eae0dee71f8d, 0x653d8223c133a25e)
/-- the test builds' buyback share of USDC fees: `APP64wD4AWRcSwKfCg8NCcYz8QzbDMhXBkrsMybZ6GSf` -/
abbrev buybackUsdcTest : W := (0x8908fbb135ef748b, 0xdefb39c33554216b, 0xe450f403ba1ea9bc, 0xf4e6c6023d4df07f)
/-- the treasury admin, devnet (lean-proofs devnet.json): `9eGyw8gbxfdL4fCcoWZp5GpQ6Ls2QjEPk6ixqGj9msQ4` -/
abbrev treasuryDev : W := (0xc7a4da86490e6a80, 0x2e3358f241901d12, 0x34eb8a9550c8e970, 0xa18c7d8b57c1a828)
/-- the treasury config (fee vault), devnet (the lean-proofs devnet treasury CBGzvsv8…): `Gj2uVn22iZsiAUf5iB9LFg98xn8UWcyJ9VBeAZJit1QG` -/
abbrev buybackDev : W := (0xb192dcc91bdaa3e9, 0x5faa7a2354d2a5c4, 0xd467703fc073f44a, 0xed714d6bfb7ee1c8)
/-- the treasury share of USDC fees, devnet: the treasury admin's associated USDC account: `GuQycsetax8ZkewGsTfa2dUegAJV98uj7ZwUQTdzSSFL` -/
abbrev treasuryUsdcDev : W := (0x20eb1b0aad9d4cec, 0x63a16f081295bd2d, 0xa22c0d191a17daca, 0xbb07a0c5702aaf29)
/-- the buyback share of USDC fees, devnet: the treasury authority's (Fx5djnXx…) associated USDC account: `AACH4Mm9BAiGWY6QmGNd6bwYQH2WqHWSsDnti1eKGMPD` -/
abbrev buybackUsdcDev : W := (0x3e761e5410291488, 0x0ecb2f64b433c3ad, 0x2c5b9c35abdcd976, 0xf0a237883d78c500)

end LeanLaunch.Keys
