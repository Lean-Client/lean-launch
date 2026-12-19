# Pump.fun Fair Launch

This SOL-only venue (6) creates a new Pump.fun token and buys on its fresh bonding curve in the same settlement transaction. Contributors share one purchase price. There is no independent LP, creator allocation or team vesting. For a project with an existing mint, a custom quote token or an explicit LP split, use a [pool launch](README.md#planning-a-fair-launch).

## Mainnet release

- [Fair Launch program](https://explorer.solana.com/address/5VPphVmfguUSQP5qL3CWnxRZWmZZXxGw8ThZWgComMjX) `5VPphVmfguUSQP5qL3CWnxRZWmZZXxGw8ThZWgComMjX`
- Frozen with no upgrade authority. Deployed at slot 483342068.
- [Source and proof revision](https://github.com/Lean-Client/lean-launch/tree/6336c53035839d27d588bab7361b10e0d1a5a0bf) `6336c53035839d27d588bab7361b10e0d1a5a0bf`
- The 43,608-byte executable has SHA-256 `54d841b9823d034ea0e3c888efdb25ead3e09979a41993c17019dd5caf3c6ca6`.

## From announcement to claim

1. The creator fixes the name, symbol, metadata URI, funding window, caps, allocation policy and initial curve parameters. The mint address is derived from the sale. The mint and token vault do not exist yet. Off-chain metadata can still change if its host allows edits.
2. Funding opens immediately or within 30 days. The window lasts 24 hours to 30 days. The minimum soft cap is 0.01 SOL. A wallet limit can be fixed, disabled or expressed as a percentage of the larger of the soft cap and current gross contributions. The optional percentage applies to the wallet's cumulative contributions.
3. Proportional launches accept SOL through the close and return excess pro rata. First-come launches stop taking deposits at the hard cap. Both wait until the announced close.
4. If the raise reaches the minimum, anyone can finalize during the next 48 hours. The finalizer pays network fees and account creation costs. The program creates a Token-2022 mint with six decimals through Pump's `create_v2` and executes one exact-output `buy_v3`. A failure rolls back the entire transaction. The launcher is recorded as the Pump creator and can earn Pump creator fees.
5. A purchase below the full inventory leaves the curve open. Buying the full inventory completes the curve. Any later migration follows Pump's rules and is a separate operation. Trading may start before an individual contributor claims.
6. Each contributor requests their tokens and excess SOL using their receipt. If the sale misses its minimum, the full contribution is refundable at close. If no settlement succeeds by the deadline, the full contribution is refundable then. Network fees and account rent are separate. Claims and refunds do not depend on fetching the current Pump quote.

## Quote and rounding

Use integers throughout. The [SDK](web/pump.js) reads Pump Global and the initial Pump Fees tier. It includes the [same-slot charge](https://github.com/pump-fun/pump-public-docs/blob/main/docs/BLOCK0_TAX.md) because mint creation and the purchase execute together. Fee rates and reserves come from accounts. Never infer a fixed SOL cap from the example below.

For an exact purchase of `x` token base units up to the initial real inventory, with virtual reserves `vs` lamports and `vt` token units, compute

```text
base = floor(vs × x / (vt − x)) + 1
protocol = ceil(base × (protocolBps + sameSlotBps) / 10000)
creator = ceil(base × creatorBps / 10000)
spend = base + protocol + creator
grossLimit(spend) = spend + floor(spend / 19)
```

The SDK's `protocolBps` field already combines the protocol and same-slot rates. The hard cap cannot exceed `grossLimit` for all initial real tokens. From the lesser of total contributions and the hard cap, reserve 5% rounded down and buy the most tokens affordable with the balance. If fee rounding leaves a few lamports unused, accepted SOL is reduced to the lesser of the original budget and `grossLimit(spend)`. Lean receives `floor(accepted / 20)`, split equally between treasury and buyback with any odd lamport going to buyback.

At the tested settings, 793,100,000 tokens are available. The curve costs 85.005359057 SOL, Pump protocol and same-slot fees total 1.657604502 SOL and creator fees are 0.255016078 SOL. Including 4.574630507 SOL of Lean fees, the full cap is **91.492610144 SOL**. The creator can choose a lower maximum. The average price paid by contributors differs from the final spot price on the curve.

For contribution `c` and total deposited SOL `raised`, each claim pays `floor(c × purchased / raised)` token base units and `floor(c × (raised − accepted) / raised)` lamports. Rounding can leave dust. A failed raise refunds the full recorded contribution.

## Integrating a client

Use the [release manifest](scripts/fair-launch-releases.json) to select the frozen program and verify its deployment slot, authority and bytes. The [Pump interface](https://github.com/pump-fun/pump-public-docs/blob/main/idl/pump.json) is a separate dependency. Settlement checks its loader deployment slot (477469970), the initial reserves, supply and fees. An upgrade or settings change can block settlement, including after deposits. Other dependencies include Token-2022, associated accounts and Pump's auxiliary programs.

- Call `parsePumpAccounts(global, config)`, then `pumpQuote(params, grossLamports)`. The creator signs a transaction containing a 744-byte rent-exempt sale account creation and `pumpAnnounceIx`. The new account also signs. For an immediate sale, pass zero as the start and duration in seconds as the end. For a scheduled sale pass two absolute Unix timestamps.
- Before offering contributions, verify the account owner and bytes, call `pumpRecord(data, sale, program)` and `decodeLaunch(data, sale)`, and compare the recorded curve parameters with a fresh read. Validate all canonical addresses, including the ATA. Supplied bumps in a hand-built announcement can produce a vault that Pump cannot initialize. An unchecked sale may remain unsettled until refunds open.
- Use the [shared SOL receipt instructions](web/INTERFACE.md) for contributions, claims and refunds. The base token balance used for distribution is the actual purchase recorded at settlement. While pending, the SDK's displayed presale quantity is an estimate at the hard cap. The raw quantity stays zero. For receipt estimates, quote against the current funding instead.
- Call `pumpFinalizeIx` with the live terms and a rent-paying signer. Simulate before signing. The transaction uses no separate creator signer and no LP instructions. Confirm the recorded curve and purchased amount at a finalized commitment.

## Replay

Use the repository's pinned Lean toolchain and dependencies. Run the following from the repository root.

```sh
make check-pump-built
make pump-proofs
```

The [source proofs](LeanLaunch/Proofs/Pump.lean) check the inverse quote and affordability, fee arithmetic, successful booking, proportional claims and aggregate payout bounds. They assume the documented execution conditions, including sufficient stack space and valid receipt totals. They do not establish receipt history, compiler correctness, deployed bytecode equivalence, external CPI behavior or later trading outcomes.

For a registered release, compare the sale, program and mint using the [replay runner](scripts/replay-fair-launch.mjs) with the web dependencies installed. A full replay checks the pinned source revision and compares the rebuilt executable.

```sh
node scripts/replay-fair-launch.mjs "$SALE" "$PROGRAM" "$MINT"
```

For the optional LiteSVM replay, set `SOLANA_RPC_URL` privately to an HTTPS mainnet reader. The fetch step reads public accounts only and requires a new output directory. If upstream code or economics have changed, use a previously checked snapshot with matching hashes. Keep test snapshots out of version control.

```sh
export PUMP_FIXTURES="$PWD/tests/fixtures/pump"
mkdir -p tests/fixtures
node scripts/pump-fixtures.mjs
make pump-test
```

The test runs offline with cached Cargo dependencies. It uses local signers, the pinned Pump and auxiliary binaries, SPL programs and the JavaScript instruction builders. It sends no transactions to the network.
