# Reproduce a Fair Launch review

Start with the sale account. In [Lean MCP](https://leanclient.app/agents), call `review_fair_launch` with `presale`, and optionally `expected_mint` and `expected_launcher` obtained from an independent source. Compare the addresses yourself. Names, descriptions and links supplied by creators can be misleading.

## Run locally

Review [the runner](scripts/replay-fair-launch.mjs) and its [release pins](scripts/fair-launch-releases.json). Use a disposable Linux environment without funds, credentials or wallet access. The runner executes published build recipes. It takes no input from the hosted report except the public addresses you choose to compare.

Use a full Git clone of [Lean Launch](https://github.com/Lean-Client/lean-launch). Start at the **runner revision** from the reviewed release. The program source used for the build will be a separate, earlier revision. The runner needs Node 22 or newer, Git, GNU Make, a systemd user session, elan and the pinned Lean toolchain. Lake may fetch pinned packages. Provide adequate memory and stack limits for Lean. The v5 proof suite can take hours. Run inside your clone.

```sh
git -C . checkout --detach "$RUNNER_REVISION"
npm install --prefix web --ignore-scripts --no-audit --no-fund
node scripts/replay-fair-launch.mjs --check-only "$SALE" "$PROGRAM" "$MINT"
node scripts/replay-fair-launch.mjs "$SALE" "$PROGRAM" "$MINT"
```

Set `SALE` to the Fair Launch account, `PROGRAM` to the Fair Launch program and `MINT` to the sale token. The last two arguments are optional as a pair. A mismatch stops the run. The default reader is the public Solana mainnet endpoint. To use an independent HTTPS reader, supply `SOLANA_RPC_URL` privately in your environment. No transaction is built or submitted.

## Read the result

1. The runner checks mainnet genesis and reads the sale, clock, executable and canonical ProgramData at a finalized slot. It compares the frozen launch payload and any padding against a known release. For native v2 it also checks the separate AMM deployment and reports whether it is frozen. Other venue programs are outside this check.
2. The full run checks out the **proof revision** in a private temporary directory, rebuilds through the release Makefile and compares the selected binary, manifest and on-chain bytes. It runs the corresponding Lean targets. The original v5 revision also gets a transitive axiom check over the 66 references in its inventory.
3. It reads mainnet again and reports any change to the sale account. Build and Lean diagnostics go to standard error. Only use the final JSON if the process exited successfully. A failed comparison, unavailable dependency or interrupted run leaves verification incomplete.
4. Compare the program, mint, revision, executable hash and sale-account digest against a fresh MCP review. Deposits can legitimately change the sale digest. Recheck the full terms after any change. Permissions, vault balances and dependencies can change independently of the sale digest.

`--check-only` never rebuilds or replays proofs. A full run with `source_proofs: completed` checked the release's source results under their stated assumptions. The uncapped creator release reports `not_applicable` because the wallet-limit theorems do not apply. The [capped creator proofs](CREATOR.md) concern allowance arithmetic. Earlier [native v2](AMM-V2.md), [scheduled](SCHEDULED.md), [wallet-cap](CAPPED.md) and [v5](README.md#replay-v5) results have different scopes. A successful replay does not establish compiler correctness, safety of an external program, liquidity permanence after an upgrade, token value or the ability to exit. Do not authorize a contribution from a review alone.

## DLMM

For venue 5 the runner checks the Fair Launch program and the external DLMM
deployment in the same finalized snapshot. A changed DLMM deployment stops
this replay. A single release handles all three wallet-limit modes.
[DLMM.md](DLMM.md) describes the five source checks, liquidity range,
position permissions and upgrade assumptions.
