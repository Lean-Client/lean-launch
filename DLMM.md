# Fair Launch on Meteora DLMM

Venue 5 uses a separate Fair Launch program. It creates a customizable
permissionless DLMM pair and one position. Existing DAMM v2 and Lean AMM
launches keep their original instructions, addresses and withdrawal rules.

## Mainnet release

[Fair Launch program](https://explorer.solana.com/address/67zSVtU5rhNDFMgDqFxuUeLHsdKMmLW5hbTZoPVi9jwt)
`67zSVtU5rhNDFMgDqFxuUeLHsdKMmLW5hbTZoPVi9jwt` was deployed at slot 481558774.
Its 101,144-byte payload has SHA-256
`6d3cb26869fc27d7d7daca7e596ea0df5aca7175260b3eb3ec2511aa37f3608e`.
[Deployment](https://explorer.solana.com/tx/5T8n4btaZ6nvvUNxHyZkS4XwHh7cAGqBWcJL3p98xt2qMkfqnAbTEYcBAufWUh1Hg688fSzkQaBpMWpN2nQpMgZa)
and [revocation of upgrade authority](https://explorer.solana.com/tx/3NnGNHGbJd3BFEb3pXqniRLujJRyKkZWwRSDFyAaTnRkiSFaGyWBMnU8UVh7zW5rpoDfVdRmH6Hop4TEWqzSiPfz)
are separate transactions. The external DLMM program remains upgradeable.

## Planning

Choose **Meteora DLMM** in the liquidity step at
[Create a Fair Launch](https://leanclient.app/presales/new). SOL and USDC,
proportional and first-come fills, fixed and percentage wallet limits and
unlimited contributions are supported. Reaching the hard cap in first-come
mode stops deposits. Settlement still waits for the scheduled close.

The creator chooses the base swap fee from 0.01% to 10% and the price
step from 25, 50, 100 or 200 basis points. A step of 100 means each bin
is priced 1% above the previous one. The sale fee is separate and is 5%
of accepted quote funds, rounded down to base units. There is no sale fee
on the token allocation.

The initial bin is the greatest DLMM price no higher than the ratio of
quote funds to tokens offered to the pool, measured in raw units. The
settlement checks the actual Q64.64 price of this bin and the next one
after the deposit. With a 1% step, the 19 bins extend about 8.6% below
and 9.4% above the opening price. The active bin receives a tenth of each
asset. Nine bins above it each receive a tenth of the tokens. Nine below
each receive a tenth of the quote. Integer rounding can leave up to nine
raw units of each asset. Leftover wrapped SOL goes to the buyback address.

Liquidity is concentrated. Trades can exhaust one side of this position.
There is no automatic rebalancing. A locked position only allows the named
recipient to collect fees. With an unlocked position that recipient can
also withdraw all remaining liquidity. The position stays under the launch
authority PDA and the recipient must sign for either action. A protocol
recipient must implement the necessary CPI. SOL proceeds arrive as wrapped SOL.

## Eligibility and external dependencies

- Use an SPL mint or a metadata-only Token-2022 mint. Revoke freeze authority.
  Revoke mint authority or transfer it through a pinned protocol. Creator
  extensions such as transfer fees and hooks require a different release.
- Allocate at least 1,000,000 raw token units and 900,000 raw quote units
  at the minimum raise. Finalization creates a fresh pair. An existing
  customizable pair for the same mints can prevent creation.
- Meteora controls the external DLMM program. Announce and Finalize check
  its mainnet ProgramData address, length and deployment slot 423977638.
  An upgrade blocks settlement on this release. After the deadline a sale
  that did not settle can refund, including if it met its minimum. Fee
  collection and withdrawals depend on the current DLMM implementation.
- A finalizer pays account rent. The 0.15 SOL advance to the authority is
  separate from the position and array rent paid directly. Unspent advance
  returns in the same transaction. Account rent can remain in the pool.
  Participants claim or refund through the original sale program.

## Reproduction

Run `make check-dlmm-built` and `make dlmm-proofs` from the release
commit. Check the deployed program against `build/DLMM-SHA256SUMS` after
removing the loader's 45-byte ProgramData header. The proof checker covers
the wide product, exact price comparison, array span, distribution totals
and fee encoding. It does not verify the external DLMM code, CPI behavior,
the compiled binary or every property of the Fair Launch program.

To repeat the local integration tests, supply a public mainnet DLMM dump
to `DLMM_ELF` and run `make dlmm-test`. The test expects the 2,229,776-byte
payload from ProgramData `HZcJwcJ2njPDxZtpPoKnF8v2w9QAx2rS7TdJPSRkbEhu`,
SHA-256 `d296c6771cec945601027613ca637c1be6721044c5859009d41c453477844c1f`.
The [Meteora interface](https://github.com/MeteoraAg/dlmm-sdk/blob/1532e540db41ac405dbf4c5bb2ddfceaa1f98ff1/idls/dlmm.json)
defines the external instructions.

## Client interface

Use `web/launch.js` for addresses and transaction construction. Announce
uses the original 304 bytes plus an optional fixed cap (8 bytes) or
percentage cap (zero u64 and u16 basis points). Append two u16 fields,
bin step and base fee in basis points. Supply the DLMM ProgramData account
before the optional protocol accounts. The 744-byte record stores step at
602, fee at 604 and signed opening bin at 606. Position address is at 712.
All integers use little-endian encoding.

Use `announceDlmm`, `dlmmVenue`, `finalizePrelude` and `finalize`.
Finalize carries opcode 4 and the signed opening bin as i32. It creates
the pool, bin arrays and position and deposits both assets in one transaction.
`dlmmManage` builds opcode 12 to collect fees or 13 to withdraw an unlocked
position. The withdrawal removes the entire position's liquidity.

For [Lean Core MCP](https://leanclient.app/agents), pass
`venue: "meteora_dlmm"`, `dlmm_bin_step: 100` and `meteora_fee_pct: 0.35`
to `plan_presale` for a 1% step and 0.35% base fee. The default wallet
cap is 200 basis points of the greater of the soft cap and the gross raise
before the deposit. Use `wallet_cap_bps: 0` to disable it. Review the
draft and the recipient address before signing.
