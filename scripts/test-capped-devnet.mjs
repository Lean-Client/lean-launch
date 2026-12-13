// Offline validation for the devnet rehearsal. No credentials or network.
import assert from 'node:assert/strict';
import { PublicKey, SystemInstruction, SystemProgram, TransactionMessage, VersionedTransaction } from '../web/node_modules/@solana/web3.js/lib/index.cjs.js';
import * as L from '../web/launch.js';
import { parseCapped, DEVNET_PAYER, DEVNET_GENESIS, devnetArtifact, verifyCappedDevnet, cappedDeposit, transactionLamports } from './capped-devnet.mjs';

const key = n => new PublicKey(Buffer.alloc(32, n));
const payer = new PublicKey(DEVNET_PAYER);
const rent = 1_500_000n;
const tx = {
  transaction: { message: { getAccountKeys: () => ({ keySegments: () => [[payer], [key(1), key(2)]] }) } },
  meta: { err: null, preBalances: [4000000, 0, 100000], postBalances: [1995000, 1000000, 1100000] },
};
assert.equal(transactionLamports(tx, payer).spent, 2005000n);
assert.equal(transactionLamports(tx, payer).delta(key(2)), 1000000n);
assert.throws(() => transactionLamports(tx, key(3)), /payer/);
assert.throws(() => transactionLamports({ ...tx, meta: { ...tx.meta, err: {} } }, payer), /successful/);
assert.equal(parseCapped(['amm', 'cpmm']), null);
for (const args of [['capped'], ['capped-foo=' + key(1)], ['capped-amm=' + L.PROGRAM_IDS.devnet.amm],
  ['capped-amm=' + L.PROGRAM_IDS.mainnet.amm], ['capped-amm=' + key(2), 'sweep']]) assert.throws(() => parseCapped(args));

for (const venue of Object.keys(L.VENUE)) {
  const program = key(L.VENUE[venue]), args = parseCapped(['capped-' + venue + '=' + program]);
  const { bytes, build } = devnetArtifact(venue);
  const data = L.programData(program), loader = L.LOADER_UPG;
  const configData = Buffer.alloc(236);
  configData.writeBigUInt64LE(1000000000n, 36);
  const account = { executable: true, owner: loader, data: Buffer.concat([Buffer.from([2, 0, 0, 0]), data.toBuffer()]) };
  const body = { executable: false, owner: loader, data: Buffer.concat([Buffer.from([3]), Buffer.alloc(11), Buffer.from([1]), payer.toBuffer(), bytes]) };
  const balance = { owner: SystemProgram.programId, lamports: 2000000000 };
  const rpc = { getGenesisHash: async () => DEVNET_GENESIS, getMultipleAccountsInfo: async (keys, commitment) => {
    assert.equal(commitment, 'finalized');
    assert(keys[0].equals(program) && keys[1].equals(data) && keys[2].equals(payer));
    return [account, body, balance, { executable: true },
      { owner: new PublicKey(L.NETS.devnet.cpmm), data: configData }, { executable: true }];
  } };
  const result = await verifyCappedDevnet(rpc, args);
  assert.equal(result.build, build);
  assert.equal(result.lend, venue === 'amm' ? 0n : venue === 'cpmm' ? 1200000000n : 80000000n);
  assert.equal(result.frozen, false);
  body.data[12] = 0;
  const refundArgs = parseCapped(['capped-refund-' + venue + '=' + program]);
  const refund = await verifyCappedDevnet(rpc, refundArgs);
  assert.equal(refund.frozen, true);
  assert.equal(refund.lend, 0n);
  body.data[12] = 1;
  await assert.rejects(verifyCappedDevnet({ ...rpc, getGenesisHash: async () => 'other chain' }, args), /devnet/);
  for (const [obj, offset, pattern] of [[account, 10, /ProgramData/], [body, 20, /authority/], [body, 80, /bytes/]]) {
    obj.data[offset] ^= 1;
    await assert.rejects(verifyCappedDevnet(rpc, args), pattern);
    obj.data[offset] ^= 1;
  }
  balance.lamports = 0;
  await assert.rejects(verifyCappedDevnet(rpc, args), /budget/);
  balance.lamports = 2000000000;
  if (venue === 'cpmm') {
    configData[9] = 1;
    await assert.rejects(verifyCappedDevnet(rpc, args), /CPMM/);
  }

  const contributor = key(4), sale = { key: key(5), quote: 0, walletCap: 30000000n, raised: 0n, hard: 40000000n, terms: { fill: 0 } };
  const base = { program, sale, contributor, payer, rent, amount: L.MIN_SOL };
  const first = await cappedDeposit({ ...base, receiptAccount: null });
  assert.equal(first.ixs.length, 4);
  assert.equal(SystemInstruction.decodeTransfer(first.ixs[0]).lamports, L.MIN_SOL + rent);
  assert.equal(SystemInstruction.decodeAllocateWithSeed(first.ixs[2]).space, L.RECEIPT_SIZE);
  const prefunded = await cappedDeposit({ ...base, receiptAccount: { owner: SystemProgram.programId, data: Buffer.alloc(0), lamports: 1000 } });
  assert.equal(SystemInstruction.decodeTransfer(prefunded.ixs[1]).lamports, rent - 1000n);
  const receiptAccount = { owner: program, data: Buffer.concat([Buffer.from('LLRCPT01'), sale.key.toBuffer(), contributor.toBuffer(), Buffer.alloc(8)]) };
  receiptAccount.data.writeBigUInt64LE(L.MIN_SOL, 72);
  sale.raised += L.MIN_SOL;
  const next = await cappedDeposit({ ...base, receiptAccount, amount: 2n * L.MIN_SOL });
  assert.equal(next.total, sale.walletCap);
  assert.equal(next.ixs.length, 2);
  assert(next.receipt.equals(first.receipt));
  assert.equal(SystemInstruction.decodeTransfer(next.ixs[0]).lamports, 2n * L.MIN_SOL);
  for (const { ixs } of [first, prefunded, next]) {
    const message = new TransactionMessage({ payerKey: payer, recentBlockhash: key(9).toBase58(), instructions: ixs }).compileToV0Message();
    assert.equal(message.header.numRequiredSignatures, 2);
    assert(new VersionedTransaction(message).serialize().length <= 1232);
  }
  receiptAccount.data.writeBigUInt64LE(sale.walletCap, 72);
  await assert.rejects(cappedDeposit({ ...base, receiptAccount }), /allowance/);
  await assert.rejects(cappedDeposit({ ...base, receiptAccount, contributor: key(6) }), /receipt/);
  console.log(venue + ' capped devnet runner checks passed');
}
