// Devnet rehearsal checks. This module loads no signing keys and never broadcasts.
import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
import { PublicKey, SystemProgram } from '../web/node_modules/@solana/web3.js/lib/index.cjs.js';
import * as L from '../web/launch.js';

export const DEVNET_GENESIS = 'EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG';
export const DEVNET_PAYER = 'GS9oLBwqu8FQg6Jcq3EVHYUfXRspguijXy2m8bpYPHq8';
const venues = ['amm', 'cpmm', 'damm'];
const requireCheck = (ok, reason) => { if (!ok) throw Error(reason); };

// Use the balances at the instruction's transaction boundary. Other transactions
// with this payer can confirm between unrelated getAccountInfo calls.
export function transactionLamports(tx, payer) {
  requireCheck(tx?.meta?.err === null, 'Expected a successful transaction.');
  const { preBalances, postBalances, loadedAddresses } = tx.meta;
  const keys = tx.transaction.message.getAccountKeys({ accountKeysFromLookups: loadedAddresses }).keySegments().flat().map(String);
  requireCheck(keys[0] === String(payer) && keys.length === preBalances.length && keys.length === postBalances.length,
    'Unexpected payer or missing account balances.');
  const delta = k => {
    const i = keys.indexOf(String(k));
    return i < 0 ? 0n : BigInt(postBalances[i]) - BigInt(preBalances[i]);
  };
  return { keys, delta, spent: -delta(payer) };
}

export function parseCapped(args) {
  if (!args.some(arg => arg.startsWith('capped'))) return null;
  const match = /^capped-(refund-)?(amm|cpmm|damm)=([1-9A-HJ-NP-Za-km-z]{32,44})$/.exec(args[0]);
  requireCheck(args.length === 1 && match, 'Run one capped-<venue>=<devnet program> or capped-refund-<venue>=<devnet program> at a time.');
  const [, refund, venue, address] = match;
  const program = new PublicKey(address);
  requireCheck(!program.equals(PublicKey.default) && !Object.values(L.PROGRAM_IDS).some(byVenue => Object.values(byVenue).includes(address)),
    'Supply a separate capped devnet program address.');
  return { venue, program, refund: !!refund };
}

export function devnetArtifact(venue) {
  requireCheck(venues.includes(venue), 'Unknown capped venue.');
  const path = 'build/lean_launch_' + venue + '_capped_devnet.so';
  const lines = readFileSync(new URL('../build/CAPPED-SHA256SUMS', import.meta.url), 'utf8').trim().split('\n');
  const bytes = readFileSync(new URL('../' + path, import.meta.url));
  const build = createHash('sha256').update(bytes).digest('hex');
  requireCheck(lines.filter(line => line.endsWith('  ' + path)).length === 1 && lines.includes(build + '  ' + path),
    'Devnet file differs from build/CAPPED-SHA256SUMS.');
  return { bytes, build, size: bytes.length };
}

export async function verifyCappedDevnet(connection, { venue, program, refund }) {
  requireCheck(await connection.getGenesisHash() === DEVNET_GENESIS, 'Expected Solana devnet.');
  const { bytes, build, size } = devnetArtifact(venue);
  const dataKey = L.programData(program), net = L.NETS.devnet;
  const addresses = [program, dataKey, new PublicKey(DEVNET_PAYER), new PublicKey(net[venue])];
  if (venue === 'cpmm') addresses.push(new PublicKey(net.cpmmConfig), new PublicKey(net.lock));
  const [account, data, payer, pool, config, lock] = await connection.getMultipleAccountsInfo(addresses, 'finalized');
  requireCheck(account?.executable && account.owner.equals(L.LOADER_UPG) && account.data.length === 36 &&
    account.data.readUInt32LE(0) === 2 && account.data.subarray(4).equals(dataKey.toBuffer()), 'Unexpected devnet program or ProgramData address.');
  requireCheck(data && !data.executable && data.owner.equals(L.LOADER_UPG) && data.data.length >= size + 45 &&
    data.data.readUInt32LE(0) === 3 && data.data.subarray(45, 45 + size).equals(bytes) &&
    !data.data.subarray(45 + size).some(Boolean), 'Deployed bytes differ from the capped devnet build.');
  // On devnet the payer may retain the ability to close the rehearsal program.
  const frozen = data.data[12] === 0;
  requireCheck(frozen || (data.data[12] === 1 && data.data.subarray(13, 45).equals(addresses[2].toBuffer())),
    'Unexpected devnet upgrade authority.');
  requireCheck(pool?.executable, 'Missing devnet pool program.');
  if (venue === 'cpmm' && !refund) {
    requireCheck(lock?.executable && config?.owner.equals(addresses[3]) && config.data.length >= 44 &&
      config.data[9] === 0 && config.data.readBigUInt64LE(36) <= 1000000000n,
    'Check the devnet CPMM configuration, pool fee and LP lock program.');
  }
  // Covers the two test deposits, rent, transaction fees and temporary venue loan.
  const lend = refund || venue === 'amm' ? 0n : venue === 'cpmm' ? net.lend : 80000000n;
  requireCheck(payer?.owner.equals(SystemProgram.programId) && BigInt(payer.lamports) >= lend + 100000000n,
    'Devnet payer balance is below the rehearsal budget.');
  return { size, build, frozen, lend };
}

// The payer supplies only the accepted amount and the exact receipt rent shortfall.
// A contribution from a fresh participant and every top-up use the same address.
export async function cappedDeposit({ program, sale, contributor, payer, rent, receiptAccount, amount }) {
  const receipt = await L.walletReceipt(sale.key, contributor, program);
  requireCheck(sale.walletCap > 0n && !sale.quote, 'Expected a capped SOL launch.');
  let previous = 0n, shortfall = 0n, setup = [];
  if (receiptAccount?.owner.equals(program)) {
    const old = L.decodeReceipt(receiptAccount.data, receipt);
    requireCheck(old?.launch.equals(sale.key) && old.contributor.equals(contributor), 'Wrong capped receipt.');
    previous = old.amount;
  } else {
    requireCheck(!receiptAccount || (receiptAccount.owner.equals(SystemProgram.programId) &&
      !receiptAccount.executable && !receiptAccount.data.length), 'Unexpected account at receipt address.');
    const balance = BigInt(receiptAccount?.lamports ?? 0);
    shortfall = rent > balance ? rent - balance : 0n;
    setup = (await L.prepareWalletReceipt({ program, launch: sale.key, contributor, rent, balance })).ixs;
  }
  const preview = L.contribution(sale, amount, previous);
  requireCheck(preview.error === null, 'Unexpected wallet allowance or sale state.');
  const ixs = [
    SystemProgram.transfer({ fromPubkey: payer, toPubkey: contributor, lamports: preview.accepted + shortfall }),
    ...setup, L.contribute({ program, L: sale, contributor, receipt, amount }),
  ];
  return { receipt, ixs, total: previous + preview.accepted };
}
