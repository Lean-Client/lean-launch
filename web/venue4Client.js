// Mainnet release IDs must come from the application's pinned configuration.
// Never accept an ID from a launch record, wallet input or URL.
import { PublicKey, SYSVAR_CLOCK_PUBKEY } from '@solana/web3.js';
import { Buffer } from 'buffer';
import * as L from './launch.js';
import { inspectCreatorMint, netAmount } from './creatorToken.js';
import { quotePolicy } from './creatorHook.js';
import { verifyV2, V2_AMM, V2_GENESIS, decodeLaunchV2, settlementAccountsV2, preflightSettlementV2 } from './ammV2.js';
import { positionAccountsV2, inspectPositionV2 } from './venue4Position.js';

export const DEVNET_V4 = Object.freeze({
  regular:'EDMcmcoCmJz9PGDxmNE2T16CoMHSJpbrS8Q3aPZKWdUc',
  capped:'63AjjZQ2jJSvjfxTti2ywQjcbB4fLdHBVAL9jzMnbguk',
});
const commitment = 'finalized';
const check = (value, message) => { if (!value) throw new Error(message); };
const publicKey = value => {
  check(typeof value === 'string' || value instanceof PublicKey, 'Use public addresses only.');
  const pk = new PublicKey(value);
  check(String(pk) === String(value), 'Use a canonical public address.');
  return pk;
};
const slotOf = (result, min=1) => {
  const slot = result?.context?.slot;
  check(Number.isSafeInteger(slot) && slot >= min, 'Stale or missing finalized slot.');
  return slot;
};
async function checkNetwork(connection, expected) {
  const release = expected === undefined ? null : {
    cluster:expected?.cluster, program:String(publicKey(expected?.program)), walletCaps:expected?.walletCaps,
    ...(expected?.customQuote === true ? {customQuote:true} : {}),
    ...(expected?.extendedQuote === true ? {extendedQuote:true} : {}),
    ...(expected?.instant === true ? {instant:true} : {}),
    ...(expected?.customSplit === true ? {customSplit:true} : {}),
    ...(expected?.configurableFees === undefined ? {} : {configurableFees:expected.configurableFees}),
  };
  if (release) check(release.cluster === 'mainnet' && typeof release.walletCaps === 'boolean',
    'A mainnet release address and wallet-limit mode must be pinned.');
  const genesis = V2_GENESIS[release?.cluster ?? 'devnet'];
  check(await connection.getGenesisHash() === genesis, release ? 'Expected mainnet.' :
    'Without an explicit mainnet release, the native client supports devnet only.');
  return { release, genesis };
}
async function initial(connection, address, expected) {
  const launch = publicKey(address);
  const { release:pin, genesis } = await checkNetwork(connection,expected);
  const res = await connection.getAccountInfoAndContext(launch, commitment);
  const account = res.value, program = String(account?.owner);
  check((pin ? pin.program === program : Object.values(DEVNET_V4).includes(program)) && account.executable === false,
    'Unknown native presale program.');
  const release = pin ?? { cluster:'devnet', program, walletCaps:program === DEVNET_V4.capped };
  return { launch, release, account, genesis, slot:slotOf(res) };
}

/** Verify both programs at one finalized slot before a mainnet Announce. */
export async function verifyVenue4Release(connection, expected) {
  check(expected, 'A mainnet release is required.');
  const { release, genesis } = await checkNetwork(connection,expected);
  const {program} = release, amm=V2_AMM[release.cluster];
  const {slot,accounts} = await readSet(connection,[program,L.programData(program),amm,L.programData(amm)],1);
  const loader=k=>({program:k,executable:accounts.get(k),programData:accounts.get(String(L.programData(k)))});
  return verifyV2({...release,genesisHash:genesis,slot,launch:loader(program),venue:loader(amm)});
}
async function readSet(connection, addresses, minContextSlot) {
  const keys = [...new Set(addresses.map(v=>String(publicKey(v))))].map(publicKey);
  const res = await connection.getMultipleAccountsInfoAndContext(keys,{ commitment, minContextSlot });
  check(Array.isArray(res.value) && res.value.length === keys.length, 'Incomplete finalized account read.');
  return { slot:slotOf(res,minContextSlot), accounts:new Map(keys.map((k,i)=>[String(k),res.value[i]])) };
}

// All numbers are decimal strings of base units. Distinguish proceeds already
// settled from refundable deposits and amounts projected while the sale is open.
export function settlementFigures(sale, now) {
  check(sale.venue === 4 && [0,1].includes(sale.quote) && sale.soft >= L.quoteSoftMinimum(sale) &&
    sale.hard >= sale.soft && sale.tPool > 0n && sale.tPresale > 0n &&
    [L.ANNOUNCED,L.FINALIZED,L.RECLAIMED].includes(sale.state), 'Invalid native sale terms.');
  const phase=L.phase(sale,now), settled=sale.state===L.FINALIZED;
  const refund=phase==='refund' || phase==='reclaimed';
  const gross=sale.raised, accepted=gross>sale.hard ? sale.hard : gross;
  check(sale.paidBack<=gross && (!settled || (accepted>=sale.soft && sale.used===accepted &&
    sale.paidBack<=gross-accepted)), 'Inconsistent settlement ledger.');
  const mode=settled?'settled':refund?'refund':accepted>=sale.soft?'projected':'below-minimum';
  const used=settled || mode==='projected' ? accepted : 0n;
  const pool=L.poolQuote(sale,used), protocol=L.protocolQuote(sale,used);
  check(pool>=0n && protocol>=0n && pool+protocol+L.fee(used)===used,'Allocation mismatch.');
  const due=refund?gross:mode==='below-minimum'?null:gross-used;
  check(due===null || due>=sale.paidBack, 'Inconsistent refunds.');
  return {phase,mode,raised:String(gross),accepted:String(used),fee:String(L.fee(used)),
    treasury:String(L.treasuryCut(used)),buyback:String(L.buybackCut(used)),
    ...L.quoteCurrency(sale),
    poolQuote:String(pool),protocolQuote:String(protocol),poolTokens:String(used?sale.tPool:0n),
    ...sale.quote?{}:{poolLamports:String(pool),protocolLamports:String(protocol)},
    paidBack:String(sale.paidBack),remainingRefunds:due===null?null:String(due-sale.paidBack),
    walletCap:sale.walletCap?String(sale.walletCap):null,
    ...(sale.walletCapBps ? {walletCapBps:sale.walletCapBps,
      openingWalletCap:String(L.openingCap(sale.soft,sale.walletCapBps)),
      minimumDeposit:String(L.effectiveMinimum(sale))} : {}),
    presalePrice:used?[String(used),String(sale.tPresale)]:null,
    openingPrice:used && !sale.customToken && !sale.extendedQuote ?
      [String(pool+(sale.terms.ammV2Fees?.virtualB ?? 0n)),String(sale.tPool+(sale.terms.ammV2Fees?.virtualA ?? 0n))] : null,
    ...(sale.terms.ammV2Fees ? {
      ammV2Fees:Object.fromEntries(Object.entries(sale.terms.ammV2Fees).map(([k,v])=>[k,typeof v==='bigint'?String(v):v])),
      mintMode:sale.mintMode,customToken:sale.customToken,
    } : {}),
    liquidity:sale.terms.lpLock===0?'permanent':'unlocked',recipient:String(sale.terms.lpDest)};
}

export async function reviewVenue4(connection, address, now=Math.floor(Date.now()/1000), expected) {
  const {launch,release,account,genesis,slot:min} = await initial(connection,address,expected);
  const hint = L.decodeLaunch(account.data,launch);
  check(hint && hint.venue===4 && [0,1].includes(hint.quote),'Wrong launch layout.');
  const program=release.program, amm=V2_AMM[release.cluster];
  const base=[launch,program,L.programData(program),amm,L.programData(amm),SYSVAR_CLOCK_PUBKEY,hint.mint];
  let floor=min;
  if (release.customQuote) {
    const initialVault = await readSet(connection,[hint.quoteVault],min);
    const bound = L.bindQuote(hint,initialVault.accounts.get(String(hint.quoteVault)),program,
      {allowFrozenFinalized:true,extendedQuote:release.extendedQuote});
    floor=initialVault.slot;
    base.push(bound.quoteVault,bound.quoteMint);
  }
  const read = async (keys, floor) => {
    const {slot,accounts}=await readSet(connection,keys,floor);
    const get=k=>accounts.get(String(k));
    const loader=k=>({program:k,executable:get(k),programData:get(L.programData(k))});
    const pin=await verifyV2({...release,genesisHash:genesis,slot,launch:loader(program),venue:loader(amm)});
    const sale=decodeLaunchV2(pin,launch,get(launch),get(hint.quoteVault),{allowFrozenFinalized:true});
    if (pin.customQuote) check(sale.quoteVault.equals(hint.quoteVault) &&
      String(get(sale.quoteMint)?.owner)===String(sale.quoteTokenProgram) &&
      L.quoteMintDecimals(sale.quoteMint,get(sale.quoteMint),sale)===sale.quoteDecimals, 'SPL quote changed.');
    const tp=get(sale.mint)?.owner;
    check(sale.mint.equals(hint.mint) && (L.TOKEN.equals(tp) || L.TOKEN_2022.equals(tp)), 'Unknown mint owner.');
    const clock=get(SYSVAR_CLOCK_PUBKEY);
    check(String(clock?.owner)==='Sysvar1111111111111111111111111111111111111' && clock.data?.length===40, 'Clock unavailable.');
    const b=Buffer.from(clock.data), unix=Number(b.readBigInt64LE(32));
    check(b.readBigUInt64LE()===BigInt(slot) && Number.isSafeInteger(unix) && Math.abs(unix-now)<=90,
      'The finalized read is too old.');
    return {pin,sale,tp,accounts,unix,epoch:b.readBigUInt64LE(16)};
  };
  let snapshot=await read(base,floor);
  let position=null;
  if(snapshot.sale.state===L.FINALIZED) {
    const {pin,sale,tp}=snapshot;
    snapshot=await read([...base,...positionAccountsV2(pin,sale,tp)],pin.slot);
    check(snapshot.sale.state===L.FINALIZED && snapshot.tp.equals(tp) && snapshot.sale.pool?.equals(sale.pool) &&
      snapshot.sale.position?.equals(sale.position) && snapshot.sale.lpKey?.equals(sale.lpKey), 'Finalized position changed.');
    position=inspectPositionV2(snapshot.pin,snapshot.sale,snapshot.tp,snapshot.accounts);
  }
  const {pin,sale,unix,epoch}=snapshot;
  const figures=settlementFigures(sale,unix);
  let currentQuote;
  if (sale.extendedQuote) {
    const policy=quotePolicy(sale,snapshot.accounts.get(String(sale.quoteMint)));
    currentQuote=JSON.parse(JSON.stringify({...policy,epoch},(_,v)=>typeof v==='bigint'?String(v):v));
    // Today's fee cannot establish what the pool received at settlement.
    if (figures.mode==='projected') {
      for (const label of ['poolQuote','protocolQuote','treasury','buyback'])
        figures[label+'Credit']=String(netAmount(BigInt(figures[label]),policy.transferFee,epoch));
    }
  }
  return {network:release.cluster,program,launch:String(launch),slot:pin.slot,unix,
    launchFrozen:pin.launchFrozen,ammFrozen:pin.venueFrozen,mint:String(sale.mint),creator:String(sale.launcher),
    ...(sale.customQuote ? {quoteVaultFrozen:sale.quoteVaultFrozen} : {}),
    ...(currentQuote ? {currentQuote} : {}),decimals:sale.decimals,figures,position};
}

// Caller supplies public addresses of persistent signers. All signing and
// broadcasting stay with the wallet. The journal must atomically compare and
// replace the previous public record before unsigned bytes are released.
export async function prepareVenue4Step(connection, inputs, journal, expected) {
  check(typeof journal?.load==='function' && typeof journal.compareAndSet==='function',
    'Persistent recovery storage is required.');
  const roles=['launch','payer','pool','position','nft','wsol','tokenProgram'];
  const args=Object.fromEntries(roles.map(k=>[k,publicKey(inputs[k])]));
  args.maxRentLamports=inputs.maxRentLamports;
  const {launch,release,account,genesis,slot:min}=await initial(connection,args.launch,expected);
  const key=['v4',genesis,release.program,launch,args.payer].join('/');
  const recovery=await journal.load(key);
  check(recovery===null || (recovery && typeof recovery.checksum==='string'),'Invalid recovery storage.');
  const saleHint = L.decodeLaunch(account.data,launch);
  if (release.customQuote) {
    const initialVault = await readSet(connection,[saleHint.quoteVault],min);
    args.quoteVaultAccount=initialVault.accounts.get(String(saleHint.quoteVault));
    if (release.extendedQuote) {
      const sale=L.bindQuote(saleHint,args.quoteVaultAccount,release.program,release);
      const hint=await readSet(connection,[sale.quoteMint],initialVault.slot);
      args.quoteHookHint=quotePolicy(sale,hint.accounts.get(String(sale.quoteMint))).transferHook;
    }
  }
  if (saleHint?.customToken) {
    const initialMint=await readSet(connection,[saleHint.mint],min);
    args.hookHint=inspectCreatorMint(initialMint.accounts.get(String(saleHint.mint))?.data).transferHook;
  }
  const plan=settlementAccountsV2(release,{...args,account});
  const rents=new Map();
  for(const size of [0,82,165,170,320,1024]) {
    const amount=await connection.getMinimumBalanceForRentExemption(size,commitment);
    check(Number.isSafeInteger(amount) && amount>0,'Rent unavailable.');
    rents.set(size,BigInt(amount));
  }
  const tip=await connection.getLatestBlockhashAndContext({commitment,minContextSlot:min});
  const {accounts,slot}=await readSet(connection,plan,slotOf(tip,min));
  const hint = L.decodeLaunch(account.data,launch);
  const extraRentSizes=[];
  if (hint.customToken) extraRentSizes.push(accounts.get(String(hint.vault))?.data?.length);
  if (release.extendedQuote) {
    const sale=L.bindQuote(hint,accounts.get(String(hint.quoteVault)),release.program,release);
    const policy=quotePolicy(sale,accounts.get(String(sale.quoteMint)));
    extraRentSizes.push(170+(policy.transferFee?12:0)+(policy.extensions.includes(14)?5:0));
  }
  for (const size of extraRentSizes) {
    if (size > 170 && !rents.has(size)) {
      const amount = await connection.getMinimumBalanceForRentExemption(size,commitment);
      check(Number.isSafeInteger(amount) && amount>0,'Token account rent unavailable.');
      rents.set(size,BigInt(amount));
    }
  }
  const blockHeight=await connection.getBlockHeight({commitment,minContextSlot:slot});
  const result=await preflightSettlementV2({release,args:{...args,rent:n=>rents.get(n)},recovery,
    snapshot:{commitment,genesisHash:genesis,accounts,slot,blockHeight,
      blockhash:tip.value.blockhash,lastValidBlockHeight:tip.value.lastValidBlockHeight},
    simulate:async(tx,opts)=>{
      if (!(tx instanceof Uint8Array)) return connection.simulateTransaction(tx,opts);
      if (typeof inputs.simulateV1==='function') return inputs.simulateV1(tx,opts);
      const reply=await connection._rpcRequest('simulateTransaction',[
        Buffer.from(tx).toString('base64'),{...opts,encoding:'base64'}]);
      check(!reply.error && reply.result,'V1 simulation unavailable.');
      return reply.result;
    }});
  check(await journal.compareAndSet(key,recovery?.checksum??null,result.recovery)===true,
    'Another settlement attempt is pending. Recheck the recovery record.');
  check((await journal.load(key))?.checksum===result.recovery.checksum,'Recovery record did not persist.');
  return {...result, journalKey:key};
}
