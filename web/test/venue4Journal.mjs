// Run with PLAYWRIGHT_CORE set to an installed playwright-core module.
import assert from 'node:assert/strict';
import { readFile } from 'node:fs/promises';
import test from 'node:test';

test('settlement progress commits once across tabs and survives reopening', async () => {
  const { chromium } = await import(process.env.PLAYWRIGHT_CORE || 'playwright-core');
  const browser = await chromium.launch({args:['--disable-dev-shm-usage']});
  try {
    const ctx = await browser.newContext({ serviceWorkers:'block' });
    const script = await readFile(new URL('../venue4Journal.js', import.meta.url), 'utf8');
    await ctx.route('**/*', route => route.request().url() === 'https://journal.invalid/'
      ? route.fulfill({ contentType:'text/html', body:'<title>Offline journal test</title>' })
      : route.abort());
    const tabs = await Promise.all([ctx.newPage(), ctx.newPage()]);
    await Promise.all(tabs.map(async tab => {
      await tab.goto('https://journal.invalid/');
      await tab.addScriptTag({type:'module',content:script+'\nwindow.openJournal = openVenue4Journal;'});
      await tab.evaluate(async () => { window.journal = await window.openJournal(); });
    }));
    const first = {version:1,cluster:'devnet',program:'program',walletCaps:false,
      launch:'launch',payer:'payer',pool:'pool',position:'position',nft:'nft',wsol:'wsol',
      tokenProgram:'token',saleHash:'digest',slot:100,blockHeight:77,lastValidBlockHeight:199,
      blockhash:'block',stage:'prepare',checksum:'a'.repeat(64)};
    const key = 'launch';
    const save = (i,old,next) => tabs[i].evaluate(
      ([k,o,n])=>window.journal.compareAndSet(k,o,n),[key,old,next]);
    const both = await Promise.all([save(0,null,first),save(1,null,first)]);
    assert.deepEqual(both.sort(), [false,true]);
    const next = {...first,stage:'finalize',checksum:'b'.repeat(64)};
    await assert.rejects(save(1,first.checksum,{...next,extra:'invalid'}),/public recovery record/);
    await assert.rejects(save(1,first.checksum,{...next,cluster:'mainnet-beta'}),/public recovery record/);
    assert.equal(await save(1,first.checksum,next),true);
    assert.equal(await save(0,first.checksum,first),false);
    await Promise.all(tabs.map(tab=>tab.evaluate(()=>window.journal.close())));
    assert.deepEqual(await tabs[0].evaluate(async k=>(await window.openJournal()).load(k),key),next);
    const main={...first,cluster:'mainnet'};
    await Promise.all(tabs.map(tab=>tab.evaluate(async()=>{
      window.journal=await window.openJournal('mainnet');
    })));
    assert.equal(await tabs[0].evaluate(k=>window.journal.load(k),key),null);
    await assert.rejects(save(0,null,first),/public recovery record/);
    const race=await Promise.all([save(0,null,main),save(1,null,main)]);
    assert.deepEqual(race.sort(),[false,true]);
    await Promise.all(tabs.map(tab=>tab.evaluate(()=>window.journal.close())));
    assert.deepEqual(await tabs[1].evaluate(async k=>(await window.openJournal('mainnet')).load(k),key),main);
    assert.deepEqual(await tabs[1].evaluate(async k=>(await window.openJournal()).load(k),key),next);
  } finally { await browser.close(); }
});
