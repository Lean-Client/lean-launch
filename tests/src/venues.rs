//! Finalize on each venue: what a finalizer prepares in the same transaction (the venue's accounts, the temporary
//! wSOL account, the authority's lent lamports), the instruction, and reading the pool back.
use super::*;

#[derive(Clone, Copy, PartialEq, Debug, Default)]
pub enum Bad { #[default] None, Treasury, Buyback, Program, Vault, Wsol, QuoteMint, QuoteVault, AmmFee, AmmUsed, DammShort, Dest, DammDust, PlpOther, PlpFake, PlpNone, PlpGrief, WsolExtra }

#[derive(Default)]
pub struct FinOpts { pub finalizer: Option<Keypair>, pub bad: Bad, pub skip_lock: bool }

pub struct Pool { pub key: Address, pub vault_q: Address, pub vault_t: Address, pub locked_what: &'static str }

/// The lamports the finalizer lends the authority for the venue's rent and pool fee; what is left comes back.
const LEND: u64 = SOL;

fn pda(seeds: &[&[u8]], prog: &Address) -> Address { Address::find_program_address(seeds, prog).0 }

/// Finalize `l` on the chain's venue, as a stranger would: everything prepared, then the instruction.
pub fn finalize(c: &mut Chain, l: &Launch, o: &FinOpts) -> Result<(), String> {
    let fin = match &o.finalizer { Some(k) => k.insecure_clone(), None => c.payer.insecure_clone() };
    let f = fin.pubkey();
    let qmint = if o.bad == Bad::QuoteMint { USDC } else { l.qmint() };
    let quote_src = if l.quote == 0 { c.token_account_of(&TOKEN, &NATIVE_MINT, &l.auth) }
        else if o.bad == Bad::QuoteVault {
            let other = c.token_account(&l.qmint(), &l.auth);
            c.mint_to(&l.qmint(), &other, c.balance(&l.qvault));
            other
        } else { l.qvault };
    if o.bad == Bad::Wsol { c.set_u64(&quote_src, 64, 1); }
    if o.bad == Bad::WsolExtra { let mut a = c.account(&quote_src); a.lamports += 1_000; c.svm.set_account(quote_src, a).unwrap(); }
    let (mut treasury, mut buyback) = if o.bad == Bad::QuoteMint { (TREASURY_USDC, BUYBACK_USDC) } else { c.fee_accounts(l.quote) };
    if o.bad == Bad::Treasury { treasury = if c.quote_mint == USDC { Address::new_unique() } else { c.token_account(&qmint, &f) }; }
    if o.bad == Bad::Buyback { buyback = if c.quote_mint == USDC { c.wallet().pubkey() } else { c.token_account(&qmint, &f) }; }
    let vault = if o.bad == Bad::Vault { l.launcher_tok } else { l.vault };
    let venue_prog = match (o.bad, c.venue) { (Bad::Program, _) => Address::new_unique(), (_, Venue::Amm) => c.amm, (_, Venue::Cpmm) => CPMM, (_, Venue::Damm) => DAMM };
    // the mint is writable when the launch hands its mint authority over (SetAuthority writes it)
    let mint_meta = if l.proto.as_ref().map_or(false, |x| x.mint_mode == 1) { w(l.mint) } else { ro(l.mint) };
    let mut accounts = vec![w(l.key), ws(f), w(l.auth), w(vault), mint_meta, ro(l.tprog), w(quote_src), ro(qmint), ro(TOKEN), ro(SYSTEM),
        w(treasury), w(buyback), ro(venue_prog)];
    let mut pre = vec![];
    let mut pre_after: Vec<Instruction> = vec![];
    let mut signers = vec![fin.insecure_clone()];
    let mut data = vec![4u8];
    // where the LP goes: the recorded destination (the finalizer's own entry when it is the finalizer) and its account
    // (burned: the slot is unused, any fresh account; the recorded zero would repeat the System program)
    let dest = if l.t.lp_lock == 2 { Address::new_unique() } else { l.t.lp_dest };
    let ata_of = |owner: &Address, mint: &Address, prog: &Address| pda(&[owner.as_ref(), prog.as_ref(), mint.as_ref()], &ATA);
    let mut lp_out = Address::new_unique();
    let mut lock_lp: Option<Instruction> = None;
    match c.venue {
        Venue::Amm => {
            // as web/launch.js's ammPrepare: one transaction makes the pool (A the token, B the quote), its vaults,
            // its LP mint and the authority's LP account (and the destination's, when the LP is handed over)
            let (pool, lp) = (Keypair::new(), Keypair::new());
            let (amm_auth, bump) = Address::find_program_address(&[b"auth", pool.pubkey().as_ref()], &c.amm);
            let (ma, mb, pa, pb) = (l.mint, qmint, l.tprog, TOKEN);
            let (va, vb) = (c.ata_addr(&ma, &amm_auth), c.ata_addr(&mb, &amm_auth));
            let pk = c.payer.pubkey();
            let ata_ix = |owner: Address, mint: Address, prog: Address| Instruction { program_id: ATA,
                accounts: vec![ws(pk), w(Address::find_program_address(&[owner.as_ref(), prog.as_ref(), mint.as_ref()], &ATA).0), ro(owner), ro(mint), ro(SYSTEM), ro(prog)], data: vec![1] };
            let lp_acct = Address::find_program_address(&[l.auth.as_ref(), TOKEN.as_ref(), lp.pubkey().as_ref()], &ATA).0;
            let fee: u16 = if o.bad == Bad::AmmFee { 30 } else { 100 };
            let mut d = vec![0u8, bump];
            d.extend_from_slice(&fee.to_le_bytes());
            let mut ixs = vec![c.create_account(&pk, &pool.pubkey(), 256, &c.amm), ata_ix(amm_auth, ma, pa), ata_ix(amm_auth, mb, pb),
                c.create_account(&pk, &lp.pubkey(), 82, &TOKEN),
                Instruction { program_id: TOKEN, accounts: vec![w(lp.pubkey())], data: [vec![20u8, 9], amm_auth.as_ref().to_vec(), vec![0]].concat() },
                Instruction { program_id: c.amm, accounts: vec![ws(pool.pubkey()), w(amm_auth), ro(ma), ro(mb), ro(va), ro(vb), ro(lp.pubkey()), ro(SYSTEM),
                    ro(TOKEN), ro(pa), ro(pb)], data: d },
                ata_ix(l.auth, lp.pubkey(), TOKEN)];
            if l.t.lp_lock == 1 {
                ixs.push(ata_ix(dest, lp.pubkey(), TOKEN));
                lp_out = ata_of(&dest, &lp.pubkey(), &TOKEN);
            }
            let pp = c.payer.insecure_clone();
            c.send(&ixs, &[&pp, &pool, &lp]).expect("the pool is not opened");
            if o.bad == Bad::AmmUsed { c.set_u64(&pool.pubkey(), 208, 5); }
            accounts.extend([w(pool.pubkey()), ro(amm_auth), w(va), w(vb), w(lp.pubkey()), w(lp_acct)]);
            data.push(0);
            lp_out = lp_out_bad(c, o.bad, lp_out, &lp.pubkey(), &f, &dest);
            accounts.extend([w(dest), w(lp_out)]);
        }
        Venue::Cpmm => {
            let qfirst = qmint.as_ref() < l.mint.as_ref();
            let (m0, m1) = if qfirst { (qmint, l.mint) } else { (l.mint, qmint) };
            let config = l.t.config;
            let pool = pda(&[b"pool", config.as_ref(), m0.as_ref(), m1.as_ref()], &CPMM);
            let lp = pda(&[b"pool_lp_mint", pool.as_ref()], &CPMM);
            let v0 = pda(&[b"pool_vault", pool.as_ref(), m0.as_ref()], &CPMM);
            let v1 = pda(&[b"pool_vault", pool.as_ref(), m1.as_ref()], &CPMM);
            let obs = pda(&[b"observation", pool.as_ref()], &CPMM);
            let lp_acct = pda(&[l.auth.as_ref(), TOKEN.as_ref(), lp.as_ref()], &ATA);
            accounts.extend([ro(config), ro(CPMM_AUTH), w(pool), w(lp), w(lp_acct), w(v0), w(v1), w(CPMM_FEE), w(obs), ro(ATA), ro(RENT_SYSVAR)]);
            data.push(qfirst as u8);
            pre.push(c.transfer(&f, &l.auth, LEND));
            // LockLp, in the same transaction: the LP locked (its fee key to the destination) or sent unlocked
            let nft = Keypair::new();
            let (nft_mint, locked, lock_vault, meta) = if l.t.lp_lock == 0 {
                lp_out = ata_of(&dest, &nft.pubkey(), &TOKEN);
                (nft.pubkey(), pda(&[b"locked_liquidity", nft.pubkey().as_ref()], &LOCK), ata_of(&LOCK_AUTH, &lp, &TOKEN),
                    pda(&[b"metadata", MPL.as_ref(), nft.pubkey().as_ref()], &MPL))
            } else {
                lp_out = ata_of(&dest, &lp, &TOKEN);
                (Address::new_unique(), Address::new_unique(), Address::new_unique(), Address::new_unique())
            };
            lp_out = lp_out_bad(c, o.bad, lp_out, if l.t.lp_lock == 0 { &nft_mint } else { &lp }, &f, &dest);
            if l.t.lp_lock == 1 {
                // the destination's associated LP account, made by the sender after Finalize made the LP mint
                pre_after.push(Instruction { program_id: ATA, accounts: vec![ws(f), w(ata_of(&dest, &lp, &TOKEN)), ro(dest), ro(lp), ro(SYSTEM), ro(TOKEN)], data: vec![1] });
            }
            lock_lp = Some(Instruction { program_id: c.prog, accounts: vec![w(l.key), ws(f), w(l.auth), ro(CPMM), ro(pool), w(lp), w(lp_acct), w(v0), w(v1), ro(TOKEN),
                ro(SYSTEM), ro(ATA), ro(RENT_SYSVAR), w(dest), w(lp_out), ro(LOCK), ro(LOCK_AUTH), if l.t.lp_lock == 0 { ws(nft_mint) } else { w(nft_mint) },
                w(locked), w(lock_vault), w(meta), ro(MPL)], data: vec![11] });
            if l.t.lp_lock == 0 { signers.push(nft); c.extra.insert(l.key, nft_mint); }
        }
        Venue::Damm => {
            let nft = Keypair::new();
            let (ma, mb) = (l.mint, qmint);
            let (hi, lo) = if ma.as_ref() > mb.as_ref() { (ma, mb) } else { (mb, ma) };
            let pool = pda(&[b"cpool", hi.as_ref(), lo.as_ref()], &DAMM);
            let nft_acct = pda(&[b"position_nft_account", nft.pubkey().as_ref()], &DAMM);
            let position = pda(&[b"position", nft.pubkey().as_ref()], &DAMM);
            let va = pda(&[b"token_vault", ma.as_ref(), pool.as_ref()], &DAMM);
            let vb = pda(&[b"token_vault", mb.as_ref(), pool.as_ref()], &DAMM);
            accounts.extend([ws(nft.pubkey()), w(nft_acct), ro(DAMM_AUTH), w(pool), w(position), w(va), w(vb), ro(TOKEN_2022), ro(DAMM_EVENT)]);
            lp_out = lp_out_bad(c, o.bad, ata_of(&dest, &nft.pubkey(), &TOKEN_2022), &nft.pubkey(), &f, &dest);
            accounts.extend([w(dest), w(lp_out), ro(ATA)]);
            let raised = c.u64_at(&l.key, 256);
            let used = raised.min(l.p.hard);
            let pool_q = if l.proto.is_some() { (used as u128 * l.p.bps as u128 / 10000) as u64 } else { used - used / 20 };
            let (mut liq, sp) = damm_liquidity(l.p.tpool, pool_q);
            if o.bad == Bad::DammShort { liq /= 2; }
            if o.bad == Bad::DammDust { liq -= liq / 1_000_000 * 9; }
            data.push(0);
            data.extend_from_slice(&liq.to_le_bytes());
            data.extend_from_slice(&sp.to_le_bytes());
            pre.push(c.transfer(&f, &l.auth, LEND));
            c.extra.insert(l.key, position);
            signers.push(nft);
        }
    }
    // a launch with a protocol: its program, data account, destination, and the destination's token accounts
    if let Some(x) = &l.proto {
        let ptok = c.token_account(&l.mint, &x.dest);
        let pquote = if l.quote == 1 { c.token_account(&l.qmint(), &x.dest) } else { Address::new_unique() };
        let pdest = if o.bad == Bad::Dest { Address::new_unique() } else { x.dest };
        accounts.extend([ro(x.prog), ro(x.pdata), w(pdest), w(ptok), w(pquote)]);
    }
    let ix = Instruction { program_id: c.prog, accounts, data };
    pre.push(ix);
    if o.skip_lock {
        // Finalize alone: LockLp (and the destination's LP account) kept for later, with the fee key's signer
        let later: Vec<Keypair> = signers.iter().skip(1).map(|k| k.insecure_clone()).collect();
        c.pending = lock_lp.map(|lk| { let mut v = pre_after; v.push(lk); (v, later) });
        let refs: Vec<&Keypair> = signers.iter().take(1).collect();
        return c.send_v0(&pre, &refs);
    }
    pre.extend(pre_after);
    if let Some(lk) = lock_lp { pre.push(lk); }
    let refs: Vec<&Keypair> = signers.iter().collect();
    c.send_v0(&pre, &refs)
}

/// The pool Finalize recorded, and its two vaults.
pub fn pool_of(c: &Chain, l: &Launch) -> Pool {
    let key = Address::try_from(&c.data(&l.key)[320..352]).unwrap();
    let q = l.qmint();
    match c.venue {
        Venue::Amm => {
            let d = c.data(&key);
            let va = Address::try_from(&d[80..112]).unwrap();
            let vb = Address::try_from(&d[112..144]).unwrap();
            let (vq, vt) = if d[16..48] == *q.as_ref() { (va, vb) } else { (vb, va) };
            Pool { key, vault_q: vq, vault_t: vt, locked_what: "the LP is where Announce recorded (burned, or sent to the destination)" }
        }
        Venue::Cpmm => Pool { key, vault_q: pda(&[b"pool_vault", key.as_ref(), q.as_ref()], &CPMM), vault_t: pda(&[b"pool_vault", key.as_ref(), l.mint.as_ref()], &CPMM),
            locked_what: "the LP is where Announce recorded (locked with its fee key at the destination, or sent to it)" },
        Venue::Damm => Pool { key, vault_q: pda(&[b"token_vault", q.as_ref(), key.as_ref()], &DAMM), vault_t: pda(&[b"token_vault", l.mint.as_ref(), key.as_ref()], &DAMM),
            locked_what: "the position is as recorded (locked for ever, or unlocked), its NFT alone at the destination" },
    }
}

/// The account the LP (or its fee key, or the position NFT) is sent to, as a red-team case would swap it: the
/// finalizer's own account of that mint, a System-owned look-alike naming the destination, an account that does not
/// exist, or (kept) the destination's address pre-funded by a stranger.
fn lp_out_bad(c: &mut Chain, bad: Bad, out: Address, mint: &Address, f: &Address, dest: &Address) -> Address {
    match bad {
        Bad::PlpOther => pda(&[f.as_ref(), TOKEN.as_ref(), mint.as_ref()], &ATA),
        Bad::PlpFake => { let k = Address::new_unique();
            let mut d = vec![0u8; 165]; d[0..32].copy_from_slice(mint.as_ref()); d[32..64].copy_from_slice(dest.as_ref()); d[108] = 1;
            c.svm.set_account(k, Account { lamports: 10_000_000, data: d, owner: SYSTEM, ..Default::default() }).unwrap(); k }
        Bad::PlpNone => Address::new_unique(),
        Bad::PlpGrief => { c.svm.set_account(out, Account { lamports: 5_000_000, owner: SYSTEM, ..Default::default() }).unwrap(); out }
        _ => out,
    }
}

/// The LP is where the launch recorded: burned (Lean AMM); locked for ever with its fee key (CPMM) or the position NFT
/// (DAMM v2, permanently locked) at the destination; or sent unlocked to the destination (its LP tokens, or the NFT of
/// an unlocked position). Nothing is left with the authority.
pub fn lp_locked(c: &Chain, l: &Launch, p: &Pool) -> bool {
    let dest = l.t.lp_dest;
    let ata = |owner: &Address, mint: &Address, prog: &Address| pda(&[owner.as_ref(), prog.as_ref(), mint.as_ref()], &ATA);
    match c.venue {
        Venue::Amm => { let lp = Address::try_from(&c.data(&p.key)[144..176]).unwrap();
            c.u64_at(&p.key, 224) > 1000 && if l.t.lp_lock == 2 { c.supply(&lp) == 0 } else { c.supply(&lp) > 0 && c.balance(&ata(&dest, &lp, &TOKEN)) == c.supply(&lp) } }
        Venue::Cpmm => {
            let lp = pda(&[b"pool_lp_mint", p.key.as_ref()], &CPMM);
            let n = c.supply(&lp);
            n > 0 && c.balance(&p.vault_q) > 0 && c.balance(&ata(&l.auth, &lp, &TOKEN)) == 0 && if l.t.lp_lock == 0 {
                let nft = c.extra[&l.key];
                c.balance(&ata(&LOCK_AUTH, &lp, &TOKEN)) == n && c.balance(&ata(&dest, &nft, &TOKEN)) == 1
            } else { c.balance(&ata(&dest, &lp, &TOKEN)) == n }
        }
        Venue::Damm => {
            let pos = c.extra[&l.key];
            let d = c.data(&pos);
            let z = |o: usize| u128::from_le_bytes(d[o..o + 16].try_into().unwrap());
            let nft = Address::try_from(&d[40..72]).unwrap();
            let nft_acct = pda(&[b"position_nft_account", nft.as_ref()], &DAMM);
            let locked = if l.t.lp_lock == 0 { z(152) == 0 && z(184) > 0 } else { z(152) > 0 && z(184) == 0 };
            locked && z(168) == 0 && c.balance(&nft_acct) == 0 && c.balance(&ata(&dest, &nft, &TOKEN_2022)) == 1
        }
    }
}

/// Someone without the token tries to make the venue's pool before Finalize, from an empty token account.
pub fn precreate_pool(c: &mut Chain, l: &Launch, thief: &Keypair, thief_tok: &Address) -> Result<(), String> {
    let t = thief.pubkey();
    let wsol = c.token_account_of(&TOKEN, &NATIVE_MINT, &t);
    let wrap = [c.transfer(&t, &wsol, SOL), Instruction { program_id: TOKEN, accounts: vec![w(wsol)], data: vec![17] }];
    c.send(&wrap, &[thief]).unwrap();
    match c.venue {
        Venue::Amm => {
            // anyone may open a Lean AMM pool, but its first deposit takes the token
            let pool = Keypair::new();
            c.svm.set_account(pool.pubkey(), Account { lamports: rent(256), data: vec![0; 256], owner: c.amm, ..Default::default() }).unwrap();
            let (amm_auth, bump) = Address::find_program_address(&[b"auth", pool.pubkey().as_ref()], &c.amm);
            let va = c.ata(&NATIVE_MINT, &amm_auth);
            let vb = c.ata(&l.mint, &amm_auth);
            let lp = Address::new_unique();
            c.put_mint(&lp, &TOKEN, 9, Some(&amm_auth), None, 0);
            let open = Instruction { program_id: c.amm, accounts: vec![ws(pool.pubkey()), w(amm_auth), ro(NATIVE_MINT), ro(l.mint), ro(va), ro(vb), ro(lp), ro(SYSTEM),
                ro(TOKEN), ro(TOKEN), ro(l.tprog)], data: vec![0, bump, 100, 0] };
            c.send(&[open], &[&pool]).unwrap();
            let ul = c.token_account_of(&TOKEN, &lp, &t);
            let mut d = vec![1u8];
            d.extend(le(&[SOL / 2, 1_000_000, 0]));
            let dep = Instruction { program_id: c.amm, accounts: vec![rs(t), w(pool.pubkey()), ro(amm_auth), ro(NATIVE_MINT), ro(l.mint), w(va), w(vb), w(wsol), w(*thief_tok),
                w(lp), w(ul), ro(TOKEN), ro(TOKEN), ro(l.tprog)], data: d };
            c.send(&[dep], &[thief])
        }
        Venue::Cpmm => {
            let qfirst = NATIVE_MINT.as_ref() < l.mint.as_ref();
            let (m0, m1, u0, u1, p0, p1) = if qfirst { (NATIVE_MINT, l.mint, wsol, *thief_tok, TOKEN, l.tprog) } else { (l.mint, NATIVE_MINT, *thief_tok, wsol, l.tprog, TOKEN) };
            let (a0, a1) = if qfirst { (SOL / 2, 1_000_000u64) } else { (1_000_000, SOL / 2) };
            let pool = pda(&[b"pool", CPMM_CONFIG.as_ref(), m0.as_ref(), m1.as_ref()], &CPMM);
            let lp = pda(&[b"pool_lp_mint", pool.as_ref()], &CPMM);
            let lp_acct = pda(&[t.as_ref(), TOKEN.as_ref(), lp.as_ref()], &ATA);
            let mut d = vec![175, 175, 109, 31, 13, 152, 155, 237];
            d.extend(le(&[a0, a1, 0]));
            let ix = Instruction { program_id: CPMM, accounts: vec![ws(t), ro(CPMM_CONFIG), ro(CPMM_AUTH), w(pool), ro(m0), ro(m1), w(lp), w(u0), w(u1), w(lp_acct),
                w(pda(&[b"pool_vault", pool.as_ref(), m0.as_ref()], &CPMM)), w(pda(&[b"pool_vault", pool.as_ref(), m1.as_ref()], &CPMM)), w(CPMM_FEE),
                w(pda(&[b"observation", pool.as_ref()], &CPMM)), ro(TOKEN), ro(p0), ro(p1), ro(ATA), ro(SYSTEM), ro(RENT_SYSVAR)], data: d };
            c.send(&[ix], &[thief])
        }
        Venue::Damm => {
            let nft = Keypair::new();
            let (ma, mb) = (l.mint, NATIVE_MINT);
            let (hi, lo) = if ma.as_ref() > mb.as_ref() { (ma, mb) } else { (mb, ma) };
            let pool = pda(&[b"cpool", hi.as_ref(), lo.as_ref()], &DAMM);
            let (liq, sp) = damm_liquidity(1_000_000, SOL / 2);
            let mut d = vec![20, 161, 241, 24, 189, 221, 180, 2];
            d.extend(damm_params(liq, sp));
            let ix = Instruction { program_id: DAMM, accounts: vec![ro(t), ws(nft.pubkey()), w(pda(&[b"position_nft_account", nft.pubkey().as_ref()], &DAMM)), ws(t),
                ro(DAMM_AUTH), w(pool), w(pda(&[b"position", nft.pubkey().as_ref()], &DAMM)), ro(ma), ro(mb),
                w(pda(&[b"token_vault", ma.as_ref(), pool.as_ref()], &DAMM)), w(pda(&[b"token_vault", mb.as_ref(), pool.as_ref()], &DAMM)),
                w(*thief_tok), w(wsol), ro(l.tprog), ro(TOKEN), ro(TOKEN_2022), ro(SYSTEM), ro(DAMM_EVENT), ro(DAMM)], data: d };
            c.send(&[ix], &[thief, &nft])
        }
    }
}

/// A stranger funds the addresses the venue will make the pool's accounts at, before Finalize (a System transfer of
/// the rent of an empty account to each). Answers how many.
pub fn squat(c: &mut Chain, l: &Launch) -> usize {
    let q = l.qmint();
    let addrs: Vec<Address> = match c.venue {
        Venue::Amm => vec![],
        Venue::Cpmm => {
            let (m0, m1) = if q.as_ref() < l.mint.as_ref() { (q, l.mint) } else { (l.mint, q) };
            let pool = pda(&[b"pool", CPMM_CONFIG.as_ref(), m0.as_ref(), m1.as_ref()], &CPMM);
            let lp = pda(&[b"pool_lp_mint", pool.as_ref()], &CPMM);
            vec![pool, lp, pda(&[b"observation", pool.as_ref()], &CPMM), pda(&[b"pool_vault", pool.as_ref(), m0.as_ref()], &CPMM),
                pda(&[b"pool_vault", pool.as_ref(), m1.as_ref()], &CPMM), pda(&[l.auth.as_ref(), TOKEN.as_ref(), lp.as_ref()], &ATA)]
        }
        Venue::Damm => {
            let (hi, lo) = if l.mint.as_ref() > q.as_ref() { (l.mint, q) } else { (q, l.mint) };
            let pool = pda(&[b"cpool", hi.as_ref(), lo.as_ref()], &DAMM);
            vec![pool, pda(&[b"token_vault", l.mint.as_ref(), pool.as_ref()], &DAMM), pda(&[b"token_vault", q.as_ref(), pool.as_ref()], &DAMM)]
        }
    };
    let s = c.wallet();
    for a in &addrs { let ix = c.transfer(&s.pubkey(), a, rent(0)); c.send(&[ix], &[&s]).expect("squat"); }
    addrs.len()
}

/// DAMM v2's `InitializeCustomizablePoolParameters` as the build writes them (Borsh), for the attack's own call.
pub fn damm_params(liq: u128, sp: u128) -> Vec<u8> {
    let mut d = vec![];
    d.extend_from_slice(&10_000_000u64.to_le_bytes());
    d.extend_from_slice(&[0u8; 19]);
    d.extend_from_slice(&[0, 0, 0, 0]); // compounding bps, padding, no dynamic fee
    d.extend_from_slice(&4295048016u128.to_le_bytes());
    d.extend_from_slice(&79226673521066979257578248091u128.to_le_bytes());
    d.push(0);
    d.extend_from_slice(&liq.to_le_bytes());
    d.extend_from_slice(&sp.to_le_bytes());
    d.extend_from_slice(&[1, 0, 0]);
    d
}

// ------------------------------------------------ DAMM v2's amounts for a liquidity, exactly (U256 by hand)

type Big = Vec<u64>;
fn big(x: u128) -> Big { vec![x as u64, (x >> 64) as u64] }
fn trim(mut a: Big) -> Big { while a.len() > 1 && *a.last().unwrap() == 0 { a.pop(); } a }
fn mul(a: &Big, b: &Big) -> Big {
    let mut r = vec![0u64; a.len() + b.len()];
    for (i, &x) in a.iter().enumerate() {
        let mut carry = 0u128;
        for (j, &y) in b.iter().enumerate() {
            let t = r[i + j] as u128 + x as u128 * y as u128 + carry;
            r[i + j] = t as u64;
            carry = t >> 64;
        }
        r[i + b.len()] = carry as u64;
    }
    trim(r)
}
fn cmp(a: &Big, b: &Big) -> std::cmp::Ordering {
    let (a, b) = (trim(a.clone()), trim(b.clone()));
    a.len().cmp(&b.len()).then_with(|| a.iter().rev().cmp(b.iter().rev()))
}
fn sub(a: &Big, b: &Big) -> Big {
    let mut r = a.clone();
    let mut borrow = 0i128;
    for i in 0..r.len() {
        let t = r[i] as i128 - *b.get(i).unwrap_or(&0) as i128 - borrow;
        r[i] = t as u64;
        borrow = if t < 0 { 1 } else { 0 };
    }
    trim(r)
}
/// ⌊a / b⌋, bit by bit.
fn div_floor(a: &Big, b: &Big) -> Big {
    let bits = a.len() * 64;
    let (mut q, mut r) = (vec![0u64; a.len()], vec![0u64]);
    for i in (0..bits).rev() {
        r = mul(&r, &vec![2]);
        if (a[i / 64] >> (i % 64)) & 1 == 1 { r[0] |= 1; }
        if cmp(&r, b) != std::cmp::Ordering::Less { r = sub(&r, b); q[i / 64] |= 1 << (i % 64); }
    }
    trim(q)
}
/// ⌈a / b⌉, as a u128 (saturating).
fn ceil_div(a: &Big, b: &Big) -> u128 {
    let q = div_floor(a, b);
    let q = if cmp(&mul(&q, b), a) == std::cmp::Ordering::Less { add1(&q) } else { q };
    if q.len() > 2 { u128::MAX } else { q[0] as u128 | ((*q.get(1).unwrap_or(&0) as u128) << 64) }
}
fn add1(a: &Big) -> Big {
    let mut r = a.clone();
    r.push(0);
    for x in r.iter_mut() { let (v, c) = x.overflowing_add(1); *x = v; if !c { break; } }
    trim(r)
}
const SMIN: u128 = 4295048016;
const SMAX: u128 = 79226673521066979257578248091;
fn amount_a(l: u128, sp: u128) -> u128 { ceil_div(&mul(&big(l), &big(SMAX - sp)), &mul(&big(sp), &big(SMAX))) }
fn amount_b(l: u128, sp: u128) -> u128 { ceil_div(&mul(&big(l), &big(sp - SMIN)), &vec![0, 0, 1]) }

/// A protocol program on the upgradeable loader: its program account and data account (with `elf_len` bytes of
/// code), frozen (no upgrade authority) unless `authority`; the destination derived from it with the seeds "launch".
pub fn make_protocol(c: &mut Chain, elf_len: usize, authority: Option<Address>) -> Proto {
    use sha2::Digest;
    let prog = Address::new_unique();
    let pdata = Address::find_program_address(&[prog.as_ref()], &LOADER_UPG).0;
    let mut pd = vec![3u8, 0, 0, 0];
    pd.extend_from_slice(&123u64.to_le_bytes());
    match authority { Some(a) => { pd.push(1); pd.extend_from_slice(a.as_ref()); } None => pd.extend_from_slice(&[0u8; 33]) }
    pd.extend((0..elf_len).map(|i| (i * 7 + 3) as u8));
    let hash: [u8; 32] = sha2::Sha256::digest(&pd[45..]).into();
    c.svm.set_account(pdata, Account { lamports: rent(pd.len()), data: pd, owner: LOADER_UPG, ..Default::default() }).unwrap();
    let mut pa = vec![2u8, 0, 0, 0];
    pa.extend_from_slice(pdata.as_ref());
    c.svm.set_account(prog, Account { lamports: rent(36), data: pa, owner: LOADER_UPG, ..Default::default() }).unwrap();
    let (dest, bump) = Address::find_program_address(&[b"launch"], &prog);
    Proto { prog, pdata, hash, seeds: b"launch".to_vec(), bump, dest, tokens: 0, mint_mode: 0, lp_mode: 0 }
}

/// The liquidity and the square-root price (Q64.64) of a whole-range position holding `xa` of A and `xb` of B (the
/// quote): the price at which its B/A ratio is xb/xa (both ends of the range counted), by bisection, then the largest
/// liquidity that fits both.
pub fn damm_liquidity(xa: u64, xb: u64) -> (u128, u128) {
    use std::cmp::Ordering::Less;
    let (mut lo, mut hi) = (SMIN + 1, SMAX - 1);
    while hi - lo > 1 {
        let sp = lo + (hi - lo) / 2;
        let lhs = mul(&mul(&mul(&big(sp - SMIN), &big(sp)), &big(SMAX)), &big(xa as u128));
        let rhs = mul(&mul(&big(xb as u128), &big(SMAX - sp)), &vec![0, 0, 1]);
        if cmp(&lhs, &rhs) == Less { lo = sp } else { hi = sp }
    }
    let sp = lo;
    let la = div_floor(&mul(&mul(&big(xa as u128), &big(sp)), &big(SMAX)), &big(SMAX - sp));
    let lb = div_floor(&mul(&big(xb as u128), &vec![0, 0, 1]), &big(sp - SMIN));
    let pick = if cmp(&la, &lb) == Less { la } else { lb };
    let mut l = pick[0] as u128 | ((*pick.get(1).unwrap_or(&0) as u128) << 64);
    while amount_a(l, sp) > xa as u128 || amount_b(l, sp) > xb as u128 { l -= 1 + l / 1_000_000_000_000_000; }
    (l, sp)
}
