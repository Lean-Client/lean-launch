//! v5: the pool and LP terms Announce records, and their use. A launch may stop at its hard cap (the crossing
//! contribution partly taken, the next refused, Finalize as soon as it is full); the LP is locked for ever with its
//! fee rights at a destination (Raydium's locking program's fee key on CPMM, the position NFT of a permanently locked
//! DAMM v2 position), sent unlocked to it, or burned (Lean AMM); CPMM pools take the recorded fee tier, DAMM v2 pools
//! the recorded fees (a schedule, the dynamic fee, fees in the quote only). Then the fee rights in use: after swaps,
//! the destination collects the pool's fees, through the venues' own instructions.
use super::*;

const MEMO: Address = address!("MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr");

fn disc(n: &str) -> Vec<u8> { use sha2::Digest; sha2::Sha256::digest(format!("global:{n}").as_bytes())[..8].to_vec() }
fn pda(seeds: &[&[u8]], prog: &Address) -> Address { Address::find_program_address(seeds, prog).0 }
fn ata_of(owner: &Address, mint: &Address, prog: &Address) -> Address { pda(&[owner.as_ref(), prog.as_ref(), mint.as_ref()], &ATA) }

pub fn run(r: &mut Report, root: &std::path::Path, builds: &[(Venue, Vec<u8>); 3], mains: &[(Venue, Vec<u8>); 3]) {
    for (v, so) in mains { fill_tests(r, root, so, *v); }
    for (v, so) in mains { dest_is_finalizer(r, root, so, *v); }
    cpmm_fees(r, root, &mains[1].1);
    cpmm_configs(r, root, &mains[1].1);
    lock_lp_alone(r, root, &mains[1].1);
    lp_deposit_before_lock(r, root, &mains[1].1);
    damm_fees(r, root, &mains[2].1);
    for (v, so) in builds { terms_refused(r, root, so, *v); }
}

/// A SOL launch of `terms` (changed from the venue's usual ones by `f`), announced, its window open.
fn sol_launch(c: &mut Chain, soft: u64, hard: u64, f: impl FnOnce(&mut Terms, &Chain)) -> Launch {
    let p = params(c, soft, hard, 1_000_000_000_000, 0);
    let mut l = prepare(c, 0, Tok::Spl, p);
    f(&mut l.t, c);
    announce(c, &l).expect("Announce");
    c.set_time(p.start);
    l
}

// ---------------------------------------------------------------- stopping at the hard cap

fn fill_tests(r: &mut Report, root: &std::path::Path, so: &[u8], v: Venue) {
    println!("\n== v5: a launch that stops at its hard cap, on {v:?}");
    let mut c = Chain::new(so, v, root);
    let l = sol_launch(&mut c, 10 * SOL, 20 * SOL, |t, _| t.fill = 1);
    r.eq(&format!("{v:?}: the record keeps the fill mode"), c.data(&l.key)[600], 1);
    let mut a = contributor(&mut c, &l);
    let mut b = contributor(&mut c, &l);
    let mut z = contributor(&mut c, &l);
    r.ok(&format!("{v:?}: 15 SOL of a 20 SOL cap"), contribute(&mut c, &l, &mut a, 15 * SOL));
    r.refused(&format!("{v:?}: Finalize before the window closes, not yet full"), finalize(&mut c, &l, &FinOpts::default()), &custom(7));
    let b0 = c.lamports(&b.kp.pubkey());
    r.ok(&format!("{v:?}: 10 SOL more is asked for"), contribute(&mut c, &l, &mut b, 10 * SOL));
    let paid = b0 - c.lamports(&b.kp.pubkey()) - rent(RECEIPT_SIZE);
    r.eq(&format!("{v:?}: only the 5 SOL left under the cap is taken, and recorded (the rest never leaves the wallet)"),
        (paid, c.u64_at(&b.receipt.pubkey(), 72), c.u64_at(&l.key, 256)), (5 * SOL, 5 * SOL, 20 * SOL));
    r.refused(&format!("{v:?}: once full, a contribution is refused"), contribute(&mut c, &l, &mut z, SOL), &custom(21));
    c.warp(60);
    r.ok(&format!("{v:?}: Finalize as soon as it is full, before the window closes"), finalize(&mut c, &l, &FinOpts::default()));
    r.eq(&format!("{v:?}: used is the whole raise, nothing to send back"), c.u64_at(&l.key, 272), 20 * SOL);
    let pool = pool_of(&c, &l);
    r.check(&format!("{v:?}: {}", pool.locked_what), lp_locked(&c, &l, &pool), String::new());
    let (a0, b1) = (c.lamports(&a.kp.pubkey()), c.lamports(&b.kp.pubkey()));
    r.ok(&format!("{v:?}: both claim"), claim(&mut c, &l, &a).and_then(|_| claim(&mut c, &l, &b)));
    r.eq(&format!("{v:?}: tokens in proportion (3 : 1), no SOL back but the receipts' rent"),
        (c.balance(&a.tok), c.balance(&b.tok), c.lamports(&a.kp.pubkey()) - a0, c.lamports(&b.kp.pubkey()) - b1),
        (l.p.tp * 3 / 4, l.p.tp / 4, rent(RECEIPT_SIZE), rent(RECEIPT_SIZE)));
    // the usual mode still takes everything above the cap
    let mut c = Chain::new(so, v, root);
    let l = sol_launch(&mut c, 10 * SOL, 20 * SOL, |_, _| {});
    let mut a = contributor(&mut c, &l);
    let mut b = contributor(&mut c, &l);
    contribute(&mut c, &l, &mut a, 15 * SOL).unwrap();
    r.ok(&format!("{v:?}: the usual mode takes a contribution past the cap whole"), contribute(&mut c, &l, &mut b, 10 * SOL));
    r.eq(&format!("{v:?}: raised 25 of a 20 SOL cap"), c.u64_at(&l.key, 256), 25 * SOL);
    r.refused(&format!("{v:?}: and is finalized only after the window"), finalize(&mut c, &l, &FinOpts::default()), &custom(7));
}

// ---------------------------------------------------------------- the destination is the finalizer

fn dest_is_finalizer(r: &mut Report, root: &std::path::Path, so: &[u8], v: Venue) {
    println!("\n== v5: the LP's destination is the finalizer itself, on {v:?}");
    let mut c = Chain::new(so, v, root);
    let l = sol_launch(&mut c, 10 * SOL, 20 * SOL, |t, c| { t.lp_dest = c.payer.pubkey(); if v == Venue::Amm { t.lp_lock = 1; } });
    let mut a = contributor(&mut c, &l);
    contribute(&mut c, &l, &mut a, 12 * SOL).unwrap();
    c.set_time(l.p.end + 1);
    r.ok(&format!("{v:?}: Finalize by the destination (its account appears once, the LP slot repeating the finalizer)"), finalize(&mut c, &l, &FinOpts::default()));
    let pool = pool_of(&c, &l);
    r.check(&format!("{v:?}: {}", pool.locked_what), lp_locked(&c, &l, &pool), String::new());
}

// ---------------------------------------------------------------- Raydium CPMM: the fee key collects

/// A CPMM `swap_base_input` of `amount` from `from` to `to` (the trader's accounts of the two mints).
fn cpmm_swap(c: &mut Chain, l: &Launch, trader: &Keypair, from: (Address, Address), to: (Address, Address), amount: u64) -> Result<(), String> {
    let pool = Address::try_from(&c.data(&l.key)[320..352]).unwrap();
    let vin = pda(&[b"pool_vault", pool.as_ref(), from.1.as_ref()], &CPMM);
    let vout = pda(&[b"pool_vault", pool.as_ref(), to.1.as_ref()], &CPMM);
    let (pin, pout) = (c.prog_of(&from.1), c.prog_of(&to.1));
    let data = [disc("swap_base_input"), le(&[amount, 0])].concat();
    let ix = Instruction { program_id: CPMM, accounts: vec![rs(trader.pubkey()), ro(CPMM_AUTH), ro(l.t.config), w(pool), w(from.0), w(to.0), w(vin), w(vout),
        ro(pin), ro(pout), ro(from.1), ro(to.1), w(pda(&[b"observation", pool.as_ref()], &CPMM))], data };
    let t = trader.insecure_clone();
    c.send(&[ix], &[&t])
}

/// A trader with tokens (claimed in the launch) and a wSOL account.
fn trader(c: &mut Chain, l: &Launch, u: &Contrib) -> Address {
    let wsol = c.token_account_of(&TOKEN, &NATIVE_MINT, &u.kp.pubkey());
    let mut acc = c.account(&wsol);
    acc.lamports += 5 * SOL;
    c.svm.set_account(wsol, acc).unwrap();
    c.set_u64(&wsol, 64, 5 * SOL);
    let _ = l;
    wsol
}

fn cpmm_fees(r: &mut Report, root: &std::path::Path, so: &[u8]) {
    println!("\n== v5: Raydium CPMM, the LP locked through Raydium's locking program: the fee key's holder collects");
    let mut c = Chain::new(so, Venue::Cpmm, root);
    let owner = c.wallet();
    let l = sol_launch(&mut c, 10 * SOL, 20 * SOL, |t, _| t.lp_dest = owner.pubkey());
    let mut u = contributor(&mut c, &l);
    contribute(&mut c, &l, &mut u, 15 * SOL).unwrap();
    c.set_time(l.p.end + 1);
    let res = finalize(&mut c, &l, &FinOpts::default());
    r.check(&format!("Cpmm: Finalize and LockLp in one v0 transaction: {} bytes (≤ 1232), {} compute units", c.last_size, c.last_cu), res.is_ok() && c.last_size <= 1232, format!("{res:?}"));
    if res.is_err() { return; }
    let pool = pool_of(&c, &l);
    r.check("Cpmm: the LP is locked for ever in the locking program's vault, the fee key NFT in the owner's account", lp_locked(&c, &l, &pool), String::new());
    let nft = c.extra[&l.key];
    let locked = pda(&[b"locked_liquidity", nft.as_ref()], &LOCK);
    let ld = c.data(&locked);
    r.check("Cpmm: the locked-liquidity record: this pool, this fee key, the launch's authority as the locker", ld[64..96] == *pool.key.as_ref() && ld[96..128] == *nft.as_ref() && ld[128..160] == *l.auth.as_ref(), String::new());
    r.check("Cpmm: the launch records the fee key's mint (where its fee rights are)", c.data(&l.key)[712..744] == *nft.as_ref(), String::new());
    claim(&mut c, &l, &u).unwrap();
    let wsol = trader(&mut c, &l, &u);
    c.warp(2); // CPMM opens a new pool for swaps a second after it is made
    let mut ok = true;
    for i in 0..6 {
        let res = if i % 2 == 0 { cpmm_swap(&mut c, &l, &u.kp, (wsol, NATIVE_MINT), (u.tok, l.mint), SOL) } else { let half = c.balance(&u.tok) / 2; cpmm_swap(&mut c, &l, &u.kp, (u.tok, l.mint), (wsol, NATIVE_MINT), half) };
        if let Err(e) = res { ok = false; println!("      swap {i}: {e}"); }
    }
    r.check("Cpmm: six swaps through the pool", ok, String::new());
    // the locking program settles the fees an epoch at a time: the next epoch
    let mut clock = c.svm.get_sysvar::<Clock>();
    clock.epoch += 1;
    clock.slot += 432_000;
    c.svm.set_sysvar(&clock);
    // collectCpFees, signed by the fee key's holder
    let lp = pda(&[b"pool_lp_mint", pool.key.as_ref()], &CPMM);
    let (m0, m1) = if NATIVE_MINT.as_ref() < l.mint.as_ref() { (NATIVE_MINT, l.mint) } else { (l.mint, NATIVE_MINT) };
    let r0 = c.ata(&m0, &owner.pubkey());
    let r1 = c.ata(&m1, &owner.pubkey());
    let (b0, b1) = (c.balance(&r0), c.balance(&r1));
    let collect = |signer: &Address, fee_acct: Address| Instruction { program_id: LOCK, accounts: vec![ro(LOCK_AUTH), rs(*signer), ro(fee_acct), w(locked), ro(CPMM), ro(CPMM_AUTH), w(pool.key), w(lp),
        w(r0), w(r1), w(pda(&[b"pool_vault", pool.key.as_ref(), m0.as_ref()], &CPMM)), w(pda(&[b"pool_vault", pool.key.as_ref(), m1.as_ref()], &CPMM)), ro(m0), ro(m1),
        w(ata_of(&LOCK_AUTH, &lp, &TOKEN)), ro(TOKEN), ro(TOKEN_2022), ro(MEMO)], data: [disc("collect_cp_fees"), le(&[u64::MAX])].concat() };
    let stranger = c.wallet();
    let ix = collect(&stranger.pubkey(), ata_of(&owner.pubkey(), &nft, &TOKEN));
    r.check("Cpmm: a stranger cannot collect the fees", c.send(&[ix], &[&stranger]).is_err(), String::new());
    let ix = collect(&owner.pubkey(), ata_of(&owner.pubkey(), &nft, &TOKEN));
    let res = c.send(&[ix], &[&owner]);
    r.check(&format!("Cpmm: the fee key's holder collects the locked LP's share of the fees: +{} and +{} ({res:?})", c.balance(&r0) - b0, c.balance(&r1) - b1),
        res.is_ok() && (c.balance(&r0) > b0 || c.balance(&r1) > b1), String::new());
    r.eq("Cpmm: the liquidity itself stays locked: the vault still holds the whole LP supply", c.balance(&ata_of(&LOCK_AUTH, &lp, &TOKEN)) <= c.supply(&lp), true);

    println!("\n== v5: Raydium CPMM, the LP sent unlocked to a wallet");
    let mut c = Chain::new(so, Venue::Cpmm, root);
    let owner = c.wallet();
    let l = sol_launch(&mut c, 10 * SOL, 20 * SOL, |t, _| { t.lp_dest = owner.pubkey(); t.lp_lock = 1; });
    let mut u = contributor(&mut c, &l);
    contribute(&mut c, &l, &mut u, 15 * SOL).unwrap();
    c.set_time(l.p.end + 1);
    r.ok("Cpmm: Finalize, then the destination's LP account, then LockLp, in one transaction", finalize(&mut c, &l, &FinOpts::default()));
    let pool = pool_of(&c, &l);
    r.check("Cpmm: the whole LP is in the wallet's account (it can withdraw the liquidity)", lp_locked(&c, &l, &pool), String::new());
}

fn cpmm_configs(r: &mut Report, root: &std::path::Path, so: &[u8]) {
    println!("\n== v5: Raydium CPMM's fee tiers");
    // another tier: index 1, 1%
    let mut c = Chain::new(so, Venue::Cpmm, root);
    let tier = Address::new_unique();
    let mut cfg = c.data(&CPMM_CONFIG);
    cfg[10] = 1;
    cfg[12..20].copy_from_slice(&10_000u64.to_le_bytes());
    c.svm.set_account(tier, Account { lamports: rent(236), data: cfg.clone(), owner: CPMM, ..Default::default() }).unwrap();
    let l = sol_launch(&mut c, 10 * SOL, 20 * SOL, |t, _| t.config = tier);
    r.check("Cpmm: the record keeps the config", c.data(&l.key)[676..708] == *tier.as_ref(), String::new());
    let mut u = contributor(&mut c, &l);
    contribute(&mut c, &l, &mut u, 15 * SOL).unwrap();
    c.set_time(l.p.end + 1);
    r.ok("Cpmm: Finalize into a pool of the 1% tier", finalize(&mut c, &l, &FinOpts::default()));
    let pool = pool_of(&c, &l);
    r.check("Cpmm: the pool's config is the recorded tier", c.data(&pool.key)[8..40] == *tier.as_ref(), String::new());
    // a config that is not CPMM's, one closed to new pools, one of another size: Announce refuses (review finding L1)
    for (what, owner, closed, len) in [("owned by another program", SYSTEM, 0u8, 236usize), ("closed to new pools", CPMM, 1, 236), ("not an AmmConfig's size", CPMM, 0, 200)] {
        let mut c = Chain::new(so, Venue::Cpmm, root);
        let k = Address::new_unique();
        let mut d = cfg.clone();
        d[9] = closed;
        d.truncate(len);
        c.svm.set_account(k, Account { lamports: rent(236), data: d, owner, ..Default::default() }).unwrap();
        let p = params(&c, 10 * SOL, 20 * SOL, 1_000_000_000_000, 0);
        let mut l = prepare(&mut c, 0, Tok::Spl, p);
        l.t.config = k;
        r.refused(&format!("Cpmm: Announce refuses a fee tier {what}"), announce(&mut c, &l), &custom(22));
        let mut ix = announce_ix(&c, &l);
        let n = ix.accounts.len();
        ix.accounts[n - 1] = ro(CPMM_CONFIG);
        let (a, b) = (l.kp.insecure_clone(), l.launcher.insecure_clone());
        r.refused(&format!("Cpmm: ... nor with another config named among the accounts than the terms'"), c.send(&[ix], &[&a, &b]), &custom(22));
    }
    // a tier Raydium closes after Announce: Finalize refuses; refunds open at the deadline
    {
        let mut c = Chain::new(so, Venue::Cpmm, root);
        let k = Address::new_unique();
        c.svm.set_account(k, Account { lamports: rent(236), data: cfg.clone(), owner: CPMM, ..Default::default() }).unwrap();
        let l = sol_launch(&mut c, 10 * SOL, 20 * SOL, |t, _| t.config = k);
        let mut acc = c.account(&k); acc.data[9] = 1; c.svm.set_account(k, acc).unwrap();
        let what = "closed after Announce";
        let mut u = contributor(&mut c, &l);
        contribute(&mut c, &l, &mut u, 15 * SOL).unwrap();
        c.set_time(l.p.end + 1);
        r.refused(&format!("Cpmm: Finalize refuses a recorded config {what}"), finalize(&mut c, &l, &FinOpts::default()), &custom(22));
        let dl = c.u64_at(&l.key, 200); c.set_time(dl + 1);
        r.ok(&format!("Cpmm: ... and its contributors are refunded at the deadline"), refund(&mut c, &l, &u));
    }
}

/// Finalize alone, LockLp later in its own transaction; LockLp twice; LockLp before Finalize; to another destination.
fn lock_lp_alone(r: &mut Report, root: &std::path::Path, so: &[u8]) {
    println!("\n== v5: LockLp on its own");
    let mut c = Chain::new(so, Venue::Cpmm, root);
    let owner = c.wallet();
    let l = sol_launch(&mut c, 10 * SOL, 20 * SOL, |t, _| t.lp_dest = owner.pubkey());
    let mut u = contributor(&mut c, &l);
    contribute(&mut c, &l, &mut u, 15 * SOL).unwrap();
    c.set_time(l.p.end + 1);
    r.ok("Cpmm: Finalize alone (without LockLp)", finalize(&mut c, &l, &FinOpts { skip_lock: true, ..Default::default() }));
    let (ixs, signers) = c.pending.take().unwrap();
    let lp = pda(&[b"pool_lp_mint", pool_of(&c, &l).key.as_ref()], &CPMM);
    r.eq("Cpmm: meanwhile the whole LP waits in the authority's account", c.balance(&ata_of(&l.auth, &lp, &TOKEN)), c.supply(&lp));
    r.ok("Cpmm: the destination's own claim on the pool stays open: a contributor claims meanwhile", claim(&mut c, &l, &u));
    // to another destination: refused
    let mut bad = ixs.clone();
    let k = bad.len() - 1;
    let thief = c.wallet();
    bad[k].accounts[13] = w(thief.pubkey());
    bad[k].accounts[14] = w(ata_of(&thief.pubkey(), &bad[k].accounts[17].pubkey, &TOKEN));
    let fin = c.payer.insecure_clone();
    let mut all: Vec<&Keypair> = vec![&fin];
    all.extend(signers.iter());
    r.refused("Cpmm: LockLp naming another destination is refused", c.send_v0(&bad, &all), &custom(19));
    r.ok("Cpmm: LockLp later, by anyone, in its own transaction", c.send_v0(&ixs, &all));
    let pool = pool_of(&c, &l);
    r.check("Cpmm: then the LP is locked and the fee key is the destination's", lp_locked(&c, &l, &pool), String::new());
    r.check("Cpmm: LockLp a second time is refused", c.send_v0(&ixs, &all).is_err(), String::new());
    // before Finalize
    let mut c = Chain::new(so, Venue::Cpmm, root);
    let l = sol_launch(&mut c, 10 * SOL, 20 * SOL, |_, _| {});
    let ix = Instruction { program_id: c.prog, accounts: (0..22).map(|i| if i == 0 { w(l.key) } else if i == 1 { ws(c.payer.pubkey()) } else { w(Address::new_unique()) }).collect(), data: vec![11] };
    r.check("Cpmm: LockLp before Finalize is refused", c.send(&[ix], &[]).is_err(), String::new());
}

/// Review finding H1 (2026-12-11): someone deposits into the new CPMM pool between Finalize and LockLp, so LP exists
/// beyond the authority's. LockLp must still lock (or send) exactly the authority's LP: it measures, it does not compare
/// with the LP supply.
fn lp_deposit_before_lock(r: &mut Report, root: &std::path::Path, so: &[u8]) {
    for mode in [0u8, 1] {
        println!("\n== v5: a deposit into the CPMM pool between Finalize and LockLp (LP {})", if mode == 0 { "locked" } else { "sent unlocked" });
        let mut c = Chain::new(so, Venue::Cpmm, root);
        let owner = c.wallet();
        let l = sol_launch(&mut c, 10 * SOL, 20 * SOL, |t, _| { t.lp_dest = owner.pubkey(); t.lp_lock = mode; });
        let mut u = contributor(&mut c, &l);
        let mut z = contributor(&mut c, &l);
        contribute(&mut c, &l, &mut u, 15 * SOL).unwrap();
        contribute(&mut c, &l, &mut z, SOL / 100).unwrap();
        c.set_time(l.p.end + 1);
        finalize(&mut c, &l, &FinOpts { skip_lock: true, ..Default::default() }).unwrap();
        let (ixs, signers) = c.pending.take().unwrap();
        claim(&mut c, &l, &z).unwrap();
        let pool = Address::try_from(&c.data(&l.key)[320..352]).unwrap();
        let lp = pda(&[b"pool_lp_mint", pool.as_ref()], &CPMM);
        let n = c.balance(&ata_of(&l.auth, &lp, &TOKEN));
        let zk = z.kp.pubkey();
        let wsol = c.token_account_of(&TOKEN, &NATIVE_MINT, &zk);
        let mut acc = c.account(&wsol); acc.lamports += SOL; c.svm.set_account(wsol, acc).unwrap(); c.set_u64(&wsol, 64, SOL);
        let zlp = c.token_account_of(&TOKEN, &lp, &zk);
        let (m0, m1, a0, a1) = if NATIVE_MINT.as_ref() < l.mint.as_ref() { (NATIVE_MINT, l.mint, wsol, z.tok) } else { (l.mint, NATIVE_MINT, z.tok, wsol) };
        let ix = Instruction { program_id: CPMM, accounts: vec![rs(zk), ro(CPMM_AUTH), w(pool), w(zlp), w(a0), w(a1), w(pda(&[b"pool_vault", pool.as_ref(), m0.as_ref()], &CPMM)),
            w(pda(&[b"pool_vault", pool.as_ref(), m1.as_ref()], &CPMM)), ro(TOKEN), ro(TOKEN_2022), ro(m0), ro(m1), w(lp)], data: [disc("deposit"), le(&[1_000_000, u64::MAX, u64::MAX])].concat() };
        let zz = z.kp.insecure_clone();
        r.ok("Cpmm: someone deposits into the pool before LockLp (10^6 LP units)", c.send(&[ix], &[&zz]));
        let fin = c.payer.insecure_clone();
        let mut all: Vec<&Keypair> = vec![&fin];
        all.extend(signers.iter());
        r.ok("Cpmm: LockLp still goes through", c.send_v0(&ixs, &all));
        let got = if mode == 0 { c.balance(&ata_of(&LOCK_AUTH, &lp, &TOKEN)) } else { c.balance(&ata_of(&owner.pubkey(), &lp, &TOKEN)) };
        r.eq(&format!("Cpmm: exactly the authority's LP is {}, none left with it; the depositor keeps its own", if mode == 0 { "locked" } else { "at the destination" }),
            (got, c.balance(&ata_of(&l.auth, &lp, &TOKEN)), c.data(&l.key)[708], c.balance(&zlp)), (n, 0, 1, 1_000_000));
    }
}

// ---------------------------------------------------------------- Meteora DAMM v2: fees and the position's NFT

/// The DAMM v2 pool's accounts: pool, vault A (the token), vault B (the quote).
fn damm_pool(c: &Chain, l: &Launch) -> (Address, Address, Address) {
    let pool = Address::try_from(&c.data(&l.key)[320..352]).unwrap();
    (pool, pda(&[b"token_vault", l.mint.as_ref(), pool.as_ref()], &DAMM), pda(&[b"token_vault", NATIVE_MINT.as_ref(), pool.as_ref()], &DAMM))
}
fn damm_swap(c: &mut Chain, l: &Launch, trader: &Keypair, input: Address, output: Address, amount: u64) -> Result<(), String> {
    let (pool, va, vb) = damm_pool(c, l);
    let ix = Instruction { program_id: DAMM, accounts: vec![ro(DAMM_AUTH), w(pool), w(input), w(output), w(va), w(vb), ro(l.mint), ro(NATIVE_MINT), rs(trader.pubkey()),
        ro(l.tprog), ro(TOKEN), ro(DAMM), ro(DAMM_EVENT), ro(DAMM)], data: [disc("swap"), le(&[amount, 0])].concat() };
    let t = trader.insecure_clone();
    c.send(&[ix], &[&t])
}

fn damm_fees(r: &mut Report, root: &std::path::Path, so: &[u8]) {
    println!("\n== v5: Meteora DAMM v2 with its fees chosen: a schedule from 50% to 1% over ten minutes, the dynamic fee, fees in SOL only");
    let mut c = Chain::new(so, Venue::Damm, root);
    let owner = c.wallet();
    let l = sol_launch(&mut c, 10 * SOL, 20 * SOL, |t, _| {
        t.lp_dest = owner.pubkey(); t.cliff = 500_000_000; t.periods = 10; t.freq = 60; t.red = 49_000_000;
        t.dynf = 1; t.filter = 10; t.decay = 120; t.dred = 5000; t.maxvol = 14_460_000; t.vfc = 1_000; t.collect = 1; });
    let mut u = contributor(&mut c, &l);
    contribute(&mut c, &l, &mut u, 15 * SOL).unwrap();
    c.set_time(l.p.end + 1);
    let res = finalize(&mut c, &l, &FinOpts::default());
    r.check(&format!("Damm: Finalize with the recorded fees: {} bytes, {} compute units", c.last_size, c.last_cu), res.is_ok(), format!("{res:?}"));
    if res.is_err() { return; }
    let pool = pool_of(&c, &l);
    r.check("Damm: the position is locked for ever, its NFT alone in the owner's account", lp_locked(&c, &l, &pool), String::new());
    r.check("Damm: the launch records the position NFT's mint", c.data(&l.key)[712..744] == c.data(&c.extra[&l.key])[40..72], String::new());
    claim(&mut c, &l, &u).unwrap();
    let wsol = trader(&mut c, &l, &u);
    let (t0, w0) = (c.balance(&u.tok), c.balance(&wsol));
    r.ok("Damm: a swap right at the opening (the starting fee)", damm_swap(&mut c, &l, &u.kp, u.tok, wsol, t0 / 100));
    let first = c.balance(&wsol) - w0;
    c.warp(700);
    let w1 = c.balance(&wsol);
    r.ok("Damm: the same swap after the schedule ended", damm_swap(&mut c, &l, &u.kp, u.tok, wsol, t0 / 100));
    let later = c.balance(&wsol) - w1;
    r.check(&format!("Damm: the schedule's starting fee took about half of the first swap ({first} lamports out, then {later})"), first * 10 < later * 6, String::new());
    damm_swap(&mut c, &l, &u.kp, wsol, u.tok, SOL).unwrap();
    // claim_position_fee by the NFT's holder: fees in SOL only
    let pos = c.extra[&l.key];
    let nft = Address::try_from(&c.data(&pos)[40..72]).unwrap();
    let (pk, va, vb) = damm_pool(&c, &l);
    let oa = c.ata(&l.mint, &owner.pubkey());
    let ob = c.ata(&NATIVE_MINT, &owner.pubkey());
    let claim_ix = |signer: &Address, nft_acct: Address| Instruction { program_id: DAMM, accounts: vec![ro(DAMM_AUTH), ro(pk), w(pos), w(oa), w(ob), w(va), w(vb), ro(l.mint), ro(NATIVE_MINT),
        ro(nft_acct), rs(*signer), ro(l.tprog), ro(TOKEN), ro(DAMM_EVENT), ro(DAMM)], data: disc("claim_position_fee") };
    let stranger = c.wallet();
    let ix = claim_ix(&stranger.pubkey(), ata_of(&owner.pubkey(), &nft, &TOKEN_2022));
    r.check("Damm: a stranger cannot claim the position's fees", c.send(&[ix], &[&stranger]).is_err(), String::new());
    let ix = claim_ix(&owner.pubkey(), ata_of(&owner.pubkey(), &nft, &TOKEN_2022));
    let (a0, b0) = (c.balance(&oa), c.balance(&ob));
    let res = c.send(&[ix], &[&owner]);
    r.check(&format!("Damm: the NFT's holder claims the fees, in SOL only: +{} SOL lamports, +{} tokens ({res:?})", c.balance(&ob) - b0, c.balance(&oa) - a0),
        res.is_ok() && c.balance(&ob) > b0 && c.balance(&oa) == a0, String::new());
    r.check("Damm: the position stays locked", lp_locked(&c, &l, &pool), String::new());

    println!("\n== v5: Meteora DAMM v2, the position sent unlocked");
    let mut c = Chain::new(so, Venue::Damm, root);
    let owner = c.wallet();
    let l = sol_launch(&mut c, 10 * SOL, 20 * SOL, |t, _| { t.lp_dest = owner.pubkey(); t.lp_lock = 1; });
    let mut u = contributor(&mut c, &l);
    contribute(&mut c, &l, &mut u, 15 * SOL).unwrap();
    c.set_time(l.p.end + 1);
    r.ok("Damm: Finalize, the position not locked", finalize(&mut c, &l, &FinOpts::default()));
    let pool = pool_of(&c, &l);
    r.check("Damm: the position's liquidity is unlocked and its NFT the wallet's (it can withdraw)", lp_locked(&c, &l, &pool), String::new());
}

// ---------------------------------------------------------------- Announce refuses terms out of the rules

fn terms_refused(r: &mut Report, root: &std::path::Path, so: &[u8], v: Venue) {
    println!("\n== v5: Announce refuses pool and LP terms out of the rules, on {v:?}");
    let cases: Vec<(&str, Box<dyn Fn(&mut Terms)>, bool)> = match v {
        Venue::Amm => vec![
            ("the LP locked (the Lean AMM has no locking program)", Box::new(|t: &mut Terms| { t.lp_lock = 0; t.lp_dest = Address::new_unique(); }), false),
            ("a CPMM config named", Box::new(|t: &mut Terms| t.config = CPMM_CONFIG), false),
            ("burned with a destination named", Box::new(|t: &mut Terms| t.lp_dest = Address::new_unique()), false),
            ("sent unlocked with no destination", Box::new(|t: &mut Terms| t.lp_lock = 1), false),
            ("sent unlocked to a destination", Box::new(|t: &mut Terms| { t.lp_lock = 1; t.lp_dest = Address::new_unique(); }), true),
        ],
        Venue::Cpmm => vec![
            ("the LP burned", Box::new(|t: &mut Terms| { t.lp_lock = 2; t.lp_dest = Address::default(); }), false),
            ("no config", Box::new(|t: &mut Terms| t.config = Address::default()), false),
            ("locked with no destination", Box::new(|t: &mut Terms| t.lp_dest = Address::default()), false),
            ("a fill mode of 2", Box::new(|t: &mut Terms| t.fill = 2), false),
            ("a DAMM v2 fee term", Box::new(|t: &mut Terms| t.cliff = 1), false),
            ("an LP lock of 3", Box::new(|t: &mut Terms| t.lp_lock = 3), false),
        ],
        Venue::Damm => vec![
            ("a base fee under 0.01%", Box::new(|t: &mut Terms| t.cliff = 99_999), false),
            ("a flat base fee over 10%", Box::new(|t: &mut Terms| t.cliff = 100_000_001), false),
            ("a flat base fee of 10%", Box::new(|t: &mut Terms| t.cliff = 100_000_000), true),
            ("a starting fee over 50%", Box::new(|t: &mut Terms| { t.cliff = 500_000_001; t.periods = 10; t.freq = 60; t.red = 49_000_000; }), false),
            ("a schedule ending over 10%", Box::new(|t: &mut Terms| { t.cliff = 500_000_000; t.periods = 10; t.freq = 60; t.red = 39_000_000; }), false),
            ("a schedule ending under 0.01%", Box::new(|t: &mut Terms| { t.cliff = 500_000_000; t.periods = 10; t.freq = 60; t.red = 49_999_000; }), false),
            ("a schedule over a day", Box::new(|t: &mut Terms| { t.cliff = 500_000_000; t.periods = 10; t.freq = 8_641; t.red = 49_000_000; }), false),
            ("a schedule with a zero period", Box::new(|t: &mut Terms| { t.cliff = 500_000_000; t.periods = 10; t.freq = 0; t.red = 49_000_000; }), false),
            ("a schedule taking more than the fee", Box::new(|t: &mut Terms| { t.cliff = 500_000_000; t.periods = 65_535; t.freq = 1; t.red = 400_000_000; }), false),
            ("a schedule from 50% to 1% in a day", Box::new(|t: &mut Terms| { t.cliff = 500_000_000; t.periods = 1440; t.freq = 60; t.red = 340_277; }), true),
            ("the dynamic fee with its filter period not under its decay", Box::new(|t: &mut Terms| { t.dynf = 1; t.filter = 120; t.decay = 120; }), false),
            ("the dynamic fee with a max volatility over 2^24", Box::new(|t: &mut Terms| { t.dynf = 1; t.filter = 10; t.decay = 120; t.maxvol = 1 << 24; }), false),
            ("dynamic fee terms with the dynamic fee off", Box::new(|t: &mut Terms| t.decay = 120), false),
            ("a collect mode of 2 (compounding)", Box::new(|t: &mut Terms| t.collect = 2), false),
            ("the LP burned", Box::new(|t: &mut Terms| { t.lp_lock = 2; t.lp_dest = Address::default(); }), false),
            ("a CPMM config named", Box::new(|t: &mut Terms| t.config = CPMM_CONFIG), false),
        ],
    };
    for (what, f, ok) in cases {
        let mut c = Chain::new(so, v, root);
        let p = params(&c, 10 * SOL, 20 * SOL, 1_000_000_000_000, 0);
        let mut l = prepare(&mut c, 0, Tok::Spl, p);
        f(&mut l.t);
        if ok { r.ok(&format!("{v:?}: Announce takes {what}"), announce(&mut c, &l)); }
        // (a config named, or missing, changes Announce's account count: refused before the terms are read)
        else { let code = if what.contains("config") { String::new() } else { custom(22) }; r.refused(&format!("{v:?}: Announce refuses {what}"), announce(&mut c, &l), &code); }
    }
}
