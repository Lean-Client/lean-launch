//! The second red team's attacks (7111bef) and what changed: each attack is refused, and the mainnet fee
//! destinations are the owner's two addresses.
use super::*;

const MIN_SOL: u64 = 10_000_000;

pub fn run(r: &mut Report, root: &std::path::Path, builds: &[(Venue, Vec<u8>); 3], mains: &[(Venue, Vec<u8>); 3]) {
    fee_destinations(r, root, &mains[1].1);
    damm_dust(r, root, &builds[2].1);
    tiny_presale(r, root, &builds[1].1);
    announce_bounds(r, root, &builds[1].1);
    claim_mint(r, root, &builds[1].1);
}

/// Mainnet code: the fee goes to the owner's two addresses as direct lamport moves from the launch. The red team's case (one address
/// empty, the other a System account with lamports) is now the intended one: each gets exactly its part. An empty
/// address and a part below the rent-exempt minimum make Finalize fail (the runtime's rent rule), hence DEPLOY.md's
/// 0.001 SOL in each before the first Finalize; once funded, the same Finalize goes through.
fn fee_destinations(r: &mut Report, root: &std::path::Path, so: &[u8]) {
    println!("\n== RED TEAM 2: mainnet fee destinations (the owner's two addresses)");
    let mut c = Chain::new(so, Venue::Cpmm, root);
    c.svm.set_account(TREASURY, Account::default()).unwrap();
    c.svm.set_account(BUYBACK, Account { lamports: 1_000_000, owner: SYSTEM, ..Default::default() }).unwrap();
    let p = params(&c, 10 * SOL, 100 * SOL, 1_000_000_000_000, 0);
    let l = launch(&mut c, 0, p);
    c.set_time(p.start);
    let mut u = contributor(&mut c, &l);
    contribute(&mut c, &l, &mut u, 50 * SOL).unwrap();
    c.set_time(p.end + 1);
    let res = finalize(&mut c, &l, &FinOpts::default());
    let (t, b) = (c.account(&TREASURY), c.account(&BUYBACK));
    r.check("mainnet: Finalize pays the treasury address (empty before) and the buyback address exactly their parts, as System accounts",
        res.is_ok() && t.owner == SYSTEM && t.lamports == tre(50 * SOL) && b.owner == SYSTEM && b.lamports == 1_000_000 + bb(50 * SOL),
        format!("{res:?}; treasury {} lamports, buyback {}", t.lamports, b.lamports));
    // a small raise: 0.01 SOL used, 250,000 lamports to each, under what an empty account needs (rent(0): 329,600 on
    // devnet and mainnet)
    for funded in [false, true] {
        let mut c = Chain::new(so, Venue::Cpmm, root);
        if !funded { c.svm.set_account(TREASURY, Account::default()).unwrap(); }
        let p = params(&c, MIN_SOL, 100 * SOL, 1_000_000_000_000, 0);
        let l = launch(&mut c, 0, p);
        c.set_time(p.start);
        let mut u = contributor(&mut c, &l);
        contribute(&mut c, &l, &mut u, MIN_SOL).unwrap();
        assert!(tre(MIN_SOL) < rent(0));
        c.set_time(p.end + 1);
        let res = finalize(&mut c, &l, &FinOpts::default());
        if funded {
            r.check("mainnet: with both addresses funded (0.001 SOL), a Finalize whose parts are under the rent-exempt minimum goes through, exactly",
                res.is_ok() && c.lamports(&TREASURY) == PREFUND + tre(MIN_SOL), format!("{res:?}"));
        } else {
            r.check("mainnet: an empty treasury address and a part under the rent-exempt minimum: Finalize fails (why DEPLOY.md funds both)",
                res.as_ref().is_err_and(|e| e.contains("Rent")), format!("{res:?}"));
        }
    }
}

/// DAMM v2: the finalizer picks the liquidity. Leaving 9 parts in a million of the pool's SOL in the temporary wSOL
/// account (under the old 1/100,000) is now refused: a SOL Finalize lets the venue leave at most 16 lamports, and
/// those go to the buyback destination, not to the finalizer.
fn damm_dust(r: &mut Report, root: &std::path::Path, so: &[u8]) {
    println!("\n== RED TEAM 2: DAMM v2 finalizer keeps the dust");
    let mut c = Chain::new(so, Venue::Damm, root);
    let p = params(&c, 100 * SOL, 1_000 * SOL, 1_000_000_000_000, 0);
    let l = launch(&mut c, 0, p);
    c.set_time(p.start);
    let mut u = contributor(&mut c, &l);
    contribute(&mut c, &l, &mut u, 900 * SOL).unwrap();
    c.set_time(p.end + 1);
    let fin = c.wallet();
    r.refused("DAMM v2: a Finalize leaving 9 parts in a million of the pool's SOL is refused", finalize(&mut c, &l,
        &FinOpts { finalizer: Some(fin.insecure_clone()), bad: Bad::DammDust, ..Default::default() }), &custom(12));
    let (b0, f0) = (c.lamports(&c.buyback), c.lamports(&fin.pubkey()));
    let res = finalize(&mut c, &l, &FinOpts { finalizer: Some(fin.insecure_clone()), ..Default::default() });
    let left = (900 * SOL - fee(900 * SOL)) - c.balance(&pool_of(&c, &l).vault_q);
    r.check(&format!("DAMM v2: the honest Finalize: the venue left {left} lamports, and they went to the buyback destination"),
        res.is_ok() && left <= 16 && c.lamports(&c.buyback) - b0 == bb(900 * SOL) + left, format!("{res:?}"));
    r.check("DAMM v2: the finalizer got back no more than it lent, the wSOL account's rent included",
        c.lamports(&fin.pubkey()) <= f0 + rent(165), String::new());
}

/// A launch with a 2-unit presale (contributors would pay for nothing) is refused at Announce: at least 10^6 base
/// units for the contributors and 10^4 for the pool.
fn tiny_presale(r: &mut Report, root: &std::path::Path, so: &[u8]) {
    println!("\n== RED TEAM 2: tiny presale");
    let mut c = Chain::new(so, Venue::Cpmm, root);
    let p = Params { tp: 2, tpool: 1, ..params(&c, 3 * MIN_SOL, 100 * SOL, 2, 0) };
    let l = prepare(&mut c, 0, Tok::Spl, p);
    r.refused("Announce refuses a presale of 2 base units", announce(&mut c, &l), &custom(16));
    let p = Params { tp: 999_999, tpool: 949_999, ..params(&c, 3 * MIN_SOL, 100 * SOL, 999_999, 0) };
    let l = prepare(&mut c, 0, Tok::Spl, p);
    r.refused("Announce refuses a presale under 10^6 base units", announce(&mut c, &l), &custom(16));
    let p = Params { tp: 1_000_000, tpool: 950_000, ..params(&c, 3 * MIN_SOL, 100 * SOL, 1_000_000, 0) };
    let l = prepare(&mut c, 0, Tok::Spl, p);
    r.ok("Announce takes a presale of 10^6 base units", announce(&mut c, &l));
    let p = Params { tp: 1_000_000, tpool: 9_900, bps: 99, ..params(&c, 3 * MIN_SOL, 100 * SOL, 1_000_000, 0) };
    let mut x = make_protocol(&mut c, 1000, None);
    x.tokens = 940_001;
    let l = prepare_with(&mut c, 0, Tok::Spl, p, Some(x));
    r.refused("Announce refuses a pool under 10^4 base units", announce(&mut c, &l), &custom(16));
}

/// The window opens within 30 days of Announce and lasts at most 30 days; a protocol of more than 1 MiB is refused.
fn announce_bounds(r: &mut Report, root: &std::path::Path, so: &[u8]) {
    println!("\n== Announce's bounds: the window's start and length, the protocol's size");
    let mut c = Chain::new(so, Venue::Cpmm, root);
    let base = params(&c, 10 * SOL, 100 * SOL, 1_000_000_000, 0);
    let day = 86_400;
    for (what, start, end, ok) in [("starting 30 days after Announce", c.now() + 30 * day, c.now() + 30 * day + 3600, true),
        ("starting a second later", c.now() + 30 * day + 1, c.now() + 30 * day + 3601, false),
        ("open for 30 days", base.start, base.start + 30 * day, true), ("open a second longer", base.start, base.start + 30 * day + 1, false)] {
        let l = prepare(&mut c, 0, Tok::Spl, Params { start, end, ..base });
        if ok { r.ok(&format!("Announce takes a window {what}"), announce(&mut c, &l)); }
        else { r.refused(&format!("Announce refuses a window {what}"), announce(&mut c, &l), &custom(BAD_PARAMS)); }
    }
    for (n, ok) in [(1_048_576usize, true), (1_048_577, false)] {
        let mut x = make_protocol(&mut c, n, None);
        x.tokens = 0;
        let l = prepare_with(&mut c, 0, Tok::Spl, Params { bps: 9000, tpool: base.tp * 9 / 10, ..base }, Some(x));
        if ok { r.ok(&format!("Announce takes a protocol of {n} bytes (1 MiB)"), announce(&mut c, &l)); }
        else { r.refused(&format!("Announce refuses a protocol of {n} bytes"), announce(&mut c, &l), &custom(17)); }
    }
}

/// A claim pays its tokens into an account of the launch's mint (F3): an account of the contributor's of another
/// mint is refused, as is a USDC claim's quote back to an account that is not of the quote vault's mint.
fn claim_mint(r: &mut Report, root: &std::path::Path, so: &[u8]) {
    println!("\n== Claims: the destination's mint");
    for q in [0u8, 1] {
        let mut c = Chain::new(so, Venue::Cpmm, root);
        let unit = if q == 0 { SOL } else { 1_000_000 };
        let p = params(&c, 10 * unit, 100 * unit, 1_000_000_000_000, 0);
        let l = launch(&mut c, q, p);
        c.set_time(p.start);
        let mut u = contributor(&mut c, &l);
        contribute(&mut c, &l, &mut u, 20 * unit).unwrap();
        c.set_time(p.end + 1);
        finalize(&mut c, &l, &FinOpts::default()).unwrap();
        let (other, ..) = make_token(&mut c, Tok::Spl, 6, 1_000_000);
        let mut ix = claim_ix(&c, &l, &u);
        ix.accounts[3] = w(c.token_account(&other, &u.kp.pubkey()));
        r.refused(&format!("{}: a claim's tokens to an account of the contributor's of another mint", if q == 0 { "SOL" } else { "USDC" }),
            c.send(&[ix], &[]), &custom(WRONG_DEST));
        if q == 1 {
            let mut ix = claim_ix(&c, &l, &u);
            ix.accounts[8] = w(c.token_account(&other, &u.kp.pubkey()));
            r.refused("USDC: a claim's quote back to an account of the contributor's that is not USDC", c.send(&[ix], &[]), &custom(WRONG_DEST));
        }
        r.ok(&format!("{}: the claim to the right accounts", if q == 0 { "SOL" } else { "USDC" }), claim(&mut c, &l, &u));
    }
}
