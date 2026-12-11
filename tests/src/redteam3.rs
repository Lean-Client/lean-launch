//! Third red team (eba9d2d): heldOr0 and the LP handover, the wSOL source, DAMM dust at extreme ratios, and the fee
//! addresses' states (a program deployed at one bricked every SOL Finalize while the fee was paid by System transfers;
//! it is now paid by direct lamport moves from the launch, after the last call).
use super::*;

pub fn run(r: &mut Report, root: &std::path::Path, builds: &[(Venue, Vec<u8>); 3], mains: &[(Venue, Vec<u8>); 3]) {
    for i in [0usize, 1] { lp_misdirect(r, root, &mains[i].1, mains[i].0); }
    wsol_extra(r, root, &mains[1].1);
    for (v, so) in mains { fee_wallet_states(r, root, so, *v); }
    empty_fee_tiny(r, root, &mains[1].1);
    // the extremes, and 1B tokens at 9 decimals, half for the presale, raising 0.1 SOL
    for (tp, raise) in [(1_000_000u64, 500 * SOL), (9_000_000_000_000_000_000u64, 10_000_000), (1_000_000u64, 10_000_000),
        (9_000_000_000_000_000_000u64, 500 * SOL), (500_000_000_000_000_000u64, SOL / 10)] {
        damm_extreme(r, root, &builds[2].1, tp, raise);
    }
}

fn handed_launch(c: &mut Chain, q: u8) -> Launch {
    let mut x = make_protocol(c, 1000, None);
    x.tokens = 30_000_000_000_000;
    x.lp_mode = 1;
    let mut p = params(c, 50 * SOL, 100 * SOL, 400_000_000_000_000, 40_000_000_000_000);
    p.bps = 6000;
    p.tpool = (p.tp as u128 * 6000 / 10000) as u64;
    let l = prepare_with(c, q, Tok::Spl, p, Some(x));
    announce(c, &l).expect("announce");
    c.set_time(p.start);
    let mut u = contributor(c, &l);
    contribute(c, &l, &mut u, 80 * SOL).unwrap();
    c.set_time(p.end + 1);
    l
}

/// The LP handover: the finalizer's own LP account, a look-alike of another program, an account that does not exist
/// (heldOr0's 0), or (CPMM) a stranger pre-funding the destination's LP ATA address.
fn lp_misdirect(r: &mut Report, root: &std::path::Path, so: &[u8], v: Venue) {
    println!("\n== RED TEAM 3: LP handover on {v:?} (mainnet build)");
    for (bad, what) in [(Bad::PlpOther, "the finalizer's own LP account"), (Bad::PlpFake, "a look-alike account (System-owned) with the destination as owner"),
        (Bad::PlpNone, "an account that does not exist (heldOr0 gives 0)")] {
        let mut c = Chain::new(so, v, root);
        let l = handed_launch(&mut c, 0);
        let res = finalize(&mut c, &l, &FinOpts { bad, ..Default::default() });
        println!("      -> {res:?}");
        r.check(&format!("{v:?}: LP handed to {what}: refused"), res.is_err(), format!("{res:?}"));
    }
    if v == Venue::Cpmm {
        let mut c = Chain::new(so, v, root);
        let l = handed_launch(&mut c, 0);
        let res = finalize(&mut c, &l, &FinOpts { bad: Bad::PlpGrief, ..Default::default() });
        r.check("Cpmm: a stranger pre-funding the destination's LP ATA does not stop Finalize", res.is_ok(), format!("{res:?}"));
    }
}

/// A finalizer that leaves extra lamports in the wSOL source before Finalize: SyncNative counts them.
fn wsol_extra(r: &mut Report, root: &std::path::Path, so: &[u8]) {
    println!("\n== RED TEAM 3: extra lamports in the wSOL source");
    let mut c = Chain::new(so, Venue::Cpmm, root);
    let p = params(&c, 10 * SOL, 100 * SOL, 1_000_000_000_000, 0);
    let l = launch(&mut c, 0, p);
    c.set_time(p.start);
    let mut u = contributor(&mut c, &l);
    contribute(&mut c, &l, &mut u, 50 * SOL).unwrap();
    c.set_time(p.end + 1);
    let res = finalize(&mut c, &l, &FinOpts { bad: Bad::WsolExtra, ..Default::default() });
    println!("      -> {res:?}");
    r.check("Cpmm: 1,000 extra lamports in the wSOL source: refused (more than 16 left)", res.is_err(), format!("{res:?}"));
}

/// DAMM v2 at extreme price ratios: the 16-lamport cap must still be reachable.
fn damm_extreme(r: &mut Report, root: &std::path::Path, so: &[u8], tp: u64, raise: u64) {
    let mut c = Chain::new(so, Venue::Damm, root);
    let p = params(&c, raise, raise, tp, 0);
    let l = launch(&mut c, 0, p);
    c.set_time(p.start);
    let mut u = contributor(&mut c, &l);
    contribute(&mut c, &l, &mut u, raise).unwrap();
    c.set_time(p.end + 1);
    let res = finalize(&mut c, &l, &FinOpts::default());
    r.check(&format!("Damm: Finalize, presale {tp} units, raise {raise} lamports"), res.is_ok(), format!("{res:?}"));
}

/// The fee addresses after their (hot) keys did something odd: a program deployed at one or both (executable,
/// loader-owned), one assigned to another program with data, one emptied (a large raise re-creates it). Each is paid
/// exactly, the buyback address also what the venue left of the pool's share.
fn fee_wallet_states(r: &mut Report, root: &std::path::Path, so: &[u8], v: Venue) {
    println!("\n== RED TEAM 3: fee address states ({v:?}, mainnet build)");
    let prog = || Account { lamports: rent(36), data: { let mut d = vec![2u8, 0, 0, 0]; d.extend([9u8; 32]); d }, owner: LOADER_UPG, executable: true, ..Default::default() };
    let cases: Vec<(&str, Option<Account>, Option<Account>, u64)> = vec![
        ("treasury is an executable loader-v3 program account", Some(prog()), None, 50 * SOL),
        ("both are executable loader-v3 program accounts", Some(prog()), Some(prog()), 50 * SOL),
        ("treasury is owned by another program, with data", Some(Account { lamports: rent(100), data: vec![1; 100], owner: Address::new_unique(), ..Default::default() }), None, 50 * SOL),
        ("treasury emptied, raise 1 SOL", Some(Account::default()), None, SOL),
    ];
    for (what, t, b, raise) in cases {
        let mut c = Chain::new(so, v, root);
        if let Some(t) = t { c.svm.set_account(TREASURY, t).unwrap(); }
        if let Some(b) = b { c.svm.set_account(BUYBACK, b).unwrap(); }
        let (t0, b0) = (c.lamports(&TREASURY), c.lamports(&BUYBACK));
        let p = params(&c, raise, 100 * SOL, 1_000_000_000_000, 0);
        let l = launch(&mut c, 0, p);
        c.set_time(p.start);
        let mut u = contributor(&mut c, &l);
        contribute(&mut c, &l, &mut u, raise).unwrap();
        c.set_time(p.end + 1);
        let res = finalize(&mut c, &l, &FinOpts::default());
        let (t1, b1) = (c.lamports(&TREASURY), c.lamports(&BUYBACK));
        r.check(&format!("{v:?}: {what}: Finalize pays each exactly"),
            res.is_ok() && t1 == t0 + tre(raise) && b1 >= b0 + bb(raise) && b1 - b0 - bb(raise) <= 16,
            format!("{res:?}; treasury +{}, buyback +{}", t1.wrapping_sub(t0), b1.wrapping_sub(b0)));
    }
}

/// An emptied treasury address and a tiny raise: its part is under the rent-exempt minimum, so Finalize fails (the
/// runtime's rent rule; DEPLOY.md funds both addresses), and once the finalize window is over the contributors get
/// their SOL back.
fn empty_fee_tiny(r: &mut Report, root: &std::path::Path, so: &[u8]) {
    println!("\n== RED TEAM 3: an empty fee address and a tiny raise");
    let mut c = Chain::new(so, Venue::Cpmm, root);
    c.svm.set_account(TREASURY, Account::default()).unwrap();
    let raise = 10_000_000;
    assert!(tre(raise) < rent(0));
    let p = params(&c, raise, 100 * SOL, 1_000_000_000_000, 0);
    let l = launch(&mut c, 0, p);
    c.set_time(p.start);
    let mut u = contributor(&mut c, &l);
    contribute(&mut c, &l, &mut u, raise).unwrap();
    c.set_time(p.end + 1);
    let res = finalize(&mut c, &l, &FinOpts::default());
    r.check("mainnet Cpmm: an empty treasury address, 0.01 SOL raised: Finalize fails (the rent rule)", res.as_ref().is_err_and(|e| e.contains("Rent")), format!("{res:?}"));
    r.refused("mainnet Cpmm: and a refund before the finalize window is over", refund(&mut c, &l, &u), &custom(NOT_NOW));
    c.set_time(p.end + 172_800);
    let b = qbal(&c, &l, &u);
    r.ok("mainnet Cpmm: then, the window over, the refund", refund(&mut c, &l, &u));
    r.eq("mainnet Cpmm: the whole contribution back, and the receipt's rent", qbal(&c, &l, &u) - b, raise + rent(RECEIPT_SIZE));
}
