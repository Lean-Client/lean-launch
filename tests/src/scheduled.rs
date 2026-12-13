//! Exercise the exact scheduled ELFs with the same venue fixtures as v5.
use super::*;

fn check_early(c: &mut Chain, l: &Launch, raised: u64) {
    let before = c.data(&l.key).to_vec();
    let funds = purse(c, l);
    let fees_before = fee_balances(c, l.quote);
    assert!(c.now() < l.p.end);
    let err = finalize(c, l, &FinOpts::default()).expect_err("early settlement");
    assert!(err.contains(&custom(NOT_NOW)), "{err}");
    assert_eq!(c.data(&l.key), before);
    assert_eq!(purse(c, l), funds);
    assert_eq!(funds, raised);
    assert_eq!(fee_balances(c, l.quote), fees_before);
}

fn announce_at(c: &mut Chain, l: &Launch, cap: u64) {
    let ix = sale_ix(c, l, cap);
    c.send(&[ix], &[&l.kp, &l.launcher]).expect("Announce");
    assert_cap(c, l, cap);
    c.set_time(l.p.start);
}

fn scheduled_fill(c: &mut Chain, q: u8, cap: u64, strict: bool, kind: Tok) {
    let u = unit(q);
    let hard = 20 * u;
    let p = params(c, 10 * u, hard, PRESALE, 0);
    let mut l = prepare(c, q, kind, p);
    l.t.fill = u8::from(strict);
    announce_at(c, &l, cap);
    let mut a = deposit(c, &l, cap, 11 * u);
    check_early(c, &l, 11 * u); // above soft cap
    let mut b = contributor(c, &l);
    let before = qbal(c, &l, &b);
    let paid = if strict { 9 * u } else { 12 * u };
    if cap == 0 {
        contribute(c, &l, &mut b, 12 * u).expect("regular deposit");
    } else {
        first(c, &l, &b, 12 * u, paid);
    }
    assert_eq!(before - qbal(c, &l, &b), paid + if q == 0 { rent(RECEIPT_SIZE) } else { 0 });
    if strict {
        let old = qbal(c, &l, &a);
        if cap == 0 {
            let failure = contribute(c, &l, &mut a, u).expect_err("no deposits once full");
            assert!(failure.contains(&custom(FULL)), "{failure}");
        } else {
            let ix = credit(c, &l, &a, u);
            reject(c, &[ix], &[&a.kp], &custom(FULL));
        }
        assert_eq!(old, qbal(c, &l, &a));
    }
    let raised = 11 * u + paid;
    totals(c, &l, raised, 2);
    check_early(c, &l, raised);
    c.set_time(l.p.end - 1);
    check_early(c, &l, raised);
    c.set_time(l.p.end);
    // A failed attempt at the deadline cannot direct USDC to a different recipient.
    if q == 1 {
        let opts = FinOpts { bad: Bad::Treasury, ..Default::default() };
        assert!(finalize(c, &l, &opts).is_err());
        assert_eq!(purse(c, &l), raised);
    }
    finish(c, &l, cap, &a, 11 * u, &b, paid);
}

fn missed_minimum(c: &mut Chain, q: u8, cap: u64) {
    let u = unit(q);
    let l = prepare_sale(c, q, 20 * u, true);
    announce_at(c, &l, cap);
    let a = deposit(c, &l, cap, 9 * u);
    c.set_time(l.p.end);
    let before = qbal(c, &l, &a);
    let sol = c.lamports(&a.kp.pubkey());
    let fees_before = fee_balances(c, q);
    assert!(finalize(c, &l, &FinOpts::default()).unwrap_err().contains(&custom(NOT_NOW)));
    let receipt = sale_receipt(c, &l, &a, cap);
    let ix = at(refund_ix(c, &l, &a, a.usdc), receipt);
    c.send(&[ix], &[]).expect("full refund");
    assert_payment(c, &l, &a, before, sol, 9 * u, receipt);
    assert_eq!(fee_balances(c, q), fees_before);
    assert_eq!(purse(c, &l), 0);
}

fn run_release(venue: Venue, name: &str, quote: u8, limited: bool) {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let suffix = if limited { "_capped" } else { "" };
    let so = std::fs::read(root.join(format!("build/lean_launch_{name}_scheduled{suffix}.so"))).unwrap();
    let mut c = Chain::new(&so, venue, &root);
    assert_eq!(c.ata_addr(&USDC, &TREASURY), TREASURY_USDC);
    assert_eq!(c.ata_addr(&USDC, &BUYBACK), BUYBACK_USDC);
    let cap = if limited { 12 * unit(quote) } else { 0 };
    for strict in [true, false] {
        scheduled_fill(&mut c, quote, cap, strict, Tok::Spl);
        scheduled_fill(&mut c, quote, cap, strict, Tok::T22Meta);
    }
    missed_minimum(&mut c, quote, cap);
    if limited {
        parameters(&mut c, quote);
        strict_remainders(&mut c, quote);
        independent_launches(&mut c, quote);
    }
}

macro_rules! cases {
    ($name:ident, $venue:expr) => {
        mod $name {
            use super::*;
            #[test] fn sol() { run_release($venue, stringify!($name), 0, false); }
            #[test] fn usdc() { run_release($venue, stringify!($name), 1, false); }
            #[test] fn sol_limited() { run_release($venue, stringify!($name), 0, true); }
            #[test] fn usdc_limited() { run_release($venue, stringify!($name), 1, true); }
        }
    }
}
cases!(amm, Venue::Amm);
cases!(cpmm, Venue::Cpmm);
cases!(damm, Venue::Damm);
