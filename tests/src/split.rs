//! Exercise creator-chosen token allocation on the four new programs.
//! The original ELFs are negative controls for the same Announce data.
use super::*;

const TABLE: u32 = 16;
const VENUES: [&str; 4] = ["creator", "cpmm", "damm", "dlmm"];

#[path = "instant.rs"]
mod instant;

#[path = "quote_mint.rs"]
mod quote_mint;

fn load(venue: &str, legacy: bool, limited: bool) -> Chain {
    let name = if legacy {
        let release = if matches!(venue, "creator" | "dlmm") {
            ""
        } else {
            "_scheduled"
        };
        let suffix = if limited && venue != "dlmm" {
            "_capped"
        } else {
            ""
        };
        format!("{venue}{release}{suffix}")
    } else {
        format!("split_{venue}")
    };
    load_venue(venue, &name)
}

fn load_venue(venue: &str, name: &str) -> Chain {
    assert!(std::env::var_os("FIXTURES").is_none() && std::env::var_os("LOGS").is_none());
    if venue == "dlmm" {
        return dlmm::chain_for(name);
    }
    let kind = match venue {
        "creator" => Venue::Amm,
        "cpmm" => Venue::Cpmm,
        "damm" => Venue::Damm,
        _ => unreachable!(),
    };
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let bytes = std::fs::read(root.join(format!("build/lean_launch_{name}.so"))).unwrap();
    Chain::with_venues(&bytes, kind, &root, false, venue != "creator")
}

fn announce_data(c: &Chain, l: &Launch, venue: &str, cap: u64, percentage: bool) -> Instruction {
    let mut ix = sale_ix(c, l, cap);
    if percentage {
        ix.data[304..312].fill(0);
        ix.data.extend(200u16.to_le_bytes());
    }
    if venue == "creator" {
        ix.data[202..206].copy_from_slice(&3_000_000u32.to_le_bytes());
    } else if venue == "dlmm" {
        ix.accounts.push(ro(dlmm::PD));
        ix.data.extend(50u16.to_le_bytes());
        ix.data.extend(35u16.to_le_bytes());
    }
    ix
}

fn sale(c: &mut Chain, q: u8, pool: u64, team: u64) -> Launch {
    let mut p = params(c, 10 * unit(q), 20 * unit(q), PRESALE, team);
    p.tpool = pool;
    let mut l = prepare(c, q, Tok::Spl, p);
    l.t.lp_lock = 0;
    l.t.lp_dest = l.launcher.pubkey();
    l
}

fn with_table(ix: &Instruction, buyers: u64, pool: u64, other: u8, amount: u64) -> Instruction {
    let mut copy = ix.clone();
    for (i, (kind, tokens)) in [(1, buyers), (2, pool), (other, amount)]
        .into_iter()
        .enumerate()
    {
        let at = 46 + 9 * i;
        copy.data[at] = kind;
        copy.data[at + 1..at + 9].copy_from_slice(&tokens.to_le_bytes());
    }
    copy
}

#[test]
#[ignore = "requires offline venue and prior release ELFs"]
fn split_legacy_parity() {
    for venue in VENUES {
        for cap in [0, SOL] {
            let mut c = load(venue, true, cap > 0);
            let l = sale(&mut c, 0, PRESALE * 19 / 20, 0);
            let ix = announce_data(&c, &l, venue, cap, false);
            let signers = [&l.kp, &l.launcher];
            let changed = with_table(&ix, l.p.tp - 1, l.p.tpool + 1, 0, 0);
            reject(&mut c, &[changed], &signers, &custom(BAD_PARAMS));
            c.send(&[ix], &signers).expect("original price parity");
        }
    }
}

#[test]
#[ignore = "requires offline venue ELFs"]
fn split_table_guards() {
    for venue in VENUES {
        let mut c = load(venue, false, false);
        let l = sale(&mut c, 0, PRESALE / 4, 0);
        let ix = announce_data(&c, &l, venue, 0, false);
        let signers = [&l.kp, &l.launcher];
        let s = l.supply();
        let team = s / 10 + 1;
        // Preserve the sum when probing each minimum and recipient rule.
        for (buyers, pool, kind, extra) in [
            (0, s, 0, 0),
            (999_999, s - 999_999, 0, 0),
            (s, 0, 0, 0),
            (s - 9_999, 9_999, 0, 0),
            (PRESALE, l.p.tpool - 1, 0, 0),
            (PRESALE, l.p.tpool + 1, 0, 0),
            (PRESALE - team, l.p.tpool, 3, team),
            (PRESALE - 1, l.p.tpool, 4, 1),
        ] {
            let bad = with_table(&ix, buyers, pool, kind, extra);
            reject(&mut c, &[bad], &signers, &custom(TABLE));
        }
        if venue == "dlmm" {
            let bad = with_table(&ix, s - 999_999, 999_999, 0, 0);
            reject(&mut c, &[bad], &signers, &custom(22));
        }
        for (bps, err) in [(0u64, BAD_PARAMS), (9501, BAD_PARAMS), (9499, TABLE)] {
            let mut bad = ix.clone();
            bad.data[34..42].copy_from_slice(&bps.to_le_bytes());
            reject(&mut c, &[bad], &signers, &custom(err));
        }
        let mut zero_cap = announce_data(&c, &l, venue, SOL, false);
        zero_cap.data[304..312].fill(0);
        reject(&mut c, &[zero_cap], &signers, &custom(BAD_PARAMS));
        let mut pct = announce_data(&c, &l, venue, SOL, true);
        if matches!(venue, "creator" | "dlmm") {
            pct.data[312..314].copy_from_slice(&10001u16.to_le_bytes());
            reject(&mut c, &[pct], &signers, &custom(BAD_PARAMS));
        } else {
            reject(&mut c, &[pct], &signers, "InvalidInstructionData");
        }
        // A rejected native deposit also rolls back the token CPI.
        assert_eq!(c.balance(&l.launcher_tok), s);
        assert_eq!(c.balance(&l.vault), 0);
        c.send(&[ix], &signers).expect("80% to contributors");
        assert_cap(&c, &l, 0);
        assert_eq!(c.u64_at(&l.key, 448), 9500);
        assert_eq!(c.balance(&l.vault), s);
        assert_eq!(c.balance(&l.launcher_tok), 0);
        // Exact lower bounds pass Announce. Pool creation has its own checks.
        let min_pool = if venue == "dlmm" { 1_000_000 } else { 10_000 };
        let mut p = params(&c, SOL, 20 * SOL, 1_000_000, 0);
        p.tpool = min_pool;
        let mut low = prepare(&mut c, 0, Tok::Spl, p);
        low.t.lp_lock = 0;
        low.t.lp_dest = low.launcher.pubkey();
        let valid = announce_data(&c, &low, venue, 0, false);
        c.send(&[valid], &[&low.kp, &low.launcher])
            .expect("minimum allocations");
        assert_cap(&c, &low, 0);
    }
}

#[test]
#[ignore = "requires offline venue ELFs"]
fn split_limits_and_refunds() {
    for venue in VENUES {
        let mut c = load(venue, false, false);
        for q in [0, 1] {
            let u = unit(q);
            for (cap, percentage) in [(0, false), (u, false), (u / 5, true)] {
                if percentage && !matches!(venue, "creator" | "dlmm") {
                    continue;
                }
                // Team has the maximum whole-unit share. Buyers receive one third of the remainder.
                let l = sale(&mut c, q, PRESALE * 2, PRESALE / 3);
                let ix = announce_data(&c, &l, venue, cap, percentage);
                c.send(&[ix], &[&l.kp, &l.launcher]).expect("announce");
                assert_cap(&c, &l, cap);
                let bps: u16 = if percentage { 200 } else { 0 };
                assert_eq!(&c.data(&l.key)[14..16], &bps.to_le_bytes());
                c.set_time(l.p.start);
                let mut paid = if cap == 0 { u } else { cap };
                let mut user = deposit(&mut c, &l, cap, paid);
                if cap != 0 {
                    let extra = credit(&c, &l, &user, u);
                    reject(&mut c, &[extra], &[&user.kp], &custom(CAP));
                    // A fresh receipt must not bypass a wallet cap.
                    let err = contribute(&mut c, &l, &mut user, u).unwrap_err();
                    assert!(err.contains(&custom(BAD_RECEIPT)), "{err}");
                } else {
                    contribute(&mut c, &l, &mut user, u).unwrap();
                    paid += u;
                }
                totals(&c, &l, paid, 1);
                let receipt = sale_receipt(&c, &l, &user, cap);
                let before = qbal(&c, &l, &user);
                let sol = c.lamports(&user.kp.pubkey());
                let fees = fee_balances(&c, q);
                let ix = at(refund_ix(&c, &l, &user, user.usdc), receipt);
                c.set_time(l.p.end);
                c.send(&[ix], &[]).expect("full refund");
                assert_payment(&c, &l, &user, before, sol, paid, receipt);
                assert_eq!(fee_balances(&c, q), fees);
                reclaim(&mut c, &l).expect("recover entire original supply");
                assert_eq!(c.balance(&l.launcher_tok), l.supply());
            }
        }
    }
}

#[test]
#[ignore = "requires offline venue ELFs"]
fn split_external_settlement() {
    for venue in ["cpmm", "damm"] {
        let mut c = load(venue, false, false);
        for q in [0, 1] {
            let u = unit(q);
            for (cap, pool) in [(0, PRESALE * 4), (12 * u, PRESALE / 4)] {
                let mut l = sale(&mut c, q, pool, 0);
                l.t.fill = u8::from(cap > 0);
                let ix = announce_data(&c, &l, venue, cap, false);
                c.send(&[ix], &[&l.kp, &l.launcher]).expect("announce");
                c.set_time(l.p.start);
                let a = deposit(&mut c, &l, cap, 12 * u);
                let paid = if cap == 0 { 11 * u } else { 8 * u };
                let b = deposit(&mut c, &l, cap, paid);
                c.set_time(l.p.end - 1);
                let err = finalize(&mut c, &l, &FinOpts::default()).unwrap_err();
                assert!(err.contains(&custom(NOT_NOW)), "{err}");
                c.set_time(l.p.end);
                // Includes checks of LP locks, reserve amounts and dust,
                // fee, excess quote return, token shares and closed receipts.
                finish(&mut c, &l, cap, &a, 12 * u, &b, paid);
            }
        }
    }
}

#[test]
#[ignore = "requires offline venue ELFs"]
fn split_team_and_protocol() {
    for venue in ["cpmm", "damm"] {
        let mut c = load(venue, false, false);
        for q in [0, 1] {
            let u = unit(q);
            let mut protocol = make_protocol(&mut c, 60_000, None);
            protocol.tokens = PRESALE / 5;
            protocol.mint_mode = 1;
            protocol.lp_mode = 1;
            // 50% contributors, 35% pool, 10% protocol and 5% team.
            // Independently, 60% of accepted funds go to the pool.
            let mut p = params(&c, 10 * u, 20 * u, PRESALE, PRESALE / 10);
            p.tpool = PRESALE * 7 / 10;
            p.bps = 6000;
            let l = prepare_with(&mut c, q, Tok::Spl, p, Some(protocol.clone()));
            let cap = 10 * u;
            let ix = announce_data(&c, &l, venue, cap, false);
            let mut bad = ix.clone();
            bad.data[132] ^= 1;
            reject(&mut c, &[bad], &[&l.kp, &l.launcher], &custom(18));
            c.send(&[ix], &[&l.kp, &l.launcher]).expect("protocol sale");
            c.set_time(p.start);
            let alice = deposit(&mut c, &l, cap, 10 * u);
            let bob = deposit(&mut c, &l, cap, 10 * u);
            c.set_time(p.end);
            let before = c.lamports(&protocol.dest);
            let fees = fee_balances(&c, q);
            finalize(&mut c, &l, &FinOpts::default()).expect("protocol settlement");
            let pool = pool_of(&c, &l);
            assert!(lp_locked(&c, &l, &pool));
            let dust = p.tpool - c.balance(&pool.vault_t);
            assert!(dust <= p.tpool / 100_000);
            let qdust = 12 * u - c.balance(&pool.vault_q);
            assert!(qdust <= if q == 0 { 16 } else { 12 * u / 100_000 });
            let (t, b) = fee_balances(&c, q);
            let extra = if q == 0 { qdust } else { 0 };
            assert_eq!((t - fees.0, b - fees.1), (u / 2, u / 2 + extra));
            assert_eq!(proto_tok_balance(&c, &l), protocol.tokens);
            let sent = if q == 0 {
                c.lamports(&protocol.dest) - before
            } else {
                proto_q_balance(&c, &l)
            };
            assert_eq!(sent, 7 * u);
            assert_eq!(&c.data(&l.mint)[4..36], protocol.dest.as_ref());
            for user in [&alice, &bob] {
                let ix = at(claim_ix(&c, &l, user), sale_receipt(&c, &l, user, cap));
                c.send(&[ix], &[]).unwrap();
                assert_eq!(c.balance(&user.tok), PRESALE / 2);
            }
            assert_eq!(c.balance(&l.vault), p.tteam + dust);
            let team = c.token_account(&l.mint, &l.team.pubkey());
            for elapsed in [7_884_000, 15_768_000] {
                c.set_time(p.end + elapsed);
                team_claim(&mut c, &l, &team).expect("vested share");
                assert_eq!(c.balance(&team), vested(p.tteam, p.end, c.now()));
            }
            assert_eq!(c.balance(&l.vault), dust);
        }
    }
}
