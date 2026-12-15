//! The zero-start wire format is relative to the Clock at execution.
//! Stored times and every subsequent instruction use absolute timestamps.
use super::*;

const DAY: u64 = 86_400;
const MAX: u64 = 30 * DAY;

fn chain(venue: &str) -> Chain {
    load_venue(venue, &format!("instant_{venue}"))
}

fn times(ix: &Instruction, start: u64, end: u64) -> Instruction {
    let mut copy = ix.clone();
    copy.data[2..10].copy_from_slice(&start.to_le_bytes());
    copy.data[10..18].copy_from_slice(&end.to_le_bytes());
    copy
}

#[test]
#[ignore = "requires offline venue and split ELFs"]
fn instant_legacy_rejects_zero() {
    for venue in VENUES {
        let mut c = load(venue, false, false);
        let l = sale(&mut c, 0, PRESALE / 4, 0);
        let signers = [&l.kp, &l.launcher];
        let ix = announce_data(&c, &l, venue, 0, false);
        for (start, end) in [(0, DAY), (c.now(), c.now() + DAY)] {
            reject(
                &mut c,
                &[times(&ix, start, end)],
                &signers,
                &custom(BAD_PARAMS),
            );
        }
        c.send(&[ix], &signers)
            .expect("previous release retains its notice and one-hour sale");
        assert_window(&c, &l, c.now());
    }
}

#[test]
#[ignore = "requires offline venue ELFs"]
fn instant_clock_boundaries() {
    for venue in VENUES {
        let mut c = chain(venue);
        // Dates past 2^32 distinguish all 64 bits from a low-word read.
        let now = (1 << 32) + 1_000_000;
        c.set_time(now);
        let l = sale(&mut c, 0, PRESALE / 4, 0);
        let signers = [&l.kp, &l.launcher];
        let ix = announce_data(&c, &l, venue, 0, false);
        for (start, end) in [
            (0, 0),
            (0, DAY - 1),
            (0, MAX + 1),
            (0, (1 << 32) + DAY),
            (0, u64::MAX),
            (now - 1, now + DAY),
            (now, now - 1),
            (now, now),
            (now, now + DAY - 1),
            (now, now + MAX + 1),
            (now, u64::MAX),
            (now + MAX + 1, now + MAX + DAY + 1),
            (now + MAX, now + MAX + DAY - 1),
            (now + (1 << 32), now + (1 << 32) + DAY),
        ] {
            reject(
                &mut c,
                &[times(&ix, start, end)],
                &signers,
                &custom(BAD_PARAMS),
            );
        }
        // Synthetic high clock words make the relative close overflow, or
        // make only the additional 48-hour deadline overflow.
        for clock in [u64::MAX - 1, u64::MAX - DAY] {
            c.set_time(clock);
            reject(
                &mut c,
                &[times(&ix, 0, DAY)],
                &signers,
                "ArithmeticOverflow",
            );
        }
        c.set_time(u64::MAX - 2 * DAY);
        let scheduled = times(&ix, c.now(), c.now() + DAY);
        reject(&mut c, &[scheduled], &signers, "ArithmeticOverflow");
        assert_eq!(c.balance(&l.launcher_tok), l.supply());
        assert_eq!(c.balance(&l.vault), 0);
        c.set_time(now);
        for (offset, duration) in [
            (None, DAY),
            (None, MAX),
            (Some(0), DAY),
            (Some(1), DAY),
            (Some(MAX), MAX),
        ] {
            let mut l = sale(&mut c, 0, PRESALE / 4, 0);
            let ix = announce_data(&c, &l, venue, 0, false);
            let encoded = if let Some(wait) = offset {
                times(&ix, now + wait, now + wait + duration)
            } else {
                times(&ix, 0, duration)
            };
            l.p.start = now + offset.unwrap_or(0);
            l.p.end = l.p.start + duration;
            c.send(&[encoded], &[&l.kp, &l.launcher])
                .expect("valid inclusive boundary");
            assert_window(&c, &l, now);
        }
    }
}

#[test]
#[ignore = "requires offline venue ELFs"]
fn instant_deposits_and_refunds() {
    for venue in VENUES {
        let mut c = chain(venue);
        for q in [0, 1] {
            let u = unit(q);
            for (cap, percentage) in [(0, false), (u, false), (u / 5, true)] {
                if percentage && !matches!(venue, "creator" | "dlmm") {
                    continue;
                }
                let mut l = sale(&mut c, q, PRESALE / 4, 0);
                let ix = announce_data(&c, &l, venue, cap, percentage);
                let tx = times(&ix, 0, DAY);
                // Time spent approving the transaction cannot shorten the sale.
                c.warp(137);
                let now = c.now();
                l.p.start = now;
                l.p.end = now + DAY;
                c.send(&[tx], &[&l.kp, &l.launcher])
                    .expect("open immediately");
                assert_window(&c, &l, now);
                assert_cap(&c, &l, cap);
                let paid = if cap == 0 { u } else { cap };
                let user = deposit(&mut c, &l, cap, paid);
                if cap > 0 {
                    let extra = credit(&c, &l, &user, u);
                    reject(&mut c, &[extra], &[&user.kp], &custom(CAP));
                }
                let receipt = sale_receipt(&c, &l, &user, cap);
                let refund = at(refund_ix(&c, &l, &user, user.usdc), receipt);
                let before = qbal(&c, &l, &user);
                let sol = c.lamports(&user.kp.pubkey());
                let fees = fee_balances(&c, q);
                c.set_time(l.p.end - 1);
                reject(&mut c, &[refund.clone()], &[], &custom(NOT_NOW));
                let early = reclaim_ix(&c, &l, true);
                reject(&mut c, &[early], &[&l.launcher], &custom(NOT_NOW));
                c.set_time(l.p.end);
                c.send(&[refund], &[]).expect("refund at close");
                assert_payment(&c, &l, &user, before, sol, paid, receipt);
                reclaim(&mut c, &l).expect("recover tokens at close");
                assert_eq!(c.balance(&l.launcher_tok), l.supply());
                assert_eq!(fee_balances(&c, q), fees);
            }
        }
    }
}

#[test]
#[ignore = "requires offline venue ELFs"]
fn instant_scheduled_window() {
    for venue in VENUES {
        let mut c = chain(venue);
        for q in [0, 1] {
            let u = unit(q);
            let mut l = sale(&mut c, q, PRESALE * 19 / 20, 0);
            let now = c.now();
            l.p.start = now + 1;
            l.p.end = l.p.start + DAY;
            let ix = announce_data(&c, &l, venue, 0, false);
            c.send(&[ix], &[&l.kp, &l.launcher])
                .expect("schedule one second ahead");
            assert_window(&c, &l, now);
            let mut user = contributor(&mut c, &l);
            let err = contribute(&mut c, &l, &mut user, 5 * u).unwrap_err();
            assert!(err.contains(&custom(NOT_NOW)), "{err}");
            c.set_time(l.p.start);
            contribute(&mut c, &l, &mut user, 5 * u).expect("start is inclusive");
            c.set_time(l.p.end - 1);
            contribute(&mut c, &l, &mut user, 5 * u).expect("last open second");
            c.set_time(l.p.end);
            let err = contribute(&mut c, &l, &mut user, u).unwrap_err();
            assert!(err.contains(&custom(NOT_NOW)), "{err}");
            totals(&c, &l, 10 * u, 1);
            let refund = refund_ix(&c, &l, &user, user.usdc);
            c.set_time(l.p.end + 2 * DAY - 1);
            reject(&mut c, &[refund.clone()], &[], &custom(NOT_NOW));
            c.warp(1);
            let before = qbal(&c, &l, &user);
            let sol = c.lamports(&user.kp.pubkey());
            c.send(&[refund], &[])
                .expect("refund if settlement missed its deadline");
            assert_payment(&c, &l, &user, before, sol, 10 * u, user.receipt.pubkey());
        }
    }
}

#[test]
#[ignore = "requires offline venue ELFs"]
fn instant_external_settlement() {
    for venue in ["cpmm", "damm"] {
        let mut c = chain(venue);
        for q in [0, 1] {
            let u = unit(q);
            for (cap, pool) in [(0, PRESALE * 19 / 20), (12 * u, PRESALE / 4)] {
                let mut l = sale(&mut c, q, pool, 0);
                l.t.fill = u8::from(cap > 0);
                let mut ix = announce_data(&c, &l, venue, cap, false);
                open_now(&c, &mut l, &mut ix);
                c.send(&[ix], &[&l.kp, &l.launcher])
                    .expect("open immediately");
                assert_window(&c, &l, c.now());
                let a = deposit(&mut c, &l, cap, 12 * u);
                let paid = if cap == 0 { 11 * u } else { 8 * u };
                let b = deposit(&mut c, &l, cap, paid);
                c.set_time(l.p.end - 1);
                let err = finalize(&mut c, &l, &FinOpts::default()).unwrap_err();
                assert!(err.contains(&custom(NOT_NOW)), "{err}");
                c.set_time(l.p.end);
                finish(&mut c, &l, cap, &a, 12 * u, &b, paid);
            }
        }
    }
}

#[test]
#[ignore = "requires offline venue ELFs"]
fn instant_proportional_limit() {
    for venue in ["creator", "dlmm"] {
        let mut c = chain(venue);
        for q in [0, 1] {
            let u = unit(q);
            let mut l = sale(&mut c, q, PRESALE / 4, 0);
            let opening = u / 5;
            let mut ix = announce_data(&c, &l, venue, opening, true);
            open_now(&c, &mut l, &mut ix);
            c.send(&[ix], &[&l.kp, &l.launcher]).unwrap();
            assert_cap(&c, &l, opening);
            assert_eq!(&c.data(&l.key)[14..16], &200u16.to_le_bytes());
            let user = deposit(&mut c, &l, opening, opening);
            for _ in 1..50 {
                deposit(&mut c, &l, opening, opening);
            }
            totals(&c, &l, l.p.soft, 50);
            let room = opening / 50;
            let extra = credit(&c, &l, &user, room);
            reject(&mut c, &[extra], &[&user.kp], &custom(CAP));
            deposit(&mut c, &l, opening, opening);
            // The other wallet's deposit increases the 2% allowance by
            // precisely this much, even below the usual minimum deposit.
            top_up(&mut c, &l, &user, room, room);
            totals(&c, &l, 51 * opening + room, 51);
        }
    }
}
