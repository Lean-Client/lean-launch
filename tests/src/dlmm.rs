//! Offline tests using the real Meteora DLMM ELF. No wallet or network.
use super::wallet_cap::Release;
use super::wallet_cap::{deposit, fee_balances, sale_ix, unit};
use super::*;
use sha2::{Digest, Sha256};
const DLMM: Address = address!("LBUZKhRxPF3XUpBCjp4YzTKgLccjZhTSDM9YuVaPwxo");
pub(super) const PD: Address = address!("HZcJwcJ2njPDxZtpPoKnF8v2w9QAx2rS7TdJPSRkbEhu");
const BASE: Address = address!("MFGQxwAmB91SwuYX36okv2Qmdc9aMuHTwWGUrp4AtB1");
fn pda(seeds: &[&[u8]]) -> Address {
    Address::find_program_address(seeds, &DLMM).0
}
fn chain() -> Chain {
    chain_for("dlmm")
}
pub(super) fn chain_for(name: &str) -> Chain {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let bytes = std::fs::read(root.join(format!("build/lean_launch_{name}.so"))).unwrap();
    let mut c = Chain::with_venues(&bytes, Venue::Amm, &root, false, false);
    let elf = std::fs::read(
        std::env::var_os("DLMM_ELF").expect("set DLMM_ELF to a pinned public fixture"),
    )
    .unwrap();
    assert_eq!(
        format!("{:x}", Sha256::digest(&elf)),
        "d296c6771cec945601027613ca637c1be6721044c5859009d41c453477844c1f"
    );
    c.svm.add_program(DLMM, &elf).unwrap();
    let mut pd = c.account(&PD);
    assert_eq!(&pd.data[45..], elf.as_slice());
    pd.data[4..12].copy_from_slice(&423977638u64.to_le_bytes());
    c.svm.set_account(PD, pd).unwrap();
    c
}
fn round(q: u8, step: u16, fee: u16, locked: bool, cap: u64, kind: Tok) {
    round_allocation(q, step, fee, locked, cap, kind, None, Release::Scheduled)
}
fn round_allocation(
    q: u8,
    step: u16,
    fee: u16,
    locked: bool,
    cap: u64,
    kind: Tok,
    pool: Option<u64>,
    release: Release,
) {
    let immediate = release != Release::Scheduled;
    let mut c = if matches!(release, Release::Quote(_)) {
        chain_for("quote_dlmm")
    } else if immediate {
        chain_for("instant_dlmm")
    } else if pool.is_some() {
        chain_for("split_dlmm")
    } else {
        chain()
    };
    let u = release.configure(&mut c, q);
    let protocol = fee == 77;
    let odd = if fee == 99 { 7u64 } else { 0 };
    let mut p = params(
        &c,
        10 * u,
        20 * u + odd,
        if fee == 30 {
            20 * u
        } else {
            400_000_000_000_000 + odd
        },
        0,
    );
    let proto = if protocol {
        let mut x = make_protocol(&mut c, 60000, None);
        x.tokens = 30_000_000_000_000;
        x.mint_mode = 1;
        p.bps = 6000;
        p.tpool = p.tp * 6 / 10;
        Some(x)
    } else {
        None
    };
    if let Some(tokens) = pool {
        p.tpool = tokens;
    }
    let mut l = prepare_with(&mut c, q, kind, p, proto);
    l.t.fill = 1;
    l.t.lp_lock = if locked { 0 } else { 1 };
    l.t.lp_dest = l.launcher.pubkey();
    let mut ix = sale_ix(&c, &l, cap);
    if immediate {
        wallet_cap::open_now(&c, &mut l, &mut ix);
    }
    ix.accounts.insert(if q == 0 { 8 } else { 10 }, ro(PD));
    if fee == 30 {
        ix.data[304..312].fill(0);
        ix.data.extend(10000u16.to_le_bytes());
    }
    ix.data.extend(step.to_le_bytes());
    ix.data.extend(fee.to_le_bytes());
    let mut bad = ix.clone();
    bad.data.pop();
    assert!(c.send(&[bad], &[&l.kp, &l.launcher]).is_err());
    c.send(&[ix], &[&l.kp, &l.launcher]).expect("announce");
    assert_eq!(c.data(&l.key)[10], 5);
    if immediate {
        wallet_cap::assert_window(&c, &l, c.now());
    } else {
        c.set_time(l.p.start);
    }
    let alice = deposit(&mut c, &l, cap, 10 * u);
    let bob = deposit(&mut c, &l, cap, 10 * u + odd);
    let payer = c.payer.pubkey();

    let wsol = c.ata_addr(&NATIVE_MINT, &l.auth);
    let x = l.mint;
    let y = l.qmint();
    let pool = pda(&[BASE.as_ref(), x.min(y).as_ref(), x.max(y).as_ref()]);
    let rx = pda(&[pool.as_ref(), x.as_ref()]);
    let ry = pda(&[pool.as_ref(), y.as_ref()]);
    let oracle = pda(&[b"oracle", pool.as_ref()]);
    let event = pda(&[b"__event_authority"]);
    let array = |i: i32| {
        pda(&[
            b"bin_array",
            pool.as_ref(),
            &((i.div_euclid(70)) as i64).to_le_bytes(),
        ])
    };
    let mut prep = vec![c.transfer(&payer, &l.auth, 150_000_000)];
    if q == 0 {
        prep.push(Instruction {
            program_id: ATA,
            accounts: vec![
                ws(payer),
                w(wsol),
                ro(l.auth),
                ro(NATIVE_MINT),
                ro(SYSTEM),
                ro(TOKEN),
            ],
            data: vec![1],
        });
    }
    let mut ext = vec![];
    if let Some(pr) = &l.proto {
        let pt = c.ata(&x, &pr.dest);
        let pq = if q == 0 {
            address!("SysvarC1ock11111111111111111111111111111111")
        } else {
            c.ata(&l.qmint(), &pr.dest)
        };
        ext = vec![
            ro(pr.prog),
            ro(pr.pdata),
            w(pr.dest),
            w(pt),
            if q == 0 { ro(pq) } else { w(pq) },
        ];
    }
    let offered = if protocol { 12 * u } else { 19 * u + odd };
    let active =
        ((offered as f64 / p.tpool as f64).ln() / (step as f64 / 10000.).ln_1p()).floor() as i32;
    let position = |i: i32| {
        pda(&[
            b"position",
            pool.as_ref(),
            l.auth.as_ref(),
            &(i - 9).to_le_bytes(),
            &19i32.to_le_bytes(),
        ])
    };
    let (treasury, buyback) = c.fee_accounts(q);
    let fin = |i: i32| Instruction {
        program_id: c.prog,
        accounts: [
            vec![
                w(l.key),
                ws(payer),
                w(l.auth),
                w(l.vault),
                if protocol { w(x) } else { ro(x) },
                ro(l.tprog),
                w(if q == 0 { wsol } else { l.qvault }),
                ro(y),
                ro(TOKEN),
                ro(SYSTEM),
                w(treasury),
                w(buyback),
                ro(DLMM),
                w(pool),
                w(rx),
                w(ry),
                w(oracle),
                ro(event),
                w(position(i)),
                w(array(i - 9)),
                w(array(i + 9)),
                ro(RENT_SYSVAR),
                ro(PD),
            ],
            ext.clone(),
        ]
        .concat(),
        data: [vec![4], i.to_le_bytes().to_vec()].concat(),
    };
    let mut good = prep.clone();
    good.push(fin(active));
    let mut wrong = prep;
    wrong.push(fin(active + 1));
    let err = c.send_v0(&good, &[]).unwrap_err();
    assert!(err.contains(&custom(NOT_NOW)), "{err}");
    if immediate {
        c.set_time(l.p.end - 1);
        let err = c.send_v0(&good, &[]).unwrap_err();
        assert!(err.contains(&custom(NOT_NOW)), "{err}");
    }
    c.set_time(l.p.end);
    if q == 1 && l.qmint() != USDC {
        wallet_cap::reject_quote_changes(&mut c, &l, &good, &[]);
    }
    let before = fee_balances(&c, q);
    let snapshot = c.data(&l.key).to_vec();
    let current = c.account(&PD);
    let mut changed = current.clone();
    changed.data[4..12].copy_from_slice(&423977639u64.to_le_bytes());
    c.svm.set_account(PD, changed).unwrap();
    assert!(c.send_v0(&good, &[]).is_err());
    c.svm.set_account(PD, current).unwrap();
    let err = c.send_v0(&wrong, &[]).unwrap_err();
    assert_eq!(c.data(&l.key), snapshot);
    assert_eq!(c.lamports(&pool), 0);
    assert_eq!(fee_balances(&c, q), before);
    c.send_v0(&good, &[]).expect("finalize DLMM");
    assert!(err.contains(&custom(22)), "{err}");
    let bin = c.data(&array(active));
    let offset = 72 + 144 * active.rem_euclid(70) as usize;
    let price = u128::from_le_bytes(bin[offset..offset + 16].try_into().unwrap());
    eprintln!(
        "DLMM price={price} step={step} q={q} bin={active} finalization {} bytes",
        c.last_size
    );
    assert!(c.last_size <= 1232);
    if let Some(pr) = &l.proto {
        assert_eq!(c.balance(&c.ata_addr(&x, &pr.dest)), pr.tokens);
        assert_eq!(&c.data(&x)[4..36], pr.dest.as_ref());
    }
    assert_eq!(c.balance(&rx), p.tpool - p.tpool % 10);
    assert_eq!(c.balance(&ry), offered - offered % 10);
    assert_eq!(&c.data(&ry)[..32], l.qmint().as_ref());
    assert_eq!(
        fee_balances(&c, q),
        (
            before.0 + u / 2,
            before.1 + u / 2 + if q == 0 { odd } else { 0 }
        )
    );
    assert_eq!(&c.data(&position(active))[40..72], l.auth.as_ref());
    let mut claimed = 0;
    for (user, amount) in [(&alice, 10 * u), (&bob, 10 * u + odd)] {
        let mut claim = claim_ix(&c, &l, user);
        claim.accounts[1] = w(super::wallet_cap::sale_receipt(&c, &l, user, cap));
        wallet_cap::claim_with_freeze(
            &mut c, &l, user, &claim, 0, user.kp.pubkey() == bob.kp.pubkey(),
        );
        let share = tok_of(amount, 20 * u + odd, p.tp);
        assert_eq!(c.balance(&user.tok), share);
        claimed += share;
    }
    assert_eq!(c.balance(&l.vault), p.tp - claimed + p.tpool % 10);
    let who = l.launcher.pubkey();
    let ox = c.ata(&x, &who);
    let oy = c.ata(&y, &who);
    let mut op = Instruction {
        program_id: c.prog,
        accounts: vec![
            w(l.key),
            ro(l.auth),
            ws(who),
            w(pool),
            w(position(active)),
            w(rx),
            w(ry),
            w(ox),
            w(oy),
            ro(x),
            ro(y),
            ro(l.tprog),
            ro(TOKEN),
            ro(address!("MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr")),
            ro(event),
            ro(DLMM),
            w(array(active - 9)),
            w(array(active + 9)),
        ],
        data: vec![12],
    };
    let mut redirect = op.clone();
    redirect.accounts[7] = w(l.vault);
    assert!(c.send(&[redirect], &[&l.launcher]).is_err());
    c.send(&[op.clone()], &[&l.launcher]).expect("claim fees");
    op.data[0] = 13;
    c.svm.warp_to_slot(100);
    c.set_time(l.p.end + 60);
    let result = c.send(&[op], &[&l.launcher]);
    if locked {
        assert!(result.is_err());
        assert_eq!(c.balance(&ry), offered - offered % 10);
    } else {
        result.expect("withdraw");
        assert!(c.balance(&oy) >= offered - 10);
    }
}
#[test]
#[ignore]
fn dlmm_roundtrip() {
    round(0, 100, 100, true, 0, Tok::Spl);
    round(1, 25, 25, false, 10 * unit(1), Tok::T22Meta);
    round(0, 50, 50, false, 10 * unit(0), Tok::Spl);
    round(1, 200, 100, true, 0, Tok::Spl);
    round(0, 100, 77, false, 0, Tok::Spl);
    round(1, 100, 77, true, 0, Tok::T22Meta);
    round(0, 50, 30, true, 10 * unit(0), Tok::Spl);
    round(0, 25, 1000, true, 0, Tok::Spl);
    round(1, 200, 1, true, 0, Tok::Spl);
    round(1, 100, 99, true, 0, Tok::Spl);
    round(0, 25, 99, true, 0, Tok::T22Meta);
}

#[cfg(feature = "scheduled")]
#[test]
#[ignore = "requires the pinned offline DLMM program"]
fn split_bin_settlement() {
    for q in [0, 1] {
        round_allocation(
            q,
            50,
            35,
            false,
            0,
            Tok::Spl,
            Some(100_000_000_000_000),
            Release::Scheduled,
        );
        round_allocation(
            q,
            100,
            77,
            true,
            10 * unit(q),
            Tok::T22Meta,
            Some(1_600_000_000_000_007),
            Release::Scheduled,
        );
        round_allocation(
            q,
            50,
            30,
            true,
            10 * unit(q),
            Tok::Spl,
            Some(5 * unit(q)),
            Release::Scheduled,
        );
    }
}

#[cfg(feature = "scheduled")]
#[test]
#[ignore = "requires the pinned offline DLMM program"]
fn instant_bin_settlement() {
    for q in [0, 1] {
        round_allocation(q, 50, 35, false, 0, Tok::Spl, None, Release::Instant);
        round_allocation(
            q,
            100,
            77,
            true,
            10 * unit(q),
            Tok::T22Meta,
            Some(1_600_000_000_000_007),
            Release::Instant,
        );
        round_allocation(
            q,
            50,
            30,
            true,
            10 * unit(q),
            Tok::Spl,
            Some(5 * unit(q)),
            Release::Instant,
        );
    }
}

#[test]
#[ignore]
fn dlmm_refunds_and_dynamic_cap() {
    for q in [0, 1] {
        for reached in [false, true] {
            let mut c = chain();
            let u = unit(q);
            let p = params(&c, 10 * u, 20 * u, 400_000_000_000_000, 0);
            let mut l = prepare(&mut c, q, Tok::Spl, p);
            l.t.lp_lock = 0;
            l.t.lp_dest = l.launcher.pubkey();
            let mut ix = sale_ix(&c, &l, 10 * u);
            ix.accounts.push(ro(PD));
            ix.data[304..312].fill(0);
            ix.data.extend(200u16.to_le_bytes());
            ix.data.extend(50u16.to_le_bytes());
            ix.data.extend(35u16.to_le_bytes());
            c.send(&[ix], &[&l.kp, &l.launcher]).unwrap();
            c.set_time(p.start);
            let alice = deposit(&mut c, &l, 10 * u, u / 5);
            let extra = super::wallet_cap::credit(&c, &l, &alice, u / 5);
            assert!(c.send(&[extra], &[&alice.kp]).is_err());
            if reached {
                for _ in 0..50 {
                    deposit(&mut c, &l, 10 * u, u / 5);
                }
                let limit = 51 * u / 5 * 2 / 100;
                deposit(&mut c, &l, 10 * u, limit);
            }
            c.set_time(p.end);
            let mut ix = refund_ix(&c, &l, &alice, alice.usdc);
            ix.accounts[1] = w(super::wallet_cap::sale_receipt(&c, &l, &alice, 10 * u));
            if reached {
                assert!(c.send(&[ix.clone()], &[]).is_err());
                c.set_time(p.end + 172800);
            }
            let before = qbal(&c, &l, &alice);
            c.send(&[ix.clone()], &[]).unwrap();
            assert!(qbal(&c, &l, &alice) >= before + u / 5);
            assert!(c.send(&[ix], &[]).is_err());
        }
    }
}

#[cfg(feature = "scheduled")]
#[test]
#[ignore = "requires the pinned offline DLMM program"]
fn quote_mint_bin_settlement() {
    for (release, u) in [
        (Release::Quote(None), unit(1)),
        (Release::Quote(Some(8)), 100_000_000),
    ] {
        round_allocation(1, 50, 35, false, 0, Tok::Spl, None, release);
        round_allocation(
            1,
            100,
            77,
            true,
            10 * u,
            Tok::T22Meta,
            Some(1_600_000_000_000_007),
            release,
        );
        round_allocation(1, 50, 30, true, 10 * u, Tok::Spl, Some(5 * u), release);
    }
}
