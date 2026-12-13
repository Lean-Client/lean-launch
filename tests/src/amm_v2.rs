//! Offline only. The venue is the actual released AMM v2 program with the
//! exact mainnet ProgramData allocation. Nothing here uses a network client.
use super::wallet_cap::{credit, deposit, fee_balances, first, sale_ix, sale_receipt, unit};
use super::wallet_cap::FULL;
use super::*;
use sha2::{Digest, Sha256};

const AMM_V2: Address = address!("E7t84KhzNoYonT5UmzYKPVvW3WJKazj2Q34A1fhiCDJs");
const DATA: Address = address!("2tjHEXtdLZv9uFeTcVSp9wKaMHQr9tCp3fMfP9EJMrYi");
const CLOCK_ID: Address = address!("SysvarC1ock11111111111111111111111111111111");

const AMM_DEVNET: Address = address!("E89Ehoojf4R2fVANATZP1Vt1GmcRXbSdmicY87BfswjC");
const DATA_DEVNET: Address = address!("G3wo6SUd6j9NrabCupyoUakp28L8vCC9TQgDDquNyyNT");

fn ids(dev: bool) -> (Address, Address) {
    if dev {
        (AMM_DEVNET, DATA_DEVNET)
    } else {
        (AMM_V2, DATA)
    }
}

fn venue_chain(capped: bool, dev: bool) -> Chain {
    let (amm_id, pd) = ids(dev);
    let network = if dev { "_devnet" } else { "" };
    assert!(std::env::var_os("FIXTURES").is_none() && std::env::var_os("LOGS").is_none());
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let suffix = if capped { "_capped" } else { "" };
    let bytes =
        std::fs::read(root.join(format!("build/lean_launch_amm_v2{suffix}{network}.so"))).unwrap();
    let mut c = Chain::with_venues(&bytes, Venue::Amm, &root, dev, false);
    let mut elf =
        std::fs::read(root.join(format!("tests/fixtures/lean_amm_v2{network}.so"))).unwrap();
    assert_eq!(elf.len(), 44616);
    assert_eq!(
        format!("{:x}", Sha256::digest(&elf)),
        if dev {
            "2743a223337093ddd076404cb75660448477358ec594899788a81b74e5304719"
        } else {
            "487a7a9b77bdb4a2f12bea1482d107440af0ebce31aad5214338e36756d8e640"
        }
    );
    if !dev {
        elf.resize(89232, 0);
    }
    c.svm.add_program(amm_id, &elf).unwrap();
    assert_eq!(c.data(&pd).len(), 45 + elf.len());
    c
}

fn ata_ix(payer: Address, mint: Address, owner: Address, token: Address) -> Instruction {
    let k = Address::find_program_address(&[owner.as_ref(), token.as_ref(), mint.as_ref()], &ATA).0;
    Instruction {
        program_id: ATA,
        accounts: vec![ws(payer), w(k), ro(owner), ro(mint), ro(SYSTEM), ro(token)],
        data: vec![1],
    }
}

fn exercise(capped: bool, locked: bool, kind: Tok, protocol: bool, dev: bool) {
    lifecycle(capped, locked, kind, protocol, dev, 0, false)
}

fn lifecycle(
    capped: bool,
    locked: bool,
    kind: Tok,
    protocol: bool,
    dev: bool,
    q: u8,
    strict: bool,
) {
    let u = unit(q);
    let (amm_id, pd) = ids(dev);
    let mut c = venue_chain(capped, dev);
    let mut p = params(&c, u, 20 * u, 400_000_000_000_000, 0);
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
    let mut l = prepare_with(&mut c, q, kind, p, proto);
    let cap = if capped { 12 * u } else { 0 };
    l.t.lp_lock = if locked { 0 } else { 1 };
    l.t.lp_dest = l.launcher.pubkey();
    l.t.fill = u8::from(strict);
    let ix = sale_ix(&c, &l, cap);
    for (offset, value) in [(197, 2), (198, 1)] {
        let mut invalid = ix.clone();
        invalid.data[offset] = value;
        assert!(c.send(&[invalid], &[&l.kp, &l.launcher]).is_err());
    }
    let mut small = ix.clone();
    small.data[18..26].copy_from_slice(&1u64.to_le_bytes());
    assert!(c.send(&[small], &[&l.kp, &l.launcher]).is_err());
    c.send(&[ix], &[&l.kp, &l.launcher]).expect("announce");
    assert_eq!(c.data(&l.key)[10], 4);
    c.set_time(l.p.start);
    let alice = deposit(&mut c, &l, cap, 12 * u);
    if capped {
        let extra = credit(&c, &l, &alice, u);
        assert!(c
            .send(&[extra], &[&alice.kp])
            .unwrap_err()
            .contains("Custom(23)"));
    }
    let paid_b = if strict { 8 * u } else { 11 * u };
    let raised = 12 * u + paid_b;
    let mut bob = contributor(&mut c, &l);
    if capped {
        first(&mut c, &l, &bob, 11 * u, paid_b);
    } else {
        contribute(&mut c, &l, &mut bob, 11 * u).unwrap();
    }
    assert_eq!(purse(&c, &l), raised);
    if strict {
        let mut late = contributor(&mut c, &l);
        if capped {
            let ix = credit(&c, &l, &bob, u);
            let err = c.send(&[ix], &[&bob.kp]).unwrap_err();
            assert!(err.contains(&custom(FULL)), "{err}");
        } else {
            assert!(contribute(&mut c, &l, &mut late, u)
                .unwrap_err()
                .contains(&custom(FULL)));
        }
    }
    c.set_time(l.p.end - 1);

    let payer = c.payer.pubkey();
    let pool = Keypair::new();
    let pos = Keypair::new();
    let nft = Keypair::new();
    let wsol = Keypair::new();
    let (auth, bump) = Address::find_program_address(&[b"auth", pool.pubkey().as_ref()], &amm_id);
    let mut prep = vec![
        c.create_account(&payer, &pool.pubkey(), 1024, &amm_id),
        c.create_account(&payer, &pos.pubkey(), 320, &amm_id),
        c.create_account(&payer, &nft.pubkey(), 82, &TOKEN),
        Instruction {
            program_id: TOKEN,
            accounts: vec![w(nft.pubkey())],
            data: [vec![20, 0], auth.as_ref().to_vec(), vec![0]].concat(),
        },
        c.create_account(&payer, &wsol.pubkey(), 165, &TOKEN),
        Instruction {
            program_id: TOKEN,
            accounts: vec![w(wsol.pubkey()), ro(l.qmint())],
            data: [vec![18], l.auth.as_ref().to_vec()].concat(),
        },
        ata_ix(payer, nft.pubkey(), l.auth, TOKEN),
        ata_ix(payer, nft.pubkey(), l.t.lp_dest, TOKEN),
    ];
    if q == 1 {
        prep.drain(4..6);
        if let Some(x) = &l.proto {
            prep.push(ata_ix(payer, l.mint, x.dest, l.tprog));
            prep.push(ata_ix(payer, USDC, x.dest, TOKEN));
            prep.push(ata_ix(payer, l.mint, auth, l.tprog));
        }
    }
    c.send_v0(&prep, &[&pool, &pos, &nft, &wsol])
        .expect("prepare fresh v2 accounts");
    let prep_size = c.last_size;
    let va = c.ata_addr(&l.mint, &auth);
    let vb = c.ata_addr(&l.qmint(), &auth);
    let own = c.ata_addr(&nft.pubkey(), &l.auth);
    let out = c.ata_addr(&nft.pubkey(), &l.t.lp_dest);
    let mut accounts = vec![
        w(l.key),
        ws(payer),
        w(l.auth),
        w(l.vault),
        if protocol { w(l.mint) } else { ro(l.mint) },
        ro(l.tprog),
        w(if q == 0 { wsol.pubkey() } else { l.qvault }),
        ro(l.qmint()),
        ro(TOKEN),
        ro(SYSTEM),
        w(if q == 0 { c.treasury } else { TREASURY_USDC }),
        w(if q == 0 { c.buyback } else { BUYBACK_USDC }),
        ro(amm_id),
        ws(pool.pubkey()),
        ro(auth),
        w(va),
        w(vb),
        ws(pos.pubkey()),
        w(nft.pubkey()),
        w(own),
        ro(l.t.lp_dest),
        w(out),
        ro(pd),
        ro(CLOCK_ID),
    ];
    if let Some(x) = &l.proto {
        accounts.extend([
            ro(x.prog),
            ro(x.pdata),
            w(x.dest),
            w(c.ata_addr(&l.mint, &x.dest)),
            if q == 0 {
                ro(RENT_SYSVAR)
            } else {
                w(c.ata_addr(&USDC, &x.dest))
            },
        ]);
    }
    let mut finish = vec![
        ata_ix(payer, l.mint, auth, l.tprog),
        ata_ix(payer, l.qmint(), auth, TOKEN),
    ];
    if let Some(x) = &l.proto {
        if q == 0 {
            finish.push(ata_ix(payer, l.mint, x.dest, l.tprog));
        } else {
            finish.remove(0);
        }
    }
    finish.push(Instruction {
        program_id: c.prog,
        accounts,
        data: vec![4, bump],
    });
    let (t0, b0) = fee_balances(&c, q);
    let va0 = c.lamports(&va);
    if !dev {
        let before = c.data(&l.key).to_vec();
        let err = c
            .send_v0(&finish, &[&pool, &pos])
            .expect_err("one second early");
        assert!(err.contains(&custom(NOT_NOW)), "{err}");
        assert_eq!(before, c.data(&l.key));
        assert_eq!(fee_balances(&c, q), (t0, b0));
        assert_eq!(purse(&c, &l), raised);
    }
    c.set_time(l.p.end);
    for slot in [10, 11, 12, 20, 22] {
        let mut bad = finish.clone();
        bad.last_mut().unwrap().accounts[slot] = ro(Address::new_unique());
        let err = c
            .send_v0(&bad, &[&pool, &pos])
            .expect_err("wrong fee, venue, destination or program data");
        assert!(err.contains("InstructionError"), "{err}");
        assert_eq!(st(&c, &l), 1);
        assert_eq!(purse(&c, &l), raised);
        assert_eq!(c.lamports(&va), va0);
        assert_eq!(c.lamports(&vb), 0);
    }
    let pd_good = c.account(&pd);
    for i in 0..4 {
        let mut bad = pd_good.clone();
        let mut tx = finish.clone();
        match i {
            0 => bad.data[45 + 100] ^= 1,
            1 => *bad.data.last_mut().unwrap() ^= 1,
            2 => bad.data[4..12].copy_from_slice(&c.svm.get_sysvar::<Clock>().slot.to_le_bytes()),
            _ => tx.last_mut().unwrap().data[1] ^= 1,
        }
        c.svm.set_account(pd, bad).unwrap();
        let err = c
            .send_v0(&tx, &[&pool, &pos])
            .expect_err("wrong code, padding, same-slot upgrade, or pool bump");
        if i < 2 {
            assert!(err.contains("Custom(18)"), "{err}");
        }
        assert_eq!(st(&c, &l), 1);
        assert_eq!(purse(&c, &l), raised);
        assert_eq!(c.lamports(&va), va0);
        assert_eq!(c.lamports(&vb), 0);
        if q == 0 {
            assert_eq!(c.balance(&wsol.pubkey()), 0);
        }
        assert_eq!(c.balance(&own), 0);
        assert_eq!(fee_balances(&c, q).0, t0);
        assert_eq!(fee_balances(&c, q).1, b0);
        c.svm.set_account(pd, pd_good.clone()).unwrap();
    }
    let protocol_before = l.proto.as_ref().map(|x| c.lamports(&x.dest));
    c.send_v0(&finish, &[&pool, &pos])
        .expect("create, fund and deliver initial position");
    println!("devnet={dev} q={q} strict={strict} cap={capped} locked={locked} token={kind:?} protocol={protocol} prepare={prep_size} B finalize={} B {} CU",c.last_size,c.last_cu);
    let state = c.data(&l.key);
    assert_eq!(st(&c, &l), 2);
    if q == 0 {
        assert_eq!(&state[80..112], pos.pubkey().as_ref());
    } else {
        assert_eq!(&state[80..112], l.qvault.as_ref());
        assert_eq!(&state[676..708], pos.pubkey().as_ref());
    }
    assert_eq!(&state[320..352], pool.pubkey().as_ref());
    assert_eq!(&state[712..744], nft.pubkey().as_ref());
    assert_eq!(c.u64_at(&l.key, 272), 20 * u);
    assert_eq!(purse(&c, &l), raised - 20 * u);
    assert_eq!(fee_balances(&c, q).0 - t0, u / 2);
    assert_eq!(fee_balances(&c, q).1 - b0, u / 2);
    assert_eq!(c.balance(&va), p.tpool);
    assert_eq!(c.balance(&vb), if protocol { 12 * u } else { 19 * u });
    assert_eq!(c.balance(&l.vault), p.tp);
    assert_eq!(c.lamports(&own), 0);
    assert_eq!(c.balance(&out), 1);
    assert_eq!(c.u64_at(&nft.pubkey(), 36), 1);
    let d = c.data(&pool.pubkey());
    assert_eq!(&d[..8], b"LEANAMM2");
    assert_eq!(&d[192..208], &[0; 16]);
    assert_eq!(c.u64_at(&pool.pubkey(), 288), 10_000_000);
    let liq = c.u64_at(&pool.pubkey(), 208);
    assert!(liq >= 1000);
    assert_eq!(c.u64_at(&pool.pubkey(), 216), if locked { liq } else { 0 });
    assert_eq!(c.u64_at(&pos.pubkey(), 80), if locked { liq } else { 0 });
    assert_eq!(c.u64_at(&pos.pubkey(), 72), if locked { 0 } else { liq });
    if let Some(x) = &l.proto {
        if q == 0 {
            assert_eq!(c.lamports(&x.dest) - protocol_before.unwrap(), 7 * u);
        } else {
            assert_eq!(c.balance(&c.ata_addr(&USDC, &x.dest)), 7 * u);
        }
        assert_eq!(c.balance(&c.ata_addr(&l.mint, &x.dest)), x.tokens);
        assert_eq!(&c.data(&l.mint)[4..36], x.dest.as_ref());
    }
    assert!(c.send_v0(&finish, &[&pool, &pos]).is_err());
    for (user, amount) in [(&alice, 12 * u), (&bob, paid_b)] {
        let mut claim = claim_ix(&c, &l, user);
        let receipt = sale_receipt(&c, &l, user, cap);
        claim.accounts[1] = w(receipt);
        let paid = qbal(&c, &l, user);
        let rent = c.lamports(&receipt);
        c.send(&[claim], &[]).unwrap();
        assert_eq!(c.balance(&user.tok), tok_of(amount, raised, p.tp));
        assert_eq!(
            qbal(&c, &l, user) - paid,
            (if q == 0 { rent } else { 0 }) + back_of(amount, raised, 20 * u)
        );
    }
    assert_eq!(c.u64_at(&l.key, 264), 0);
    // Exercise the venue's real withdrawal branch with the delivered NFT.
    let dst_q = c.ata(&l.qmint(), &l.launcher.pubkey());
    let mut data = vec![0u8; 27];
    data[0] = 2;
    data[1..9].copy_from_slice(&(liq / 2).to_le_bytes());
    let rem = Instruction {
        program_id: amm_id,
        accounts: vec![
            rs(l.launcher.pubkey()),
            w(pool.pubkey()),
            ro(auth),
            w(pos.pubkey()),
            ro(out),
            ro(l.mint),
            ro(l.qmint()),
            w(va),
            w(vb),
            w(l.launcher_tok),
            w(dst_q),
            ro(l.tprog),
            ro(TOKEN),
        ],
        data,
    };
    if locked {
        let err = c.send(&[rem], &[&l.launcher]).unwrap_err();
        assert!(err.contains("Custom(8)"), "{err}");
        assert_eq!(c.balance(&va), p.tpool);
    } else {
        c.send(&[rem], &[&l.launcher]).unwrap();
        assert!(c.balance(&va) < p.tpool);
        assert!(c.balance(&dst_q) > 0);
    }
}

#[test]
#[ignore = "requires local venue and launch ELFs"]
fn scheduled_quotes() {
    for q in 0..=1 {
        for capped in [false, true] {
            for strict in [false, true] {
                for kind in [Tok::Spl, Tok::T22Meta] {
                    lifecycle(capped, !strict, kind, false, false, q, strict);
                }
                lifecycle(capped, true, Tok::T22Meta, true, false, q, strict);
            }
        }
    }
}

#[test]
#[ignore = "requires local venue and launch ELFs"]
fn regular() {
    exercise(false, true, Tok::Spl, false, false);
    exercise(false, false, Tok::T22Meta, false, false);
}

#[test]
#[ignore = "requires local venue and launch ELFs"]
fn limited() {
    exercise(true, true, Tok::T22Meta, false, false);
    exercise(true, false, Tok::Spl, false, false);
}

#[test]
#[ignore = "requires local venue and launch ELFs"]
fn handover() {
    exercise(true, true, Tok::Spl, true, false);
}

#[test]
#[ignore = "requires local devnet venue and launch ELFs"]
fn devnet() {
    exercise(false, true, Tok::Spl, false, true);
    exercise(true, true, Tok::Spl, false, true);
    exercise(true, false, Tok::T22Meta, false, true);
}

#[test]
#[ignore = "requires local venue and launch ELFs"]
fn permissionless_refund() {
    for (dev, q) in [(true, 0), (false, 0), (false, 1)] {
        let u = unit(q);
        for capped in [true, false] {
            for missed in [true, false] {
                let mut c = venue_chain(capped, dev);
                let p = params(
                    &c,
                    if missed { 3 * u } else { u },
                    6 * u,
                    400_000_000_000_000,
                    0,
                );
                let mut l = prepare_with(&mut c, q, Tok::Spl, p, None);
                l.t.lp_lock = 0;
                l.t.lp_dest = l.launcher.pubkey();
                let cap = if capped { 3 * u } else { 0 };
                let announce = sale_ix(&c, &l, cap);
                c.send(&[announce], &[&l.kp, &l.launcher]).unwrap();
                c.set_time(l.p.start);
                let a = deposit(&mut c, &l, cap, 2 * u);
                let receipt = sale_receipt(&c, &l, &a, cap);
                let mut refund = refund_ix(&c, &l, &a, a.usdc);
                refund.accounts[1] = w(receipt);
                let before = qbal(&c, &l, &a);
                let rent = c.lamports(&receipt);
                c.set_time(l.p.end + 1);
                if !missed {
                    // No settlement, e.g. a pinned AMM upgrade invalidated the offer.
                    assert!(c.send(&[refund.clone()], &[]).is_err());
                    c.set_time(c.u64_at(&l.key, 200));
                }
                c.send(&[refund.clone()], &[]).unwrap();
                assert_eq!(
                    qbal(&c, &l, &a) - before,
                    2 * u + if q == 0 { rent } else { 0 }
                );
                assert!(c.send(&[refund], &[]).is_err());
                reclaim(&mut c, &l).unwrap();
                assert_eq!(c.balance(&l.launcher_tok), l.supply());
                assert_eq!(c.balance(&l.vault), 0);
                assert_eq!(purse(&c, &l), 0);
            }
        }
    }
}
