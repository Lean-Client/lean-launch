//! Exercise the token-only release on the pinned venue programs. The local
//! USDC accounts and lookup table remain in place for the negative controls.
use super::*;

fn chain(venue: &str) -> Chain {
    load_venue(venue, &format!("quote_{venue}"))
}

fn immediate(c: &Chain, l: &mut Launch, venue: &str, cap: u64) -> Instruction {
    let mut ix = announce_data(c, l, venue, cap, false);
    open_now(c, l, &mut ix);
    ix
}

fn assert_binding(c: &Chain, l: &Launch) {
    let state = c.data(&l.key);
    assert_eq!(state.len(), 744);
    assert_eq!(state[13], c.data(&l.qmint())[44]);
    assert_eq!(&state[80..112], l.qvault.as_ref());
    let vault = c.data(&l.qvault);
    assert_eq!(&vault[..32], l.qmint().as_ref());
    assert_eq!(&vault[32..64], l.auth.as_ref());
}

#[test]
#[ignore = "requires offline venue ELFs"]
fn quote_mint_external_settlement() {
    for venue in ["cpmm", "damm"] {
        for decimals in [None, Some(8)] {
            let mut c = chain(venue);
            let u = Release::Quote(decimals).configure(&mut c, 1);
            for (cap, pool, paid) in [
                (0, PRESALE * 19 / 20, 11 * u),
                (12 * u, PRESALE / 4, 8 * u),
                // Both receipts individually round down to zero excess.
                (0, PRESALE / 4, 8 * u + 1),
            ] {
                let mut l = sale(&mut c, 1, pool, 0);
                l.p.soft = 10 * u;
                l.p.hard = 20 * u;
                l.t.fill = u8::from(cap > 0);
                let ix = immediate(&c, &mut l, venue, cap);
                c.send(&[ix], &[&l.kp, &l.launcher]).expect("announce");
                assert_binding(&c, &l);
                let a = deposit(&mut c, &l, cap, 12 * u);
                let b = deposit(&mut c, &l, cap, paid);
                c.set_time(l.p.end);
                if decimals.is_some() {
                    for bad in [Bad::QuoteMint, Bad::QuoteVault, Bad::Treasury, Bad::Buyback] {
                        let before = c.data(&l.key);
                        let fees = fee_balances(&c, 1);
                        let err = finalize(
                            &mut c,
                            &l,
                            &FinOpts {
                                bad,
                                ..Default::default()
                            },
                        )
                        .unwrap_err();
                        assert!(err.contains("InstructionError"), "{venue}: {bad:?} {err}");
                        assert_eq!(c.data(&l.key), before);
                        assert_eq!(purse(&c, &l), 12 * u + paid);
                        assert_eq!(fee_balances(&c, 1), fees);
                    }
                }
                finish(&mut c, &l, cap, &a, 12 * u, &b, paid);
                let pool = pool_of(&c, &l);
                assert_eq!(&c.data(&pool.vault_q)[..32], l.qmint().as_ref());
                if decimals.is_some() {
                    assert_eq!(c.balance(&TREASURY_USDC), 0);
                    assert_eq!(c.balance(&BUYBACK_USDC), 0);
                }
                println!("{venue}: {decimals:?} cap={cap} settled");
            }
        }
    }
}

#[track_caller]
fn reject_start(c: &mut Chain, l: &Launch, ix: Instruction) {
    let before = c.account(&l.key);
    let err = c
        .send(&[ix], &[&l.kp, &l.launcher])
        .expect_err("invalid Announce");
    assert!(err.contains("InstructionError"), "{err}");
    assert_eq!(c.account(&l.key), before);
    assert_eq!(c.balance(&l.launcher_tok), l.supply());
    assert_eq!(c.balance(&l.vault), 0);
}

#[test]
#[ignore = "requires offline venue and instant ELFs"]
fn quote_mint_release_isolation() {
    for venue in VENUES {
        let mut old = load_venue(venue, &format!("instant_{venue}"));
        old.custom_quote(6, false);
        let mut l = sale(&mut old, 1, PRESALE / 4, 0);
        let ix = immediate(&old, &mut l, venue, 0);
        reject(&mut old, &[ix], &[&l.kp, &l.launcher], &custom(WRONG_QUOTE));

        let mut c = chain(venue);
        let mut l = sale(&mut c, 0, PRESALE / 4, 0);
        let ix = immediate(&c, &mut l, venue, 0);
        reject_start(&mut c, &l, ix);

        // The new program must keep the one-USDC minimum for genuine USDC.
        let mut l = sale(&mut c, 1, PRESALE / 4, 0);
        let ix = immediate(&c, &mut l, venue, 0);
        c.send(&[ix], &[&l.kp, &l.launcher]).unwrap();
        let mut user = contributor(&mut c, &l);
        let err = contribute(&mut c, &l, &mut user, unit(1) - 1).unwrap_err();
        assert!(err.contains(&custom(TOO_SMALL)), "{err}");
        contribute(&mut c, &l, &mut user, unit(1)).unwrap();
    }
}

#[test]
#[ignore = "requires offline venue ELFs"]
fn quote_mint_admission() {
    for venue in VENUES {
        let mut c = chain(venue);
        c.custom_quote(8, true);
        let mut l = sale(&mut c, 1, PRESALE / 4, 0);
        let ix = immediate(&c, &mut l, venue, 0);
        let extension_mint = Address::new_unique();
        c.put_mint(&extension_mint, &TOKEN_2022, 8, None, None, 0);
        for mint in [NATIVE_MINT, l.mint, extension_mint] {
            if mint == extension_mint && venue == "creator" {
                continue; // Plain Token-2022 is covered separately on venue 4.
            }
            let mut wrong = ix.clone();
            wrong.accounts[8] = w(c.token_account(&mint, &l.auth));
            wrong.accounts[9] = ro(mint);
            reject_start(&mut c, &l, wrong);
        }

        let alt = c.token_account(&l.qmint(), &l.launcher.pubkey());
        let surplus = c.token_account(&l.qmint(), &l.auth);
        c.mint_to(&l.qmint(), &surplus, 1);
        for (slot, key) in [(8, alt), (8, surplus), (9, USDC)] {
            let mut wrong = ix.clone();
            wrong.accounts[slot].pubkey = key;
            reject_start(&mut c, &l, wrong);
        }

        // Preserve the original mint/vault keys and corrupt one field only.
        // The fixture intentionally includes states SPL won't create itself.
        for (key, offset, value) in [
            (l.qmint(), 45, 0), // not initialized
            (l.qmint(), 0, 2),  // invalid mint authority COption
            (l.qmint(), 46, 2), // invalid freeze authority COption
            (l.qvault, 72, 1),  // delegate
            (l.qvault, 129, 1), // close authority
            (l.qvault, 108, 2), // frozen
            (l.qvault, 109, 1), // native reserve
        ] {
            let original = c.account(&key);
            let mut modified = original.clone();
            modified.data[offset] = value;
            c.svm.set_account(key, modified).unwrap();
            reject_start(&mut c, &l, ix.clone());
            c.svm.set_account(key, original).unwrap();
        }
        c.send(&[ix], &[&l.kp, &l.launcher]).unwrap();
        assert_binding(&c, &l);
    }
}

#[test]
#[ignore = "requires offline venue ELFs"]
fn quote_mint_refunds() {
    for venue in VENUES {
        let mut c = chain(venue);
        // A non-USDC mint may itself have six decimals.
        for decimals in [0, 6, 8, 18] {
            c.custom_quote(decimals, true);
            let mut l = sale(&mut c, 1, PRESALE / 4, 0);
            let ix = immediate(&c, &mut l, venue, 0);
            c.send(&[ix], &[&l.kp, &l.launcher]).unwrap();
            assert_binding(&c, &l);
            let a = deposit(&mut c, &l, 0, 1);
            let credit = contribute_ix(&c, &l, &a, 42);
            let alt = c.token_account(&l.qmint(), &l.auth);
            let diverted = c.token_account(&l.qmint(), &l.launcher.pubkey());
            c.mint_to(&l.qmint(), &diverted, 42);
            for (slot, key, code) in [
                (4, alt, BAD_VAULT),
                (5, USDC, WRONG_QUOTE),
                (3, diverted, WRONG_DEST),
            ] {
                let mut wrong = credit.clone();
                wrong.accounts[slot].pubkey = key;
                reject(&mut c, &[wrong], &[&a.kp], &custom(code));
            }
            // The deposit has no explicit PDA account. Check it still
            // validates the vault's SPL authority and the saved decimals.
            for (key, offset, code) in [(l.qvault, 32, BAD_VAULT), (l.qmint(), 44, WRONG_QUOTE)] {
                let original = c.account(&key);
                let mut modified = original.clone();
                modified.data[offset] ^= 1;
                c.svm.set_account(key, modified).unwrap();
                reject(&mut c, &[credit.clone()], &[&a.kp], &custom(code));
                c.svm.set_account(key, original).unwrap();
            }
            c.send(&[credit], &[&a.kp]).unwrap();
            totals(&c, &l, 43, 1);
            let before = qbal(&c, &l, &a);
            let sol = c.lamports(&a.kp.pubkey());
            let receipt = a.receipt.pubkey();
            c.set_time(l.p.end);
            let refund = refund_ix(&c, &l, &a, a.usdc);
            c.mint_to(&l.qmint(), &alt, 43);
            for (slot, key, code) in [
                (4, alt, BAD_VAULT),
                (5, USDC, WRONG_QUOTE),
                (3, diverted, WRONG_DEST),
            ] {
                let mut wrong = refund.clone();
                wrong.accounts[slot].pubkey = key;
                reject(&mut c, &[wrong], &[], &custom(code));
            }
            for acct in [a.usdc, l.qvault] {
                c.freeze(&acct, true).unwrap();
                assert!(c
                    .send(&[refund.clone()], &[])
                    .unwrap_err()
                    .contains("InstructionError"));
                assert_eq!(purse(&c, &l), 43);
                assert_eq!(c.lamports(&receipt), rent(RECEIPT_SIZE));
                c.freeze(&acct, false).unwrap();
            }
            c.send(&[refund.clone()], &[]).unwrap();
            assert_payment(&c, &l, &a, before, sol, 43, receipt);
            assert!(c.send(&[refund], &[]).is_err());
            assert_eq!(purse(&c, &l), 0);
            assert_eq!(fee_balances(&c, 1), (0, 0));
            reclaim(&mut c, &l).unwrap();
            assert_eq!(c.balance(&l.launcher_tok), l.supply());
        }
    }
}

#[test]
#[ignore = "requires offline venue ELFs"]
fn quote_mint_minimums() {
    for venue in VENUES {
        let mut c = chain(venue);
        c.custom_quote(0, false);
        let mut l = sale(&mut c, 1, PRESALE / 4, 0);
        let floor: u64 = if venue == "dlmm" { 900_000 } else { 100 };
        l.p.soft = (floor * 10_000).div_ceil(l.p.bps);
        let ix = immediate(&c, &mut l, venue, 1);
        let mut low = ix.clone();
        low.data[18..26].copy_from_slice(&(l.p.soft - 1).to_le_bytes());
        reject_start(&mut c, &l, low);
        c.send(&[ix], &[&l.kp, &l.launcher])
            .expect("inclusive pool floor");
        let user = deposit(&mut c, &l, 1, 1);
        let extra = credit(&c, &l, &user, 1);
        reject(&mut c, &[extra], &[&user.kp], &custom(CAP));
        if matches!(venue, "creator" | "dlmm") {
            let mut l = sale(&mut c, 1, PRESALE / 4, 0);
            let opening = l.p.soft / 50;
            let mut ix = announce_data(&c, &l, venue, opening, true);
            open_now(&c, &mut l, &mut ix);
            c.send(&[ix], &[&l.kp, &l.launcher]).unwrap();
            assert_cap(&c, &l, opening);
            let user = deposit(&mut c, &l, opening, opening);
            let extra = credit(&c, &l, &user, 1);
            reject(&mut c, &[extra], &[&user.kp], &custom(CAP));
        }
    }
}

#[test]
#[ignore = "requires offline venue ELFs"]
fn quote_mint_fee_custody() {
    for venue in ["cpmm", "damm"] {
        let mut c = chain(venue);
        c.custom_quote(8, true);
        let mut l = sale(&mut c, 1, PRESALE / 4, 0);
        let ix = immediate(&c, &mut l, venue, 0);
        c.send(&[ix], &[&l.kp, &l.launcher]).unwrap();
        let raised = l.p.hard;
        let a = deposit(&mut c, &l, 0, raised / 2);
        let b = deposit(&mut c, &l, 0, raised / 2);
        c.set_time(l.p.end);
        let (treasury, buyback) = c.fee_accounts(1);
        for address in [treasury, buyback] {
            for (offset, value) in [(72, 1), (129, 1), (108, 2)] {
                let original = c.account(&address);
                let mut bad = original.clone();
                bad.data[offset] = value;
                c.svm.set_account(address, bad).unwrap();
                let err = finalize(&mut c, &l, &FinOpts::default()).unwrap_err();
                assert!(
                    err.contains(&custom(if offset == 108 {
                        WRONG_QUOTE
                    } else {
                        BAD_VAULT
                    })),
                    "{err}"
                );
                assert_eq!(fee_balances(&c, 1), (0, 0));
                assert_eq!(purse(&c, &l), raised);
                c.svm.set_account(address, original).unwrap();
            }
        }
        finish(&mut c, &l, 0, &a, raised / 2, &b, raised / 2);
    }
}
