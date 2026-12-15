//! Venue 4 with transfer hooks and/or transfer fees on the raise mint.
//! LiteSVM executes the pinned AMM, SPL Token-2022 and the real test hook.
use super::*;
use solana_message::{v1, VersionedMessage};
use solana_transaction::versioned::VersionedTransaction;
use wallet_cap::{seed, seeded};

const U: u64 = 100_000_000;
const TAX: u64 = 1_000;
const HARD: u64 = 20 * U;
const CAP: u64 = 12 * U;

fn chain() -> Chain {
    load_program("extended_quote_creator", false, true)
}

/// Same fixed lookup table as the previous release. Use the v1 wire format
/// with explicit limits when both hooks no longer fit the 1,232-byte packet.
fn send(c: &mut Chain, ixs: &[Instruction], keys: &[&Keypair]) -> Result<(), String> {
    match c.send_v0(ixs, keys) {
        Err(err) if err.ends_with("over 1232") => (),
        result => return result,
    }
    let config = v1::TransactionConfig::empty()
        .with_compute_unit_limit(1_400_000)
        .with_loaded_accounts_data_size_limit(64 * 1024 * 1024)
        .with_heap_size(256 * 1024);
    let msg = v1::Message::try_compile_with_config(
        &c.payer.pubkey(),
        ixs,
        c.svm.latest_blockhash(),
        config,
    )
    .unwrap();
    let mut signers = vec![&c.payer];
    signers.extend_from_slice(keys);
    let tx = VersionedTransaction::try_new(VersionedMessage::V1(msg), &signers).unwrap();
    c.last_size = tx.message.serialize().len() + 64 * tx.signatures.len();
    assert!(c.last_size <= v1::MAX_TRANSACTION_SIZE);
    match c.svm.send_transaction(tx) {
        Ok(meta) => {
            c.last_cu = meta.compute_units_consumed;
            Ok(())
        }
        Err(err) => Err(format!("{:?}", err.err)),
    }
}

/// Require a program rejection and atomic rollback, including any successful
/// transfers or hook calls preceding the failure.
#[track_caller]
fn reject(c: &mut Chain, ixs: &[Instruction], keys: &[&Keypair]) -> String {
    let before: Vec<_> = ixs
        .iter()
        .flat_map(|ix| &ix.accounts)
        .filter(|m| m.is_writable && m.pubkey != c.payer.pubkey())
        .map(|m| (m.pubkey, c.account(&m.pubkey)))
        .collect();
    let err = send(c, ixs, keys).expect_err("instruction unexpectedly passed");
    assert!(err.contains("InstructionError"), "{err}");
    for (key, prior) in before {
        assert!(c.account(&key) == prior, "rollback mismatch");
    }
    err
}

/// The creator keeps mint, freeze, hook-update and fee authorities. The
/// hook increments a counter, records gross transfers, and refuses 13.
fn install_quote(c: &mut Chain, hooked: bool, taxed: bool) -> Vec<AccountMeta> {
    let hook = Address::new_unique();
    let pk = c.payer.pubkey();
    let mut ext = vec![];
    if hooked {
        ext.push((
            68,
            [vec![36, 0], pk.as_ref().to_vec(), hook.as_ref().to_vec()].concat(),
        ));
    }
    if taxed {
        ext.push((
            112,
            [
                vec![26, 0, 1],
                pk.as_ref().to_vec(),
                vec![1],
                pk.as_ref().to_vec(),
                100u16.to_le_bytes().to_vec(),
                TAX.to_le_bytes().to_vec(),
            ]
            .concat(),
        ));
    }
    c.initialize_quote_2022(hooked && taxed, ext);
    let mint = c.quote_mint;
    assert_eq!(&c.data(&mint)[4..36], pk.as_ref());
    assert_eq!(&c.data(&mint)[50..82], c.freezer.pubkey().as_ref());
    if hooked {
        install_hook(c, hook, mint)
    } else {
        vec![]
    }
}

fn withheld(c: &Chain, key: Address) -> u64 {
    let data = c.data(&key);
    let mut at = 166;
    while at + 4 <= data.len() {
        let tag = u16::from_le_bytes(data[at..at + 2].try_into().unwrap());
        let size = u16::from_le_bytes(data[at + 2..at + 4].try_into().unwrap()) as usize;
        if tag == 2 {
            assert_eq!(size, 8);
            return c.u64_at(&key, at + 4);
        }
        at += 4 + size;
    }
    0
}

fn user(c: &mut Chain, l: &Launch) -> Contrib {
    let kp = c.wallet();
    let usdc = c.ata(&l.qmint(), &kp.pubkey());
    c.mint_to(&l.qmint(), &usdc, 100 * U);
    let tok = c.ata(&l.mint, &kp.pubkey());
    Contrib {
        kp,
        usdc,
        tok,
        receipt: Keypair::new(),
        opened: false,
    }
}

fn payment(
    c: &Chain,
    l: &Launch,
    u: &Contrib,
    gross: u64,
    min_net: u64,
    q: &[AccountMeta],
) -> Instruction {
    let mut ix = credit(c, l, u, gross);
    ix.data.extend_from_slice(&min_net.to_le_bytes());
    ix.accounts.extend_from_slice(q);
    ix
}

fn pay(c: &mut Chain, l: &Launch, u: &Contrib, gross: u64, net: u64, q: &[AccountMeta]) {
    let before = c.balance(&u.usdc);
    let vault = purse(c, l);
    let receipt = sale_receipt(c, l, u, CAP);
    let old = c.u64_at(&receipt, 72);
    let mut ixs = vec![];
    if old == 0 {
        ixs.push(seeded(c, u.kp.pubkey(), seed(l.key), true));
    }
    ixs.push(payment(c, l, u, gross, net, q));
    send(c, &ixs, &[&u.kp]).expect("net deposit");
    assert_eq!(before - c.balance(&u.usdc), gross);
    assert_eq!(purse(c, l), vault + net);
    assert_eq!(c.u64_at(&receipt, 72), old + net);
    assert_eq!(c.u64_at(&l.key, 256), vault + net);
}

fn start(
    c: &mut Chain,
    strict: bool,
    protocol: bool,
    sold_hook: bool,
) -> (Launch, Vec<AccountMeta>) {
    let mut p = params(c, U, HARD, 400_000_000_000_000, 0);
    p.tpool = 150_000_000_000_007;
    let proto = protocol.then(|| {
        let mut x = make_protocol(c, 60000, None);
        x.tokens = 30_000_000_000_000;
        x.mint_mode = 1;
        p.bps = 6000;
        x
    });
    let mut gross = p;
    let hook = Address::new_unique();
    let kind = if sold_hook {
        gross.tteam += TAX;
        Tok::T22Hook(hook)
    } else {
        Tok::Spl
    };
    let mut l = prepare_with(c, 1, kind, gross, proto);
    l.p = p;
    l.t.fill = u8::from(strict);
    l.t.lp_lock = 0;
    l.t.lp_dest = l.proto.as_ref().map_or(l.launcher.pubkey(), |x| x.dest);
    let mut ix = sale_ix(c, &l, CAP);
    wallet_cap::open_now(c, &mut l, &mut ix);
    ix.data[202..206].copy_from_slice(&3_000_000u32.to_le_bytes());
    let mut sold = vec![];
    if sold_hook {
        sold = install_hook(c, hook, l.mint);
        ix.data[43] = 1;
        if !protocol {
            ix.data[42] = 2;
        }
        ix.accounts.extend_from_slice(&sold);
    }
    send(c, &[ix], &[&l.kp, &l.launcher]).expect("announce");
    assert_eq!(c.data(&l.key)[10], 4);
    assert_eq!(c.data(&l.key)[13], 8);
    assert_eq!(c.balance(&l.vault), l.supply());
    check_hook(c, &sold, 1, l.supply() + TAX);
    (l, sold)
}

#[test]
#[ignore = "requires offline venue ELFs"]
fn extended_quote_hook_refunds_and_rollback() {
    for taxed in [false, true] {
        let mut c = chain();
        let q = install_quote(&mut c, true, taxed);
        let (l, _) = start(&mut c, false, false, false);
        let a = user(&mut c, &l);
        let b = user(&mut c, &l);
        let amount = U / 3;
        let tax = if taxed { TAX } else { 0 };
        let first = seeded(&c, a.kp.pubkey(), seed(l.key), true);
        let good = payment(&c, &l, &a, amount + tax, amount, &q);
        let mut missing = good.clone();
        missing.accounts.pop();
        let mut old = good.clone();
        old.data.truncate(9);
        let mut alias = good.clone();
        alias.accounts.push(ro(l.key));
        let mut too_many = good.clone();
        too_many.accounts.extend(vec![ro(q[1].pubkey); 6]);
        let mut wrong_mint = good.clone();
        wrong_mint.accounts[5] = ro(USDC);
        let mut wrong_program = good.clone();
        wrong_program.accounts[6] = ro(TOKEN);
        for bad in [
            missing,
            old,
            alias,
            too_many,
            wrong_mint,
            wrong_program,
            payment(&c, &l, &a, amount + tax, amount + 1, &q),
            payment(&c, &l, &a, amount, 0, &q),
            payment(&c, &l, &a, 1, 2, &q),
        ] {
            reject(&mut c, &[first.clone(), bad], &[&a.kp]);
        }
        if taxed {
            let no_credit = payment(&c, &l, &a, 1, 1, &q);
            reject(&mut c, &[first.clone(), no_credit], &[&a.kp]);
        }
        let forbidden = payment(&c, &l, &a, 13, 1, &q);
        let err = reject(&mut c, &[first, forbidden], &[&a.kp]);
        assert!(err.contains("Custom(77)"), "{err}");
        check_hook(&c, &q, 0, 0);
        pay(&mut c, &l, &a, amount + tax, amount, &q);
        check_hook(&c, &q, 1, amount + tax);
        // Two valid deposits whose combined gross refund the hook refuses.
        let small_tax = u64::from(taxed);
        pay(&mut c, &l, &b, 6 + small_tax, 6, &q);
        pay(&mut c, &l, &b, 7 + small_tax, 7, &q);
        check_hook(&c, &q, 3, 7 + small_tax);
        let mut refund = refund_ix(&c, &l, &a, a.usdc);
        refund.accounts[1] = w(sale_receipt(&c, &l, &a, CAP));
        refund.accounts.extend_from_slice(&q);
        reject(&mut c, &[refund.clone()], &[]);
        c.set_time(l.p.end);
        let mut refused = refund_ix(&c, &l, &b, b.usdc);
        refused.accounts[1] = w(sale_receipt(&c, &l, &b, CAP));
        refused.accounts.extend_from_slice(&q);
        let err = reject(&mut c, &[refused], &[]);
        assert!(err.contains("Custom(77)"), "{err}");
        let mut wrong = refund.clone();
        wrong.accounts[3] = w(b.usdc);
        reject(&mut c, &[wrong], &[]);
        let mut missing = refund.clone();
        missing.accounts.pop();
        reject(&mut c, &[missing], &[]);
        c.freeze(&l.qvault, true).unwrap();
        reject(&mut c, &[refund.clone()], &[]);
        c.freeze(&l.qvault, false).unwrap();
        let before = c.balance(&a.usdc);
        send(&mut c, &[refund.clone()], &[]).expect("refund");
        check_hook(&c, &q, 4, amount);
        assert_eq!(c.balance(&a.usdc) - before, amount - tax);
        assert_eq!(withheld(&c, a.usdc), tax);
        assert_eq!(withheld(&c, l.qvault), tax + 2 * small_tax);
        assert_eq!(purse(&c, &l), 13);
        assert_eq!(c.lamports(&sale_receipt(&c, &l, &a, CAP)), 0);
        reject(&mut c, &[refund], &[]);
        reclaim(&mut c, &l).expect("failed launch reclaim");
        assert_eq!(c.balance(&l.launcher_tok), l.supply());
    }
}

#[test]
#[ignore = "requires offline venue ELFs"]
fn extended_quote_mint_and_vault_checks() {
    // The extension release is specific to Token-2022. PermanentDelegate
    // and MintCloseAuthority are real initialized but unsupported TLVs.
    for kind in [0, 1, 2] {
        let mut c = chain();
        let pk = c.payer.pubkey().to_bytes().to_vec();
        match kind {
            0 => c.custom_quote(8, true),
            1 => {
                c.initialize_quote_2022(false, vec![(36, [vec![35], pk].concat())]);
            }
            _ => {
                c.initialize_quote_2022(false, vec![(36, [vec![25, 1], pk].concat())]);
            }
        }
        let (l, ix) = quote_t22::announcement(&mut c);
        quote_t22::reject_announcement(&mut c, &l, &ix);
    }
    let mut c = chain();
    install_quote(&mut c, true, true);
    let (l, ix) = quote_t22::announcement(&mut c);
    for key in [l.qmint(), l.qvault] {
        let original = c.account(&key);
        for bad in 0..8 {
            let mut account = original.clone();
            match bad {
                0 => account.owner = TOKEN,
                1 => account.data[165] = 3,
                2 => account.data[166] = 250,
                3 => account.data[168] ^= 1,
                4 => account.data.extend_from_slice(&[0]),
                5 => {
                    account.data.pop();
                }
                6 => account.data.extend_from_slice(&original.data[166..]),
                _ if key == l.qmint() => account.data[45] = 0,
                _ => account.data[32] ^= 1,
            }
            c.svm.set_account(key, account).unwrap();
            quote_t22::reject_announcement(&mut c, &l, &ix);
        }
        c.svm.set_account(key, original).unwrap();
    }
    send(&mut c, &[ix], &[&l.kp, &l.launcher]).expect("unmodified T22 mint and vault");
}

#[test]
#[ignore = "requires offline venue ELFs"]
fn extended_quote_fully_withheld_refund_rejected() {
    let mut c = chain();
    let q = install_quote(&mut c, true, true);
    let (l, _) = start(&mut c, false, false, false);
    let a = user(&mut c, &l);
    pay(&mut c, &l, &a, 2, 1, &q);
    c.set_time(l.p.end);
    let mut ix = refund_ix(&c, &l, &a, a.usdc);
    ix.accounts[1] = w(sale_receipt(&c, &l, &a, CAP));
    ix.accounts.extend_from_slice(&q);
    reject(&mut c, &[ix.clone()], &[]);
    ix.accounts[2].is_signer = true;
    reject(&mut c, &[ix], &[&a.kp]);
    assert_eq!(purse(&c, &l), 1);
    check_hook(&c, &q, 1, 2);
}

fn settlement(c: &mut Chain, l: &Launch, sold: &[AccountMeta], quote: &[AccountMeta]) -> PoolSetup {
    let mut setup = prepare_pool(c, l, AMM_V2, DATA, !sold.is_empty() || !quote.is_empty());
    let mut data = vec![4, setup.bump];
    let mut accounts = std::mem::take(&mut setup.accounts);
    let protocol = l.proto.is_some();
    for extras in [
        sold,
        quote,
        if protocol { sold } else { &[] },
        if protocol { quote } else { &[] },
        quote,
        quote,
    ] {
        data.push(extras.len() as u8);
        accounts.extend_from_slice(extras);
    }
    setup.finish.push(Instruction {
        program_id: c.prog,
        accounts,
        data,
    });
    setup
}

fn settle_checks(c: &mut Chain, l: &Launch, pool: &PoolSetup) {
    let keys = [&pool.pool, &pool.pos];
    let finish = &pool.finish;
    let ix = finish.last().unwrap();
    let core = if l.proto.is_some() { 30 } else { 25 };
    for i in 0..6 {
        let count = ix.data[2 + i] as usize;
        let index = core + ix.data[2..2 + i].iter().map(|n| *n as usize).sum::<usize>();
        let mut tx = finish.clone();
        let bad = tx.last_mut().unwrap();
        if count == 0 {
            if i != 2 && i != 3 || l.proto.is_some() {
                continue;
            }
            // The two protocol groups must be empty without a protocol.
            bad.data[2 + i] = 1;
            bad.accounts.insert(index, ro(Address::new_unique()));
        } else {
            // Missing groups for treasury / buyback fail after actual pool
            // creation. Check every writable account, including the AMM.
            bad.data[2 + i] = 0;
            bad.accounts.drain(index..index + count);
        }
        reject(c, &tx, &keys);
    }
    for (slot, replacement) in [
        (6, l.vault),
        (7, USDC),
        (10, l.vault),
        (11, l.vault),
        (24, TOKEN),
    ] {
        let mut tx = finish.clone();
        tx.last_mut().unwrap().accounts[slot].pubkey = replacement;
        reject(c, &tx, &keys);
    }
    if ix.accounts.len() > core {
        for slot in [0, 2, 10, core - 1] {
            let mut tx = finish.clone();
            let bad = tx.last_mut().unwrap();
            bad.data[7] += 1;
            bad.accounts.push(ro(ix.accounts[slot].pubkey));
            reject(c, &tx, &keys);
        }
    }
    for wire in [vec![4, ix.data[1]], vec![4, ix.data[1], 9, 0, 0, 0, 0, 0]] {
        let mut tx = finish.clone();
        tx.last_mut().unwrap().data = wire;
        reject(c, &tx, &keys);
    }
    let (t, _) = c.fee_accounts(1);
    c.freeze(&t, true).unwrap();
    reject(c, finish, &keys);
    c.freeze(&t, false).unwrap();
}

fn lifecycle_ext(hooked: bool, taxed: bool, protocol: bool, sold_hook: bool, excess: u64) {
    let mut c = chain();
    let q = install_quote(&mut c, hooked, taxed);
    let strict = excess == 0;
    let (l, sold) = start(&mut c, strict, protocol, sold_hook);
    let a = user(&mut c, &l);
    let b = user(&mut c, &l);
    let tax = if taxed { TAX } else { 0 };
    let sold_tax = if sold_hook { TAX } else { 0 };
    let raised = HARD + excess;
    let paid_b = raised - CAP;
    // The gross debit exceeds the wallet cap. The actual net reaches it.
    pay(&mut c, &l, &a, CAP + tax, CAP, &q);
    let extra = payment(&c, &l, &a, U, 1, &q);
    reject(&mut c, &[extra], &[&a.kp]);
    if strict {
        // Net would exceed remaining capacity by one. No silent clipping.
        let setup = seeded(&c, b.kp.pubkey(), seed(l.key), true);
        let over = payment(&c, &l, &b, paid_b + tax + 1, 1, &q);
        reject(&mut c, &[setup, over], &[&b.kp]);
    }
    pay(&mut c, &l, &b, paid_b + tax, paid_b, &q);
    check_hook(&c, &q, 2, paid_b + tax);
    assert_eq!(withheld(&c, l.qvault), 2 * tax);
    c.set_time(l.p.end - 1);
    let s = settlement(&mut c, &l, &sold, &q);
    let keys = [&s.pool, &s.pos];
    reject(&mut c, &s.finish, &keys);
    c.set_time(l.p.end);
    settle_checks(&mut c, &l, &s);
    send(&mut c, &s.finish, &keys).expect("settle with the released AMM v2");
    println!("quote_hook={hooked} fee={taxed} protocol={protocol} sold_hook={sold_hook} prepare={} B finalize={} B {} CU", s.prep_size, c.last_size, c.last_cu);
    let mut q_count = 5 + u64::from(protocol);
    let mut q_last = bb(HARD);
    check_hook(&c, &q, q_count, q_last);
    check_hook(
        &c,
        &sold,
        2 + u64::from(protocol),
        l.proto.as_ref().map_or(l.p.tpool, |x| x.tokens),
    );
    assert_eq!(st(&c, &l), 2);
    assert_eq!(purse(&c, &l), excess);
    assert_eq!(c.u64_at(&l.key, 272), HARD);
    assert_eq!(c.balance(&l.vault), l.p.tp);
    let (t, bbuy) = c.fee_accounts(1);
    for (key, gross) in [
        (t, tre(HARD)),
        (bbuy, bb(HARD)),
        (s.vb, if protocol { 12 * U } else { 19 * U }),
    ] {
        assert_eq!(c.balance(&key), gross - tax);
        assert_eq!(withheld(&c, key), tax);
        assert_eq!(&c.data(&key)[..32], l.qmint().as_ref());
        assert_eq!(c.prog_of(&key), TOKEN_2022);
    }
    let pool = s.pool.pubkey();
    assert_eq!(&c.data(&pool)[..8], b"LEANAMM2");
    assert_eq!(&c.data(&pool)[16..48], l.mint.as_ref());
    assert_eq!(&c.data(&pool)[48..80], l.qmint().as_ref());
    assert_eq!(c.balance(&s.va), l.p.tpool - sold_tax);
    assert_eq!(c.u64_at(&pool, 176), c.balance(&s.va));
    assert_eq!(c.u64_at(&pool, 184), c.balance(&s.vb));
    let liquidity = c.u64_at(&pool, 208);
    assert!(liquidity >= 1000);
    assert_eq!(c.u64_at(&s.pos.pubkey(), 80), liquidity);
    assert_eq!(c.balance(&s.out), 1);
    if let Some(x) = &l.proto {
        let pquote = c.ata_addr(&l.qmint(), &x.dest);
        assert_eq!(c.balance(&pquote), 7 * U - tax);
        assert_eq!(withheld(&c, pquote), tax);
        assert_eq!(
            c.balance(&c.ata_addr(&l.mint, &x.dest)),
            x.tokens - sold_tax
        );
        assert_eq!(&c.data(&l.mint)[4..36], x.dest.as_ref());
    }
    reject(&mut c, &s.finish, &keys);
    let mut remaining = excess;
    for (index, (u, paid)) in [(&a, CAP), (&b, paid_b)].into_iter().enumerate() {
        let back = back_of(paid, raised, HARD);
        let tokens = tok_of(paid, raised, l.p.tp);
        let receipt = sale_receipt(&c, &l, u, CAP);
        let mut ix = claim_ix(&c, &l, u);
        ix.accounts[1] = w(receipt);
        ix.data.push(sold.len() as u8);
        ix.accounts.extend_from_slice(&sold);
        let mut invalid = ix.clone();
        invalid.data.pop();
        reject(&mut c, &[invalid], &[]);
        if back == 0 {
            if !q.is_empty() {
                let mut unnecessary = ix.clone();
                unnecessary.accounts.extend_from_slice(&q);
                reject(&mut c, &[unnecessary], &[]);
            }
            c.freeze(&l.qvault, true).unwrap();
            c.freeze(&u.usdc, true).unwrap();
            ix.accounts[8] = ro(u.usdc);
            ix.accounts[9] = ro(l.qvault);
        } else {
            if !q.is_empty() {
                reject(&mut c, &[ix.clone()], &[]);
            }
            ix.accounts.extend_from_slice(&q);
            let mut bad = ix.clone();
            bad.accounts[8] = w(if index == 0 { b.usdc } else { a.usdc });
            reject(&mut c, &[bad], &[]);
            c.freeze(&u.usdc, true).unwrap();
            reject(&mut c, &[ix.clone()], &[]);
            c.freeze(&u.usdc, false).unwrap();
            q_last = back;
            q_count += 1;
        }
        let mut unknown = ix.clone();
        unknown.data[1] |= 0x40;
        reject(&mut c, &[unknown], &[]);
        let before = c.balance(&u.usdc);
        let back_tax = if taxed {
            back.div_ceil(100).min(TAX)
        } else {
            0
        };
        if back != 0 && back_tax == back {
            // A one-unit excess is wholly withheld. The owner may already
            // sign to pay fees, so the signature cannot imply consent.
            reject(&mut c, &[ix.clone()], &[]);
            let mut opted = ix.clone();
            opted.data[1] |= 0x80;
            reject(&mut c, &[opted], &[]);
            ix.accounts[2].is_signer = true;
            reject(&mut c, &[ix.clone()], &[&u.kp]);
            ix.data[1] |= 0x80;
            send(&mut c, &[ix], &[&u.kp]).expect("owner-authorized dust claim");
        } else {
            send(&mut c, &[ix], &[]).expect("claim tokens and excess");
        }
        if back == 0 {
            c.freeze(&l.qvault, false).unwrap();
            c.freeze(&u.usdc, false).unwrap();
        }
        remaining -= back;
        assert_eq!(purse(&c, &l), remaining);
        assert_eq!(c.balance(&u.usdc) - before, back - back_tax);
        assert_eq!(withheld(&c, u.usdc), back_tax);
        assert_eq!(c.balance(&u.tok), tokens - sold_tax);
        assert_eq!(c.lamports(&receipt), 0);
        check_hook(&c, &q, q_count, q_last);
        check_hook(&c, &sold, 3 + u64::from(protocol) + index as u64, tokens);
    }
    assert_eq!(c.u64_at(&l.key, 264), 0);
}

#[test]
#[ignore = "requires offline venue ELFs"]
fn extended_quote_hook_fee_and_protocol_settlement() {
    lifecycle_ext(false, false, false, false, 3 * U);
    lifecycle_ext(true, false, false, false, 3 * U);
    lifecycle_ext(false, true, true, false, 0);
    lifecycle_ext(true, true, true, false, 3 * U);
}

#[test]
#[ignore = "requires offline venue ELFs"]
fn extended_quote_both_hooks() {
    lifecycle_ext(true, true, false, true, 0);
    lifecycle_ext(true, true, true, true, 3 * U);
}

#[test]
#[ignore = "requires offline venue ELFs"]
fn extended_quote_dust_owner_consent() {
    lifecycle_ext(true, true, true, true, 2);
}

#[test]
#[ignore = "requires offline venue ELFs"]
fn extended_quote_percentage_uses_spendable_credit() {
    let mut c = chain();
    let q = install_quote(&mut c, true, true);
    let (l, mut ix) = quote_t22::announcement(&mut c);
    ix.data.extend(0u64.to_le_bytes());
    ix.data.extend(5_000u16.to_le_bytes());
    send(&mut c, &[ix], &[&l.kp, &l.launcher]).expect("percentage launch");
    let a = user(&mut c, &l);
    let b = user(&mut c, &l);
    let d = user(&mut c, &l);
    pay(&mut c, &l, &a, U / 2 + TAX, U / 2, &q);
    let overflow = payment(&c, &l, &a, 2, 1, &q);
    reject(&mut c, &[overflow.clone()], &[&a.kp]);
    pay(&mut c, &l, &b, U / 2 + TAX, U / 2, &q);
    // Exactly at soft cap, gross spend exceeds it by 2 * TAX, but the
    // counter only sees U. A's 50% ceiling must not yet have increased.
    reject(&mut c, &[overflow], &[&a.kp]);
    pay(&mut c, &l, &d, U / 2 + TAX, U / 2, &q);
    pay(&mut c, &l, &a, U / 4 + TAX, U / 4, &q);
    assert_eq!(purse(&c, &l), 7 * U / 4);
    check_hook(&c, &q, 4, U / 4 + TAX);
}

#[test]
#[ignore = "requires offline venue ELFs"]
fn extended_quote_uncapped_late_refund_after_hook_failure() {
    let mut c = chain();
    let q = install_quote(&mut c, true, false);
    let (l, mut ix) = quote_t22::announcement(&mut c);
    ix.data[18..26].copy_from_slice(&106u64.to_le_bytes());
    ix.data[26..34].copy_from_slice(&500u64.to_le_bytes());
    send(&mut c, &[ix], &[&l.kp, &l.launcher]).expect("uncapped launch");
    let a = user(&mut c, &l);
    let first = c.create_account(&a.kp.pubkey(), &a.receipt.pubkey(), RECEIPT_SIZE, &c.prog);
    let mut deposit = contribute_ix(&c, &l, &a, 500);
    deposit.data.extend(500u64.to_le_bytes());
    deposit.accounts.extend_from_slice(&q);
    send(&mut c, &[first, deposit], &[&a.kp, &a.receipt]).expect("uncapped deposit");
    c.set_time(l.p.end);
    let s = settlement(&mut c, &l, &[], &q);
    // The hook rejects exactly 13 raw units. This is the last transfer
    // here, after the AMM and treasury have already been called.
    assert_eq!(bb(500), 13);
    let err = reject(&mut c, &s.finish, &[&s.pool, &s.pos]);
    assert!(err.contains("Custom(77)"), "{err}");
    check_hook(&c, &q, 1, 500);
    assert_eq!(purse(&c, &l), 500);
    let mut refund = refund_ix(&c, &l, &a, a.usdc);
    refund.accounts.extend_from_slice(&q);
    reject(&mut c, &[refund.clone()], &[]);
    c.set_time(l.p.end + 172_801);
    send(&mut c, &[refund], &[]).expect("late refund");
    assert_eq!(purse(&c, &l), 0);
    assert_eq!(c.balance(&a.usdc), 100 * U);
    check_hook(&c, &q, 2, 500);
}

#[test]
#[ignore = "requires offline venue ELFs"]
fn extended_quote_maximum_hook_groups() {
    let mut c = chain();
    let mut quote = install_quote(&mut c, true, true);
    let (l, mut sold) = start(&mut c, false, true, true);
    // Exercise all 48 extra slots in Finalize. Reuse the five additional
    // accounts across both hooks and across the six separate transfers.
    let extras: Vec<_> = (0..5).map(|_| ro(Address::new_unique())).collect();
    quote.extend_from_slice(&extras);
    sold.extend_from_slice(&extras);
    let a = user(&mut c, &l);
    let b = user(&mut c, &l);
    pay(&mut c, &l, &a, CAP + TAX, CAP, &quote);
    pay(&mut c, &l, &b, CAP + TAX, CAP, &quote);
    c.set_time(l.p.end);
    let s = settlement(&mut c, &l, &sold, &quote);
    assert_eq!(s.finish.last().unwrap().accounts.len(), 78);
    send(&mut c, &s.finish, &[&s.pool, &s.pos]).expect("six maximum hook groups");
    println!("48 extras finalize={} B {} CU", c.last_size, c.last_cu);
    check_hook(&c, &sold, 3, l.proto.as_ref().unwrap().tokens);
    check_hook(&c, &quote, 6, bb(HARD));
    let mut claim = claim_ix(&c, &l, &a);
    claim.accounts[1] = w(sale_receipt(&c, &l, &a, CAP));
    claim.data.push(8);
    claim.accounts.extend_from_slice(&sold);
    claim.accounts.extend_from_slice(&quote);
    send(&mut c, &[claim], &[]).expect("two maximum hook groups");
    check_hook(&c, &sold, 4, l.p.tp / 2);
    check_hook(&c, &quote, 7, 2 * U);
}

/// Use the transfer fee configuration authority, then advance two
/// epochs. This models an adverse change after a contribution or settlement.
fn update_fee(c: &mut Chain, mint: Address, bps: u16) {
    let ix = Instruction {
        program_id: TOKEN_2022,
        accounts: vec![w(mint), rs(c.payer.pubkey())],
        data: [
            vec![26, 5],
            bps.to_le_bytes().to_vec(),
            u64::MAX.to_le_bytes().to_vec(),
        ]
        .concat(),
    };
    send(c, &[ix], &[]).expect("set transfer fee");
    let mut clock = c.svm.get_sysvar::<Clock>();
    clock.epoch += 2;
    c.svm.set_sysvar(&clock);
}

#[test]
#[ignore = "requires offline venue ELFs"]
fn extended_quote_fee_changes_require_explicit_consent() {
    let mut c = chain();
    let quote = install_quote(&mut c, true, true);
    let (l, sold) = start(&mut c, false, true, true);
    let a = user(&mut c, &l);
    let b = user(&mut c, &l);
    pay(&mut c, &l, &a, CAP + TAX, CAP, &quote);
    pay(&mut c, &l, &b, CAP + TAX, CAP, &quote);
    c.set_time(l.p.end);
    let s = settlement(&mut c, &l, &sold, &quote);
    send(&mut c, &s.finish, &[&s.pool, &s.pos]).expect("settle before rate change");
    let mut claim = claim_ix(&c, &l, &a);
    claim.accounts[1] = w(sale_receipt(&c, &l, &a, CAP));
    claim.accounts[2].is_signer = true;
    claim.data.push(sold.len() as u8);
    claim.accounts.extend_from_slice(&sold);
    claim.accounts.extend_from_slice(&quote);
    update_fee(&mut c, l.qmint(), 10_000);
    reject(&mut c, &[claim.clone()], &[&a.kp]);
    claim.data[1] |= 0x80;
    // Explicit consent to a withheld excess cannot authorize a claim that
    // credits no spendable sold tokens as well.
    update_fee(&mut c, l.mint, 10_000);
    reject(&mut c, &[claim.clone()], &[&a.kp]);
    update_fee(&mut c, l.mint, 0);
    let before = c.balance(&a.usdc);
    send(&mut c, &[claim], &[&a.kp]).expect("signed opt-in with spendable sold tokens");
    assert_eq!(c.balance(&a.usdc), before);
    assert_eq!(withheld(&c, a.usdc), 2 * U);
    assert_eq!(c.balance(&a.tok), l.p.tp / 2);
}

#[test]
#[ignore = "requires offline venue ELFs"]
fn extended_quote_refresh_after_authority_changes() {
    let mut c = chain();
    let quote = install_quote(&mut c, true, true);
    let (l, _) = start(&mut c, false, false, false);
    let a = user(&mut c, &l);
    pay(&mut c, &l, &a, U / 4 + TAX, U / 4, &quote);
    let stale = payment(&c, &l, &a, U / 4, U / 4 - TAX, &quote);
    update_fee(&mut c, l.qmint(), 2_000);
    reject(&mut c, &[stale], &[&a.kp]);
    pay(&mut c, &l, &a, U / 4, U / 5, &quote);
    let next = Address::new_unique();
    let refreshed = install_hook(&mut c, next, l.qmint());
    let change = Instruction {
        program_id: TOKEN_2022,
        accounts: vec![w(l.qmint()), rs(c.payer.pubkey())],
        data: [vec![36, 1], next.as_ref().to_vec()].concat(),
    };
    send(&mut c, &[change], &[]).expect("update transfer hook");
    c.set_time(l.p.end);
    let mut refund = refund_ix(&c, &l, &a, a.usdc);
    refund.accounts[1] = w(sale_receipt(&c, &l, &a, CAP));
    let mut obsolete = refund.clone();
    obsolete.accounts.extend_from_slice(&quote);
    reject(&mut c, &[obsolete], &[]);
    let before = c.balance(&a.usdc);
    refund.accounts.extend_from_slice(&refreshed);
    send(&mut c, &[refund], &[]).expect("refund through updated hook");
    assert_eq!(c.balance(&a.usdc) - before, 36 * U / 100);
    assert_eq!(purse(&c, &l), 0);
    check_hook(&c, &quote, 2, U / 4);
    check_hook(&c, &refreshed, 1, 45 * U / 100);
}
