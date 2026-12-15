//! Quote mints created by the real Token-2022 program on the local simulator.
use super::*;

impl Chain {
    pub fn custom_quote_2022(&mut self, metadata: bool) -> u64 {
        self.initialize_quote_2022(metadata, vec![])
    }

    /// Extra extension TLV sizes (including header) and real Token-2022
    /// initialization instructions to send before InitializeMint2.
    pub(super) fn initialize_quote_2022(
        &mut self,
        metadata: bool,
        extensions: Vec<(usize, Vec<u8>)>,
    ) -> u64 {
        let payer = self.payer.pubkey();
        let len = if metadata || !extensions.is_empty() {
            166 + 68 * usize::from(metadata) + extensions.iter().map(|e| e.0).sum::<usize>()
        } else {
            82
        };
        let mint = Address::new_unique();
        self.svm
            .set_account(
                mint,
                Account {
                    lamports: SOL,
                    owner: TOKEN_2022,
                    data: vec![0; len],
                    ..Default::default()
                },
            )
            .unwrap();
        let init = |data| Instruction {
            program_id: TOKEN_2022,
            accounts: vec![w(mint)],
            data,
        };
        let mut ixs = vec![];
        if metadata {
            ixs.push(init(
                [vec![39, 0], payer.as_ref().to_vec(), mint.as_ref().to_vec()].concat(),
            ));
        }
        ixs.extend(extensions.into_iter().map(|(_, data)| init(data)));
        ixs.push(init(
            [
                vec![20, 8],
                payer.as_ref().to_vec(),
                vec![1],
                self.freezer.pubkey().as_ref().to_vec(),
            ]
            .concat(),
        ));
        if metadata {
            let mut data =
                Sha256::digest(b"spl_token_metadata_interface:initialize_account")[..8].to_vec();
            for s in ["Raise token", "REAL", "https://example.org/asset"] {
                data.extend_from_slice(&(s.len() as u32).to_le_bytes());
                data.extend_from_slice(s.as_bytes());
            }
            ixs.push(Instruction {
                program_id: TOKEN_2022,
                accounts: vec![w(mint), ro(payer), ro(mint), rs(payer)],
                data,
            });
        }
        self.send(&ixs, &[])
            .expect("initialize Token-2022 raise mint");
        self.quote_mint = mint;
        for owner in [self.treasury, self.buyback] {
            self.ata(&mint, &owner);
        }
        100_000_000
    }
}

#[cfg(feature = "scheduled")]
#[test]
#[ignore = "requires offline venue ELFs"]
fn quote_mint_t22_native_settlement() {
    for metadata in [false, true] {
        for (kind, strict, protocol) in [
            (Tok::Spl, false, false),
            (Tok::T22Meta, true, false),
            (Tok::T22Hook(Address::new_unique()), true, true),
        ] {
            run_allocation(
                strict,
                strict,
                kind,
                protocol,
                false,
                1,
                strict,
                Some(if protocol { 2 } else { 0 }),
                Some(150_000_000_000_007),
                Release::Quote2022(metadata),
            );
        }
    }
}

#[cfg(feature = "scheduled")]
pub(super) fn announcement(c: &mut Chain) -> (Launch, Instruction) {
    let p = params(c, 100_000_000, 2_000_000_000, 400_000_000_000_000, 0);
    let mut l = prepare(c, 1, Tok::Spl, p);
    l.t.lp_lock = 0;
    l.t.lp_dest = l.launcher.pubkey();
    let mut ix = sale_ix(c, &l, 0);
    wallet_cap::open_now(c, &mut l, &mut ix);
    ix.data[202..206].copy_from_slice(&3_000_000u32.to_le_bytes());
    (l, ix)
}

#[cfg(feature = "scheduled")]
pub(super) fn reject_announcement(c: &mut Chain, l: &Launch, ix: &Instruction) {
    let err = c
        .send(std::slice::from_ref(ix), &[&l.kp, &l.launcher])
        .expect_err("invalid raise mint");
    assert!(err.contains("InstructionError"), "{err}");
    assert_eq!(c.balance(&l.vault), 0);
    assert_eq!(c.balance(&l.launcher_tok), l.supply());
    assert_eq!(c.data(&l.key), vec![0; 744]);
}

#[cfg(feature = "scheduled")]
#[test]
#[ignore = "requires offline venue ELFs"]
fn quote_mint_t22_admission() {
    let mut c = load_program("quote_creator", false, true);
    c.custom_quote_2022(true);
    let (l, ix) = announcement(&mut c);
    let mint = l.qmint();
    let orig = c.account(&mint);
    assert_eq!(orig.data[166], 18);
    assert_eq!(orig.data[234], 19);
    // Reject fee, close authority, delegate, hook, duplicate and unknown
    // entries even if the rest of the account looks valid. Exercise
    // malformed, truncated, trailing and forged metadata as well.
    for (off, val) in [
        (0, 2),
        (45, 0),
        (46, 2),
        (82, 1),
        (164, 1),
        (165, 2),
        (166, 1),
        (166, 3),
        (166, 12),
        (166, 14),
        (166, 250),
        (168, 65),
        (234, 1),
        (234, 18),
        (236, 255),
        (237, 255),
    ] {
        let mut wrong = orig.clone();
        wrong.data[off] = val;
        c.svm.set_account(mint, wrong).unwrap();
        reject_announcement(&mut c, &l, &ix);
    }
    for i in 0..6 {
        let mut wrong = orig.clone();
        match i {
            0 => wrong.data[270] ^= 1, // embedded mint of TokenMetadata
            1 => wrong.data.extend_from_slice(&[14, 0, 0, 0]),
            2 => wrong.data.truncate(232),
            3 => wrong.data.extend_from_slice(&[0, 0, 0, 0]),
            4 => wrong.data.extend_from_slice(&orig.data[166..234]),
            _ => wrong.data.extend_from_slice(&[0]),
        }
        c.svm.set_account(mint, wrong).unwrap();
        reject_announcement(&mut c, &l, &ix);
    }
    c.svm.set_account(mint, orig.clone()).unwrap();
    // The two native mint addresses are never valid raise mints.
    for native in [
        NATIVE_MINT,
        address!("9pan9bMn5HatX4EJdBwg9VgCa7Uz5HL8N1m5D3NdXejP"),
    ] {
        let mut wrong = ix.clone();
        wrong.accounts[9] = ro(native);
        reject_announcement(&mut c, &l, &wrong);
    }
    let vault = c.account(&l.qvault);
    for (offset, val) in [
        (72, 1),
        (129, 1),
        (108, 2),
        (109, 1),
        (165, 1),
        (166, 8),
        (168, 2),
    ] {
        let mut wrong = vault.clone();
        wrong.data[offset] = val;
        c.svm.set_account(l.qvault, wrong).unwrap();
        reject_announcement(&mut c, &l, &ix);
    }
    c.svm.set_account(l.qvault, vault).unwrap();
    c.send(&[ix], &[&l.kp, &l.launcher]).unwrap();
    assert_eq!(c.data(&l.key)[13], 8);
}

#[cfg(feature = "scheduled")]
#[test]
#[ignore = "requires offline venue ELFs"]
fn quote_mint_t22_refund() {
    for metadata in [false, true] {
        let mut c = load_program("quote_creator", false, true);
        c.custom_quote_2022(metadata);
        let (mut l, mut ix) = announcement(&mut c);
        if !metadata {
            // Token-2022 also allows 165-byte accounts initialized without
            // the optional ImmutableOwner extension.
            let vault = Address::new_unique();
            c.svm
                .set_account(
                    vault,
                    Account {
                        lamports: rent(165),
                        owner: TOKEN_2022,
                        data: vec![0; 165],
                        ..Default::default()
                    },
                )
                .unwrap();
            let init = Instruction {
                program_id: TOKEN_2022,
                accounts: vec![w(vault), ro(l.qmint())],
                data: [vec![18], l.auth.as_ref().to_vec()].concat(),
            };
            c.send(&[init], &[]).unwrap();
            l.qvault = vault;
            ix.accounts[8] = w(vault);
        }
        c.send(&[ix], &[&l.kp, &l.launcher]).unwrap();
        let user = deposit(&mut c, &l, 0, 1);
        let before = qbal(&c, &l, &user);
        let mut wrong = contribute_ix(&c, &l, &user, 2);
        wrong.accounts[6] = ro(TOKEN);
        assert!(c.send(&[wrong], &[&user.kp]).is_err());
        assert_eq!(purse(&c, &l), 1);
        c.set_time(l.p.end);
        let refund = refund_ix(&c, &l, &user, user.usdc);
        for (slot, addr) in [(5, USDC), (7, TOKEN)] {
            let mut bad = refund.clone();
            bad.accounts[slot] = ro(addr);
            assert!(c.send(&[bad], &[]).is_err());
            assert_eq!(purse(&c, &l), 1);
            assert_eq!(qbal(&c, &l, &user), before);
        }
        let original = c.account(&l.qmint());
        let mut wrong = original.clone();
        wrong.data[44] ^= 1;
        c.svm.set_account(l.qmint(), wrong).unwrap();
        assert!(c.send(std::slice::from_ref(&refund), &[]).is_err());
        assert_eq!(purse(&c, &l), 1);
        c.svm.set_account(l.qmint(), original).unwrap();
        c.send(std::slice::from_ref(&refund), &[]).unwrap();
        assert_eq!(qbal(&c, &l, &user), before + 1);
        assert_eq!(purse(&c, &l), 0);
        assert_eq!(fee_balances(&c, 1), (0, 0));
        assert!(c.send(&[refund], &[]).is_err());
    }
}
