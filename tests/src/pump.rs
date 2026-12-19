//! Offline Pump integration tests. Set PUMP_FIXTURES to a directory of pinned
//! public program and account snapshots. Every signer is created in memory.
use super::*;
use sha2::{Digest, Sha256};
use std::path::Path;

const PUMP: Address = address!("6EF8rrecthR5Dkzon8Nwu78hRvfCKubJ14M5uBEwF6P");
const FEES: Address = address!("pfeeUxB6jkeY1Hxd7CsFCAjcbHA9rWtchMGdZ6VojVZ");

fn pda(program: Address, seeds: &[&[u8]]) -> Address {
    Address::find_program_address(seeds, &program).0
}

fn ata(owner: Address, mint: Address) -> Address {
    pda(ATA, &[owner.as_ref(), TOKEN_2022.as_ref(), mint.as_ref()])
}

fn pump(seeds: &[&[u8]]) -> Address {
    pda(PUMP, seeds)
}

fn fee_config() -> Address {
    pda(FEES, &[b"fee_config", PUMP.as_ref()])
}

fn fixture(name: &str) -> Vec<u8> {
    let dir = std::env::var_os("PUMP_FIXTURES").expect("set PUMP_FIXTURES");
    std::fs::read(Path::new(&dir).join(name)).unwrap_or_else(|e| panic!("{name}: {e}"))
}

fn program(name: &str, sha: &str) -> Vec<u8> {
    let data = fixture(name);
    assert_eq!(format!("{:x}", Sha256::digest(&data)), sha, "{name}");
    data
}

fn state(c: &mut Chain, key: Address, owner: Address, name: &str) {
    let data = fixture(name);
    let account = Account {
        lamports: rent(data.len()),
        data,
        owner,
        ..Default::default()
    };
    c.svm.set_account(key, account).unwrap();
}

fn key_at(data: &[u8], offset: usize) -> Address {
    Address::new_from_array(data[offset..offset + 32].try_into().unwrap())
}

fn discriminator(instruction: &str) -> Vec<u8> {
    Sha256::digest(format!("global:{instruction}"))[..8].to_vec()
}

fn metadata(name: &str, symbol: &str, uri: &str) -> Vec<u8> {
    let mut data = vec![];
    for text in [name, symbol, uri] {
        data.extend((text.len() as u32).to_le_bytes());
        data.extend(text.as_bytes());
    }
    data
}

fn make_ata(payer: Address, owner: Address, mint: Address) -> Instruction {
    Instruction {
        program_id: ATA,
        accounts: vec![
            ws(payer),
            w(ata(owner, mint)),
            ro(owner),
            ro(mint),
            ro(SYSTEM),
            ro(TOKEN_2022),
        ],
        data: vec![1],
    }
}

// Capture every writable account other than the harness's network fee payer.
// A failed settlement must also undo the new mint, all CPIs and the rent.
#[track_caller]
fn reject(c: &mut Chain, ixs: &[Instruction], signers: &[&Keypair], expected: &str) {
    let before = ixs
        .iter()
        .flat_map(|ix| &ix.accounts)
        .filter(|a| a.is_writable && a.pubkey != c.payer.pubkey())
        .map(|a| (a.pubkey, c.account(&a.pubkey)))
        .collect::<Vec<_>>();
    let err = c.send_v0(ixs, signers).unwrap_err();
    let index = budget().len() + ixs.len() - 1;
    assert!(
        err.starts_with(&format!("InstructionError({index}, {expected}")),
        "{err}"
    );
    for (key, old) in before {
        assert!(c.account(&key) == old, "failed transaction changed {key}");
    }
}

// The mint is created at settlement. Derive the contributor's ATA without
// attempting to initialize an account against a mint which doesn't exist yet.
fn participant(c: &mut Chain, l: &Launch) -> Contrib {
    let kp = c.wallet();
    Contrib {
        tok: ata(kp.pubkey(), l.mint),
        kp,
        usdc: Address::default(),
        receipt: Keypair::new(),
        opened: false,
    }
}

fn pay(c: &mut Chain, l: &Launch, user: &mut Contrib, amount: u64) {
    let key = user.receipt.pubkey();
    let paid = c.u64_at(&key, 72);
    let before = c.lamports(&user.kp.pubkey());
    let rent_paid = if user.opened { 0 } else { rent(RECEIPT_SIZE) };
    contribute(c, l, user, amount).expect("contribute");
    assert_eq!(before - c.lamports(&user.kp.pubkey()), amount + rent_paid);
    assert_eq!(c.u64_at(&key, 72), paid + amount);
    assert_eq!(&c.data(&key)[8..40], l.key.as_ref());
    assert_eq!(&c.data(&key)[40..72], user.kp.pubkey().as_ref());
}

fn refunded(c: &mut Chain, l: &Launch, user: &Contrib, amount: u64) {
    let before = c.lamports(&user.kp.pubkey());
    let escrow = purse(c, l);
    refund(c, l, user).expect("return principal and receipt rent");
    assert_eq!(
        c.lamports(&user.kp.pubkey()),
        before + amount + rent(RECEIPT_SIZE)
    );
    assert_eq!(purse(c, l), escrow - amount);
    assert_eq!(c.lamports(&user.receipt.pubkey()), 0);
    assert!(refund(c, l, user).is_err());
}

fn claims(c: &mut Chain, l: &Launch, users: [(&Contrib, u64); 2], used: u64, bought: u64) {
    let raised = users[0].1 + users[1].1;
    let mut returned = 0;
    let mut claimed = 0;
    let mut redirect = claim_ix(c, l, users[0].0);
    redirect.accounts[3] = w(users[1].0.tok);
    let other = make_ata(c.payer.pubkey(), users[1].0.kp.pubkey(), l.mint);
    reject(c, &[other, redirect], &[], &custom(WRONG_DEST));

    for (user, amount) in users {
        let before = c.lamports(&user.kp.pubkey());
        let tokens = tok_of(amount, raised, bought);
        let back = back_of(amount, raised, used);
        let setup = make_ata(c.payer.pubkey(), user.kp.pubkey(), l.mint);
        let pay = claim_ix(c, l, user);
        c.send_v0(&[setup, pay], &[]).expect("claim");
        assert_eq!(
            c.lamports(&user.kp.pubkey()),
            before + back + rent(RECEIPT_SIZE)
        );
        assert_eq!(c.balance(&user.tok), tokens);
        assert_eq!(c.lamports(&user.receipt.pubkey()), 0);
        claimed += tokens;
        returned += back;
        assert_eq!(c.balance(&l.vault), bought - claimed);
        assert_eq!(purse(c, l), raised - used - returned);
        assert_eq!(c.u64_at(&l.key, 288), returned);
        assert_eq!(c.u64_at(&l.key, 296), claimed);
        assert!(claim(c, l, user).is_err());
        assert!(refund(c, l, user).is_err());
    }
    assert_eq!(c.u64_at(&l.key, 264), 0);
    assert!(purse(c, l) <= 1);
    assert!(c.balance(&l.vault) <= 1);
}

const MAYHEM: Address = address!("MAyhSmzXzV1pTf7LsNkrNwkWKTo4ougAJ1PPg47MD4e");
const DAY: u64 = 86_400;
const MIN: u64 = SOL / 100;

fn global() -> Address {
    pump(&[b"global"])
}

fn curve(mint: Address) -> Address {
    pump(&[b"bonding-curve", mint.as_ref()])
}

fn volume(user: Address) -> Address {
    pump(&[b"user_volume_accumulator", user.as_ref()])
}

fn event() -> Address {
    pump(&[b"__event_authority"])
}

fn wsol(owner: Address) -> Address {
    pda(ATA, &[owner.as_ref(), TOKEN.as_ref(), NATIVE_MINT.as_ref()])
}

fn program_data() -> Address {
    pda(LOADER_UPG, &[PUMP.as_ref()])
}

fn create_accounts(payer: Address, mint: Address) -> Vec<AccountMeta> {
    let curve = curve(mint);
    let mayhem_state = pda(MAYHEM, &[b"mayhem-state", mint.as_ref()]);
    let sol_vault = pda(MAYHEM, &[b"sol-vault"]);
    vec![
        ws(mint),
        ro(pump(&[b"mint-authority"])),
        w(curve),
        w(ata(curve, mint)),
        ro(global()),
        ws(payer),
        ro(SYSTEM),
        ro(TOKEN_2022),
        ro(ATA),
        w(MAYHEM),
        ro(pda(MAYHEM, &[b"global-params"])),
        w(sol_vault),
        w(mayhem_state),
        w(ata(sol_vault, mint)),
        ro(event()),
        ro(PUMP),
    ]
}

fn buy_accounts(user: Address, mint: Address, recipient: Address) -> Vec<AccountMeta> {
    let curve = curve(mint);
    vec![
        ro(global()),
        ro(mint),
        ro(NATIVE_MINT),
        ro(TOKEN_2022),
        ro(TOKEN),
        w(curve),
        w(ata(curve, mint)),
        w(wsol(curve)),
        ws(user),
        w(ata(user, mint)),
        w(wsol(user)),
        w(volume(user)),
        ro(fee_config()),
        w(recipient),
        ro(SYSTEM),
        ro(event()),
        ro(PUMP),
    ]
}

fn payload() -> Vec<u8> {
    metadata(NAME, SYMBOL, URI)
}

fn create(payer: Address, mint: Address, creator: Address) -> Instruction {
    let mut data = discriminator("create_v2");
    data.extend(payload());
    data.extend(creator.as_ref());
    data.extend([0; 11]);
    Instruction {
        program_id: PUMP,
        accounts: create_accounts(payer, mint),
        data,
    }
}

fn init_volume(payer: Address, user: Address) -> Instruction {
    Instruction {
        program_id: PUMP,
        accounts: vec![
            ws(payer),
            ro(user),
            w(volume(user)),
            ro(SYSTEM),
            ro(event()),
            ro(PUMP),
        ],
        data: discriminator("init_user_volume_accumulator"),
    }
}

fn buy(user: Address, mint: Address, recipient: Address, tokens: u64, budget: u64) -> Instruction {
    let mut data = discriminator("buy_v3");
    data.extend(le(&[tokens, budget]));
    data.push(0); // no partial fills
    Instruction {
        program_id: PUMP,
        accounts: buy_accounts(user, mint, recipient),
        data,
    }
}

fn local_chain(elf: &[u8]) -> Chain {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    Chain::with_venues(elf, Venue::Amm, &root, false, false)
}

fn launch_elf() -> Vec<u8> {
    std::fs::read(Path::new(env!("CARGO_MANIFEST_DIR")).join("../build/lean_launch_pump.so"))
        .expect("build/lean_launch_pump.so")
}

fn replay(launch: bool) -> Chain {
    let bytes = program(
        "pump.so",
        "ab497fa0c0194a80337ac4fe532753e5a363ff451d5278077782e07f9cb25bfe",
    );
    let mut c = if launch {
        local_chain(&launch_elf())
    } else {
        local_chain(&bytes)
    };
    c.svm.add_program(PUMP, &bytes).unwrap();
    state(&mut c, program_data(), LOADER_UPG, "pump_programdata.bin");
    let pd = c.data(&program_data());
    assert!(pd[45..] == bytes);
    assert_eq!(u64::from_le_bytes(pd[4..12].try_into().unwrap()), PUMP_SLOT);
    state(&mut c, global(), PUMP, "global.bin");
    state(&mut c, fee_config(), FEES, "fee_config.bin");
    let mayhem = program(
        "mayhem.so",
        "a87fa9f866272514e6acb852b668c4a08aeb173d56c883039991d114d1199bdb",
    );
    c.svm.add_program(MAYHEM, &mayhem).unwrap();
    state(
        &mut c,
        pda(MAYHEM, &[b"global-params"]),
        MAYHEM,
        "global_params.bin",
    );
    // The selected Pump fee wallet must already exist for payments below
    // the rent-exempt minimum. Other account lamports are fixture rent too.
    for key in [pda(MAYHEM, &[b"sol-vault"]), buyback(&c)] {
        c.svm
            .set_account(
                key,
                Account {
                    lamports: rent(0),
                    owner: SYSTEM,
                    ..Default::default()
                },
            )
            .unwrap();
    }
    assert_eq!(
        terms(&c),
        [
            1_073_000_000_000_000,
            30 * SOL,
            793_100_000_000_000,
            1_000_000_000_000_000,
            195,
            30
        ],
        "Pump pricing changed since the 483337056 snapshot"
    );
    assert_eq!(
        c.u64_at(&global(), 1096),
        100,
        "Pump creation-slot tax changed"
    );
    let mut clock = c.svm.get_sysvar::<Clock>();
    clock.slot = 483_337_056;
    c.svm.set_sysvar(&clock);
    c
}

fn buyback(c: &Chain) -> Address {
    key_at(&c.data(&global()), 741)
}

// Isolate upstream quoting and mint creation from the launch program. The
// buyer pays the trade. A different signer pays for all new accounts.
#[test]
#[ignore = "requires pinned Pump snapshots"]
fn pump_fills() {
    let mut c = replay(false);
    let [vt, _, available, supply, _, _] = terms(&c);
    for amount in [
        available / 7,
        available,
        vt / 4,
        vt / 4 - 1,
        vt / 4 + 1,
        vt / 2,
        237_133_492_524_409,
    ] {
        let full = amount == available;
        let mint = Keypair::new();
        let m = mint.pubkey();
        let curve = curve(m);
        let buyer = c.wallet();
        let user = buyer.pubkey();
        let payer = c.payer.pubkey();
        let recipient = buyback(&c);
        let before = c.lamports(&user);
        let fees = c.lamports(&recipient);
        let ixs = vec![
            create(payer, m, payer),
            make_ata(payer, user, m),
            init_volume(payer, user),
            buy(user, m, recipient, amount, 200 * SOL),
        ];
        c.send_v0(&ixs, &[&mint, &buyer])
            .expect("create and first buy");
        let spent = before - c.lamports(&user);
        let net = c.u64_at(&curve, 32);
        eprintln!(
            "Pump amount={amount} spent={spent} curve={net} fee={} buyback={} compute={} bytes={}",
            spent - net,
            c.lamports(&recipient) - fees,
            c.last_cu,
            c.last_size
        );
        assert_eq!(c.balance(&ata(user, m)), amount);
        assert_eq!(c.balance(&ata(curve, m)), supply - amount);
        assert_eq!(c.u64_at(&curve, 24), available - amount);
        assert_eq!(c.data(&curve)[48], full as u8);
        assert_eq!(c.supply(&m), supply);
        assert_eq!(c.prog_of(&m), TOKEN_2022);
        assert_eq!(c.data(&m)[0], 0);
        assert_eq!(c.data(&m)[44], 6);
        assert_eq!(c.data(&m)[46], 0);
        assert_eq!(c.lamports(&wsol(user)), 0);
        assert_eq!(c.lamports(&wsol(curve)), 0);
        assert_eq!((net, spent), price(&c, amount));
        assert_eq!(key_at(&c.data(&curve), 49), payer);
        assert_eq!(key_at(&c.data(&curve), 174), payer);
        assert!(c.last_size <= 1232);
    }
}

const PUMP_SLOT: u64 = 477_469_970;
const NAME: &str = "Lean launch test";
const SYMBOL: &str = "TEST";
const URI: &str = "ipfs://offline-test";

fn terms(c: &Chain) -> [u64; 6] {
    [
        c.u64_at(&global(), 73),
        c.u64_at(&global(), 81),
        c.u64_at(&global(), 89),
        c.u64_at(&global(), 97),
        c.u64_at(&fee_config(), 93) + c.u64_at(&global(), 1096),
        c.u64_at(&fee_config(), 101),
    ]
}

fn sale(c: &mut Chain, soft: u64, hard: u64, delay: u64) -> Launch {
    let kp = Keypair::new();
    let key = kp.pubkey();
    let (auth, bump) = Address::find_program_address(&[b"auth", key.as_ref()], &c.prog);
    let mint = pda(c.prog, &[b"mint", key.as_ref()]);
    let launcher = c.wallet();
    let mut p = params(c, soft, hard, 0, 0);
    p.start = c.now() + delay;
    p.end = p.start + DAY;
    Launch {
        kp,
        key,
        auth,
        bump,
        quote: 0,
        quote_asset: NATIVE_MINT,
        mint,
        tprog: TOKEN_2022,
        vault: ata(auth, mint),
        qvault: Address::default(),
        launcher_tok: Address::default(),
        team: launcher.insecure_clone(),
        launcher,
        p,
        proto: None,
        t: Terms::default(),
    }
}

fn announcement(c: &Chain, l: &Launch) -> [Instruction; 2] {
    let payer = l.launcher.pubkey();
    let mint_bump = Address::find_program_address(&[b"mint", l.key.as_ref()], &c.prog).1;
    let vault_bump = Address::find_program_address(
        &[l.auth.as_ref(), TOKEN_2022.as_ref(), l.mint.as_ref()],
        &ATA,
    )
    .1;
    let (start, end) = if l.p.start == c.now() {
        (0, DAY)
    } else {
        (l.p.start, l.p.end)
    };
    let mut data = vec![0, l.bump];
    data.extend(le(&[start, end, l.p.soft, l.p.hard]));
    data.extend([mint_bump, l.t.fill]);
    data.extend([0; 10]); // optional wallet cap in lamports or bps
    data.extend([NAME.len() as u8, SYMBOL.len() as u8, URI.len() as u8]);
    for (s, width) in [(NAME, 32), (SYMBOL, 10), (URI, 179)] {
        data.extend(s.as_bytes());
        data.resize(data.len() + width - s.len(), 0);
    }
    assert_eq!(data.len(), 270);
    data.extend(le(&terms(c)));
    data.push(vault_bump);
    let accounts = vec![
        ws(l.key),
        ws(payer),
        w(l.auth),
        ro(l.mint),
        ro(l.vault),
        ro(SYSTEM),
        ro(PUMP),
        ro(program_data()),
        ro(global()),
        ro(fee_config()),
    ];
    [
        c.create_account(&payer, &l.key, LAUNCH_SIZE, &c.prog),
        Instruction {
            program_id: c.prog,
            accounts,
            data,
        },
    ]
}

fn open(c: &mut Chain, l: &Launch, ixs: &[Instruction; 2]) {
    c.send_v0(ixs, &[&l.kp, &l.launcher]).expect("announce");
    eprintln!("Pump announce compute={} bytes={}", c.last_cu, c.last_size);
    assert_eq!(c.lamports(&l.mint), 0);
    assert_eq!(c.lamports(&l.vault), 0);
    assert_eq!(st(c, l), 1);
    let d = c.data(&l.key);
    assert_eq!(d.len(), LAUNCH_SIZE);
    assert_eq!(d[10], 6);
    assert_eq!(key_at(&d, 16), l.mint);
    assert_eq!(key_at(&d, 48), l.vault);
    assert_eq!(key_at(&d, 112), l.launcher.pubkey());
    assert_eq!(c.u64_at(&l.key, 184), l.p.start);
    assert_eq!(c.u64_at(&l.key, 192), l.p.end);
    assert_eq!(c.u64_at(&l.key, 200), l.p.end + 2 * DAY);
    assert_eq!(c.u64_at(&l.key, 208), l.p.soft);
    assert_eq!(c.u64_at(&l.key, 216), l.p.hard);
    if std::env::var("PUMP_WEB").as_deref() == Ok("1") {
        web_parity(c, l, &ixs[1]);
    }
}

fn finalize(c: &Chain, l: &Launch) -> Instruction {
    let payer = c.payer.pubkey();
    let mint = l.mint;
    let auth = l.auth;
    let pool = curve(mint);
    let sol = pda(MAYHEM, &[b"sol-vault"]);
    let accounts = vec![
        w(l.key),
        ws(payer),
        w(auth),
        w(mint),
        w(l.vault),
        w(pool),
        ro(PUMP),
        ro(pump(&[b"mint-authority"])),
        w(ata(pool, mint)),
        ro(global()),
        w(c.treasury),
        w(c.buyback),
        ro(SYSTEM),
        ro(TOKEN_2022),
        ro(ATA),
        w(MAYHEM),
        ro(pda(MAYHEM, &[b"global-params"])),
        w(sol),
        w(pda(MAYHEM, &[b"mayhem-state", mint.as_ref()])),
        w(ata(sol, mint)),
        ro(event()),
        ro(NATIVE_MINT),
        ro(TOKEN),
        w(wsol(pool)),
        w(wsol(auth)),
        w(volume(auth)),
        ro(fee_config()),
        w(buyback(c)),
        ro(program_data()),
    ];
    Instruction {
        program_id: c.prog,
        accounts,
        data: vec![4],
    }
}

#[test]
fn wire_format() {
    assert_eq!(
        fee_config(),
        address!("8Wf5TiAheLUqBrKXeYg2JtAFFMWtKdG2BSFgqUcPVwTt")
    );
    assert_eq!(discriminator("buy_v3"), [7, 5, 29, 196, 245, 23, 101, 80]);
    assert_eq!(
        discriminator("create_v2"),
        [214, 144, 76, 236, 95, 139, 49, 180]
    );
    assert_eq!(
        discriminator("init_user_volume_accumulator"),
        [94, 6, 202, 115, 255, 96, 232, 183]
    );
}

#[test]
#[ignore = "requires pinned Pump snapshots and launch build"]
fn refunds() {
    for reached in [false, true] {
        let mut c = replay(true);
        let l = sale(&mut c, SOL, 5 * SOL, if reached { 0 } else { 90 });
        let ixs = announcement(&c, &l);
        open(&mut c, &l, &ixs);
        let mut alice = participant(&mut c, &l);
        if !reached {
            assert!(contribute(&mut c, &l, &mut alice, MIN)
                .unwrap_err()
                .contains(&custom(NOT_NOW)));
            c.set_time(l.p.start);
        }
        assert!(contribute(&mut c, &l, &mut alice, MIN - 1)
            .unwrap_err()
            .contains(&custom(TOO_SMALL)));
        pay(&mut c, &l, &mut alice, MIN);
        c.set_time(l.p.end - 1);
        let total = if reached { SOL } else { SOL - 1 };
        pay(&mut c, &l, &mut alice, total - MIN);
        let finish = finalize(&c, &l);
        reject(&mut c, std::slice::from_ref(&finish), &[], &custom(NOT_NOW));
        assert!(refund(&mut c, &l, &alice).is_err());
        c.set_time(l.p.end);
        assert!(contribute(&mut c, &l, &mut alice, MIN)
            .unwrap_err()
            .contains(&custom(NOT_NOW)));
        if reached {
            c.set_time(l.p.end + 2 * DAY - 1);
            assert!(refund(&mut c, &l, &alice).is_err());
            c.warp(1);
        }
        reject(&mut c, &[finish], &[], &custom(NOT_NOW));
        refunded(&mut c, &l, &alice, total);
        assert_eq!(purse(&c, &l), 0);
        assert_eq!(c.lamports(&l.mint), 0);
    }
}

// Independent quote oracle: search all affordable token amounts instead of
// relying on the inverse-price arithmetic used in the launch program.
fn price(c: &Chain, tokens: u64) -> (u64, u64) {
    let [vt, vs, _, _, p, f] = terms(c);
    let base = (vs as u128 * tokens as u128 / (vt - tokens) as u128) as u64 + 1;
    let rounded_fee = |bps: u64| (base as u128 * bps as u128).div_ceil(10_000) as u64;
    (base, base + rounded_fee(p) + rounded_fee(f))
}

fn exact(c: &Chain, budget: u64) -> (u64, u64) {
    let mut lo = 0;
    let mut hi = terms(c)[2] + 1;
    while lo + 1 < hi {
        let mid = (lo + hi) / 2;
        if price(c, mid).1 <= budget - fee(budget) {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    let cost = price(c, lo).1;
    let mut used = budget;
    while used - fee(used) > cost {
        used -= 1;
        assert!(budget - used <= 4, "budget beyond full-curve cap");
    }
    assert_eq!(used - fee(used), cost);
    (lo, used)
}

fn settlement(mut c: Chain, cap: u64) {
    let real = terms(&c)[2];
    let max = price(&c, real).1;
    let full = cap == max + max / 19;
    let l = sale(&mut c, SOL.min(cap), cap, 0);
    let mut ann = announcement(&c, &l);
    if cap == MIN {
        ann[1].data[46..49].copy_from_slice(&[32, 10, 179]);
        ann[1].data[49..81].fill(b'L');
        ann[1].data[81..91].fill(b'X');
        ann[1].data[91 + URI.len()..270].fill(b'1');
    }
    open(&mut c, &l, &ann);
    let mut alice = participant(&mut c, &l);
    let mut bob = participant(&mut c, &l);
    let paid = (cap / 3).max(MIN);
    pay(&mut c, &l, &mut alice, paid);
    pay(&mut c, &l, &mut bob, cap);
    let finish = finalize(&c, &l);
    c.set_time(l.p.end - 1);
    reject(&mut c, std::slice::from_ref(&finish), &[], &custom(NOT_NOW));
    c.set_time(l.p.end);
    for i in [10, 11, 27] {
        let mut bad = finish.clone();
        bad.accounts[i] = w(Address::new_unique());
        reject(&mut c, &[bad], &[], &custom(WRONG_DEST));
    }
    // This rejection occurs after creation. The transaction must undo
    // the entire mint, curve, ATA and debit when volume initialization fails.
    let mut bad = finish.clone();
    bad.accounts[25] = w(Address::new_unique());
    reject(&mut c, &[bad], &[], "");
    if cap == 49_331_253_789 {
        let payer = c.payer.pubkey();
        let pool = curve(l.mint);
        c.send(&[c.transfer(&payer, &pool, SOL / 100)], &[])
            .expect("prefund curve");
    }
    if full {
        let payer = c.payer.pubkey();
        c.send(
            &[
                c.transfer(&payer, &l.mint, SOL / 100),
                c.transfer(&payer, &l.auth, SOL / 100),
                init_volume(payer, l.auth),
            ],
            &[],
        )
        .expect("prefund mint and authority, prepare user volume");
    }
    let treasury = c.lamports(&c.treasury);
    let buyback = c.lamports(&c.buyback);
    let (tokens, used) = exact(&c, cap);
    assert_eq!(full, tokens == real);
    if cap - fee(cap) == 10_225_000_000 {
        assert_eq!(tokens, 268_249_999_999_999);
    }
    let auth = c.lamports(&l.auth);
    c.send_v0(std::slice::from_ref(&finish), &[])
        .expect("settle Pump launch");
    let pool = curve(l.mint);
    eprintln!(
        "Pump full={full} raised={} used={used} bought={tokens} fee={} compute={} bytes={}",
        cap + paid,
        fee(used),
        c.last_cu,
        c.last_size
    );
    assert_eq!(st(&c, &l), 2);
    assert!(c.last_size <= 1232);
    assert_eq!(c.u64_at(&l.key, 224), tokens);
    assert_eq!(c.u64_at(&l.key, 272), used);
    assert_eq!(c.u64_at(&l.key, 280), l.p.end);
    assert_eq!(key_at(&c.data(&l.key), 320), pool);
    assert_eq!(c.lamports(&l.auth), auth);
    assert_eq!(c.lamports(&c.treasury), treasury + tre(used));
    assert_eq!(c.lamports(&c.buyback), buyback + bb(used));
    assert_eq!(c.u64_at(&pool, 32), price(&c, tokens).0);
    assert_eq!(c.u64_at(&pool, 24), real - tokens);
    assert_eq!(c.data(&pool)[48], full as u8);
    assert_eq!(key_at(&c.data(&pool), 49), l.launcher.pubkey());
    assert_eq!(c.balance(&l.vault), tokens);
    let meta = &ann[1].data[46..270];
    for (index, start) in [(0, 3), (1, 35), (2, 45)] {
        let field = &meta[start..start + meta[index] as usize];
        assert!(c.data(&l.mint).windows(field.len()).any(|w| w == field));
    }
    assert_eq!(c.balance(&ata(pool, l.mint)), terms(&c)[3] - tokens);
    assert_eq!(purse(&c, &l), cap + paid - used);
    reject(&mut c, &[finish], &[], "");
    claims(&mut c, &l, [(&alice, paid), (&bob, cap)], used, tokens);
}

#[test]
#[ignore = "requires pinned public Pump snapshots and launch build"]
fn replay_settlement() {
    // The divisible quotient at q=10 SOL and the two lamports just above
    // it all yield the same affordable token count. Each excess is retained.
    let exact = 10_225_000_000u64;
    let cap = exact + exact / 19;
    for amount in [
        MIN,
        cap,
        cap + 1,
        cap + 2,
        12 * SOL + 31,
        49_331_253_789,
        91_492_610_144,
    ] {
        settlement(replay(true), amount);
    }
}

#[test]
#[ignore = "requires pinned Pump snapshots and launch build"]
fn announcement_checks() {
    let mut c = replay(true);
    let l = sale(&mut c, SOL, 3 * SOL, 0);
    let ix = announcement(&c, &l);
    let signers = [&l.kp, &l.launcher];
    let invalid = [
        (10, DAY - 1),
        (10, 30 * DAY + 1),
        (18, MIN - 1),
        (18, 4 * SOL),
        (26, 91_492_610_145),
        (36, MIN - 1),
        (36, 4 * SOL),
    ];
    for (off, value) in invalid {
        let mut bad = ix.clone();
        bad[1].data[off..off + 8].copy_from_slice(&value.to_le_bytes());
        reject(&mut c, &bad, &signers, &custom(BAD_PARAMS));
    }
    for (off, value) in [
        (35, 2),
        (46, 33),
        (47, 0),
        (48, 180),
        (49, 31),
        (81, 32),
        (91, 127),
    ] {
        let mut bad = ix.clone();
        bad[1].data[off] = value;
        reject(&mut c, &bad, &signers, &custom(BAD_PARAMS));
    }
    for (index, err) in [
        (3, BAD_MINT),
        (4, BAD_VAULT),
        (7, VENUE),
        (8, VENUE),
        (9, 22),
    ] {
        let mut bad = ix.clone();
        bad[1].accounts[index] = ro(Address::new_unique());
        reject(&mut c, &bad, &signers, &custom(err));
    }
    for off in (270..318).step_by(8) {
        let mut bad = ix.clone();
        bad[1].data[off] ^= 1;
        reject(&mut c, &bad, &signers, &custom(22));
    }
    let mut bad = ix.clone();
    bad[1].data.pop();
    reject(&mut c, &bad, &signers, "InvalidInstructionData");
    open(&mut c, &l, &ix);
    assert_eq!(&c.data(&l.key)[376..600], &ix[1].data[46..270]);
    assert_eq!(&c.data(&l.key)[608..656], &ix[1].data[270..318]);
}

#[test]
#[ignore = "requires pinned Pump snapshots and launch build"]
fn settlement_checks() {
    let mut c = replay(true);
    let l = sale(&mut c, SOL, 3 * SOL, 0);
    let ix = announcement(&c, &l);
    open(&mut c, &l, &ix);
    let mut alice = participant(&mut c, &l);
    pay(&mut c, &l, &mut alice, SOL);
    let finish = finalize(&c, &l);
    c.set_time(l.p.end);
    for (index, err) in [
        (2, BAD_LAUNCH),
        (3, BAD_MINT),
        (4, BAD_VAULT),
        (26, 22),
        (28, VENUE),
    ] {
        let mut bad = finish.clone();
        bad.accounts[index].pubkey = Address::new_unique();
        reject(&mut c, &[bad], &[], &custom(err));
    }
    // Replay the original transaction after an upgrade or configuration change.
    for (key, offset, err) in [
        (program_data(), 4, VENUE),
        (global(), 450, VENUE),
        (global(), 73, 22),
        (global(), 1096, 22),
        (fee_config(), 93, 22),
        (fee_config(), 101, 22),
    ] {
        let prior = c.account(&key);
        let mut updated = prior.clone();
        updated.data[offset] ^= 1;
        c.svm.set_account(key, updated).unwrap();
        reject(&mut c, std::slice::from_ref(&finish), &[], &custom(err));
        c.svm.set_account(key, prior).unwrap();
    }
    for (key, err) in [(global(), VENUE), (fee_config(), 22)] {
        let prior = c.account(&key);
        let mut updated = prior.clone();
        updated.owner = Address::new_unique();
        c.svm.set_account(key, updated).unwrap();
        reject(&mut c, std::slice::from_ref(&finish), &[], &custom(err));
        c.svm.set_account(key, prior).unwrap();
    }
    assert_eq!(purse(&c, &l), SOL);
    c.set_time(l.p.end + 2 * DAY);
    refunded(&mut c, &l, &alice, SOL);
}

#[test]
#[ignore = "requires pinned Pump snapshots and launch build"]
fn fixed_and_percentage_limits() {
    for percent in [false, true] {
        let mut c = replay(true);
        let mut l = sale(&mut c, 2 * SOL, 3 * SOL, 0);
        l.t.fill = 1;
        let mut ix = announcement(&c, &l);
        if percent {
            ix[1].data[44..46].copy_from_slice(&10_000u16.to_le_bytes());
        } else {
            ix[1].data[36..44].copy_from_slice(&(2 * SOL).to_le_bytes());
        }
        open(&mut c, &l, &ix);
        let mut alice = participant(&mut c, &l);
        let bob = participant(&mut c, &l);
        // A fresh, independently signed non-canonical receipt is refused.
        assert!(contribute(&mut c, &l, &mut alice, SOL)
            .unwrap_err()
            .contains(&custom(BAD_RECEIPT)));
        wallet_cap::first(&mut c, &l, &alice, 2 * SOL, 2 * SOL);
        let top = wallet_cap::credit(&c, &l, &alice, MIN);
        reject(&mut c, &[top], &[&alice.kp], &custom(23));
        // The last request is clipped to the one SOL still available.
        wallet_cap::first(&mut c, &l, &bob, 2 * SOL, SOL);
        let top = wallet_cap::credit(&c, &l, &bob, MIN);
        reject(&mut c, &[top], &[&bob.kp], &custom(21));
        assert_eq!(purse(&c, &l), 3 * SOL);
        let finish = finalize(&c, &l);
        c.set_time(l.p.end - 1);
        reject(&mut c, std::slice::from_ref(&finish), &[], &custom(NOT_NOW));
        c.warp(1);
        c.send_v0(&[finish], &[]).expect("capped sale settlement");
        let (tokens, used) = exact(&c, 3 * SOL);
        for (user, paid) in [(&alice, 2 * SOL), (&bob, SOL)] {
            let receipt = wallet_cap::sale_receipt(&c, &l, user, 2 * SOL);
            let mut redeem = claim_ix(&c, &l, user);
            redeem.accounts[1] = w(receipt);
            let setup = make_ata(c.payer.pubkey(), user.kp.pubkey(), l.mint);
            let before = c.lamports(&user.kp.pubkey());
            c.send_v0(&[setup, redeem], &[])
                .expect("permissionless claim");
            assert_eq!(
                c.lamports(&user.kp.pubkey()),
                before + rent(RECEIPT_SIZE) + back_of(paid, 3 * SOL, used)
            );
            assert_eq!(c.balance(&user.tok), tok_of(paid, 3 * SOL, tokens));
            assert_eq!(c.lamports(&receipt), 0);
        }
    }
}

// Optional cross-check requiring only Node and the existing web dependencies.
fn web_parity(c: &Chain, l: &Launch, announce: &Instruction) {
    let out = std::process::Command::new("node")
        .arg(Path::new(env!("CARGO_MANIFEST_DIR")).join("pump-wire.mjs"))
        .arg(std::env::var_os("PUMP_FIXTURES").unwrap())
        .args([
            c.prog.to_string(),
            l.key.to_string(),
            l.launcher.pubkey().to_string(),
            c.payer.pubkey().to_string(),
            fixtures::hex(&c.data(&l.key)),
            (l.p.start == c.now()).to_string(),
        ])
        .output()
        .expect("node pump-wire.mjs");
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let wire = |ix: &Instruction| {
        let mut out = format!("{} {}", ix.program_id, fixtures::hex(&ix.data));
        for k in &ix.accounts {
            out.push_str(&format!(" {},{},{}", k.pubkey, k.is_signer, k.is_writable));
        }
        out
    };
    let (tokens, used) = exact(c, l.p.hard);
    let expected = format!(
        "{}\n{}\n{tokens} {used}\n",
        wire(announce),
        wire(&finalize(c, l))
    );
    assert_eq!(String::from_utf8(out.stdout).unwrap(), expected);
}

#[test]
#[ignore = "requires pinned Pump snapshots and launch build"]
fn sponsored_settlement() {
    let mut c = replay(true);
    let l = sale(&mut c, SOL, 10 * SOL, 0);
    let ix = announcement(&c, &l);
    open(&mut c, &l, &ix);
    let mut alice = participant(&mut c, &l);
    pay(&mut c, &l, &mut alice, 5 * SOL);
    c.set_time(l.p.end);
    let mut finish = finalize(&c, &l);
    let signer = c.wallet();
    finish.accounts[1] = w(signer.pubkey());
    reject(
        &mut c,
        std::slice::from_ref(&finish),
        &[],
        "MissingRequiredSignature",
    );
    finish.accounts[1] = ws(signer.pubkey());
    let sponsor = c.payer.pubkey();
    let fees = c.lamports(&sponsor);
    let rent = c.lamports(&signer.pubkey());
    let launcher = c.lamports(&l.launcher.pubkey());
    let contributor = c.lamports(&alice.kp.pubkey());
    c.send_v0(&[finish], &[&signer])
        .expect("independent fee and rent payers");
    let (tokens, used) = exact(&c, 5 * SOL);
    assert_eq!(c.u64_at(&l.key, 272), used);
    assert_eq!(c.balance(&l.vault), tokens);
    assert_eq!(c.lamports(&l.launcher.pubkey()), launcher);
    assert_eq!(c.lamports(&alice.kp.pubkey()), contributor);
    assert_eq!(fees - c.lamports(&sponsor), 10_000);
    let setup = rent - c.lamports(&signer.pubkey());
    assert!(setup > 0);
    assert_eq!(
        setup,
        [
            l.mint,
            l.vault,
            volume(l.auth),
            curve(l.mint),
            ata(curve(l.mint), l.mint),
            buyback(&c)
        ]
        .iter()
        .map(|key| c.lamports(key))
        .sum::<u64>()
            - chain::rent(0)
            - (used - fee(used))
    );
    eprintln!(
        "Pump sponsored settle setup={setup} compute={} bytes={}",
        c.last_cu, c.last_size
    );
}

#[test]
#[ignore = "requires pinned Pump snapshots and launch build"]
fn percentage_limit_grows_only_after_other_deposits() {
    let mut c = replay(true);
    let l = sale(&mut c, 2 * SOL, 4 * SOL, 0);
    let mut ix = announcement(&c, &l);
    ix[1].data[44..46].copy_from_slice(&5_000u16.to_le_bytes());
    open(&mut c, &l, &ix);
    let alice = participant(&mut c, &l);
    let bob = participant(&mut c, &l);
    let carol = participant(&mut c, &l);
    wallet_cap::first(&mut c, &l, &alice, SOL, SOL);
    wallet_cap::first(&mut c, &l, &bob, SOL, SOL);
    let top_up = |c: &Chain, user: &Contrib, amount| wallet_cap::credit(c, &l, user, amount);
    let too_early = top_up(&c, &alice, MIN);
    reject(&mut c, &[too_early], &[&alice.kp], &custom(23));

    // The old counter is 1 SOL and the new limit rounds down to 1,499,999,999.
    // The proposed contribution must not count towards its own allowance.
    wallet_cap::first(&mut c, &l, &carol, SOL - 1, SOL - 1);
    let over = top_up(&c, &alice, SOL / 2);
    reject(&mut c, &[over], &[&alice.kp], &custom(23));
    for user in [&alice, &bob] {
        let limit = purse(&c, &l) / 2;
        let allowed = top_up(&c, user, limit - SOL);
        c.send_v0(&[allowed], &[&user.kp]).expect("expanded limit");
        let receipt = wallet_cap::sale_receipt(&c, &l, user, SOL);
        assert_eq!(c.u64_at(&receipt, 72), limit);
    }
    assert_eq!(purse(&c, &l), 4_249_999_997);
    assert_eq!(c.u64_at(&l.key, 264), 3);
}

#[test]
#[ignore = "requires pinned Pump snapshots and launch build"]
fn signatures_and_distinct_accounts() {
    let mut c = replay(true);
    let l = sale(&mut c, SOL, 3 * SOL, 0);
    let [setup, announce] = announcement(&c, &l);
    let signers = [&l.kp, &l.launcher];
    // Create accounts separately so System signatures cannot supply missing
    // signatures to a later instruction in the same Solana transaction.
    c.send_v0(&[setup], &signers).unwrap();
    for index in [0, 1] {
        let mut missing = announce.clone();
        missing.accounts[index].is_signer = false;
        reject(&mut c, &[missing], &signers, "MissingRequiredSignature");
    }
    let mut duplicate = announce.clone();
    duplicate.accounts[4] = ro(l.mint);
    reject(&mut c, &[duplicate], &signers, "InvalidAccountData");
    c.send_v0(&[announce], &signers).expect("both signatures");

    let mut alice = participant(&mut c, &l);
    let signers = [&alice.kp, &alice.receipt];
    let setup = c.create_account(
        &alice.kp.pubkey(),
        &alice.receipt.pubkey(),
        RECEIPT_SIZE,
        &c.prog,
    );
    c.send_v0(&[setup], &signers).unwrap();
    let pay = contribute_ix(&c, &l, &alice, SOL);
    for index in [1, 2] {
        let mut missing = pay.clone();
        missing.accounts[index].is_signer = false;
        reject(&mut c, &[missing], &signers, "MissingRequiredSignature");
    }
    c.send_v0(&[pay], &signers).expect("first deposit");
    alice.opened = true;
    let mut top = contribute_ix(&c, &l, &alice, MIN);
    top.accounts[2].is_signer = false;
    reject(&mut c, &[top], &[], "MissingRequiredSignature");
    assert_eq!(purse(&c, &l), SOL);
    c.set_time(l.p.end);
    let mut duplicate = finalize(&c, &l);
    duplicate.accounts[11] = w(c.treasury);
    reject(&mut c, &[duplicate], &[], "InvalidAccountData");
    assert_eq!(c.lamports(&l.mint), 0);
}

#[test]
#[ignore = "requires pinned Pump snapshots and launch build"]
fn receipts_stay_with_their_launch() {
    let mut c = replay(true);
    let a = sale(&mut c, SOL, 3 * SOL, 0);
    let b = sale(&mut c, 2 * SOL, 3 * SOL, 0);
    for l in [&a, &b] {
        let ix = announcement(&c, l);
        open(&mut c, l, &ix);
    }
    // Same owner on both receipts. Only A reaches its target.
    let mut first = participant(&mut c, &a);
    let mut second = participant(&mut c, &b);
    second.kp = first.kp.insecure_clone();
    second.tok = ata(second.kp.pubkey(), b.mint);
    pay(&mut c, &a, &mut first, SOL);
    pay(&mut c, &b, &mut second, SOL);
    let wrong_top = contribute_ix(&c, &a, &second, MIN);
    reject(&mut c, &[wrong_top], &[&second.kp], &custom(BAD_LAUNCH));
    c.set_time(a.p.end);
    let finish = finalize(&c, &a);
    c.send_v0(&[finish], &[]).expect("settle A");
    let mut wrong_claim = claim_ix(&c, &a, &first);
    wrong_claim.accounts[1] = w(second.receipt.pubkey());
    let setup = make_ata(c.payer.pubkey(), first.kp.pubkey(), a.mint);
    reject(
        &mut c,
        &[setup.clone(), wrong_claim],
        &[],
        &custom(BAD_LAUNCH),
    );
    let wrong_refund = refund_ix(&c, &b, &first, first.usdc);
    reject(&mut c, &[wrong_refund], &[], &custom(BAD_LAUNCH));
    refunded(&mut c, &b, &second, SOL);
    let redeem = claim_ix(&c, &a, &first);
    c.send_v0(&[setup, redeem], &[]).unwrap();
    assert_eq!(c.balance(&first.tok), exact(&c, SOL).0);
    for l in [&a, &b] {
        assert_eq!(purse(&c, l), 0);
        assert_eq!(c.u64_at(&l.key, 264), 0);
    }
}

#[test]
#[ignore = "requires pinned Pump snapshots and launch build"]
fn launcher_paid_close() {
    let mut c = replay(true);
    let real = terms(&c)[2];
    let full = price(&c, real).1;
    let max = full + full / 19;
    assert_eq!(max - fee(max), full);
    assert!(max + 1 - fee(max + 1) > full);
    // The creator signs as fee payer for both transactions. BuyV3 still
    // charges the sale authority the creation-slot rate.
    let l = sale(&mut c, SOL, max, 0);
    c.payer = l.launcher.insecure_clone();
    let creator = l.launcher.pubkey();
    let start = c.lamports(&creator);
    let ix = announcement(&c, &l);
    open(&mut c, &l, &ix);
    assert_eq!(start - c.lamports(&creator), rent(LAUNCH_SIZE) + 10_000);
    let mut user = participant(&mut c, &l);
    // The last lamport to the maximum changes the completion flag.
    pay(&mut c, &l, &mut user, max - 1);
    c.set_time(l.p.end);
    let before = c.lamports(&creator);
    let recipient = buyback(&c);
    let previous = c.lamports(&recipient);
    let finish = finalize(&c, &l);
    c.send_v0(&[finish], &[])
        .expect("creator funds settlement setup");
    let curve = curve(l.mint);
    let (bought, used) = exact(&c, max - 1);
    let (base, spent) = price(&c, bought);
    assert_eq!(c.u64_at(&l.key, 272), used);
    assert_eq!(c.balance(&l.vault), bought);
    assert!(bought < real);
    assert_eq!(c.data(&curve)[48], 0);
    assert_eq!(key_at(&c.data(&curve), 49), creator);
    assert_eq!(key_at(&c.data(&curve), 174), creator);
    let creator_fee = (base * 30).div_ceil(10_000);
    assert_eq!(c.u64_at(&curve, 125), creator_fee);
    let buyback_paid = c.lamports(&recipient) - previous;
    let protocol_retained = c.u64_at(&curve, 133);
    assert_eq!(base + creator_fee + protocol_retained + buyback_paid, spent);
    assert_eq!(spent + fee(used), used);
    let setup = [l.mint, l.vault, volume(l.auth), curve, ata(curve, l.mint)]
        .iter()
        .map(|key| c.lamports(key))
        .sum::<u64>()
        + buyback_paid
        - spent;
    assert_eq!(before - c.lamports(&creator), setup + 5_000);
    eprintln!(
        "Pump creator close setup={setup} accrued={creator_fee} amount={bought} bytes={}",
        c.last_size
    );
}
