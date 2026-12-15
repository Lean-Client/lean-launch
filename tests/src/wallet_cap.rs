//! Optional wallet-cap and profile tests. The normal v5 binary does not
//! compile this module. Run after building the selected test artifacts.
//!   cargo test --release --offline --locked --manifest-path tests/Cargo.toml wallet_cap:: -- --ignored --test-threads=1
//! Append a group and venue to the filter to select one artifact.
//! All signers and accounts live only inside the local LiteSVM test.
use super::*;

#[derive(Clone, Copy, PartialEq)]
pub(super) enum Release {
    Scheduled,
    Instant,
    /// None retains the USDC mint. Some installs a different SPL mint.
    Quote(Option<u8>),
    /// Venue 4 also accepts plain or metadata-only Token-2022 quotes.
    Quote2022(bool),
}

impl Release {
    pub(super) fn configure(self, c: &mut Chain, q: u8) -> u64 {
        if let Self::Quote2022(metadata) = self {
            assert_eq!(q, 1);
            return c.custom_quote_2022(metadata);
        }
        if let Self::Quote(decimals) = self {
            assert_eq!(q, 1);
            if let Some(decimals) = decimals {
                c.custom_quote(decimals, true);
                return 10u64.pow(decimals as u32);
            }
        }
        unit(q)
    }
}

/// Replay Finalize with a different quote account, mint or fee recipient.
/// Each failure must reach the program and leave the balances untouched.
pub(super) fn reject_quote_changes(
    c: &mut Chain,
    l: &Launch,
    good: &[Instruction],
    signers: &[&Keypair],
) {
    let sale = c.data(&l.key);
    let funds = purse(c, l);
    let fees = fee_balances(c, 1);
    let alt = c.token_account(&l.qmint(), &l.auth);
    c.mint_to(&l.qmint(), &alt, funds);
    let diverted = c.token_account(&l.qmint(), &l.launcher.pubkey());
    for (index, key) in [
        (6, alt), (7, USDC), (10, diverted), (11, diverted), (10, TREASURY_USDC)
    ] {
        let mut changed = good.to_vec();
        changed.last_mut().unwrap().accounts[index].pubkey = key;
        let err = c.send_v0(&changed, signers).unwrap_err();
        assert!(err.contains("InstructionError"), "{err}");
        assert_eq!(c.data(&l.key), sale);
        assert_eq!(purse(c, l), funds);
        assert_eq!(c.balance(&alt), funds);
        assert_eq!(c.balance(&diverted), 0);
        assert_eq!(fee_balances(c, 1), fees);
    }
}

const CAP: u32 = 23;
pub(super) const FULL: u32 = 21;
const PRESALE: u64 = 400_000_000_000_000;
const DEV_CPMM: Address = address!("CPMDWBwJDtYax9qW7AyRuVC19Cc4L4Vcy4n2BHAbHkCW");
const DEV_CONFIG: Address = address!("9zSzfkYy6awexsHvmggeH36pfVUdDGyCcwmjT3AQPBj6");

fn minimum(q: u8) -> u64 {
    if q == 0 {
        SOL / 100
    } else {
        1_000_000
    }
}
pub(super) fn unit(q: u8) -> u64 {
    if q == 0 {
        SOL
    } else {
        1_000_000
    }
}
pub(super) fn seed(launch: Address) -> [u8; 32] {
    launch.to_bytes().map(|x| (x & 63) + b'0')
}
fn derived(c: &Chain, base: Address, bytes: &[u8; 32]) -> Address {
    Address::create_with_seed(&base, std::str::from_utf8(bytes).unwrap(), &c.prog).unwrap()
}
fn receipt(c: &Chain, l: &Launch, u: &Contrib) -> Address {
    derived(c, u.kp.pubkey(), &seed(l.key))
}

// SystemInstruction::CreateAccountWithSeed (base pays) or AllocateWithSeed.
// Encode the bincode fields as in the existing System create_account helper.
// The receipt never signs. System validates the hash and the base signature.
pub(super) fn seeded(c: &Chain, base: Address, bytes: [u8; 32], create: bool) -> Instruction {
    let key = derived(c, base, &bytes);
    let mut data = (if create { 3u32 } else { 9u32 }).to_le_bytes().to_vec();
    data.extend_from_slice(base.as_ref());
    data.extend_from_slice(&32u64.to_le_bytes());
    data.extend(bytes);
    if create {
        data.extend_from_slice(&rent(RECEIPT_SIZE).to_le_bytes());
    }
    data.extend_from_slice(&(RECEIPT_SIZE as u64).to_le_bytes());
    data.extend_from_slice(c.prog.as_ref());
    let accounts = if create { vec![ws(base), w(key)] } else { vec![w(key), rs(base)] };
    Instruction { program_id: SYSTEM, accounts, data }
}

fn announce_cap(c: &Chain, l: &Launch, cap: u64) -> Instruction {
    let mut ix = announce_ix(c, l);
    assert_eq!(ix.data.len(), 304);
    ix.data.extend_from_slice(&cap.to_le_bytes());
    ix
}

fn at(mut ix: Instruction, address: Address) -> Instruction {
    ix.accounts[1] = w(address);
    ix
}
pub(super) fn credit(c: &Chain, l: &Launch, u: &Contrib, amount: u64) -> Instruction {
    at(contribute_ix(c, l, u, amount), receipt(c, l, u))
}

// Confirm that the last instruction failed, not an earlier System setup
// instruction with the same error number. Snapshot all writable accounts
// other than the test's separate transaction fee payer to verify rollback.
#[track_caller]
fn reject(c: &mut Chain, ixs: &[Instruction], signers: &[&Keypair], expected: &str) {
    let before: Vec<_> = ixs
        .iter()
        .flat_map(|ix| &ix.accounts)
        .filter(|m| m.is_writable && m.pubkey != c.payer.pubkey())
        .map(|m| (m.pubkey, c.account(&m.pubkey)))
        .collect();
    let err = c.send(ixs, signers).expect_err("transaction unexpectedly passed");
    let index = budget().len() + ixs.len() - 1;
    assert_eq!(err, format!("InstructionError({index}, {expected})"));
    for (key, prior) in before {
        assert!(c.account(&key) == prior, "failed transaction changed a writable account");
    }
}

fn prepare_sale(c: &mut Chain, q: u8, hard: u64, strict: bool) -> Launch {
    let p = params(c, 10 * unit(q), hard, PRESALE, 0);
    let mut l = prepare(c, q, Tok::Spl, p);
    l.t.fill = u8::from(strict);
    if c.venue == Venue::Cpmm && c.amm == AMM_DEV {
        l.t.config = DEV_CONFIG;
    }
    l
}
fn assert_cap(c: &Chain, l: &Launch, cap: u64) {
    let d = c.data(&l.key);
    assert_eq!(d.len(), LAUNCH_SIZE);
    let word = |i| u32::from_le_bytes(d[i..i + 4].try_into().unwrap()) as u64;
    assert_eq!(word(356) | (word(372) << 32), cap);
    assert_eq!((d[352], d[368], d[600]), (1, 2, l.t.fill));
    assert_eq!((c.u64_at(&l.key, 360), c.u64_at(&l.key, 376)), (l.p.tp, l.p.tpool));
}
fn start(c: &mut Chain, l: &Launch, cap: u64) {
    let ix = announce_cap(c, l, cap);
    c.send(&[ix], &[&l.kp, &l.launcher]).expect("capped Announce");
    assert_cap(c, l, cap);
    // No token fee on issuance or funding.
    assert_eq!(c.balance(&l.launcher_tok), 0);
    assert_eq!(c.balance(&l.vault), l.supply());
    c.set_time(l.p.start);
}
fn held(c: &Chain, l: &Launch, u: &Contrib, amount: u64) {
    let key = receipt(c, l, u);
    let a = c.account(&key);
    assert!(a.owner == c.prog);
    assert_eq!(a.data.len(), RECEIPT_SIZE);
    assert_eq!(&a.data[..8], b"LLRCPT01");
    assert!(&a.data[8..40] == l.key.as_ref());
    assert!(&a.data[40..72] == u.kp.pubkey().as_ref());
    assert_eq!(c.u64_at(&key, 72), amount);
}
fn totals(c: &Chain, l: &Launch, raised: u64, open: u64) {
    assert_eq!((c.u64_at(&l.key, 256), c.u64_at(&l.key, 264)), (raised, open));
    assert_eq!(purse(c, l), raised);
}
pub(super) fn first(c: &mut Chain, l: &Launch, u: &Contrib, requested: u64, taken: u64) {
    let setup = seeded(c, u.kp.pubkey(), seed(l.key), true);
    let ix = credit(c, l, u, requested);
    let before = qbal(c, l, u);
    c.send(&[setup, ix], &[&u.kp]).expect("seeded receipt and first deposit");
    let rent_paid = if l.quote == 0 { rent(RECEIPT_SIZE) } else { 0 };
    assert_eq!(before - qbal(c, l, u), taken + rent_paid);
    held(c, l, u, taken);
}
fn top_up(c: &mut Chain, l: &Launch, u: &Contrib, requested: u64, taken: u64) {
    let old = c.u64_at(&receipt(c, l, u), 72);
    let before = qbal(c, l, u);
    let ix = credit(c, l, u, requested);
    c.send(&[ix], &[&u.kp]).expect("receipt top-up");
    assert_eq!(before - qbal(c, l, u), taken);
    held(c, l, u, old + taken);
}

fn parameters(c: &mut Chain, q: u8) {
    let hard = 20 * unit(q);
    let l = prepare_sale(c, q, hard, false);
    let min = minimum(q);
    let signers = [&l.kp, &l.launcher];
    for n in [304, 311, 313] {
        let mut ix = announce_cap(c, &l, min);
        ix.data.resize(n, 0);
        reject(c, &[ix], &signers, "InvalidInstructionData");
    }
    for cap in [0, min - 1, hard + 1, u64::MAX] {
        let ix = announce_cap(c, &l, cap);
        reject(c, &[ix], &signers, &custom(BAD_PARAMS));
    }
    start(c, &l, min);
    let a = contributor(c, &l);
    first(c, &l, &a, min, min);
    let ix = credit(c, &l, &a, min);
    reject(c, &[ix], &[&a.kp], &custom(CAP));

    // Exact hard cap and a value with both native 32-bit words set.
    // Use the same test for USDC, where ordinary caps fit in the low word.
    for cap in [hard, 1u64 << 32, (1u64 << 32) + min + 17] {
        let l = prepare_sale(c, q, cap.max(hard), false);
        start(c, &l, cap);
        let u = contributor(c, &l);
        first(c, &l, &u, cap - 1, cap - 1);
        top_up(c, &l, &u, 1, 1);
        totals(c, &l, cap, 1);
    }
    // All high bits are valid when the global hard cap also allows them.
    let l = prepare_sale(c, q, u64::MAX, false);
    start(c, &l, u64::MAX);
    let u = contributor(c, &l);
    first(c, &l, &u, min, min);
    let wrapped = credit(c, &l, &u, u64::MAX);
    reject(c, &[wrapped], &[&u.kp], &custom(CAP));
}
fn deterministic(c: &mut Chain, q: u8) {
    let min = minimum(q);
    let cap = 4 * min + 7;
    let l = prepare_sale(c, q, 20 * unit(q), false);
    start(c, &l, cap);
    let a = contributor(c, &l);
    let b = contributor(c, &l);
    let base = a.kp.pubkey();
    let key = receipt(c, &l, &a);
    let correct = seed(l.key);
    let mut changed = correct;
    changed[31] ^= 1;
    assert_ne!(changed, correct);

    // The alternate accounts have the right size and program owner. Even
    // a normal v5 receipt with its own valid signature cannot open a counter.
    for (signer, bytes) in [(&a.kp, changed), (&a.kp, seed(Address::new_unique())), (&b.kp, correct)] {
        let other = derived(c, signer.pubkey(), &bytes);
        assert!(other != key);
        let setup = seeded(c, signer.pubkey(), bytes, true);
        let ix = at(contribute_ix(c, &l, &a, min), other);
        reject(c, &[setup, ix], &[signer, &a.kp], &custom(BAD_RECEIPT));
    }

    // Two credits in one transaction use the same counter. Overflow in the
    // second reverses account creation, the first transfer and all counters.
    let create = seeded(c, base, correct, true);
    let first_ix = credit(c, &l, &a, 2 * min);
    let excess = credit(c, &l, &a, 2 * min + 8);
    reject(c, &[create.clone(), first_ix.clone(), excess.clone()], &[&a.kp], &custom(CAP));
    totals(c, &l, 0, 0);
    assert_eq!(c.lamports(&key), 0);

    let small = credit(c, &l, &a, min - 1);
    reject(c, &[create.clone(), small], &[&a.kp], &custom(TOO_SMALL));
    let too_much = credit(c, &l, &a, cap + 1);
    reject(c, &[create, too_much], &[&a.kp], &custom(CAP));

    // A third party sent some lamports before this receipt was created.
    // Fund only the missing rent and allocate the pre-existing System account.
    let donor = c.wallet();
    let dust = rent(0) + 1;
    let transfer = c.transfer(&donor.pubkey(), &key, dust);
    c.send(&[transfer], &[&donor]).expect("pre-fund seeded receipt");
    let fund = c.transfer(&base, &key, rent(RECEIPT_SIZE) - dust);
    let allocate = seeded(c, base, correct, false);
    let second = credit(c, &l, &a, min);
    c.send(&[fund, allocate, first_ix, second.clone()], &[&a.kp]).expect("allocate and credit twice");
    assert_eq!(c.lamports(&key), rent(RECEIPT_SIZE));
    held(c, &l, &a, 3 * min);
    totals(c, &l, 3 * min, 1);
    let mut unsigned = second.clone();
    unsigned.accounts[2].is_signer = false;
    reject(c, &[unsigned], &[], "MissingRequiredSignature");
    // Both handlers record the credit before checking the transfer accounts.
    // A subsequent refusal must roll the updated counters back too.
    let mut invalid = second.clone();
    if q == 0 {
        invalid.accounts[3] = ro(TOKEN);
        reject(c, &[invalid], &[&a.kp], "IncorrectProgramId");
    } else {
        invalid.accounts[3] = w(b.usdc);
        reject(c, &[invalid], &[&a.kp], &custom(WRONG_DEST));
    }
    reject(c, &[second.clone(), second.clone()], &[&a.kp], &custom(CAP));
    let wrap = credit(c, &l, &a, u64::MAX);
    reject(c, &[wrap], &[&a.kp], &custom(CAP));
    top_up(c, &l, &a, min, min);

    // Only the exact residual can be requested below the usual minimum.
    for amount in [0, 6, 8] {
        let ix = credit(c, &l, &a, amount);
        reject(c, &[ix], &[&a.kp], &custom(TOO_SMALL));
    }
    reject(c, &[second.clone()], &[&a.kp], &custom(CAP));
    top_up(c, &l, &a, 7, 7);
    reject(c, &[second], &[&a.kp], &custom(CAP));

    // Attempt to restart the capped wallet with a fresh signed v5 receipt.
    let legacy = c.create_account(&base, &a.receipt.pubkey(), RECEIPT_SIZE, &c.prog);
    let ix = contribute_ix(c, &l, &a, min);
    reject(c, &[legacy, ix], &[&a.kp, &a.receipt], &custom(BAD_RECEIPT));
    if q == 1 {
        let alternate = c.token_account(&USDC, &base);
        c.mint_to(&USDC, &alternate, min);
        let mut changed_source = credit(c, &l, &a, min);
        changed_source.accounts[3] = w(alternate);
        reject(c, &[changed_source], &[&a.kp], &custom(CAP));
    }
    first(c, &l, &b, cap, cap);
    let swapped = at(credit(c, &l, &b, min), key);
    reject(c, &[swapped], &[&b.kp], &custom(BAD_RECEIPT));
    held(c, &l, &a, cap);
    held(c, &l, &b, cap);
    totals(c, &l, 2 * cap, 2);
    assert_cap(c, &l, cap);

    // Missing soft cap. Refund both contributions to their owners without
    // requiring signatures, after which the launcher recovers all tokens.
    c.set_time(l.p.end + 1);
    for u in [&a, &b] {
        let ix = at(refund_ix(c, &l, u, u.usdc), receipt(c, &l, u));
        let before = qbal(c, &l, u);
        let sol = c.lamports(&u.kp.pubkey());
        c.send(&[ix.clone()], &[]).expect("refund");
        assert_payment(c, &l, u, before, sol, cap, receipt(c, &l, u));
        assert_eq!(c.balance(&u.tok), 0);
        assert!(c.send(&[ix], &[]).is_err());
    }
    assert_eq!(purse(c, &l), 0);
    assert_eq!(c.u64_at(&l.key, 264), 0);
    assert_eq!(c.u64_at(&l.key, 288), 2 * cap);
    reclaim(c, &l).expect("full token reclaim");
    assert_eq!(c.balance(&l.launcher_tok), l.supply());
    assert_eq!(c.balance(&l.vault), 0);
    assert_cap(c, &l, cap);
}

fn independent_launches(c: &mut Chain, q: u8) {
    let cap = minimum(q);
    let a = prepare_sale(c, q, 20 * unit(q), false);
    let b = prepare_sale(c, q, 20 * unit(q), false);
    c.send(&[announce_cap(c, &b, cap)], &[&b.kp, &b.launcher]).unwrap();
    start(c, &a, cap);
    let user = contributor(c, &a);
    first(c, &a, &user, cap, cap);
    let first_address = receipt(c, &a, &user);
    assert!(first_address != receipt(c, &b, &user));
    // An initialized, genuine receipt from another live launch is invalid.
    let wrong = at(credit(c, &b, &user, cap), first_address);
    reject(c, &[wrong], &[&user.kp], &custom(BAD_RECEIPT));
    first(c, &b, &user, cap, cap);
    for l in [&a, &b] {
        totals(c, l, cap, 1);
        held(c, l, &user, cap);
    }
}

fn assert_payment(c: &Chain, l: &Launch, u: &Contrib, before: u64, sol: u64, back: u64, key: Address) {
    let extra = if l.quote == 0 { rent(RECEIPT_SIZE) } else { 0 };
    assert_eq!(qbal(c, l, u) - before, back + extra);
    assert_eq!(c.lamports(&u.kp.pubkey()) - sol, rent(RECEIPT_SIZE) + if l.quote == 0 { back } else { 0 });
    assert_eq!(c.lamports(&key), 0);
}

pub(super) fn fee_balances(c: &Chain, q: u8) -> (u64, u64) {
    if q == 0 {
        (c.lamports(&c.treasury), c.lamports(&c.buyback))
    } else {
        let (treasury, buyback) = c.fee_accounts(q);
        (c.balance(&treasury), c.balance(&buyback))
    }
}
fn settlement(c: &mut Chain, q: u8, strict: bool) {
    let u = unit(q);
    let hard = 20 * u;
    let cap = 12 * u;
    let l = prepare_sale(c, q, hard, strict);
    start(c, &l, cap);
    let a = contributor(c, &l);
    let b = contributor(c, &l);
    first(c, &l, &a, 11 * u, 11 * u);
    first(c, &l, &b, 6 * u, 6 * u);
    // At 17 of 20, a 5-unit request clips to 3 under strict fill. Even
    // after clipping it still exceeds wallet A's remaining 1 unit.
    let ix = credit(c, &l, &a, 5 * u);
    reject(c, &[ix], &[&a.kp], &custom(CAP));
    totals(c, &l, 17 * u, 2);
    let (paid_a, paid_b) = if strict {
        // Wallet B has 6 left under its cap. Of a request for 10, the
        // hard cap admits 3. Check the actual debit before finalizing.
        top_up(c, &l, &b, 10 * u, 3 * u);
        let ix = credit(c, &l, &a, u);
        reject(c, &[ix], &[&a.kp], &custom(FULL));
        c.warp(5);
        assert!(c.now() < l.p.end);
        (11 * u, 9 * u)
    } else {
        top_up(c, &l, &a, u, u);
        top_up(c, &l, &b, 5 * u, 5 * u);
        let ix = credit(c, &l, &a, u);
        reject(c, &[ix], &[&a.kp], &custom(CAP));
        c.set_time(l.p.end + 1);
        (12 * u, 11 * u)
    };
    finish(c, &l, cap, &a, paid_a, &b, paid_b);
}

pub(super) fn sale_receipt(c: &Chain, l: &Launch, user: &Contrib, cap: u64) -> Address {
    if cap == 0 {
        user.receipt.pubkey()
    } else {
        receipt(c, l, user)
    }
}

/// Exercise the issuer's real freeze instruction after settlement. A
/// nonzero quote payment must fail atomically until its accounts thaw.
/// On the zero path, the quote keys may be read-only and the destination
/// may even be an associated address that has not been created.
pub(super) fn claim_with_freeze(
    c: &mut Chain, l: &Launch, user: &Contrib, ix: &Instruction, back: u64, missing: bool
) {
    if l.quote != 1 || l.qmint() == USDC {
        c.send(std::slice::from_ref(ix), &[]).expect("permissionless claim");
        return;
    }
    if back != 0 {
        for address in [l.qvault, user.usdc] {
            c.freeze(&address, true).unwrap();
            reject(c, std::slice::from_ref(ix), &[], &custom(WRONG_QUOTE));
            c.freeze(&address, false).unwrap();
        }
        c.send(std::slice::from_ref(ix), &[]).expect("thawed excess");
        return;
    }
    c.freeze(&l.qvault, true).unwrap();
    c.freeze(&user.usdc, true).unwrap();
    let vault = c.account(&l.qvault);
    let recipient = c.account(&user.usdc);
    assert_eq!(vault.data[108], 2);
    assert_eq!(recipient.data[108], 2);
    let mut zero = ix.clone();
    zero.accounts[8] = ro(user.usdc);
    zero.accounts[9] = ro(l.qvault);
    if missing {
        let absent = c.ata_addr(&l.qmint(), &user.kp.pubkey());
        assert_eq!(c.lamports(&absent), 0);
        zero.accounts[8] = ro(absent);
    }
    let mut bad = zero.clone();
    bad.accounts[9] = ro(c.token_account(&l.qmint(), &l.auth));
    reject(c, &[bad], &[], &custom(BAD_VAULT));
    let other = Address::new_unique();
    c.put_mint(&other, &c.prog_of(&l.qmint()), 8, None, None, 0);
    let mut bad = zero.clone();
    bad.accounts[10] = ro(other);
    reject(c, &[bad], &[], &custom(WRONG_QUOTE));
    if zero.accounts.len() > 12 {
        let mut leak = zero.clone();
        leak.accounts.push(w(l.qvault));
        reject(c, &[leak], &[], &custom(BAD_VAULT));
    }
    c.send(&[zero], &[]).expect("sold tokens without a quote transfer");
    assert_eq!(c.account(&l.qvault), vault);
    assert_eq!(c.account(&user.usdc), recipient);
    c.freeze(&l.qvault, false).unwrap();
    c.freeze(&user.usdc, false).unwrap();
}

fn finish(c: &mut Chain, l: &Launch, cap: u64, a: &Contrib, paid_a: u64, b: &Contrib, paid_b: u64) {
    let q = l.quote;
    let hard = l.p.hard;
    let raised = paid_a + paid_b;
    totals(c, l, raised, 2);
    // The local CPMM binary checks its own mainnet ID. As in the v5
    // harness, devnet CPMM uses its real config ID but stops before CPI.
    if c.venue == Venue::Cpmm && c.amm == AMM_DEV {
        return;
    }

    let (t0, b0) = fee_balances(c, q);
    finalize(c, l, &FinOpts::default()).expect("Finalize");
    assert_eq!(st(c, l), 2);
    assert_eq!(c.u64_at(&l.key, 272), hard);
    assert_eq!(c.u64_at(&l.key, 280), c.now());
    assert_cap(c, l, cap);
    let pool = pool_of(c, l);
    assert!(lp_locked(c, l, &pool));
    let offered = hard - fee(hard);
    let quote_dust = offered - c.balance(&pool.vault_q);
    let token_dust = l.p.tpool - c.balance(&pool.vault_t);
    assert!(quote_dust <= if q == 0 { 16 } else { offered / 100_000 });
    assert!(token_dust <= l.p.tpool / 100_000);
    let (t1, b1) = fee_balances(c, q);
    let to_buyback = if q == 0 { quote_dust } else { 0 };
    assert_eq!((t1 - t0, b1 - b0), (tre(hard), bb(hard) + to_buyback));
    assert_eq!(t1 - t0 + b1 - b0 - to_buyback, hard / 20);
    assert_eq!(c.balance(&l.vault), PRESALE + token_dust);
    let excess = raised - hard;
    let left = if q == 0 { 0 } else { quote_dust };
    assert_eq!(purse(c, l), excess + left);

    let mut total_tokens = 0;
    let mut total_back = 0;
    let wrong = at(claim_ix(c, l, a), sale_receipt(c, l, b, cap));
    reject(c, &[wrong], &[], &custom(BAD_RECEIPT));
    for (user, amount) in [(a, paid_a), (b, paid_b)] {
        let before = qbal(c, l, user);
        let sol = c.lamports(&user.kp.pubkey());
        let key = sale_receipt(c, l, user, cap);
        let ix = at(claim_ix(c, l, user), key);
        if q == 1 && l.qmint() != USDC && back_of(amount, raised, hard) > 0 {
            let diverted = c.token_account(&l.qmint(), &l.launcher.pubkey());
            let alt = c.token_account(&l.qmint(), &l.auth);
            c.mint_to(&l.qmint(), &alt, excess);
            for (slot, address, code) in [
                (8, diverted, WRONG_DEST), (9, alt, BAD_VAULT), (10, USDC, WRONG_QUOTE)
            ] {
                let mut wrong = ix.clone();
                wrong.accounts[slot].pubkey = address;
                reject(c, &[wrong], &[], &custom(code));
            }
        }
        let tokens = tok_of(amount, raised, PRESALE);
        let back = back_of(amount, raised, hard);
        claim_with_freeze(c, l, user, &ix, back, user.kp.pubkey() == b.kp.pubkey());
        assert_eq!(c.balance(&user.tok), tokens);
        assert_payment(c, l, user, before, sol, back, key);
        assert!(c.send(&[ix], &[]).is_err());
        total_tokens += tokens;
        total_back += back;
    }
    assert_eq!(c.u64_at(&l.key, 264), 0);
    assert_eq!(c.u64_at(&l.key, 288), total_back);
    assert_eq!(c.u64_at(&l.key, 296), total_tokens);
    assert_eq!(purse(c, l), excess - total_back + left);
    assert_eq!(c.balance(&l.vault), PRESALE - total_tokens + token_dust);
    assert_eq!(fee_balances(c, q), (t1, b1));
    assert_cap(c, l, cap);
}

fn strict_remainders(c: &mut Chain, q: u8) {
    let min = minimum(q);
    let hard = 20 * unit(q) + 1;
    let limit = 10 * unit(q) + 7;
    let l = prepare_sale(c, q, hard, true);
    start(c, &l, limit);
    let a = contributor(c, &l);
    let b = contributor(c, &l);
    let d = contributor(c, &l);
    first(c, &l, &a, limit - 7, limit - 7);
    let ix = credit(c, &l, &a, 6);
    reject(c, &[ix], &[&a.kp], &custom(TOO_SMALL));
    top_up(c, &l, &a, 7, 7);
    first(c, &l, &b, hard - limit - 1, hard - limit - 1);
    // The strict hard-cap residue is below the normal minimum. A new
    // wallet may request the minimum and only that last unit is taken.
    first(c, &l, &d, min, 1);
    totals(c, &l, hard, 3);
}

fn run(venue: Venue, suffix: &str, q: u8) {
    assert!(
        std::env::var_os("FIXTURES").is_none() && std::env::var_os("LOGS").is_none(),
        "Run wallet-cap tests without fixture recording or transaction logs"
    );
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let name = match venue {
        Venue::Amm => "amm",
        Venue::Cpmm => "cpmm",
        Venue::Damm => "damm",
    };
    let path = format!("build/lean_launch_{name}_capped{suffix}.so");
    let bytes = std::fs::read(root.join(&path)).unwrap_or_else(|_| panic!("Build {path} first"));
    let dev = suffix == "_devnet";
    let mut c = Chain::new_on(&bytes, venue, &root, dev);
    if dev && venue == Venue::Cpmm {
        let template = c.account(&CPMM_CONFIG);
        c.svm.set_account(DEV_CONFIG, Account { owner: DEV_CPMM, ..template }).unwrap();
    }
    parameters(&mut c, q);
    deterministic(&mut c, q);
    independent_launches(&mut c, q);
    strict_remainders(&mut c, q);
    settlement(&mut c, q, true);
    settlement(&mut c, q, false);
}

macro_rules! group {
    ($group:ident, $suffix:literal, $quote:literal) => {
        mod $group {
            use super::*;
            #[test]
            #[ignore = "requires the optional wallet-cap ELF"]
            fn amm() {
                run(Venue::Amm, $suffix, $quote);
            }
            #[test]
            #[ignore = "requires the optional wallet-cap ELF"]
            fn cpmm() {
                run(Venue::Cpmm, $suffix, $quote);
            }
            #[test]
            #[ignore = "requires the optional wallet-cap ELF"]
            fn damm() {
                run(Venue::Damm, $suffix, $quote);
            }
        }
    };
}
group!(main_builds, "", 0);
group!(test_quotes, "_test", 1);
group!(devnet_builds, "_devnet", 0);

// Public profile storage is a client convention for ordinary presales.
// The program copies these bytes without parsing a profile or fetching it.
// The CID is SHA2-256 over the DAG-PB block 0a020801, encoded as CIDv0.
const IPFS_PROFILE: &str = "LLP1:QmUNLLsPACCz1vLxQVkXqqLX5R1X345qqfHbsf67hvA3Nn";
const DIRECT_PROFILE: &str = "LLD1:m/0123456789abcdef";

fn profile_bytes(locator: &str) -> [u8; 64] {
    let mut out = [0u8; 64];
    out[..locator.len()].copy_from_slice(locator.as_bytes());
    out
}

fn check_profile(c: &Chain, l: &Launch, profile: &[u8; 64], cap: u64) {
    let d = c.data(&l.key);
    assert_eq!(d.len(), 744);
    // Protocol allocation, authority modes, seed length, bump, ID and
    // derived destination stay empty. The halves surround the destination.
    assert!(d[456..504].iter().all(|b| *b == 0));
    assert!(d[504..536] == profile[..32]);
    assert!(d[536..568].iter().all(|b| *b == 0));
    assert!(d[568..600] == profile[32..]);
    assert!(d[16..48] == *l.mint.as_ref() && d[48..80] == *l.vault.as_ref());
    assert!(d[112..144] == *l.launcher.pubkey().as_ref() && d[144..176] == *l.team.pubkey().as_ref());
    assert_eq!(c.u64_at(&l.key, 448), 9500);
    assert!(d[600..708] == l.t.bytes());
    assert_cap(c, l, cap);
    let mint = c.data(&l.mint);
    assert_eq!(&mint[..4], &[0; 4]);
    assert_eq!(&mint[46..50], &[0; 4]);
    assert_eq!(c.u64_at(&l.mint, 36), l.supply());
}

pub(super) fn sale_ix(c: &Chain, l: &Launch, cap: u64) -> Instruction {
    if cap == 0 {
        announce_ix(c, l)
    } else {
        announce_cap(c, l, cap)
    }
}

pub(super) fn open_now(c: &Chain, l: &mut Launch, ix: &mut Instruction) {
    l.p.start = c.now();
    l.p.end = l.p.start + 86_400;
    ix.data[2..10].fill(0);
    ix.data[10..18].copy_from_slice(&86_400u64.to_le_bytes());
}

pub(super) fn assert_window(c: &Chain, l: &Launch, announced: u64) {
    assert_eq!(c.u64_at(&l.key, 176), announced);
    assert_eq!(c.u64_at(&l.key, 184), l.p.start);
    assert_eq!(c.u64_at(&l.key, 192), l.p.end);
    assert_eq!(c.u64_at(&l.key, 200), l.p.end + 172_800);
}

pub(super) fn deposit(c: &mut Chain, l: &Launch, cap: u64, amount: u64) -> Contrib {
    let mut user = contributor(c, l);
    if cap == 0 {
        contribute(c, l, &mut user, amount).expect("v5 contribution");
    } else {
        first(c, l, &user, amount, amount);
    }
    user
}

fn ordinary_profile(c: &mut Chain, cap: u64, locator: &str) {
    let l = prepare_sale(c, 0, 20 * SOL, false);
    let mut ix = sale_ix(c, &l, cap);
    assert_eq!(ix.data.len(), if cap == 0 { 304 } else { 312 });
    assert!(ix.data[42..46].iter().all(|b| *b == 0));
    assert!(ix.data[100..196].iter().all(|b| *b == 0));
    let profile = profile_bytes(locator);
    ix.data[132..196].copy_from_slice(&profile);
    c.send(&[ix], &[&l.kp, &l.launcher]).expect("Announce with optional profile");
    check_profile(c, &l, &profile, cap);
    assert_eq!(c.balance(&l.launcher_tok), 0);
    assert_eq!(c.balance(&l.vault), l.supply());

    c.set_time(l.p.start);
    let a = deposit(c, &l, cap, 12 * SOL);
    let b = deposit(c, &l, cap, 11 * SOL);
    c.set_time(l.p.end + 1);
    // Same pro-rata example, fees, LP ownership, token conservation and
    // permissionless claims as above. A zero cap denotes the original v5.
    finish(c, &l, cap, &a, 12 * SOL, &b, 11 * SOL);
    check_profile(c, &l, &profile, cap);
}

fn protocol_control(c: &mut Chain, cap: u64) {
    let mut protocol = make_protocol(c, 60_000, None);
    protocol.tokens = 30_000_000_000_000;
    protocol.mint_mode = 1;
    protocol.lp_mode = 1;
    let mut p = params(c, 10 * SOL, 20 * SOL, PRESALE, 0);
    p.bps = 6000;
    p.tpool = PRESALE * 6000 / 10000;
    let l = prepare_with(c, 0, Tok::Spl, p, Some(protocol.clone()));
    let valid = sale_ix(c, &l, cap);
    // Reusing the profile area for a real protocol corrupts its pinned
    // program hash. Announce must reject this before funding the vault.
    let mut bad = valid.clone();
    bad.data[132..196].copy_from_slice(&profile_bytes(IPFS_PROFILE));
    reject(c, &[bad], &[&l.kp, &l.launcher], &custom(18));
    c.send(&[valid], &[&l.kp, &l.launcher]).expect("pinned protocol still announces");
    let d = c.data(&l.key);
    assert!(d[472..504] == *protocol.prog.as_ref() && d[504..536] == protocol.hash);
    assert!(d[536..568] == *protocol.dest.as_ref());
    assert_eq!(d[466] as usize, protocol.seeds.len());
    assert_eq!(d[467], protocol.bump);
    assert!(d[568..568 + protocol.seeds.len()] == protocol.seeds);
    assert_eq!(c.u64_at(&l.key, 456), protocol.tokens);
    assert_cap(c, &l, cap);

    c.set_time(l.p.start);
    let a = deposit(c, &l, cap, 10 * SOL);
    let b = deposit(c, &l, cap, 10 * SOL);
    c.set_time(l.p.end + 1);
    let dest_before = c.lamports(&protocol.dest);
    let (t0, b0) = fee_balances(c, 0);
    finalize(c, &l, &FinOpts::default()).expect("protocol Finalize");
    let pool = pool_of(c, &l);
    let dust = 12 * SOL - c.balance(&pool.vault_q);
    assert!(dust <= 16);
    let (t1, b1) = fee_balances(c, 0);
    assert_eq!((t1 - t0, b1 - b0), (tre(p.hard), bb(p.hard) + dust));
    assert_eq!(c.lamports(&protocol.dest) - dest_before, 7 * SOL);
    assert_eq!(proto_tok_balance(c, &l), protocol.tokens);
    let md = c.data(&l.mint);
    assert_eq!(md[0], 1);
    assert!(md[4..36] == *protocol.dest.as_ref());
    assert!(lp_locked(c, &l, &pool));
    for user in [&a, &b] {
        let key = sale_receipt(c, &l, user, cap);
        c.send(&[at(claim_ix(c, &l, user), key)], &[]).expect("protocol launch claim");
        assert_eq!(c.balance(&user.tok), PRESALE / 2);
    }
    assert_cap(c, &l, cap);
}

mod profiles {
    use super::*;

    fn check(venue: Venue, name: &str) {
        assert!(std::env::var_os("FIXTURES").is_none() && std::env::var_os("LOGS").is_none());
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
        for (suffix, cap) in [("", 0), ("_capped", 12 * SOL)] {
            let path = format!("build/lean_launch_{name}{suffix}.so");
            let bytes = std::fs::read(root.join(&path)).unwrap_or_else(|_| panic!("Build {path} first"));
            let mut c = Chain::new(&bytes, venue, &root);
            for profile in ["", IPFS_PROFILE, DIRECT_PROFILE] {
                ordinary_profile(&mut c, cap, profile);
            }
            protocol_control(&mut c, cap);
        }
    }
    #[test]
    #[ignore = "requires v5 and capped main ELFs"]
    fn amm() {
        check(Venue::Amm, "amm");
    }
    #[test]
    #[ignore = "requires v5 and capped main ELFs"]
    fn cpmm() {
        check(Venue::Cpmm, "cpmm");
    }
    #[test]
    #[ignore = "requires v5 and capped main ELFs"]
    fn damm() {
        check(Venue::Damm, "damm");
    }
}

#[cfg(feature = "scheduled")]
#[path = "scheduled.rs"]
mod scheduled;

#[cfg(feature = "scheduled")]
#[path = "split.rs"]
mod split;
