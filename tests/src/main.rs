//! Lean Launch in LiteSVM: Agave's runtime with the real SPL Token, Token-2022 and associated token account
//! programs, the Lean AMM build (c4f6e7e8, at the mainnet address of its frozen copy), and Raydium CPMM and
//! Meteora DAMM v2 as dumped from mainnet. Every instruction and its refusals, for SOL and USDC, on each venue's
//! build; amounts compared with the formulas of the standard; and a long random run that checks after every step
//! that each launch's purse and vault cover everything they owe.
//!
//!     cargo run --release --manifest-path tests/Cargo.toml [STEPS=20000] [SEED=1]
#![allow(clippy::too_many_arguments)]
use {
    litesvm::LiteSVM,
    solana_account::Account,
    solana_address::{address, Address},
    solana_clock::Clock,
    solana_instruction::{account_meta::AccountMeta, Instruction},
    solana_keypair::Keypair,
    solana_message::Message,
    solana_signer::Signer,
    solana_transaction::Transaction,
};

mod chain;
mod venues;
mod redteam;
mod redteam2;
mod redteam3;
mod v5;
#[cfg(test)]
mod wallet_cap;
#[cfg(test)]
mod amm_v2;
#[cfg(test)]
mod dlmm;
#[cfg(test)]
mod pump;
use chain::*;
use venues::*;

// ---------------------------------------------------------------- the report

pub struct Report { passed: u32, failed: u32 }
impl Report {
    pub fn check(&mut self, what: &str, ok: bool, detail: String) {
        if ok { self.passed += 1 } else { self.failed += 1 }
        println!("{}  {what}{}", if ok { "ok  " } else { "FAIL" }, if ok || detail.is_empty() { String::new() } else { format!(" ({detail})") });
    }
    pub fn ok(&mut self, what: &str, res: Result<(), String>) -> bool {
        let ok = res.is_ok();
        self.check(what, ok, if let Err(e) = res { e } else { String::new() });
        ok
    }
    /// Refused, with an error whose text contains `want`.
    pub fn refused(&mut self, what: &str, res: Result<(), String>, want: &str) {
        match res {
            Ok(_) => self.check(what, false, "it went through".into()),
            Err(e) => self.check(what, e.contains(want), format!("refused: {e}")),
        }
    }
    pub fn eq<T: PartialEq + std::fmt::Debug>(&mut self, what: &str, got: T, want: T) {
        let ok = got == want;
        self.check(what, ok, if ok { String::new() } else { format!("got {got:?}, want {want:?}") });
    }
}
pub fn custom(n: u32) -> String { format!("Custom({n})") }
// the program's errors (LeanLaunch/Program.lean, namespace E)
pub const BAD_LAUNCH: u32 = 1;
pub const BAD_RECEIPT: u32 = 2;
pub const BAD_PARAMS: u32 = 3;
pub const BAD_MINT: u32 = 4;
pub const BAD_VAULT: u32 = 5;
pub const NOT_NOW: u32 = 7;
pub const TOO_SMALL: u32 = 8;
pub const WRONG_QUOTE: u32 = 9;
pub const WRONG_DEST: u32 = 10;
pub const VENUE: u32 = 11;

// ---------------------------------------------------------------- launches

#[derive(Clone, Copy, Debug)]
pub struct Params { pub start: u64, pub end: u64, pub soft: u64, pub hard: u64, pub tp: u64, pub tpool: u64, pub tteam: u64, pub bps: u64 }

/// A protocol a launch pins: its program (upgradeable, its data account `pdata`), the SHA-256 of its bytes, the
/// destination derived from it with `seeds`, and what it gets: `tokens`, a share of the raise (`10000 − 500 − bps`
/// basis points of what is used), the mint authority (`mint_mode` 1), the LP (`lp_mode` 1).
#[derive(Clone, Debug)]
pub struct Proto { pub prog: Address, pub pdata: Address, pub hash: [u8; 32], pub seeds: Vec<u8>, pub bump: u8, pub dest: Address,
    pub tokens: u64, pub mint_mode: u8, pub lp_mode: u8 }
/// Parameters that pass Announce: the window opens a day and a minute from now and lasts an hour.
pub fn params(c: &Chain, soft: u64, hard: u64, tp: u64, tteam: u64) -> Params {
    let start = c.now() + 86_400 + 60;
    Params { start, end: start + 3600, soft, hard, tp, tpool: (tp as u128 * 19 / 20) as u64, tteam, bps: 9500 }
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Tok { Spl, T22Meta, T22Fee, T22Hook(Address), MintAuth, Freeze }
thread_local! {
    /// The token kind `launch` makes (the venue flows run once more with a Token-2022 token with metadata).
    pub static TOK: std::cell::Cell<Tok> = const { std::cell::Cell::new(Tok::Spl) };
}

/// A launch's pool and LP terms (Announce's data 196–304): the fill mode (1: it stops at the hard cap); the LP locked
/// with its fee rights at `lp_dest` (0), sent unlocked to it (1) or burned (2, Lean AMM); DAMM v2's fees (collect mode,
/// dynamic fee and its terms, the base fee's schedule: periods, starting fee of 10^9, period seconds, reduction);
/// CPMM's config.
#[derive(Clone, Debug, Default)]
pub struct Terms { pub fill: u8, pub lp_lock: u8, pub lp_dest: Address, pub collect: u8, pub dynf: u8, pub periods: u16, pub cliff: u64,
    pub freq: u64, pub red: u64, pub filter: u16, pub decay: u16, pub dred: u16, pub maxvol: u32, pub vfc: u32, pub config: Address }
impl Terms {
    pub fn bytes(&self) -> Vec<u8> {
        let mut d = vec![self.fill, self.lp_lock, self.collect, self.dynf];
        d.extend_from_slice(&self.periods.to_le_bytes());
        d.extend(le(&[self.cliff, self.freq, self.red]));
        for x in [self.filter, self.decay, self.dred] { d.extend_from_slice(&x.to_le_bytes()); }
        d.extend_from_slice(&self.maxvol.to_le_bytes());
        d.extend_from_slice(&self.vfc.to_le_bytes());
        d.extend_from_slice(self.lp_dest.as_ref());
        d.extend_from_slice(self.config.as_ref());
        assert_eq!(d.len(), 108);
        d
    }
    /// The venue's usual terms: the LP locked with its fees to `owner` (CPMM, DAMM v2) or burned (Lean AMM); a
    /// protocol that takes the LP gets it unlocked; CPMM's config index 0; DAMM v2 a flat 1%.
    pub fn usual(v: Venue, owner: Address, proto: Option<&Proto>) -> Terms {
        let mut t = Terms::default();
        match proto.filter(|x| x.lp_mode == 1) {
            Some(x) => { t.lp_lock = 1; t.lp_dest = x.dest; }
            None if v == Venue::Amm => { t.lp_lock = 2; }
            None => { t.lp_lock = 0; t.lp_dest = owner; }
        }
        if v == Venue::Cpmm { t.config = CPMM_CONFIG; }
        if v == Venue::Damm { t.cliff = 10_000_000; }
        t
    }
}

pub struct Launch {
    pub kp: Keypair,
    pub key: Address,
    pub auth: Address,
    pub bump: u8,
    pub quote: u8,
    pub quote_asset: Address,
    pub mint: Address,
    pub tprog: Address,
    pub vault: Address,
    pub qvault: Address,
    pub launcher: Keypair,
    pub launcher_tok: Address,
    pub team: Keypair,
    pub p: Params,
    pub proto: Option<Proto>,
    pub t: Terms,
}
impl Launch {
    pub fn supply(&self) -> u64 { self.p.tp + self.p.tpool + self.p.tteam + self.proto.as_ref().map_or(0, |x| x.tokens) }
    pub fn qmint(&self) -> Address { if self.quote == 0 { NATIVE_MINT } else { self.quote_asset } }
}

/// A mint of `kind` with the whole `supply` in the launcher's account and (but for `MintAuth`, `Freeze`, `T22Hook`) no
/// authority left.
pub fn make_token(c: &mut Chain, kind: Tok, dec: u8, supply: u64) -> (Address, Address, Keypair, Address) {
    make_token_to(c, kind, dec, supply, None)
}
/// As `make_token`; with `to`, the mint authority is handed to `to` instead of revoked.
pub fn make_token_to(c: &mut Chain, kind: Tok, dec: u8, supply: u64, to: Option<Address>) -> (Address, Address, Keypair, Address) {
    let pk = c.payer.pubkey();
    let mint = Address::new_unique();
    let (prog, len, mut ixs) = match kind {
        Tok::T22Meta => (TOKEN_2022, 166 + 4 + 64, vec![Instruction { program_id: TOKEN_2022, accounts: vec![w(mint)],
            data: [vec![39u8, 0], pk.as_ref().to_vec(), mint.as_ref().to_vec()].concat() }]),
        Tok::T22Fee | Tok::T22Hook(_) => {
            let fee = [vec![26u8, 0, 1], pk.as_ref().to_vec(), vec![1], pk.as_ref().to_vec(), 100u16.to_le_bytes().to_vec(), 1_000u64.to_le_bytes().to_vec()].concat();
            let init = |data| Instruction { program_id: TOKEN_2022, accounts: vec![w(mint)], data };
            if let Tok::T22Hook(hook) = kind {
                let pointer = [vec![39, 0], vec![0; 32], mint.as_ref().to_vec()].concat();
                let delegate = [vec![35], pk.as_ref().to_vec()].concat();
                let transfer_hook = [vec![36, 0], pk.as_ref().to_vec(), hook.as_ref().to_vec()].concat();
                (TOKEN_2022, 166 + 68 + 36 + 68 + 112, vec![init(pointer), init(delegate), init(transfer_hook), init(fee)])
            } else {
                (TOKEN_2022, 166 + 4 + 108, vec![init(fee)])
            }
        }
        _ => (TOKEN, 82, vec![]),
    };
    c.svm.set_account(mint, Account { lamports: SOL, data: vec![0; len], owner: prog, ..Default::default() }).unwrap();
    let mut d = vec![20u8, dec];
    d.extend_from_slice(pk.as_ref());
    if matches!(kind, Tok::Freeze | Tok::T22Hook(_)) { d.push(1); d.extend_from_slice(pk.as_ref()); } else { d.push(0); }
    ixs.push(Instruction { program_id: prog, accounts: vec![w(mint)], data: d });
    c.send(&ixs, &[]).expect("the mint is not made");
    let launcher = c.wallet();
    let tok = c.ata(&mint, &launcher.pubkey());
    c.mint_to(&mint, &tok, supply);
    if let Some(t) = to {
        let ix = Instruction { program_id: prog, accounts: vec![w(mint), rs(pk)], data: [vec![6, 0, 1], t.as_ref().to_vec()].concat() };
        c.send(&[ix], &[]).expect("the mint authority is not handed over");
    } else if !matches!(kind, Tok::MintAuth | Tok::T22Hook(_)) {
        let ix = Instruction { program_id: prog, accounts: vec![w(mint), rs(pk)], data: vec![6, 0, 0] };
        c.send(&[ix], &[]).expect("the mint authority is not revoked");
    }
    (mint, prog, launcher, tok)
}

/// A launch ready to announce: its account (744 zero bytes of the program), its authority, the vault (an
/// associated token account of the authority) and, for SPL raises, the quote vault.
pub fn prepare(c: &mut Chain, quote: u8, kind: Tok, p: Params) -> Launch { prepare_with(c, quote, kind, p, None) }
pub fn prepare_with(c: &mut Chain, quote: u8, kind: Tok, p: Params, proto: Option<Proto>) -> Launch {
    let kp = Keypair::new();
    let key = kp.pubkey();
    let held = proto.as_ref().filter(|x| x.mint_mode == 1).map(|_| Address::find_program_address(&[b"auth", key.as_ref()], &c.prog).0);
    let total = p.tp + p.tpool + p.tteam + proto.as_ref().map_or(0, |x| x.tokens);
    let (mint, tprog, launcher, launcher_tok) = make_token_to(c, kind, 6, total, held);
    let ix = c.create_account(&launcher.pubkey(), &key, LAUNCH_SIZE, &c.prog.clone());
    c.send(&[ix], &[&launcher, &kp]).expect("the launch account is not made");
    let (auth, bump) = Address::find_program_address(&[b"auth", key.as_ref()], &c.prog);
    let vault = c.ata(&mint, &auth);
    let quote_asset = c.quote_mint;
    let qvault = if quote == 1 { c.ata(&quote_asset, &auth) } else { Address::default() };
    let team = c.wallet();
    let t = Terms::usual(c.venue, launcher.pubkey(), proto.as_ref());
    Launch { kp, key, auth, bump, quote, quote_asset, mint, tprog, vault, qvault, launcher, launcher_tok, team, p, proto, t }
}

pub fn announce_ix(c: &Chain, l: &Launch) -> Instruction {
    let mut d = vec![l.quote, l.bump];
    d.extend(le(&[l.p.start, l.p.end, l.p.soft, l.p.hard, l.p.bps]));
    let x = l.proto.clone();
    d.extend([x.as_ref().map_or(0, |x| x.mint_mode), 0, x.as_ref().map_or(0, |x| x.seeds.len() as u8),
        x.as_ref().map_or(0, |x| x.bump)]);
    let mut table = vec![(1u8, l.p.tp), (2, l.p.tpool)];
    if l.p.tteam > 0 { table.push((3, l.p.tteam)); }
    if let Some(x) = &x { if x.tokens > 0 { table.push((4, x.tokens)); } }
    table.resize(6, (0, 0));
    for (k, n) in table { d.push(k); d.extend_from_slice(&n.to_le_bytes()); }
    let mut seeds = [0u8; 32];
    if let Some(x) = &x { seeds[..x.seeds.len()].copy_from_slice(&x.seeds); }
    d.extend_from_slice(x.as_ref().map_or([0u8; 32], |x| x.prog.to_bytes()).as_ref());
    d.extend_from_slice(&x.as_ref().map_or([0u8; 32], |x| x.hash));
    d.extend_from_slice(&seeds);
    d.extend(l.t.bytes());
    let mut a = vec![ws(l.key), rs(l.launcher.pubkey()), w(l.launcher_tok), w(l.vault), ro(l.mint), ro(l.auth), ro(l.tprog), ro(l.team.pubkey())];
    if l.quote == 1 { a.push(w(l.qvault)); a.push(ro(l.qmint())); }
    // CPMM: the fee tier the terms name (Announce checks it is one Finalize will take)
    if l.t.config != Address::default() { a.push(ro(l.t.config)); }
    // with a protocol, its program and program-data accounts (Announce checks it is frozen and of the pinned bytes)
    if let Some(x) = &x { a.push(ro(x.prog)); a.push(ro(x.pdata)); }
    Instruction { program_id: c.prog, accounts: a, data: d }
}
pub fn announce(c: &mut Chain, l: &Launch) -> Result<(), String> {
    let ix = announce_ix(c, l);
    let (a, b) = (l.kp.insecure_clone(), l.launcher.insecure_clone());
    c.send(&[ix], &[&a, &b])
}
pub fn launch(c: &mut Chain, quote: u8, p: Params) -> Launch {
    let l = prepare(c, quote, TOK.with(|t| t.get()), p);
    announce(c, &l).expect("Announce");
    l
}

// ---------------------------------------------------------------- contributors

pub struct Contrib { pub kp: Keypair, pub receipt: Keypair, pub usdc: Address, pub tok: Address, pub opened: bool }
pub fn contributor(c: &mut Chain, l: &Launch) -> Contrib {
    let kp = c.wallet();
    let usdc = if l.quote == 1 { let a = c.token_account(&l.qmint(), &kp.pubkey()); c.mint_to(&l.qmint(), &a, 1_000_000_000_000); a } else { Address::default() };
    let tok = if l.tprog == TOKEN_2022 && c.data(&l.mint).len() >= 278 {
        c.ata(&l.mint, &kp.pubkey())
    } else { c.token_account(&l.mint, &kp.pubkey()) };
    Contrib { kp, receipt: Keypair::new(), usdc, tok, opened: false }
}
pub fn contribute_ix(c: &Chain, l: &Launch, u: &Contrib, amount: u64) -> Instruction {
    let r = if u.opened { w(u.receipt.pubkey()) } else { ws(u.receipt.pubkey()) };
    let mut d = vec![if l.quote == 0 { 2 } else { 3 }];
    d.extend_from_slice(&amount.to_le_bytes());
    let a = if l.quote == 0 { vec![w(l.key), r, ws(u.kp.pubkey()), ro(SYSTEM)] }
        else { vec![w(l.key), r, rs(u.kp.pubkey()), w(u.usdc), w(l.qvault), ro(l.qmint()), ro(c.prog_of(&l.qmint()))] };
    Instruction { program_id: c.prog, accounts: a, data: d }
}
/// A contribution; the first one makes the receipt account (paid by the contributor) in the same transaction.
pub fn contribute(c: &mut Chain, l: &Launch, u: &mut Contrib, amount: u64) -> Result<(), String> {
    let mut ixs = vec![];
    if !u.opened { ixs.push(c.create_account(&u.kp.pubkey(), &u.receipt.pubkey(), RECEIPT_SIZE, &c.prog.clone())); }
    ixs.push(contribute_ix(c, l, u, amount));
    let (a, b) = (u.kp.insecure_clone(), u.receipt.insecure_clone());
    let res = c.send(&ixs, &[&a, &b]);
    if res.is_ok() { u.opened = true; }
    res
}
pub fn claim_ix(c: &Chain, l: &Launch, u: &Contrib) -> Instruction {
    let mut a = vec![w(l.key), w(u.receipt.pubkey()), w(u.kp.pubkey()), w(u.tok), w(l.vault), ro(l.mint), ro(l.auth), ro(l.tprog)];
    if l.quote == 1 { a.extend([w(u.usdc), w(l.qvault), ro(l.qmint()), ro(c.prog_of(&l.qmint()))]); }
    Instruction { program_id: c.prog, accounts: a, data: vec![if l.quote == 0 { 5 } else { 6 }] }
}
pub fn claim(c: &mut Chain, l: &Launch, u: &Contrib) -> Result<(), String> { let ix = claim_ix(c, l, u); c.send(&[ix], &[]) }
pub fn refund_ix(c: &Chain, l: &Launch, u: &Contrib, qdest: Address) -> Instruction {
    let a = if l.quote == 0 { vec![w(l.key), w(u.receipt.pubkey()), w(u.kp.pubkey())] }
        else { vec![w(l.key), w(u.receipt.pubkey()), w(u.kp.pubkey()), w(qdest), w(l.qvault), ro(l.qmint()), ro(l.auth), ro(c.prog_of(&l.qmint()))] };
    Instruction { program_id: c.prog, accounts: a, data: vec![if l.quote == 0 { 7 } else { 8 }] }
}
pub fn refund(c: &mut Chain, l: &Launch, u: &Contrib) -> Result<(), String> { let ix = refund_ix(c, l, u, u.usdc); c.send(&[ix], &[]) }
pub fn reclaim_ix(c: &Chain, l: &Launch, signer: bool) -> Instruction {
    let lr = if signer { rs(l.launcher.pubkey()) } else { ro(l.launcher.pubkey()) };
    Instruction { program_id: c.prog, accounts: vec![w(l.key), lr, w(l.launcher_tok), w(l.vault), ro(l.mint), ro(l.auth), ro(l.tprog)], data: vec![9] }
}
pub fn reclaim(c: &mut Chain, l: &Launch) -> Result<(), String> {
    let ix = reclaim_ix(c, l, true);
    let k = l.launcher.insecure_clone();
    c.send(&[ix], &[&k])
}
pub fn team_claim(c: &mut Chain, l: &Launch, dest: &Address) -> Result<(), String> {
    let ix = Instruction { program_id: c.prog, accounts: vec![w(l.key), w(*dest), w(l.vault), ro(l.mint), ro(l.auth), ro(l.tprog)], data: vec![10] };
    c.send(&[ix], &[])
}

// ---------------------------------------------------------------- the standard's formulas

pub fn used_of(raised: u64, hard: u64) -> u64 { raised.min(hard) }
pub fn fee(used: u64) -> u64 { used / 20 }
pub fn tre(used: u64) -> u64 { fee(used) / 2 }
pub fn bb(used: u64) -> u64 { fee(used) - tre(used) }
pub fn tok_of(amount: u64, raised: u64, tp: u64) -> u64 { (amount as u128 * tp as u128 / raised as u128) as u64 }
pub fn back_of(amount: u64, raised: u64, used: u64) -> u64 { (amount as u128 * (raised - used) as u128 / raised as u128) as u64 }
pub fn vested(tteam: u64, opened: u64, now: u64) -> u64 {
    let len = 15_768_000u64;
    let el = now.saturating_sub(opened).min(len);
    (tteam as u128 * el as u128 / len as u128) as u64
}
pub fn st(c: &Chain, l: &Launch) -> u8 { c.data(&l.key).get(11).copied().unwrap_or(0) }

/// The quote a contributor holds: SOL lamports, or SPL tokens in their account.
pub fn qbal(c: &Chain, l: &Launch, u: &Contrib) -> u64 { if l.quote == 0 { c.lamports(&u.kp.pubkey()) } else { c.balance(&u.usdc) } }
/// The quote a launch holds for its receipts: the launch account's lamports above its rent, or the quote vault.
pub fn purse(c: &Chain, l: &Launch) -> u64 { if l.quote == 0 { c.lamports(&l.key) - rent(LAUNCH_SIZE) } else { c.balance(&l.qvault) } }

fn main() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let read = |n: &str| {
        let b = std::fs::read(root.join(format!("build/lean_launch_{n}.so"))).unwrap_or_else(|e| panic!("build/lean_launch_{n}.so: {e} (make)"));
        use sha2::Digest;
        println!("build/lean_launch_{n}.so sha256 {}", fixtures::hex(&sha2::Sha256::digest(&b)));
        b
    };
    let mut r = Report { passed: 0, failed: 0 };
    // the suite runs on the test builds (the mainnet code with USDC launches on); the mainnet code as it is (built
    // from the same entrypoints as the mainnet builds, whatever the fee addresses in Keys.lean) runs every SOL path
    // below, and refuses USDC launches
    let builds = [(Venue::Amm, read("amm_test")), (Venue::Cpmm, read("cpmm_test")), (Venue::Damm, read("damm_test"))];
    let mains = [(Venue::Amm, read("amm_main_test")), (Venue::Cpmm, read("cpmm_main_test")), (Venue::Damm, read("damm_main_test"))];
    // the mainnet builds themselves (make mainnet), once the fee addresses are in: they replace the main_test ones,
    // which are the same bytes
    let made = ["amm", "cpmm", "damm"].iter().all(|n| root.join(format!("build/lean_launch_{n}.so")).exists());
    let mains = if !made { mains } else {
        let real = [(Venue::Amm, read("amm")), (Venue::Cpmm, read("cpmm")), (Venue::Damm, read("damm"))];
        for ((v, a), (_, b)) in mains.iter().zip(&real) { r.check(&format!("{v:?}: the mainnet build is the main_test build, byte for byte"), a == b, String::new()); }
        println!("the mainnet builds' fee addresses: treasury {TREASURY}, buyback {BUYBACK}");
        real
    };
    for (v, so) in &mains { println!("lean_launch_{v:?}.so: {} bytes", so.len()); }
    let only = std::env::var("ONLY").unwrap_or_default();
    if only.is_empty() || only == "redteam" { redteam::run(&mut r, &root, &builds); }
    if only.is_empty() || only == "redteam2" { redteam2::run(&mut r, &root, &builds, &mains); }
    if only.is_empty() || only == "redteam3" { redteam3::run(&mut r, &root, &builds, &mains); }
    if only.is_empty() || only == "v5" { v5::run(&mut r, &root, &builds, &mains); }
    let mut c = Chain::new(&builds[1].1, Venue::Cpmm, &root);
    if only.is_empty() || only == "announce" { announce_tests(&mut r, &mut c); table_tests(&mut r, &mut c); devnet_notice(&mut r, &read("cpmm_devnet"), &root); }
    if only.is_empty() || only == "cost" { hash_cost(&mut r, &builds, &root); }
    if only.is_empty() || only == "contribute" { contribute_tests(&mut r, &mut c); }
    if only.is_empty() || only == "refund" { refund_tests(&mut r, &mut c, 0); refund_tests(&mut r, &mut c, 1); freeze_tests(&mut r, &mut c); }
    for (v, so) in &builds {
        if !only.is_empty() && only != "venues" && only != format!("{v:?}").to_lowercase() { continue; }
        for q in [0u8, 1] {
            let mut c = Chain::new(so, *v, &root);
            venue_flow(&mut r, &mut c, q);
        }
        // the same with a Token-2022 token with metadata (as the site's "Create a new token" makes it)
        TOK.with(|t| t.set(Tok::T22Meta));
        let mut c = Chain::new(so, *v, &root);
        venue_flow(&mut r, &mut c, 0);
        TOK.with(|t| t.set(Tok::Spl));
        let mut c = Chain::new(so, *v, &root);
        attack_tests(&mut r, &mut c);
        for q in [0u8, 1] {
            let mut c = Chain::new(so, *v, &root);
            protocol_tests(&mut r, &mut c, q);
        }
    }
    // the mainnet builds: a whole SOL launch and a SOL launch handing over to a protocol on each venue; no USDC
    if only.is_empty() || only == "mainnet" {
        for (v, so) in &mains {
            let mut c = Chain::new(so, *v, &root);
            venue_flow(&mut r, &mut c, 0);
            let mut c = Chain::new(so, *v, &root);
            refund_tests(&mut r, &mut c, 0);
            let mut c = Chain::new(so, *v, &root);
            protocol_tests(&mut r, &mut c, 0);
            let mut c = Chain::new(so, *v, &root);
            let p = params(&c, 100 * 1_000_000, 200 * 1_000_000, 1_000_000_000, 0);
            let l = prepare(&mut c, 1, Tok::Spl, p);
            r.refused(&format!("{v:?} mainnet build: a USDC launch is refused (USDC launches are off on mainnet)"), announce(&mut c, &l), &custom(WRONG_QUOTE));
        }
    }
    // the devnet builds (what is deployed first): a whole SOL launch with the devnet addresses (CPMM's devnet
    // program checks its own id, so only its mainnet build runs here)
    if only.is_empty() || only == "devnet" {
        for (v, n) in [(Venue::Amm, "amm_devnet"), (Venue::Damm, "damm_devnet")] {
            let mut c = Chain::new_on(&read(n), v, &root, true);
            venue_flow(&mut r, &mut c, 0);
        }
    }
    if only.is_empty() || only == "random" {
        let steps = std::env::var("STEPS").ok().and_then(|s| s.parse().ok()).unwrap_or(20000);
        let seed = std::env::var("SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(1);
        let mut c = Chain::new(&builds[0].1, Venue::Amm, &root);
        random_run(&mut r, &mut c, steps, seed);
    }
    fixtures::write();
    println!("\n{} passed, {} failed", r.passed, r.failed);
    std::process::exit(if r.failed == 0 { 0 } else { 1 });
}

// ---------------------------------------------------------------- Announce

fn announce_tests(r: &mut Report, c: &mut Chain) {
    println!("\n== Announce");
    for q in [0u8, 1] {
        let name = if q == 0 { "SOL" } else { "USDC" };
        let p = params(c, 100 * SOL, 200 * SOL, 1_000_000_000_000, 100_000_000_000);
        let l = prepare(c, q, Tok::Spl, p);
        let now = c.now();
        r.ok(&format!("{name}: Announce of a launch whose parameters pass"), announce(c, &l));
        let d = c.data(&l.key);
        r.eq(&format!("{name}: the vault holds the whole supply, the launcher nothing"), (c.balance(&l.vault), c.balance(&l.launcher_tok)), (l.supply(), 0));
        r.eq(&format!("{name}: the record: announced = now, deadline = end + two days, state ANNOUNCED, quote, venue 2"),
            (c.u64_at(&l.key, 176), c.u64_at(&l.key, 200), d[11], d[9], d[10]), (now, p.end + 172_800, 1, q, 2));
        r.eq(&format!("{name}: the record: caps, token amounts, the team's vesting length (182.5 days)"),
            (c.u64_at(&l.key, 208), c.u64_at(&l.key, 216), c.u64_at(&l.key, 224), c.u64_at(&l.key, 232), c.u64_at(&l.key, 240), c.u64_at(&l.key, 248)),
            (p.soft, p.hard, p.tp, p.tpool, p.tteam, 15_768_000));
        r.eq(&format!("{name}: the record's base: the launch account's lamports at Announce (SOL), 0 (USDC)"), c.u64_at(&l.key, 312),
            if q == 0 { c.lamports(&l.key) } else { 0 });
        r.check(&format!("{name}: the record names the mint, vault, launcher and team"),
            d[16..48] == *l.mint.as_ref() && d[48..80] == *l.vault.as_ref() && d[112..144] == *l.launcher.pubkey().as_ref() && d[144..176] == *l.team.pubkey().as_ref()
                && (q == 0 || d[80..112] == *l.qvault.as_ref()), String::new());
        r.refused(&format!("{name}: a second Announce of the same account"), announce(c, &l), "AccountAlreadyInitialized");
    }
    // refused parameters
    let cases: Vec<(&str, Box<dyn Fn(&mut Params, u64)>, u32)> = vec![
        ("the window opens before a day's notice", Box::new(|p, now| { p.start = now + 86_399; p.end = p.start + 10 }), BAD_PARAMS),
        ("the window closes before it opens", Box::new(|p, _| { p.end = p.start }), BAD_PARAMS),
        ("a soft cap of 0", Box::new(|p, _| { p.soft = 0 }), BAD_PARAMS),
        ("a soft cap above the hard cap", Box::new(|p, _| { p.soft = p.hard + 1 }), BAD_PARAMS),
        ("pool tokens not 19/20 of the contributors'", Box::new(|p, _| { p.tpool += 1 }), BAD_PARAMS),
        ("pool tokens one short", Box::new(|p, _| { p.tpool -= 1 }), BAD_PARAMS),
        ("a team share above a tenth of the supply", Box::new(|p, _| { p.tteam = (p.tp + p.tpool) / 9 + 1 }), 16),
    ];
    for (what, f, e) in cases {
        let mut p = params(c, SOL, 2 * SOL, 1_000_000_000, 100_000_000);
        f(&mut p, c.now());
        let l = prepare(c, 0, Tok::Spl, p);
        r.refused(&format!("Announce refuses {what}"), announce(c, &l), &custom(e));
    }
    // the team share at exactly a tenth (floor) is accepted
    let mut p = params(c, SOL, 2 * SOL, 1_000_000_000, 0);
    p.tteam = (p.tp + p.tpool) / 9; // supply = tp + tpool + tteam; tteam <= supply / 10
    while p.tteam > (p.tp + p.tpool + p.tteam) / 10 { p.tteam -= 1; }
    let l = prepare(c, 0, Tok::Spl, p);
    r.ok("Announce accepts a team share of a tenth of the supply", announce(c, &l));
    // the token
    for (what, kind, e) in [("a mint that still has a mint authority", Tok::MintAuth, custom(BAD_MINT)), ("a mint with a freeze authority", Tok::Freeze, custom(BAD_MINT)),
        ("a Token-2022 mint with a transfer fee", Tok::T22Fee, custom(BAD_MINT))] {
        let p = params(c, SOL, 2 * SOL, 1_000_000_000, 0);
        let l = prepare(c, 0, kind, p);
        r.refused(&format!("Announce refuses {what}"), announce(c, &l), &e);
    }
    let p = params(c, SOL, 2 * SOL, 1_000_000_000, 0);
    let l = prepare(c, 1, Tok::T22Meta, p);
    r.ok("Announce accepts a Token-2022 mint with a metadata pointer (USDC)", announce(c, &l));
    // the accounts
    let p = params(c, SOL, 2 * SOL, 1_000_000_000, 0);
    let mut l = prepare(c, 0, Tok::Spl, p);
    let other = c.wallet();
    let not_auth = c.token_account(&l.mint, &other.pubkey());
    let v = l.vault;
    l.vault = not_auth;
    r.refused("Announce refuses a vault the authority does not own", announce(c, &l), &custom(BAD_VAULT));
    l.vault = v;
    c.set_u64(&l.vault, 64, 1);
    r.refused("Announce refuses a vault that is not empty", announce(c, &l), &custom(BAD_VAULT));
    c.set_u64(&l.vault, 64, 0);
    let (good_auth, good_bump) = (l.auth, l.bump);
    l.bump = l.bump.wrapping_sub(1);
    r.refused("Announce refuses a bump that does not give the authority", announce(c, &l), "");
    l.bump = good_bump;
    let fake_auth = Keypair::new();
    l.auth = fake_auth.pubkey();
    let fv = c.ata(&l.mint, &l.auth);
    let ov = l.vault;
    l.vault = fv;
    let mut ix = announce_ix(c, &l);
    ix.accounts[5] = rs(l.auth);
    let (a, b) = (l.kp.insecure_clone(), l.launcher.insecure_clone());
    r.refused("Announce refuses an authority that signed (a key pair the launcher holds)", c.send(&[ix], &[&a, &b, &fake_auth]), &custom(6));
    let mut ix = announce_ix(c, &l);
    ix.accounts[5] = ro(l.auth);
    r.refused("Announce refuses an authority that is not the launch's address (the signed zero transfer fails)", c.send(&[ix], &[&a, &b]), "");
    l.auth = good_auth;
    l.vault = ov;
    let mut ix = announce_ix(c, &l);
    ix.accounts[1] = ro(l.launcher.pubkey());
    r.refused("Announce refuses a launcher that did not sign", c.send(&[ix], &[&a]), "MissingRequiredSignature");
    let mut ix = announce_ix(c, &l);
    ix.data[0] = 1;
    ix.data.truncate(304);
    r.refused("Announce as USDC without the quote accounts", c.send(&[ix], &[&a, &b]), "NotEnoughAccountKeys");
    let pq = params(c, SOL, 2 * SOL, 1_000_000_000, 0);
    let mut lq = prepare(c, 1, Tok::Spl, pq);
    let wrong = Address::new_unique();
    c.put_mint(&wrong, &TOKEN, 6, None, None, 0);
    let mut ix = announce_ix(c, &lq);
    ix.accounts[9] = ro(wrong);
    let (a2, b2) = (lq.kp.insecure_clone(), lq.launcher.insecure_clone());
    r.refused("Announce (USDC) refuses another quote mint", c.send(&[ix], &[&a2, &b2]), &custom(WRONG_QUOTE));
    let other_q = c.token_account(&USDC, &other.pubkey());
    lq.qvault = other_q;
    r.refused("Announce (USDC) refuses a quote vault the authority does not own", announce(c, &lq), &custom(BAD_VAULT));
}

fn devnet_notice(r: &mut Report, so: &[u8], root: &std::path::Path) {
    println!("\n== The devnet build: the same program with a minute's notice");
    let mut c = Chain::new(so, Venue::Cpmm, root);
    // the devnet CPMM's fee tier (its config, owned by the devnet CPMM program the devnet build pins)
    let (dev_cpmm, dev_cfg) = (address!("CPMDWBwJDtYax9qW7AyRuVC19Cc4L4Vcy4n2BHAbHkCW"), address!("9zSzfkYy6awexsHvmggeH36pfVUdDGyCcwmjT3AQPBj6"));
    let cfg = c.account(&CPMM_CONFIG);
    c.svm.set_account(dev_cfg, Account { owner: dev_cpmm, ..cfg }).unwrap();
    let mut p = params(&c, SOL, 2 * SOL, 1_000_000_000, 0);
    p.start = c.now() + 60;
    p.end = p.start + 600;
    let mut l = prepare(&mut c, 0, Tok::Spl, p);
    l.t.config = dev_cfg;
    r.ok("devnet: Announce with sixty seconds of notice", announce(&mut c, &l));
    r.eq("devnet: the deadline is the end + ten minutes", c.u64_at(&l.key, 200), p.end + 600);
    let mut p = params(&c, SOL, 2 * SOL, 1_000_000_000, 0);
    p.start = c.now() + 59;
    let mut l = prepare(&mut c, 0, Tok::Spl, p);
    l.t.config = dev_cfg;
    r.refused("devnet: fifty-nine seconds are refused", announce(&mut c, &l), &custom(BAD_PARAMS));
    let mut c2 = Chain::new(&std::fs::read(root.join("build/lean_launch_cpmm_main_test.so")).unwrap(), Venue::Cpmm, root);
    let mut p = params(&c2, SOL, 2 * SOL, 1_000_000_000, 0);
    p.start = c2.now() + 60;
    p.end = p.start + 600;
    let l = prepare(&mut c2, 0, Tok::Spl, p);
    r.refused("mainnet: sixty seconds of notice are refused", announce(&mut c2, &l), &custom(BAD_PARAMS));
}

// ---------------------------------------------------------------- Contribute

fn contribute_tests(r: &mut Report, c: &mut Chain) {
    println!("\n== Contribute");
    for q in [0u8, 1] {
        let name = if q == 0 { "SOL" } else { "USDC" };
        let unit = if q == 0 { SOL } else { 1_000_000 };
        let p = params(c, 10 * unit, 20 * unit, 1_000_000_000, 0);
        let l = launch(c, q, p);
        let mut u = contributor(c, &l);
        r.refused(&format!("{name}: a contribution before the window opens"), contribute(c, &l, &mut u, unit), &custom(NOT_NOW));
        c.set_time(p.start);
        let (q0, p0) = (qbal(c, &l, &u), purse(c, &l));
        r.ok(&format!("{name}: a first contribution, with a new receipt"), contribute(c, &l, &mut u, 3 * unit));
        let rent_r = if q == 0 { rent(RECEIPT_SIZE) } else { 0 };
        r.eq(&format!("{name}: the contributor paid exactly the amount (and the receipt's rent), the purse holds it"),
            (q0 - qbal(c, &l, &u), purse(c, &l) - p0), (3 * unit + rent_r, 3 * unit));
        r.eq(&format!("{name}: the receipt: launch, contributor, amount; the launch: raised, one open"),
            (c.data(&u.receipt.pubkey())[8..40] == *l.key.as_ref(), c.data(&u.receipt.pubkey())[40..72] == *u.kp.pubkey().as_ref(),
                c.u64_at(&u.receipt.pubkey(), 72), c.u64_at(&l.key, 256), c.u64_at(&l.key, 264)), (true, true, 3 * unit, 3 * unit, 1));
        r.ok(&format!("{name}: a top-up of the same receipt"), contribute(c, &l, &mut u, 2 * unit));
        r.eq(&format!("{name}: the receipt holds the sum, still one open"), (c.u64_at(&u.receipt.pubkey(), 72), c.u64_at(&l.key, 256), c.u64_at(&l.key, 264)), (5 * unit, 5 * unit, 1));
        let min = if q == 0 { 10_000_000 } else { 1_000_000 };
        r.refused(&format!("{name}: a contribution under the minimum"), contribute(c, &l, &mut u, min - 1), &custom(TOO_SMALL));
        // someone else's receipt
        let mut v = contributor(c, &l);
        v.receipt = u.receipt.insecure_clone();
        v.opened = true;
        r.refused(&format!("{name}: a top-up of another contributor's receipt"), contribute(c, &l, &mut v, unit), &custom(BAD_RECEIPT));
        // a new receipt that did not sign
        let mut x = contributor(c, &l);
        let ix0 = c.create_account(&x.kp.pubkey(), &x.receipt.pubkey(), RECEIPT_SIZE, &c.prog.clone());
        let (k, rk) = (x.kp.insecure_clone(), x.receipt.insecure_clone());
        c.send(&[ix0], &[&k, &rk]).unwrap();
        x.opened = true;
        r.refused(&format!("{name}: a new receipt that did not sign"), contribute(c, &l, &mut x, unit), "MissingRequiredSignature");
        // the wrong instruction for the quote
        let mut y = contributor(c, &l);
        let mut ix = contribute_ix(c, &l, &y, unit);
        if q == 0 {
            ix.data[0] = 3;
            let ua = c.token_account(&USDC, &y.kp.pubkey());
            c.mint_to(&USDC, &ua, 10 * unit);
            ix.accounts = vec![w(l.key), ws(y.receipt.pubkey()), rs(y.kp.pubkey()), w(ua), w(ua), ro(USDC), ro(TOKEN)];
            let other = c.ata(&USDC, &Address::new_unique());
            ix.accounts[4] = w(other);
        } else {
            ix.data[0] = 2;
            ix.accounts = vec![w(l.key), ws(y.receipt.pubkey()), ws(y.kp.pubkey()), ro(SYSTEM)];
        }
        let mk = c.create_account(&y.kp.pubkey(), &y.receipt.pubkey(), RECEIPT_SIZE, &c.prog.clone());
        let (k, rk) = (y.kp.insecure_clone(), y.receipt.insecure_clone());
        r.refused(&format!("{name}: the other quote's Contribute"), c.send(&[mk, ix], &[&k, &rk]), &custom(WRONG_QUOTE));
        if q == 1 {
            // USDC to an account that is not the launch's quote vault
            let mut ix = contribute_ix(c, &l, &y, unit);
            let other = c.ata(&USDC, &Address::new_unique());
            ix.accounts[4] = w(other);
            let mk = c.create_account(&y.kp.pubkey(), &y.receipt.pubkey(), RECEIPT_SIZE, &c.prog.clone());
            r.refused("USDC: a contribution to another quote vault", c.send(&[mk, ix], &[&k, &rk]), &custom(BAD_LAUNCH));
            // from a frozen USDC account
            c.freeze(&y.usdc, true).unwrap();
            r.refused("USDC: a contribution from a frozen account (the token program refuses)", contribute(c, &l, &mut y, unit), "Custom(17)");
            c.freeze(&y.usdc, false).unwrap();
            r.ok("USDC: the same once thawed", contribute(c, &l, &mut y, unit));
        }
        c.set_time(p.end);
        let mut z = contributor(c, &l);
        r.refused(&format!("{name}: a contribution once the window has closed"), contribute(c, &l, &mut z, unit), &custom(NOT_NOW));
    }
}

// ---------------------------------------------------------------- Refund, Reclaim

fn refund_tests(r: &mut Report, c: &mut Chain, q: u8) {
    let name = if q == 0 { "SOL" } else { "USDC" };
    println!("\n== Refund and Reclaim ({name})");
    let unit = if q == 0 { SOL } else { 1_000_000 };
    // the soft cap missed
    let p = params(c, 100 * unit, 200 * unit, 1_000_000_000, 50_000_000);
    let l = launch(c, q, p);
    r.refused(&format!("{name}: the launcher's Reclaim needs the launcher's signature"), {
        let ix = reclaim_ix(c, &l, false); c.send(&[ix], &[]) }, "MissingRequiredSignature");
    c.set_time(p.start);
    let mut us: Vec<Contrib> = (0..3).map(|_| contributor(c, &l)).collect();
    for (i, u) in us.iter_mut().enumerate() { contribute(c, &l, u, (i as u64 + 1) * 7 * unit).unwrap(); }
    r.refused(&format!("{name}: a refund during the window"), refund(c, &l, &us[0]), &custom(NOT_NOW));
    r.refused(&format!("{name}: Reclaim during the window"), reclaim(c, &l), &custom(NOT_NOW));
    c.set_time(p.end);
    r.refused(&format!("{name}: Finalize with the soft cap missed"), finalize(c, &l, &FinOpts::default()), &custom(NOT_NOW));
    for (i, u) in us.iter().enumerate() {
        let (b, pb) = (qbal(c, &l, u), purse(c, &l));
        let lam = c.lamports(&u.kp.pubkey());
        r.ok(&format!("{name}: refund {i}, sent by someone else"), refund(c, &l, u));
        let amount = (i as u64 + 1) * 7 * unit;
        r.eq(&format!("{name}: refund {i}: exactly the amount back, from the purse"), (qbal(c, &l, u) - b, pb - purse(c, &l)),
            (if q == 0 { amount + rent(RECEIPT_SIZE) } else { amount }, amount));
        if q == 1 { r.eq(&format!("{name}: refund {i}: and the receipt's rent"), c.lamports(&u.kp.pubkey()) - lam, rent(RECEIPT_SIZE)); }
        r.eq(&format!("{name}: refund {i}: the receipt is closed"), c.account(&u.receipt.pubkey()).lamports, 0);
        r.refused(&format!("{name}: refund {i} again"), refund(c, &l, u), "");
    }
    r.eq(&format!("{name}: none open; paid back = raised; the purse is empty"), (c.u64_at(&l.key, 264), c.u64_at(&l.key, 288), purse(c, &l)), (0, 42 * unit, 0));
    let wrong = c.ata(&l.mint, &Address::new_unique());
    let mut ix = reclaim_ix(c, &l, true);
    ix.accounts[2] = w(wrong);
    let k = l.launcher.insecure_clone();
    r.refused(&format!("{name}: Reclaim to a token account that is not the launcher's"), c.send(&[ix], &[&k]), &custom(WRONG_DEST));
    r.ok(&format!("{name}: the launcher reclaims the supply"), reclaim(c, &l));
    r.eq(&format!("{name}: the whole supply is back, the launch RECLAIMED"), (c.balance(&l.launcher_tok), c.balance(&l.vault), st(c, &l)), (l.supply(), 0, 3));
    r.refused(&format!("{name}: Reclaim again"), reclaim(c, &l), &custom(NOT_NOW));
    // the deadline passed without a Finalize
    let p = params(c, 10 * unit, 20 * unit, 1_000_000_000, 0);
    let l = launch(c, q, p);
    c.set_time(p.start);
    let mut u = contributor(c, &l);
    contribute(c, &l, &mut u, 15 * unit).unwrap();
    c.set_time(p.end);
    r.refused(&format!("{name}: the soft cap met: no refund before the deadline"), refund(c, &l, &u), &custom(NOT_NOW));
    c.set_time(p.end + 172_800);
    r.refused(&format!("{name}: Finalize at the deadline"), finalize(c, &l, &FinOpts::default()), &custom(NOT_NOW));
    let b = qbal(c, &l, &u);
    r.ok(&format!("{name}: after the deadline, not finalized: anyone refunds"), refund(c, &l, &u));
    r.eq(&format!("{name}: the whole amount back"), qbal(c, &l, &u) - b, 15 * unit + if q == 0 { rent(RECEIPT_SIZE) } else { 0 });
    // a cancel: before the window opens
    let p = params(c, 10 * unit, 20 * unit, 1_000_000_000, 0);
    let l = launch(c, q, p);
    r.ok(&format!("{name}: the launcher cancels before the window opens"), reclaim(c, &l));
    c.set_time(p.start);
    let mut u = contributor(c, &l);
    r.refused(&format!("{name}: a cancelled launch takes no contribution"), contribute(c, &l, &mut u, unit), &custom(NOT_NOW));
}

fn freeze_tests(r: &mut Report, c: &mut Chain) {
    println!("\n== USDC's freeze authority");
    let unit = 1_000_000;
    let p = params(c, 100 * unit, 200 * unit, 1_000_000_000, 0);
    let l = launch(c, 1, p);
    c.set_time(p.start);
    let mut u = contributor(c, &l);
    let mut v = contributor(c, &l);
    contribute(c, &l, &mut u, 5 * unit).unwrap();
    contribute(c, &l, &mut v, 5 * unit).unwrap();
    c.set_time(p.end);
    c.freeze(&u.usdc, true).unwrap();
    r.refused("a refund to the contributor's frozen USDC account fails (the token program refuses)", refund(c, &l, &u), "Custom(17)");
    let other = c.token_account(&USDC, &u.kp.pubkey());
    let ix = refund_ix(c, &l, &u, other);
    r.ok("the same refund to another USDC account of the contributor's goes through", c.send(&[ix], &[]));
    r.eq("it holds the whole amount", c.balance(&other), 5 * unit);
    let stranger = c.token_account(&USDC, &Address::new_unique());
    let ix = refund_ix(c, &l, &v, stranger);
    r.refused("a refund to someone else's USDC account", c.send(&[ix], &[]), &custom(WRONG_DEST));
    c.freeze(&l.qvault, true).unwrap();
    r.refused("with the quote vault frozen by the issuer, refunds stop (the stated assumption)", refund(c, &l, &v), "Custom(17)");
    c.freeze(&l.qvault, false).unwrap();
    r.ok("thawed, the refund goes through", refund(c, &l, &v));
}

// ---------------------------------------------------------------- a whole launch on a venue

fn venue_flow(r: &mut Report, c: &mut Chain, q: u8) {
    let v = c.venue;
    let name = format!("{v:?}{} {}{}", if c.amm == AMM_DEV { " devnet" } else { "" }, if q == 0 { "SOL" } else { "USDC" }, if TOK.with(|t| t.get()) == Tok::T22Meta { ", a Token-2022 token" } else { "" });
    println!("\n== A launch on {name}");
    let unit = if q == 0 { SOL } else { 1_000_000 };
    let tp = 400_000_000_000_000u64;
    let p = params(c, 50 * unit, 100 * unit, tp, 80_000_000_000_000);
    let l = launch(c, q, p);
    c.set_time(p.start);
    let amounts = [37 * unit + 1, 61 * unit + 3, 49 * unit + 7, 5 * unit];
    let mut us: Vec<Contrib> = amounts.iter().map(|_| contributor(c, &l)).collect();
    for (u, a) in us.iter_mut().zip(amounts) { contribute(c, &l, u, a).unwrap(); }
    let raised: u64 = amounts.iter().sum();
    r.refused(&format!("{name}: Finalize before the window closes"), finalize(c, &l, &FinOpts::default()), &custom(NOT_NOW));
    r.refused(&format!("{name}: a claim before Finalize"), claim(c, &l, &us[0]), &custom(NOT_NOW));
    c.set_time(p.end + 10);
    let used = used_of(raised, p.hard);
    let offer = used - fee(used);
    let (t0, b0) = if q == 0 { (c.lamports(&c.treasury), c.lamports(&c.buyback)) } else { (c.balance(&TREASURY_USDC), c.balance(&BUYBACK_USDC)) };
    let purse0 = purse(c, &l);
    let fin = c.wallet();
    let fin_l0 = c.lamports(&fin.pubkey());
    let o = FinOpts { finalizer: Some(fin.insecure_clone()), ..Default::default() };
    let res = finalize(c, &l, &o);
    if !r.ok(&format!("{name}: Finalize, sent by a stranger"), res) { return; }
    r.check(&format!("{name}: Finalize went as a v0 transaction with the cluster's lookup table: {} bytes (≤ 1232)", c.last_size), c.last_size > 0 && c.last_size <= 1232, String::new());
    let pool = pool_of(c, &l);
    let (t1, b1) = if q == 0 { (c.lamports(&c.treasury), c.lamports(&c.buyback)) } else { (c.balance(&TREASURY_USDC), c.balance(&BUYBACK_USDC)) };
    let (pq, pt) = (c.balance(&pool.vault_q), c.balance(&pool.vault_t));
    // SOL: what the venue left of the offer (a few lamports at most) went to the buyback destination; USDC: it stays
    // in the quote vault, beside the excess
    let left = if q == 0 { offer - pq } else { 0 };
    if q == 0 { r.check(&format!("{name}: the venue left at most 16 lamports of the offer ({left})"), left <= 16, String::new()); }
    r.eq(&format!("{name}: the fee: exactly ⌊used/20⌋/2 to the treasury and the rest of ⌊used/20⌋ (and what the venue left) to the buyback destination"),
        (t1 - t0, b1 - b0), (tre(used), bb(used) + left));
    r.eq(&format!("{name}: the fee is 5% of what is used: treasury + buyback = ⌊used/20⌋"), (t1 - t0) + (b1 - b0) - left, used / 20);
    println!("     fee: used {used}; treasury {} +{}, buyback {} +{} (of which the venue's {left})", if q == 0 { c.treasury } else { TREASURY_USDC }, t1 - t0, if q == 0 { c.buyback } else { BUYBACK_USDC }, b1 - b0);
    let qdust = if q == 0 { 0 } else { offer - pq };
    r.eq(&format!("{name}: the purse kept exactly the excess above the hard cap (USDC: and the venue's dust)"), purse0 - purse(c, &l), used - qdust);
    r.eq(&format!("{name}: the record: FINALIZED, used = min(raised, hard), opened = now"), (st(c, &l), c.u64_at(&l.key, 272), c.u64_at(&l.key, 280)), (2, used, c.now()));
    r.check(&format!("{name}: the record names the pool"), c.data(&l.key)[320..352] == *pool.key.as_ref(), String::new());
    r.check(&format!("{name}: the pool holds the raise less the fee and the pool tokens, within the dust"),
        pq <= offer && offer - pq <= offer / 100_000 && pt <= p.tpool && p.tpool - pt <= p.tpool / 100_000, format!("pool {pq} {pt}, offered {offer} {}", p.tpool));
    // the opening price against the presale price: (pool quote / pool tokens) / (used / tp)
    let ratio = (pq as f64 / pt as f64) / (used as f64 / tp as f64);
    r.check(&format!("{name}: the pool opens at the presale price (ratio {ratio:.9})"), (ratio - 1.0).abs() < 1e-4, String::new());
    r.check(&format!("{name}: {}", pool.locked_what), lp_locked(c, &l, &pool), String::new());
    r.eq(&format!("{name}: the vault keeps the contributors' and the team's tokens (and the pool's dust)"), c.balance(&l.vault), tp + p.tteam + (p.tpool - pt));
    r.check(&format!("{name}: what the finalizer lent the authority came back but for the venue's rent and fee: the authority holds nothing"),
        c.lamports(&l.auth) == 0 && c.lamports(&fin.pubkey()) + 2 * SOL > fin_l0, String::new());
    r.refused(&format!("{name}: a second Finalize"), finalize(c, &l, &FinOpts::default()), &custom(NOT_NOW));
    r.refused(&format!("{name}: a refund after Finalize"), refund(c, &l, &us[0]), &custom(NOT_NOW));
    r.refused(&format!("{name}: Reclaim after Finalize"), reclaim(c, &l), &custom(NOT_NOW));
    // claims: one price, pro rata above the hard cap
    let mut tok_sum = 0;
    let mut back_sum = 0;
    let stranger = c.token_account(&l.mint, &Address::new_unique());
    let mut bad = claim_ix(c, &l, &us[0]);
    bad.accounts[3] = w(stranger);
    r.refused(&format!("{name}: a claim to someone else's token account"), c.send(&[bad], &[]), &custom(WRONG_DEST));
    for (i, (u, a)) in us.iter().zip(amounts).enumerate() {
        let (b, lam) = (qbal(c, &l, u), c.lamports(&u.kp.pubkey()));
        r.ok(&format!("{name}: claim {i}, sent by someone else"), claim(c, &l, u));
        let (tk, bk) = (tok_of(a, raised, tp), back_of(a, raised, used));
        tok_sum += tk;
        back_sum += bk;
        r.eq(&format!("{name}: claim {i}: tokens ⌊a·tp/raised⌋, quote back ⌊a·(raised−used)/raised⌋"), (c.balance(&u.tok), qbal(c, &l, u) - b),
            (tk, if q == 0 { bk + rent(RECEIPT_SIZE) } else { bk }));
        if q == 1 { r.eq(&format!("{name}: claim {i}: and the receipt's rent in lamports"), c.lamports(&u.kp.pubkey()) - lam, rent(RECEIPT_SIZE)); }
        // the same price for everyone: tokens per used quote = tp / used, to within one base unit
        let ui = a - bk;
        r.check(&format!("{name}: claim {i}: the price is the same for everyone"), ((tk as f64) - (ui as f64) * (tp as f64) / (used as f64)).abs() <= (tp as f64 / used as f64) + 1.0, String::new());
        r.refused(&format!("{name}: claim {i} again"), claim(c, &l, u), "");
    }
    r.check(&format!("{name}: the claims together: tokens ≤ t_presale, quote back ≤ raised − used, short by less than one unit a receipt"),
        tok_sum <= tp && tp - tok_sum < amounts.len() as u64 && back_sum <= raised - used && raised - used - back_sum < amounts.len() as u64, format!("{tok_sum} {back_sum}"));
    r.check(&format!("{name}: the purse is left with less than one unit a receipt (and the venue's dust)"), purse(c, &l) < amounts.len() as u64 + qdust, format!("{}", purse(c, &l)));
    // the team's schedule: linear over 182.5 days from the opening
    let opened = c.u64_at(&l.key, 280);
    let td = c.ata(&l.mint, &l.team.pubkey());
    let wrong = c.token_account(&l.mint, &Address::new_unique());
    r.refused(&format!("{name}: team tokens to an account that is not the team recipient's"), team_claim(c, &l, &wrong), &custom(WRONG_DEST));
    for (i, dt) in [0u64, 3_942_000, 7_884_000, 7_884_001, 15_767_999, 15_768_000, 30_000_000].iter().enumerate() {
        c.set_time(opened + dt);
        r.ok(&format!("{name}: team claim at +{dt} s"), team_claim(c, &l, &td));
        r.eq(&format!("{name}: team at +{dt} s: ⌊t_team · min(elapsed, len) / len⌋ paid in all"), c.balance(&td), vested(p.tteam, opened, opened + dt));
        let _ = i;
    }
    r.eq(&format!("{name}: the team got exactly t_team"), c.balance(&td), p.tteam);
}

// ---------------------------------------------------------------- attacks

fn attack_tests(r: &mut Report, c: &mut Chain) {
    let v = c.venue;
    println!("\n== Attacks on the {v:?} build");
    let unit = SOL;
    let p = params(c, 10 * unit, 20 * unit, 1_000_000_000_000, 0);
    let l = launch(c, 0, p);
    c.set_time(p.start);
    let mut u = contributor(c, &l);
    contribute(c, &l, &mut u, 12 * unit).unwrap();
    // nobody but the vault holds the token: no pool can be made before Finalize
    let thief = c.wallet();
    let thief_tok = c.token_account(&l.mint, &thief.pubkey());
    r.eq(&format!("{v:?}: before Finalize the whole supply is in the vault"), (c.balance(&l.vault), c.supply(&l.mint)), (l.supply(), l.supply()));
    r.refused(&format!("{v:?}: a pre-made pool needs the token: an attempt with an empty account fails"), precreate_pool(c, &l, &thief, &thief_tok), "");
    c.set_time(p.end + 1);
    // the pool's addresses funded by someone else first
    let pre = squat(c, &l);
    r.check(&format!("{v:?}: the venue's accounts for the pool were funded by a stranger first ({pre} accounts)"), true, String::new());
    // wrong accounts
    for (what, o, e) in [
        ("a treasury that is not the build's", FinOpts { bad: Bad::Treasury, ..Default::default() }, custom(VENUE)),
        ("a buyback pot that is not the build's", FinOpts { bad: Bad::Buyback, ..Default::default() }, custom(VENUE)),
        ("a venue program that is not the build's", FinOpts { bad: Bad::Program, ..Default::default() }, custom(VENUE)),
        ("another launch's vault", FinOpts { bad: Bad::Vault, ..Default::default() }, custom(BAD_LAUNCH)),
        ("a wSOL account that is not empty", FinOpts { bad: Bad::Wsol, ..Default::default() }, custom(BAD_VAULT)),
        ("the USDC mint on a SOL launch", FinOpts { bad: Bad::QuoteMint, ..Default::default() }, custom(WRONG_QUOTE)),
    ] {
        r.refused(&format!("{v:?}: Finalize with {what}"), finalize(c, &l, &o), &e);
    }
    if v == Venue::Amm {
        r.refused("Amm: Finalize into a pool of another fee", finalize(c, &l, &FinOpts { bad: Bad::AmmFee, ..Default::default() }), &custom(VENUE));
        r.refused("Amm: Finalize into a pool that already has reserves", finalize(c, &l, &FinOpts { bad: Bad::AmmUsed, ..Default::default() }), &custom(VENUE));
    }
    if v == Venue::Damm {
        r.refused("Damm: Finalize asking the venue for less than offered (beyond the dust)", finalize(c, &l, &FinOpts { bad: Bad::DammShort, ..Default::default() }), &custom(12));
    }
    r.ok(&format!("{v:?}: Finalize with the right accounts still goes through"), finalize(c, &l, &FinOpts::default()));
    let pool = pool_of(c, &l);
    r.check(&format!("{v:?}: {}", pool.locked_what), lp_locked(c, &l, &pool), String::new());
    r.refused(&format!("{v:?}: and only once"), finalize(c, &l, &FinOpts::default()), &custom(NOT_NOW));
    // the program has no instruction that moves the LP or the position: every unknown tag is refused
    for op in [11u8, 12, 100, 255] {
        let ix = Instruction { program_id: c.prog, accounts: vec![w(l.key), w(l.vault), w(l.auth)], data: vec![op] };
        r.refused(&format!("{v:?}: tag {op} does not exist"), c.send(&[ix], &[]), "");
    }
    let _ = thief;
}

// ---------------------------------------------------------------- a long random run

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 }
    fn below(&mut self, n: u64) -> u64 { self.next() % n }
}

struct RL { l: Launch, us: Vec<Contrib>, amounts: Vec<u64>, settled: Vec<bool>, team_dest: Address, finalized: bool }

/// What the launch owes in quote and tokens, from its receipts as the chain has them.
fn owed(c: &Chain, x: &RL) -> (u64, u64) {
    let raised = c.u64_at(&x.l.key, 256);
    let used = c.u64_at(&x.l.key, 272);
    let fin = st(c, &x.l) == 2;
    let (mut q, mut t) = (0u64, 0u64);
    for u in &x.us {
        let rk = u.receipt.pubkey();
        if c.lamports(&rk) == 0 || c.u64_at(&rk, 0) == 0 { continue; }
        let a = c.u64_at(&rk, 72);
        if fin { q += back_of(a, raised, used); t += tok_of(a, raised, x.l.p.tp); } else { q += a; }
    }
    if fin { t += x.l.p.tteam - c.u64_at(&x.l.key, 304); } else if st(c, &x.l) == 1 { t = x.l.supply(); }
    (q, t)
}

fn random_run(r: &mut Report, c: &mut Chain, steps: u64, seed: u64) {
    println!("\n== A random run on the {:?} build: {steps} steps, seed {seed}", c.venue);
    let mut g = Rng(seed.wrapping_mul(0x9E3779B97F4A7C15) | 1);
    let mut ls: Vec<RL> = vec![];
    let mut counts = [0u64; 8]; // went through: contribute, finalize, claim, refund, team, reclaim; refused; launches
    let mut bad = 0u64;
    let mut first_bad = String::new();
    let mut step = 0;
    while step < steps {
        // a round: two to four launches with the same window, then random steps over them as time passes
        let first = ls.len();
        let start = c.now() + 86_400 + 60;
        for _ in 0..2 + g.below(3) {
            let q = (g.below(2)) as u8;
            let unit = if q == 0 { SOL / 10 } else { 1_000_000 };
            let soft = (1 + g.below(20)) * unit;
            let hard = soft + g.below(40) * unit;
            let tp = 1_000 + g.below(1_000_000_000_000);
            let mut p = params(c, soft, hard, tp, 0);
            p.start = start;
            p.end = start + 3600;
            p.tteam = g.below((tp + p.tpool) / 9 + 1);
            while p.tteam > (p.tp + p.tpool + p.tteam) / 10 { p.tteam -= 1; }
            let l = launch(c, q, p);
            let team_dest = c.ata(&l.mint, &l.team.pubkey());
            ls.push(RL { l, us: vec![], amounts: vec![], settled: vec![], team_dest, finalized: false });
            counts[7] += 1;
        }
        if g.below(10) != 0 { c.set_time(start); }
        for _ in 0..80 {
            step += 1;
            let i = first + g.below((ls.len() - first) as u64) as usize;
            let k = g.below(100);
            let (res, slot): (Result<(), String>, usize) = if k < 45 {
                let x = &mut ls[i];
                let min = if x.l.quote == 0 { 10_000_000 } else { 1_000_000 };
                let amount = min + g.below(x.l.p.soft / 4 + 1);
                if x.us.is_empty() || g.below(3) == 0 { let u = contributor(c, &x.l); x.us.push(u); x.amounts.push(0); x.settled.push(false); }
                let j = g.below(x.us.len() as u64) as usize;
                let res = contribute(c, &x.l, &mut x.us[j], amount);
                if res.is_ok() { x.amounts[j] += amount; }
                (res, 0)
            } else if k < 62 {
                let dt = if g.below(6) == 0 { [3_600, 43_200, 86_400, 2_000_000][g.below(4) as usize] } else { g.below(900) };
                c.warp(dt);
                continue;
            } else if k < 70 {
                let res = finalize(c, &ls[i].l, &FinOpts::default());
                if res.is_ok() { ls[i].finalized = true; }
                (res, 1)
            } else if k < 82 {
                let x = &mut ls[i];
                if x.us.is_empty() { continue; }
                let j = g.below(x.us.len() as u64) as usize;
                let res = claim(c, &x.l, &x.us[j]);
                if res.is_ok() { x.settled[j] = true; }
                (res, 2)
            } else if k < 93 {
                let x = &mut ls[i];
                if x.us.is_empty() { continue; }
                let j = g.below(x.us.len() as u64) as usize;
                let res = refund(c, &x.l, &x.us[j]);
                if res.is_ok() { x.settled[j] = true; }
                (res, 3)
            } else if k < 98 {
                let d = ls[i].team_dest;
                (team_claim(c, &ls[i].l, &d), 4)
            } else {
                (reclaim(c, &ls[i].l), 5)
            };
            if res.is_ok() { counts[slot] += 1 } else { counts[6] += 1 }
            // after every step: each launch covers what it owes
            for x in &ls {
                let (q, t) = owed(c, x);
                let (pq, vt) = (purse(c, &x.l), c.balance(&x.l.vault));
                if pq < q || vt < t {
                    bad += 1;
                    if first_bad.is_empty() { first_bad = format!("step {step}: purse {pq} < owed {q} or vault {vt} < owed {t}"); }
                }
                // before Finalize, the open receipts and what was paid back make up the raise
                let open_sum: u64 = x.us.iter().filter(|u| c.lamports(&u.receipt.pubkey()) > 0 && c.u64_at(&u.receipt.pubkey(), 0) != 0).map(|u| c.u64_at(&u.receipt.pubkey(), 72)).sum();
                if st(c, &x.l) != 2 && open_sum + c.u64_at(&x.l.key, 288) != c.u64_at(&x.l.key, 256) {
                    bad += 1;
                    if first_bad.is_empty() { first_bad = format!("step {step}: receipts {open_sum} + paid back ≠ raised"); }
                }
                // the team never has more than has vested
                if st(c, &x.l) == 2 && c.balance(&x.team_dest) > vested(x.l.p.tteam, c.u64_at(&x.l.key, 280), c.now()) {
                    bad += 1;
                    if first_bad.is_empty() { first_bad = format!("step {step}: the team holds more than has vested"); }
                }
            }
        }
        // the round ends past every deadline
        c.warp(3 * 86_400);
    }
    r.check(&format!("random run: {} launches; went through: {} contributions, {} finalizes, {} claims, {} refunds, {} team claims, {} reclaims; {} refused; every launch always covered what it owed",
        counts[7], counts[0], counts[1], counts[2], counts[3], counts[4], counts[5], counts[6]), bad == 0, first_bad);
    r.check("random run: it reached every instruction", counts[..6].iter().all(|&n| n > 0), format!("{counts:?}"));
}

// ---------------------------------------------------------------- the allocation table and the protocol

/// The data of Announce with its allocation table replaced by `table` (kind, amount).
fn with_table(c: &Chain, l: &Launch, table: &[(u8, u64)]) -> Instruction {
    let mut ix = announce_ix(c, l);
    let mut t = table.to_vec();
    t.resize(6, (0, 0));
    for (i, (k, n)) in t.iter().enumerate() { ix.data[46 + 9 * i] = *k; ix.data[47 + 9 * i..55 + 9 * i].copy_from_slice(&n.to_le_bytes()); }
    ix
}
fn send_announce(c: &mut Chain, l: &Launch, ix: Instruction) -> Result<(), String> {
    let (a, b) = (l.kp.insecure_clone(), l.launcher.insecure_clone());
    c.send(&[ix], &[&a, &b])
}

fn table_tests(r: &mut Report, c: &mut Chain) {
    println!("\n== The allocation table");
    let p = params(c, SOL, 2 * SOL, 1_000_000_000, 100_000_000);
    let l = prepare(c, 0, Tok::Spl, p);
    let s = l.supply();
    let ix = with_table(c, &l, &[(1, p.tp), (2, p.tpool), (3, p.tteam), (5, 0)]);
    r.refused("Announce refuses an allocation of an unknown kind", send_announce(c, &l, ix), &custom(16));
    let ix = with_table(c, &l, &[(1, p.tp), (2, p.tpool), (3, p.tteam - 1)]);
    r.refused("Announce refuses a table one token short of the supply", send_announce(c, &l, ix), &custom(16));
    let ix = with_table(c, &l, &[(1, p.tp), (2, p.tpool), (4, p.tteam)]);
    r.refused("Announce refuses a protocol allocation with no protocol pinned", send_announce(c, &l, ix), &custom(16));
    let ix = with_table(c, &l, &[(0, 5), (1, p.tp), (2, p.tpool), (3, p.tteam)]);
    r.refused("Announce refuses an empty entry with an amount", send_announce(c, &l, ix), &custom(16));
    let ix = with_table(c, &l, &[(2, p.tpool), (1, p.tp / 2), (3, p.tteam), (1, p.tp - p.tp / 2)]);
    r.ok("Announce accepts the same supply split over entries in any order (two presale entries add up)", send_announce(c, &l, ix));
    let d = c.data(&l.key);
    r.eq("the record holds the table as given, and the totals by kind", (d[352], d[368], u64::from_le_bytes(d[224..232].try_into().unwrap()),
        u64::from_le_bytes(d[232..240].try_into().unwrap()), u64::from_le_bytes(d[240..248].try_into().unwrap())), (2, 1, p.tp, p.tpool, p.tteam));
    let _ = s;
    let mut p2 = params(c, SOL, 2 * SOL, 1_000_000_000, 0);
    p2.bps = 6000;
    p2.tpool = p2.tp * 6000 / 10000;
    let l2 = prepare(c, 0, Tok::Spl, p2);
    r.refused("Announce refuses a pool share under 95% with no protocol", announce(c, &l2), &custom(16));
}

/// A launch with a protocol: `tokens` to it, the pool `bps` of what is used (the protocol the rest after the fee).
fn proto_launch(c: &mut Chain, q: u8, x: Proto, bps: u64, unit: u64) -> Launch {
    let mut p = params(c, 50 * unit, 100 * unit, 400_000_000_000_000, 40_000_000_000_000);
    p.bps = bps;
    p.tpool = (p.tp as u128 * bps as u128 / 10000) as u64;
    let l = prepare_with(c, q, Tok::Spl, p, Some(x));
    announce(c, &l).expect("Announce with a protocol");
    l
}

fn protocol_tests(r: &mut Report, c: &mut Chain, q: u8) {
    let v = c.venue;
    let name = format!("{v:?} {} protocol", if q == 0 { "SOL" } else { "USDC" });
    println!("\n== A launch handing over to a protocol, on {name}");
    let unit = if q == 0 { SOL } else { 1_000_000 };
    // refusals at Announce
    let mut x = make_protocol(c, 60_000, None);
    x.mint_mode = 1;
    let mut p = params(c, unit, 2 * unit, 1_000_000_000, 0);
    p.bps = 6000; p.tpool = p.tp * 6000 / 10000;
    let mut l = prepare_with(c, q, Tok::Spl, p, Some(x.clone()));
    l.proto.as_mut().unwrap().mint_mode = 0;
    r.refused(&format!("{name}: a mint whose authority is held by the launch, announced as revoked"), announce(c, &l), &custom(4));
    // the handover
    x.tokens = 30_000_000_000_000;
    x.lp_mode = 1;
    let l = proto_launch(c, q, x.clone(), 6000, unit);
    let d = c.data(&l.key);
    r.check(&format!("{name}: the record pins the program, its hash, the destination derived from it, and the allocation"),
        d[472..504] == *x.prog.as_ref() && d[504..536] == x.hash && d[536..568] == *x.dest.as_ref() && u64::from_le_bytes(d[456..464].try_into().unwrap()) == x.tokens
            && d[464] == 1 && u64::from_le_bytes(d[448..456].try_into().unwrap()) == 6000, String::new());
    c.set_time(l.p.start);
    let mut us: Vec<Contrib> = (0..3).map(|_| contributor(c, &l)).collect();
    for (i, u) in us.iter_mut().enumerate() { contribute(c, &l, u, (30 + 20 * i as u64) * unit).unwrap(); }
    let raised = 150 * unit;
    c.set_time(l.p.end + 1);
    // the checks of the protocol program
    let frozen = l.proto.clone().unwrap();
    let mut acc = c.account(&frozen.pdata);
    acc.data[12] = 1;
    acc.data[13..45].copy_from_slice(Address::new_unique().as_ref());
    c.svm.set_account(frozen.pdata, acc.clone()).unwrap();
    r.refused(&format!("{name}: Finalize refuses a protocol that can still be upgraded"), finalize(c, &l, &FinOpts::default()), &custom(17));
    acc.data[12] = 0;
    acc.data[13..45].copy_from_slice(&[0u8; 32]);
    acc.data[100] ^= 1;
    c.svm.set_account(frozen.pdata, acc.clone()).unwrap();
    r.refused(&format!("{name}: Finalize refuses a protocol whose bytes are not the pinned ones"), finalize(c, &l, &FinOpts::default()), &custom(18));
    acc.data[100] ^= 1;
    c.svm.set_account(frozen.pdata, acc).unwrap();
    r.refused(&format!("{name}: Finalize refuses a destination that is not the derived one"), finalize(c, &l, &FinOpts { bad: Bad::Dest, ..Default::default() }), &custom(19));
    let used = raised.min(l.p.hard);
    let pool_q = (used as u128 * 6000 / 10000) as u64;
    let proto_q = used - fee(used) - pool_q;
    let (dl0, ptok_bal0) = (c.lamports(&frozen.dest), 0u64);
    let (t0, b0) = if q == 0 { (c.lamports(&c.treasury), c.lamports(&c.buyback)) } else { (c.balance(&TREASURY_USDC), c.balance(&BUYBACK_USDC)) };
    let res = finalize(c, &l, &FinOpts::default());
    if !r.ok(&format!("{name}: Finalize with the protocol frozen and its bytes the pinned ones"), res) { return; }
    r.check(&format!("{name}: Finalize with a protocol went as a v0 transaction with the lookup table: {} bytes (≤ 1232)", c.last_size), c.last_size > 0 && c.last_size <= 1232, String::new());
    let (t1, b1) = if q == 0 { (c.lamports(&c.treasury), c.lamports(&c.buyback)) } else { (c.balance(&TREASURY_USDC), c.balance(&BUYBACK_USDC)) };
    let pool = pool_of(c, &l);
    let pq = c.balance(&pool.vault_q);
    let left = if q == 0 { pool_q - pq } else { 0 };
    r.eq(&format!("{name}: the fee is still exactly ⌊used/20⌋, split (the buyback destination also gets what the venue left: {left})"), (t1 - t0, b1 - b0), (tre(used), bb(used) + left));
    r.check(&format!("{name}: the pool got its share of the raise (60% of what is used), within the dust"), pq <= pool_q && pool_q - pq <= pool_q / 100_000, format!("{pq} {pool_q}"));
    let ptok = c.ata_addr(&l.mint, &frozen.dest);
    let _ = ptok;
    let got_q = if q == 0 { c.lamports(&frozen.dest) - dl0 } else { proto_q_balance(c, &l) };
    r.eq(&format!("{name}: the protocol's destination got exactly the rest of the raise after the fee and the pool"), got_q, proto_q);
    r.eq(&format!("{name}: the protocol's token account got exactly its allocation"), proto_tok_balance(c, &l) - ptok_bal0, x.tokens);
    let md = c.data(&l.mint);
    r.check(&format!("{name}: the mint authority is the protocol's destination"), md[0] == 1 && md[4..36] == *frozen.dest.as_ref(), String::new());
    r.check(&format!("{name}: the LP (DAMM v2: the position's NFT) went unlocked to the protocol's destination, none left with the authority"), lp_locked(c, &l, &pool), String::new());
    for u in &us { r.ok(&format!("{name}: a contributor claims after the handover"), claim(c, &l, u)); }
    let _ = &mut us;
    // a protocol that is not frozen: Finalize never goes through, nothing is handed over, refunds open at the deadline
    // a protocol that can still be upgraded, or whose bytes are not the pinned ones, is refused at Announce already
    let mut p = params(c, 50 * unit, 100 * unit, 400_000_000_000_000, 0);
    p.bps = 6000; p.tpool = (p.tp as u128 * 6000 / 10000) as u64;
    let mut y = make_protocol(c, 10_000, Some(Address::new_unique()));
    y.tokens = 1_000_000_000;
    let l = prepare_with(c, q, Tok::Spl, p, Some(y.clone()));
    r.refused(&format!("{name}: Announce refuses an upgradeable protocol"), announce(c, &l), &custom(17));
    let mut y = make_protocol(c, 10_000, None);
    y.tokens = 1_000_000_000;
    y.hash[0] ^= 1;
    let l = prepare_with(c, q, Tok::Spl, p, Some(y.clone()));
    r.refused(&format!("{name}: Announce refuses a protocol whose bytes are not the pinned ones"), announce(c, &l), &custom(18));
    let y = make_protocol(c, 10_000, None);
    let mut l = prepare_with(c, q, Tok::Spl, p, Some(y.clone()));
    let mut ix = announce_ix(c, &l);
    let n = ix.accounts.len();
    ix.accounts.truncate(n - 2);
    l.proto = None;
    r.refused(&format!("{name}: Announce of a launch pinning a protocol refuses to go without the protocol's accounts"), send_announce(c, &l, ix), "NotEnoughAccountKeys");
}

/// What the destination's quote token account holds (USDC launches).
fn proto_q_balance(c: &Chain, l: &Launch) -> u64 { find_owned(c, &l.qmint(), &l.proto.as_ref().unwrap().dest) }
fn proto_tok_balance(c: &Chain, l: &Launch) -> u64 { find_owned(c, &l.mint, &l.proto.as_ref().unwrap().dest) }
/// The sum held by the token accounts of `mint` owned by `owner`.
fn find_owned(c: &Chain, mint: &Address, owner: &Address) -> u64 {
    use solana_account::ReadableAccount;
    let prog = c.prog_of(mint);
    c.svm.accounts_db().inner.iter().filter(|(_, a)| a.owner() == &prog && a.data().len() >= 165 && a.data()[0..32] == *mint.as_ref() && a.data()[32..64] == *owner.as_ref())
        .map(|(_, a)| u64::from_le_bytes(a.data()[64..72].try_into().unwrap())).sum()
}
fn lp_handed(c: &Chain, l: &Launch) -> bool {
    let pool = pool_of(c, l);
    let lp = match c.venue { Venue::Amm => Address::try_from(&c.data(&pool.key)[144..176]).unwrap(), _ => Address::find_program_address(&[b"pool_lp_mint", pool.key.as_ref()], &CPMM).0 };
    let dest = l.proto.as_ref().unwrap().dest;
    c.supply(&lp) > 0 && find_owned(c, &lp, &dest) == c.supply(&lp) && find_owned(c, &lp, &l.auth) == 0
}

/// The compute cost of the on-chain check of a protocol's bytes (SHA-256 of its program data), against its size.
fn hash_cost(r: &mut Report, builds: &[(Venue, Vec<u8>); 3], root: &std::path::Path) {
    println!("\n== What checking a protocol's bytes costs (Finalize, SOL; the largest protocol a launch pins, 1 MiB, on every venue)");
    let mut base = 0;
    for (v, so, size) in [0usize, 50_000, 100_000, 200_000, 300_000].map(|n| (Venue::Amm, &builds[0].1, n)).into_iter()
        .chain(builds.iter().map(|(v, so)| (*v, so, 1_048_576))) {
        let mut c = Chain::new(so, v, root);
        let x = if size == 0 { None } else { let mut x = make_protocol(&mut c, size, None); x.tokens = 0; Some(x) };
        let mut p = params(&c, 10 * SOL, 20 * SOL, 1_000_000_000, 0);
        if x.is_some() { p.bps = 9000; p.tpool = p.tp * 9 / 10; }
        let l = prepare_with(&mut c, 0, Tok::Spl, p, x);
        announce(&mut c, &l).unwrap();
        c.set_time(p.start);
        let mut u = contributor(&mut c, &l);
        contribute(&mut c, &l, &mut u, 12 * SOL).unwrap();
        c.set_time(p.end + 1);
        let res = finalize(&mut c, &l, &FinOpts::default());
        let cu = c.last_cu;
        if size == 0 { base = cu; }
        r.check(&format!("{v:?}: Finalize with a protocol of {} KB: {cu} compute units ({} more than the Lean AMM without a protocol; at most 1,000,000)",
            size / 1000, cu.saturating_sub(base)), res.is_ok() && cu <= 1_000_000, format!("{res:?}"));
    }
}
