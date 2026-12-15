//! The chain the tests run on: LiteSVM with the real token programs, the three venues, the build's fixed accounts,
//! and helpers to make mints, token accounts and transactions.
use super::*;

pub const TOKEN: Address = address!("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
pub const TOKEN_2022: Address = address!("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb");
pub const SYSTEM: Address = address!("11111111111111111111111111111111");
pub const ATA: Address = address!("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL");
pub const NATIVE_MINT: Address = address!("So11111111111111111111111111111111111111112");
pub const RENT_SYSVAR: Address = address!("SysvarRent111111111111111111111111111111111");
pub const CB: Address = address!("ComputeBudget111111111111111111111111111111");
// the build's pinned addresses (LeanLaunch/Keys.lean, tests/keys.json): mainnet builds
pub const USDC: Address = address!("EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v");
pub const CPMM: Address = address!("CPMMoo8L3F4NbTegBCKVNunggL7H1ZpdTHKxQB5qKP1C");
pub const CPMM_CONFIG: Address = address!("D4FPEruKEHrG5TenZ2mpDGEfu1iUvTiqBxvpU8HLBvC2");
pub const CPMM_AUTH: Address = address!("GpMZbSM2GgvTKHJirzeGfMFoaZ8UR2X7F4v8vHTvxFbL");
pub const CPMM_FEE: Address = address!("DNXgeM9EiiaAbaWvwjHj9fQQLAX5ZsfHyvmYUNRAdNC8");
pub const DAMM: Address = address!("cpamdpZCGKUy5JxQXB4dcpGPiikHawvSWAd6mEn1sGG");
pub const DAMM_AUTH: Address = address!("HLnpSz9h2S4hiLQ43rnSD9XkcUThA7B8hQMKmDaiTLcC");
pub const DAMM_EVENT: Address = address!("3rmHSu74h1ZcmAisVcWerTCiRDQbUrBKmcwptYGjHfet");
/// Raydium's liquidity locking program (Burn & Earn) and its authority, and Metaplex token metadata (mainnet).
pub const LOCK: Address = address!("LockrWmn6K5twhz3y9w1dQERbmgSaRkfnTeTKbpofwE");
pub const LOCK_AUTH: Address = address!("3f7GcQFG397GAaEnv51zR6tsTVihYRydnydDD1cXekxH");
pub const MPL: Address = address!("metaqbxxUerdq28cj1RbAWkYQm3ybzjb6a8bt518x1s");
/// The frozen Lean AMM (its mainnet program id).
pub const AMM: Address = address!("BgUcdcjV71LtCFMa8cKqa2EitBgVVuSsffxC9cs57ptN");
/// The mainnet builds' SOL fee destinations: the owner's two addresses (scripts/keys.mjs MAINNET).
pub const TREASURY: Address = address!("5nz2dksxmDg2wwbbTEdQuYsn6KgwWmgMxog4xeYqC61F");
pub const BUYBACK: Address = address!("5PHS2HPbzMHQ5PVWMJMdABqhUNoZdKvLjqDfybHdySk8");
/// What DEPLOY.md has the owner put in each fee address before the first Finalize.
pub const PREFUND: u64 = 1_000_000;
/// The test builds' USDC fee accounts (the mainnet builds take no USDC launch).
#[cfg(not(feature = "scheduled"))]
pub const TREASURY_USDC: Address = address!("zxAevPvzFQNvoCX6cDjKdw13fF28qMBmZo2hE7RLh6k");
#[cfg(feature = "scheduled")]
pub const TREASURY_USDC: Address = address!("9Ecn1ZEfi8gQwNu4EcejbDPf2dehVBNyxseyAGQP4oXg");
#[cfg(not(feature = "scheduled"))]
pub const BUYBACK_USDC: Address = address!("APP64wD4AWRcSwKfCg8NCcYz8QzbDMhXBkrsMybZ6GSf");
#[cfg(feature = "scheduled")]
pub const BUYBACK_USDC: Address = address!("7RNhaaRvWL4FwLAkvh5nhPzwBAdEFUUrfvo5u73G3bLv");
/// The devnet builds' USDC (only the notice test uses a devnet build).
pub const LOADER_UPG: Address = address!("BPFLoaderUpgradeab1e11111111111111111111111");
pub const USDC_DEV: Address = address!("4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU");
/// The devnet builds' frozen Lean AMM and SOL fee destinations (DAMM v2 has one id on both clusters).
pub const AMM_DEV: Address = address!("HahrVLi2i6VpjhdfxMPhgbMTrfZqcosMGmov3YQ5qTLQ");
pub const TREASURY_DEV: Address = address!("9eGyw8gbxfdL4fCcoWZp5GpQ6Ls2QjEPk6ixqGj9msQ4");
pub const BUYBACK_DEV: Address = address!("Gj2uVn22iZsiAUf5iB9LFg98xn8UWcyJ9VBeAZJit1QG");

/// The test chain's lookup table, and the address-lookup-table program.
pub const ALT: Address = address!("A1tLookupTab1e111111111111111111111111111111");
pub const ALT_PROG: Address = address!("AddressLookupTab1e1111111111111111111111111");
/// A transaction's size on the wire.
pub fn bincode_len(tx: &solana_transaction::versioned::VersionedTransaction) -> usize {
    let sigs = tx.signatures.len();
    let m = tx.message.serialize().len();
    (if sigs < 128 { 1 } else { 2 }) + 64 * sigs + m
}
pub const SOL: u64 = 1_000_000_000;
pub const LAUNCH_SIZE: usize = 744;
pub const RECEIPT_SIZE: usize = 80;

/// The rent-exempt minimum of an account of `len` bytes under this runtime's Rent sysvar (checked at start).
pub fn rent(len: usize) -> u64 { (128 + len as u64) * 2575 }
pub fn w(k: Address) -> AccountMeta { AccountMeta::new(k, false) }
pub fn ro(k: Address) -> AccountMeta { AccountMeta::new_readonly(k, false) }
pub fn ws(k: Address) -> AccountMeta { AccountMeta::new(k, true) }
pub fn rs(k: Address) -> AccountMeta { AccountMeta::new_readonly(k, true) }
pub fn le(v: &[u64]) -> Vec<u8> { v.iter().flat_map(|x| x.to_le_bytes()).collect() }
pub fn budget() -> Vec<Instruction> {
    vec![Instruction { program_id: CB, accounts: vec![], data: [vec![1u8], (256u32 * 1024).to_le_bytes().to_vec()].concat() },
        Instruction { program_id: CB, accounts: vec![], data: [vec![2u8], 1_400_000u32.to_le_bytes().to_vec()].concat() }]
}

/// A token account's 165 bytes.
pub fn pack_token(mint: &Address, owner: &Address, amount: u64, native: Option<u64>) -> Vec<u8> {
    let mut d = vec![0u8; 165];
    d[0..32].copy_from_slice(mint.as_ref());
    d[32..64].copy_from_slice(owner.as_ref());
    d[64..72].copy_from_slice(&amount.to_le_bytes());
    d[108] = 1;
    if let Some(r) = native { d[109] = 1; d[113..121].copy_from_slice(&r.to_le_bytes()); }
    d
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Venue { Amm, Cpmm, Damm }

pub struct Chain {
    pub svm: LiteSVM,
    pub payer: Keypair,
    pub prog: Address,
    pub venue: Venue,
    /// A token-denominated raise defaults to USDC. Quote tests can install a different mint.
    pub quote_mint: Address,
    /// The quote issuer's freeze authority, where present.
    pub freezer: Keypair,
    /// What a test remembers of a launch beyond its record (DAMM v2: the position Finalize made).
    pub extra: std::collections::HashMap<Address, Address>,
    /// A LockLp kept for later by `finalize` with `skip_lock` (its instructions and the fee key's signer).
    pub pending: Option<(Vec<Instruction>, Vec<Keypair>)>,
    /// Compute units of the last transaction sent, and the size of the last v0 one.
    pub last_cu: u64,
    pub last_size: usize,
    pub creator_table: Option<Vec<Address>>,
    /// The build's cluster: the Lean AMM's id and the SOL fee destinations it pins.
    pub amm: Address,
    pub treasury: Address,
    pub buyback: Address,
}

impl Chain {
    pub fn new(so: &[u8], venue: Venue, root: &std::path::Path) -> Chain { Chain::new_on(so, venue, root, false) }
    /// A chain for a devnet build (`dev`): the Lean AMM at its devnet id, the devnet SOL fee destinations.
    pub fn new_on(so: &[u8], venue: Venue, root: &std::path::Path, dev: bool) -> Chain {
        Chain::with_venues(so, venue, root, dev, true)
    }
    /// Venue 4 loads only the pinned AMM v2 fixture, never the older venue binaries.
    pub fn with_venues(so: &[u8], venue: Venue, root: &std::path::Path, dev: bool, legacy: bool) -> Chain {
        // the runtime features active on devnet and mainnet (tests/features.txt, `make features`), not LiteSVM's own
        // list, which lags the clusters (it lacked SIMD-0219's account data regions sized to the data)
        let mut fs = agave_feature_set::FeatureSet::default();
        for id in std::fs::read_to_string(root.join("tests/features.txt")).expect("tests/features.txt (make features)").lines() {
            fs.activate(&id.parse().unwrap(), 0);
        }
        let mut svm = LiteSVM::default().with_feature_set(fs).with_builtins().with_lamports(1_000_000 * SOL).with_sysvars()
            .with_feature_accounts().with_default_programs().with_sigverify(true).with_blockhash_check(true);
        let payer = Keypair::new();
        let prog = Address::new_unique();
        svm.add_program(prog, so).expect("the build does not load");
        let read = |p: &str| std::fs::read(root.join(p)).unwrap_or_else(|e| panic!("{p}: {e} (make venues)"));
        let (amm, treasury, buyback) = if dev { (AMM_DEV, TREASURY_DEV, BUYBACK_DEV) } else { (AMM, TREASURY, BUYBACK) };
        if legacy {
            svm.add_program(amm, &read("tests/programs/lean_amm.so")).unwrap();
            svm.add_program(CPMM, &read("tests/fixtures/raydium_cpmm.so")).unwrap();
            svm.add_program(DAMM, &read("tests/fixtures/damm_v2.so")).unwrap();
            svm.add_program(LOCK, &read("tests/fixtures/raydium_lock.so")).unwrap();
            svm.add_program(MPL, &read("tests/fixtures/mpl_metadata.so")).unwrap();
        }
        svm.set_account(payer.pubkey(), Account { lamports: 1_000_000 * SOL, owner: SYSTEM, ..Default::default() }).unwrap();
        assert_eq!(svm.minimum_balance_for_rent_exemption(165), rent(165), "the runtime's rent changed");
        let mut c = Chain { svm, payer, prog, venue, quote_mint: USDC, freezer: Keypair::new(), extra: Default::default(), pending: None, last_cu: 0, last_size: 0, creator_table: None, amm, treasury, buyback };
        c.put_alt();
        c.set_time(1_000_000);
        // the fee destinations: (mainnet) the owner's two addresses, funded with 0.001 SOL each (DEPLOY.md), (devnet) a
        // wallet and a config of the lean-proofs treasury program; and two USDC token accounts
        let tprog = Address::new_unique();
        let wallet = Account { lamports: PREFUND, owner: SYSTEM, ..Default::default() };
        c.svm.set_account(treasury, wallet.clone()).unwrap();
        c.svm.set_account(buyback, if dev { Account { lamports: rent(336), data: vec![7; 336], owner: tprog, ..Default::default() } } else { wallet }).unwrap();
        // the native mint, as SPL Token has it
        if c.account(&NATIVE_MINT).owner != TOKEN { c.put_mint(&NATIVE_MINT, &TOKEN, 9, None, None, 0); }
        // USDC as the real one: SPL Token, 6 decimals, with a freeze authority
        let fz = c.freezer.pubkey();
        c.put_mint(&USDC, &TOKEN, 6, Some(&c.payer.pubkey().clone()), Some(&fz), 0);
        c.put_mint(&USDC_DEV, &TOKEN, 6, Some(&c.payer.pubkey().clone()), Some(&fz), 0);
        #[cfg(not(feature = "scheduled"))]
        let tadmin = Address::new_unique();
        for k in [TREASURY_USDC, BUYBACK_USDC] {
            #[cfg(feature = "scheduled")]
            let tadmin = if k == TREASURY_USDC { TREASURY } else { BUYBACK };
            c.svm.set_account(k, Account { lamports: rent(165), data: pack_token(&USDC, &tadmin, 0, None), owner: TOKEN, ..Default::default() }).unwrap();
        }
        // Raydium CPMM's config index 0 (0.25%, a pool fee of 0.15 SOL) and its pool-fee receiver (a wSOL account)
        let mut cfg = vec![218, 244, 33, 104, 203, 203, 43, 111];
        cfg.extend_from_slice(&[255, 0, 0, 0]);
        cfg.extend(le(&[2500, 120_000, 40_000, 150_000_000]));
        cfg.extend_from_slice(Address::new_unique().as_ref());
        cfg.extend_from_slice(Address::new_unique().as_ref());
        cfg.resize(236, 0);
        c.svm.set_account(CPMM_CONFIG, Account { lamports: rent(236), data: cfg, owner: CPMM, ..Default::default() }).unwrap();
        c.svm.set_account(CPMM_FEE, Account { lamports: rent(165), data: pack_token(&NATIVE_MINT, &Address::new_unique(), 0, Some(rent(165))),
            owner: TOKEN, ..Default::default() }).unwrap();
        c
    }

    pub fn now(&self) -> u64 { self.svm.get_sysvar::<Clock>().unix_timestamp as u64 }
    pub fn set_time(&mut self, t: u64) {
        let mut clock = self.svm.get_sysvar::<Clock>();
        clock.unix_timestamp = t as i64;
        clock.slot += 1;
        self.svm.set_sysvar(&clock);
    }
    pub fn warp(&mut self, dt: u64) { let t = self.now(); self.set_time(t + dt) }

    pub fn send(&mut self, ixs: &[Instruction], signers: &[&Keypair]) -> Result<(), String> { self.send_as(ixs, signers, false) }
    /// As a v0 transaction with the cluster's frozen lookup table (as a page sends every Finalize), which must then
    /// fit Solana's 1,232 bytes.
    pub fn send_v0(&mut self, ixs: &[Instruction], signers: &[&Keypair]) -> Result<(), String> { self.send_as(ixs, signers, true) }
    fn send_as(&mut self, ixs: &[Instruction], signers: &[&Keypair], v0: bool) -> Result<(), String> {
        use solana_message::{v0, AddressLookupTableAccount, VersionedMessage};
        self.svm.expire_blockhash();
        let mut all_ixs = budget();
        all_ixs.extend_from_slice(ixs);
        let pk = self.payer.pubkey();
        let tx = if v0 {
            let table = AddressLookupTableAccount { key: ALT, addresses: self.alt_addresses() };
            let msg = v0::Message::try_compile(&pk, &all_ixs, &[table], self.svm.latest_blockhash()).map_err(|e| format!("{e:?}"))?;
            let need = msg.account_keys[..msg.header.num_required_signatures as usize].to_vec();
            let mut all: Vec<&Keypair> = vec![&self.payer];
            for s in signers { if need.contains(&s.pubkey()) && !all.iter().any(|k| k.pubkey() == s.pubkey()) { all.push(s) } }
            let tx = solana_transaction::versioned::VersionedTransaction::try_new(VersionedMessage::V0(msg), &all).map_err(|e| format!("{e:?}"))?;
            let n = bincode_len(&tx);
            if n > 1232 { return Err(format!("the v0 transaction is {n} bytes, over 1232")); }
            self.last_size = n;
            tx
        } else {
            let msg = Message::new(&all_ixs, Some(&pk));
            // the keys the message asks to sign, and no others
            let need = &msg.account_keys[..msg.header.num_required_signatures as usize];
            let mut all: Vec<&Keypair> = vec![&self.payer];
            for s in signers { if need.contains(&s.pubkey()) && !all.iter().any(|k| k.pubkey() == s.pubkey()) { all.push(s) } }
            Transaction::new(&all, msg, self.svm.latest_blockhash()).into()
        };
        let before: Vec<_> = if fixtures::on() { ixs.iter().filter(|i| i.program_id == self.prog || i.program_id == self.amm).map(|i| self.snap(i)).collect() } else { vec![] };
        match self.svm.send_transaction(tx) {
            Ok(m) => {
                self.last_cu = m.compute_units_consumed;
                for (i, b) in ixs.iter().filter(|i| i.program_id == self.prog || i.program_id == self.amm).zip(before) { fixtures::record(self, i, b); }
                Ok(())
            }
            Err(e) => Err(if std::env::var("LOGS").is_ok() { format!("{:?} {:#?}", e.err, e.meta.logs) } else { format!("{:?}", e.err) }),
        }
    }

    /// The cluster's lookup table's addresses (web/launch.js `altAddresses`, each once), as this chain's build pins them.
    pub fn alt_addresses(&self) -> Vec<Address> {
        if let Some(a) = &self.creator_table { return a.clone(); }
        let mut v: Vec<Address> = vec![];
        for a in [TOKEN, TOKEN_2022, SYSTEM, ATA, RENT_SYSVAR, NATIVE_MINT, USDC, self.treasury, self.buyback, TREASURY_USDC,
            BUYBACK_USDC, self.amm, CPMM, CPMM_CONFIG, CPMM_AUTH, CPMM_FEE, DAMM, DAMM_AUTH, DAMM_EVENT, LOCK, LOCK_AUTH, MPL] { if !v.contains(&a) { v.push(a) } }
        // The frozen mainnet table predates both USDC fee ATAs. Their
        // full addresses must count against the 1,232-byte wire limit.
        #[cfg(feature = "scheduled")]
        if self.amm == AMM {
            v.retain(|a| *a != TREASURY_USDC && *a != BUYBACK_USDC);
        }
        v
    }
    /// The frozen lookup table (no authority), as the address-lookup-table program lays it out: a 56-byte header
    /// (type 1, deactivation slot u64::MAX, last extended slot 0 with every address already active, no authority)
    /// and the addresses.
    pub fn put_alt(&mut self) {
        let addrs = self.alt_addresses();
        let mut d = vec![0u8; 56];
        d[0] = 1;
        d[4..12].copy_from_slice(&u64::MAX.to_le_bytes());
        d[20] = addrs.len() as u8;
        for a in &addrs { d.extend_from_slice(a.as_ref()); }
        self.svm.set_account(ALT, Account { lamports: rent(d.len()), data: d, owner: ALT_PROG, ..Default::default() }).unwrap();
    }

    /// What a fixture keeps of an instruction's accounts: each one's lamports and token balance (token accounts), and
    /// the first two accounts' data (the launch and, for most instructions, the receipt).
    fn snap(&self, i: &Instruction) -> Vec<String> {
        i.accounts.iter().enumerate().map(|(n, m)| {
            let a = self.account(&m.pubkey);
            let tok = (a.owner == TOKEN || a.owner == TOKEN_2022) && a.data.len() >= 165;
            let bal = if tok { u64::from_le_bytes(a.data[64..72].try_into().unwrap()).to_string() } else { "null".into() };
            let data = if n < 2 { format!("\"{}\"", fixtures::hex(&a.data)) } else { "null".into() };
            format!("{{\"lamports\":\"{}\",\"token\":{},\"data\":{}}}", a.lamports, if tok { format!("\"{bal}\"") } else { bal }, data)
        }).collect()
    }
    pub fn account(&self, a: &Address) -> Account { self.svm.get_account(a).unwrap_or_default() }
    pub fn data(&self, a: &Address) -> Vec<u8> { self.account(a).data }
    pub fn lamports(&self, a: &Address) -> u64 { self.account(a).lamports }
    pub fn u64_at(&self, a: &Address, o: usize) -> u64 {
        let d = self.data(a);
        if d.len() < o + 8 { 0 } else { u64::from_le_bytes(d[o..o + 8].try_into().unwrap()) }
    }
    pub fn balance(&self, a: &Address) -> u64 { self.u64_at(a, 64) }
    pub fn supply(&self, mint: &Address) -> u64 { self.u64_at(mint, 36) }
    pub fn set_u64(&mut self, a: &Address, o: usize, v: u64) {
        let mut acc = self.account(a);
        acc.data[o..o + 8].copy_from_slice(&v.to_le_bytes());
        self.svm.set_account(*a, acc).unwrap();
    }
    pub fn wallet(&mut self) -> Keypair {
        let k = Keypair::new();
        self.svm.set_account(k.pubkey(), Account { lamports: 1_000 * SOL, owner: SYSTEM, ..Default::default() }).unwrap();
        k
    }
    pub fn transfer(&self, from: &Address, to: &Address, lamports: u64) -> Instruction {
        let mut d = vec![2, 0, 0, 0];
        d.extend_from_slice(&lamports.to_le_bytes());
        Instruction { program_id: SYSTEM, accounts: vec![ws(*from), w(*to)], data: d }
    }
    /// A System CreateAccount of `len` bytes owned by `owner`, paid by `payer`.
    pub fn create_account(&self, payer: &Address, to: &Address, len: usize, owner: &Address) -> Instruction {
        let mut d = vec![0u8; 4];
        d.extend_from_slice(&rent(len).to_le_bytes());
        d.extend_from_slice(&(len as u64).to_le_bytes());
        d.extend_from_slice(owner.as_ref());
        Instruction { program_id: SYSTEM, accounts: vec![ws(*payer), ws(*to)], data: d }
    }

    // ------------------------------------------------ tokens

    pub fn put_mint(&mut self, mint: &Address, prog: &Address, decimals: u8, auth: Option<&Address>, freeze: Option<&Address>, supply: u64) {
        let mut d = vec![0u8; 82];
        if let Some(a) = auth { d[0] = 1; d[4..36].copy_from_slice(a.as_ref()); }
        d[36..44].copy_from_slice(&supply.to_le_bytes());
        d[44] = decimals;
        d[45] = 1;
        if let Some(f) = freeze { d[46] = 1; d[50..82].copy_from_slice(f.as_ref()); }
        self.svm.set_account(*mint, Account { lamports: SOL, data: d, owner: *prog, ..Default::default() }).unwrap();
    }
    /// A token account of `prog` for `mint`, owned by `owner`, made by the token program (InitializeAccount3).
    pub fn token_account_of(&mut self, prog: &Address, mint: &Address, owner: &Address) -> Address {
        let a = Address::new_unique();
        let len = if *prog == TOKEN_2022 { 170 } else { 165 };
        self.svm.set_account(a, Account { lamports: rent(len), data: vec![0; len], owner: *prog, ..Default::default() }).unwrap();
        let mut ixs = vec![];
        if *prog == TOKEN_2022 { ixs.push(Instruction { program_id: *prog, accounts: vec![w(a)], data: vec![22] }); }
        let mut d = vec![18u8];
        d.extend_from_slice(owner.as_ref());
        ixs.push(Instruction { program_id: *prog, accounts: vec![w(a), ro(*mint)], data: d });
        self.send(&ixs, &[]).expect("the token account is not made");
        a
    }
    pub fn prog_of(&self, mint: &Address) -> Address { self.account(mint).owner }
    pub fn token_account(&mut self, mint: &Address, owner: &Address) -> Address { let p = self.prog_of(mint); self.token_account_of(&p, mint, owner) }
    pub fn ata_addr(&self, mint: &Address, owner: &Address) -> Address {
        let prog = self.prog_of(mint);
        Address::find_program_address(&[owner.as_ref(), prog.as_ref(), mint.as_ref()], &ATA).0
    }
    pub fn ata(&mut self, mint: &Address, owner: &Address) -> Address {
        let prog = self.prog_of(mint);
        let a = self.ata_addr(mint, owner);
        let ix = Instruction { program_id: ATA, accounts: vec![ws(self.payer.pubkey()), w(a), ro(*owner), ro(*mint), ro(SYSTEM), ro(prog)], data: vec![1] };
        self.send(&[ix], &[]).expect("the associated token account is not made");
        a
    }
    pub fn mint_to(&mut self, mint: &Address, to: &Address, amount: u64) {
        let prog = self.prog_of(mint);
        let mut d = vec![7u8];
        d.extend_from_slice(&amount.to_le_bytes());
        let pk = self.payer.pubkey();
        self.send(&[Instruction { program_id: prog, accounts: vec![w(*mint), w(*to), rs(pk)], data: d }], &[]).expect("mint_to");
    }
    /// Install a classic SPL quote mint. Fee ATAs are funded separately and
    /// must count as static keys when absent from the original frozen table.
    #[cfg(test)]
    pub fn custom_quote(&mut self, decimals: u8, freeze: bool) {
        let mint = Address::new_unique();
        let freezer = self.freezer.pubkey();
        self.put_mint(&mint, &TOKEN, decimals, Some(&self.payer.pubkey()), freeze.then_some(&freezer), 0);
        self.quote_mint = mint;
        for owner in [self.treasury, self.buyback] { self.ata(&mint, &owner); }
    }
    pub fn fee_accounts(&self, quote: u8) -> (Address, Address) {
        if quote == 0 { (self.treasury, self.buyback) }
        else if self.quote_mint == USDC { (TREASURY_USDC, BUYBACK_USDC) }
        else { (self.ata_addr(&self.quote_mint, &self.treasury), self.ata_addr(&self.quote_mint, &self.buyback)) }
    }
    /// Freeze or thaw a quote account (the issuer's power).
    pub fn freeze(&mut self, acct: &Address, freeze: bool) -> Result<(), String> {
        let fz = self.freezer.insecure_clone();
        let ix = Instruction { program_id: self.prog_of(&self.quote_mint), accounts: vec![w(*acct), ro(self.quote_mint), rs(fz.pubkey())], data: vec![if freeze { 10 } else { 11 }] };
        self.send(&[ix], &[&fz])
    }
    /// A wallet holding `amount` USDC in a token account of its own.
    pub fn usdc_holder(&mut self, amount: u64) -> (Keypair, Address) {
        let k = self.wallet();
        let a = self.token_account(&USDC, &k.pubkey());
        if amount > 0 { self.mint_to(&USDC, &a, amount); }
        (k, a)
    }
}

/// web/test/launch.mjs's fixtures (FIXTURES=path): the program instructions that succeeded, a few of each kind per
/// venue, with their accounts' state before and after.
pub mod fixtures {
    use super::*;
    use std::sync::Mutex;
    static OUT: Mutex<Vec<String>> = Mutex::new(Vec::new());
    static COUNT: Mutex<Vec<(String, u32)>> = Mutex::new(Vec::new());
    pub fn on() -> bool { std::env::var("FIXTURES").is_ok() }
    pub fn hex(b: &[u8]) -> String { b.iter().map(|x| format!("{x:02x}")).collect() }
    pub fn record(c: &Chain, i: &Instruction, before: Vec<String>) {
        let k = format!("{:?}/{}/{}/{}", c.venue, i.program_id == c.amm, i.data[0], i.accounts.len());
        let mut cnt = COUNT.lock().unwrap();
        let n = match cnt.iter_mut().find(|(x, _)| *x == k) { Some(e) => { e.1 += 1; e.1 } None => { cnt.push((k, 1)); 1 } };
        if n > 6 { return; }
        let after = c.snap(i);
        let keys: Vec<String> = i.accounts.iter().map(|m| format!("[\"{}\",{},{}]", m.pubkey, m.is_signer, m.is_writable)).collect();
        OUT.lock().unwrap().push(format!("{{\"program\":\"{}\",\"launchProgram\":\"{}\",\"venue\":\"{:?}\",\"now\":\"{}\",\"data\":\"{}\",\"keys\":[{}],\"before\":[{}],\"after\":[{}]}}",
            i.program_id, c.prog, c.venue, c.now(), hex(&i.data), keys.join(","), before.join(","), after.join(",")));
    }
    pub fn write() {
        if let Ok(p) = std::env::var("FIXTURES") {
            let o = OUT.lock().unwrap();
            std::fs::write(&p, format!("[\n{}\n]\n", o.join(",\n"))).unwrap();
            println!("fixtures: {} instructions to {p}", o.len());
        }
    }
}
