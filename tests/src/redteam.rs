//! The red team's attacks on ea2eb6b (2026-12-11), each now refused: a fake token program in a token-program slot
//! (tests/evil, built into tests/programs/evil.so), a loader-v2 account that is no program pinned as the protocol,
//! a launch with no team share naming the launcher, and a DAMM v2 pool squatted before Finalize.
use super::*;

const SMIN: u128 = 4295048016;
const SMAX: u128 = 79226673521066979257578248091;

fn pda(seeds: &[&[u8]], prog: &Address) -> Address { Address::find_program_address(seeds, prog).0 }

fn damm_params_custom(smin: u128, smax: u128, liq: u128, sp: u128) -> Vec<u8> {
    let mut d = vec![];
    d.extend_from_slice(&10_000_000u64.to_le_bytes());
    d.extend_from_slice(&[0u8; 19]);
    d.extend_from_slice(&[0, 0, 0, 0]);
    d.extend_from_slice(&smin.to_le_bytes());
    d.extend_from_slice(&smax.to_le_bytes());
    d.push(0);
    d.extend_from_slice(&liq.to_le_bytes());
    d.extend_from_slice(&sp.to_le_bytes());
    d.extend_from_slice(&[1, 0, 0]);
    d
}

/// A stranger with NO launch tokens opens DAMM v2's one customizable pool for (token, quote), single-sided in the
/// quote, before Finalize. `a_is_token`: the token as mint A (price at the top of the range) or as B (at the bottom).
fn damm_single_sided(c: &mut Chain, l: &Launch, thief: &Keypair, a_is_token: bool, smin: u128, smax: u128, liq: u128, sp: u128) -> Result<(), String> {
    let t = thief.pubkey();
    let q = l.qmint();
    let thief_tok = c.token_account(&l.mint, &t);
    let thief_q = if l.quote == 0 {
        let wsol = c.token_account_of(&TOKEN, &NATIVE_MINT, &t);
        let wrap = [c.transfer(&t, &wsol, SOL), Instruction { program_id: TOKEN, accounts: vec![w(wsol)], data: vec![17] }];
        c.send(&wrap, &[thief]).unwrap();
        wsol
    } else { let a = c.token_account(&USDC, &t); c.mint_to(&USDC, &a, 1_000_000_000); a };
    let (ma, mb, ua, ub, pa, pb) = if a_is_token { (l.mint, q, thief_tok, thief_q, l.tprog, TOKEN) } else { (q, l.mint, thief_q, thief_tok, TOKEN, l.tprog) };
    let (hi, lo) = if ma.as_ref() > mb.as_ref() { (ma, mb) } else { (mb, ma) };
    let pool = pda(&[b"cpool", hi.as_ref(), lo.as_ref()], &DAMM);
    let nft = Keypair::new();
    let mut d = vec![20, 161, 241, 24, 189, 221, 180, 2];
    d.extend(damm_params_custom(smin, smax, liq, sp));
    let ix = Instruction { program_id: DAMM, accounts: vec![ro(t), ws(nft.pubkey()), w(pda(&[b"position_nft_account", nft.pubkey().as_ref()], &DAMM)), ws(t),
        ro(DAMM_AUTH), w(pool), w(pda(&[b"position", nft.pubkey().as_ref()], &DAMM)), ro(ma), ro(mb),
        w(pda(&[b"token_vault", ma.as_ref(), pool.as_ref()], &DAMM)), w(pda(&[b"token_vault", mb.as_ref(), pool.as_ref()], &DAMM)),
        w(ua), w(ub), ro(pa), ro(pb), ro(TOKEN_2022), ro(SYSTEM), ro(DAMM_EVENT), ro(DAMM)], data: d };
    let res = c.send(&[ix], &[thief, &nft]);
    if res.is_ok() {
        println!("     pool {pool} made by a stranger holding {} tokens; its vaults: token {} quote {}", c.balance(&thief_tok),
            c.balance(&pda(&[b"token_vault", l.mint.as_ref(), pool.as_ref()], &DAMM)), c.balance(&pda(&[b"token_vault", q.as_ref(), pool.as_ref()], &DAMM)));
    }
    res
}

pub fn damm_squat(r: &mut Report, root: &std::path::Path, so: &[u8]) {
    println!("\n== RED TEAM: DAMM v2 pool squatted single-sided before Finalize");
    let variants: [(&str, bool, u128, u128, u128, u128); 3] = [
        ("token = A, price at the top of the full range", true, SMIN, SMAX, 1u128 << 50, SMAX),
        ("token = B, price at the bottom of the full range", false, SMIN, SMAX, 1u128 << 40, SMIN),
        ("token = A, a narrow custom range, price at its top", true, 1u128 << 60, 1u128 << 64, 1u128 << 40, 1u128 << 64),
    ];
    for q in [0u8, 1] {
        for (what, a_tok, smin, smax, liq, sp) in variants {
            let mut c = Chain::new(so, Venue::Damm, root);
            let unit = if q == 0 { SOL } else { 1_000_000 };
            let p = params(&c, 10 * unit, 20 * unit, 1_000_000_000_000, 0);
            let l = launch(&mut c, q, p);
            c.set_time(p.start);
            let mut u = contributor(&mut c, &l);
            contribute(&mut c, &l, &mut u, 12 * unit).unwrap();
            let thief = c.wallet();
            let name = format!("DAMM {} [{what}]", if q == 0 { "SOL" } else { "USDC" });
            let res = damm_single_sided(&mut c, &l, &thief, a_tok, smin, smax, liq, sp);
            let made = res.is_ok();
            println!("     squat: {:?}", res.as_ref().err());
            if !made { r.check(&format!("{name}: (squat refused by DAMM)"), true, String::new()); continue; }
            r.check(&format!("{name}: a stranger with no token made the launch's pool before Finalize"), false, String::new());
            c.set_time(p.end + 1);
            let res = finalize(&mut c, &l, &FinOpts::default());
            r.check(&format!("{name}: EXPLOIT Finalize now fails: {:?}", res.as_ref().err().map(|e| e.chars().take(160).collect::<String>())), res.is_err(), String::new());
            c.set_time(p.end + 172_800);
            r.ok(&format!("{name}: at the deadline the launch is refundable (the launch is dead)"), refund(&mut c, &l, &u));
        }
    }
}

pub fn run(r: &mut Report, root: &std::path::Path, builds: &[(Venue, Vec<u8>); 3]) {
    if std::env::var("SKIP_DAMM").is_err() { damm_squat(r, root, &builds[2].1); }
    loader2_ghost(r, root, &builds[1].1);
    team_is_launcher(r, root, &builds[1].1);
    fake_token_program(r, root, &builds[1].1);
    end_custody(r, root, &builds[1].1);
}

/// A "protocol" that is no program: an account of loader v2 that anyone can make with System CreateAccount (zero
/// data, never executable; loader v2 takes no instructions any more). Its hash is SHA-256 of zeros. The launch pins
/// it with the smallest pool share (1 bps): Finalize sends 94.99% of what is used to an address no program can
/// ever sign for.
pub fn loader2_ghost(r: &mut Report, root: &std::path::Path, so: &[u8]) {
    use sha2::Digest;
    println!("\n== RED TEAM: a loader-v2 'protocol' that is not a program");
    let mut c = Chain::new(so, Venue::Cpmm, root);
    let loader2 = address!("BPFLoader2111111111111111111111111111111111");
    let ghost = Keypair::new();
    let pk = c.payer.pubkey();
    let n = 64usize;
    let ix = c.create_account(&pk, &ghost.pubkey(), n, &loader2);
    r.ok("anyone makes a loader-v2 account with System CreateAccount (64 zero bytes, not executable)", c.send(&[ix], &[&ghost]));
    let acc = c.account(&ghost.pubkey());
    println!("     ghost: owner {} executable {} len {}", acc.owner, acc.executable, acc.data.len());
    let hash: [u8; 32] = sha2::Sha256::digest(&vec![0u8; n]).into();
    let (dest, bump) = Address::find_program_address(&[b"launch"], &ghost.pubkey());
    let x = Proto { prog: ghost.pubkey(), pdata: Address::new_unique(), hash, seeds: b"launch".to_vec(), bump, dest, tokens: 30_000_000_000_000, mint_mode: 1, lp_mode: 1 };
    let mut p = params(&c, 50 * SOL, 100 * SOL, 400_000_000_000_000, 40_000_000_000_000);
    p.bps = 1; p.tpool = (p.tp as u128 / 10000) as u64;
    let l = prepare_with(&mut c, 0, Tok::Spl, p, Some(x));
    r.refused("Announce refuses the loader-v2 account as the protocol (only the upgradeable loader's programs, frozen)", announce(&mut c, &l), &custom(17));
}


/// launchpage.js names the launcher as the team recipient when the table has no team tokens; Announce takes the
/// team recipient as an account distinct from the launcher.
pub fn team_is_launcher(r: &mut Report, root: &std::path::Path, so: &[u8]) {
    println!("\n== RED TEAM: Announce with the launcher as the team recipient (what the site sends with no team share)");
    let mut c = Chain::new(so, Venue::Cpmm, root);
    let p = params(&c, SOL, 2 * SOL, 1_000_000_000, 0);
    let mut l = prepare(&mut c, 0, Tok::Spl, p);
    l.team = l.launcher.insecure_clone();
    let mut ix = announce_ix(&c, &l);
    ix.accounts[7] = ro(l.launcher.pubkey());
    r.ok("Announce with no team share names the launcher as the team recipient", super::send_announce(&mut c, &l, ix));
    c.set_time(p.start);
    let mut u = contributor(&mut c, &l);
    contribute(&mut c, &l, &mut u, 2 * SOL).unwrap();
    c.set_time(p.end + 1);
    finalize(&mut c, &l, &FinOpts::default()).expect("finalize");
    let v0 = c.balance(&l.vault);
    let lt = l.launcher_tok;
    let res = team_claim(&mut c, &l, &lt);
    r.check("a TeamClaim of a 0% team pays nothing", res.is_err() || c.balance(&l.vault) == v0, format!("{res:?}"));
}

fn evil(c: &mut Chain) -> Address {
    let id = Address::new_unique();
    let so = std::fs::read(std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("programs/evil.so")).expect("tests/programs/evil.so");
    c.svm.add_program(id, &so).expect("evil loads");
    id
}

/// A token account of `mint` (SPL Token) owned by `owner`, at the address of a key pair the attacker holds.
fn account_at_keypair(c: &mut Chain, mint: &Address, owner: &Address) -> Keypair {
    let k = Keypair::new();
    let pk = c.payer.pubkey();
    let mut d = vec![18u8];
    d.extend_from_slice(owner.as_ref());
    let ixs = [c.create_account(&pk, &k.pubkey(), 165, &TOKEN), Instruction { program_id: TOKEN, accounts: vec![w(k.pubkey()), ro(*mint)], data: d }];
    c.send(&ixs, &[&k]).expect("account at a key pair");
    k
}

/// The attacker, as delegate (key pair `k`), moves everything out of `src` into `to`.
fn drain(c: &mut Chain, src: &Address, to: &Address, k: &Keypair) -> Result<u64, String> {
    let n = c.balance(src);
    let mut d = vec![3u8];
    d.extend_from_slice(&n.to_le_bytes());
    let ix = Instruction { program_id: TOKEN, accounts: vec![w(*src), w(*to), rs(k.pubkey())], data: d };
    c.send(&[ix], &[k]).map(|_| n)
}

pub fn fake_token_program(r: &mut Report, root: &std::path::Path, so: &[u8]) {
    println!("\n== RED TEAM: the token-program slot of RefundUsdc / ClaimUsdc / ClaimSol / TeamClaim is not checked");
    let unit = 1_000_000u64;
    // ---- A. a USDC launch that missed its soft cap: one RefundUsdc steals every contributor's USDC
    {
        let mut c = Chain::new(so, Venue::Cpmm, root);
        let ev = evil(&mut c);
        let p = params(&c, 100_000 * unit, 200_000 * unit, 1_000_000_000_000, 0);
        let l = launch(&mut c, 1, p);
        c.set_time(p.start);
        let mut victims: Vec<Contrib> = (0..3).map(|_| contributor(&mut c, &l)).collect();
        for v in victims.iter_mut() { contribute(&mut c, &l, v, 20_000 * unit).unwrap(); }
        let mut atk = contributor(&mut c, &l);
        contribute(&mut c, &l, &mut atk, unit).unwrap();
        c.set_time(p.end + 1);
        let k = account_at_keypair(&mut c, &USDC, &atk.kp.pubkey());
        let before = c.balance(&l.qvault);
        // RefundUsdc: launch, receipt, contributor, contributor's USDC account, quote vault, USDC mint, authority, SPL Token
        let ix = Instruction { program_id: c.prog, accounts: vec![w(l.key), w(atk.receipt.pubkey()), w(atk.kp.pubkey()), w(k.pubkey()), w(l.qvault),
            ro(TOKEN) /* the "USDC mint" slot: SPL Token's program account */, ro(l.auth), ro(ev) /* the "SPL Token" slot */], data: vec![8] };
        let res = c.send(&[ix], &[]);
        r.refused("A: RefundUsdc with a fake token program (and SPL Token's program in the USDC slot) is refused", res.clone(), "");
        let ix = Instruction { program_id: c.prog, accounts: vec![w(l.key), w(atk.receipt.pubkey()), w(atk.kp.pubkey()), w(k.pubkey()), w(l.qvault),
            ro(USDC), ro(l.auth), ro(ev)], data: vec![8] };
        r.refused("A: RefundUsdc with a fake token program in SPL Token's slot is refused", c.send(&[ix], &[]), "IncorrectProgramId");
        r.eq("A: the quote vault holds every contributor's USDC, with no delegate", (c.balance(&l.qvault), c.data(&l.qvault)[72]), (before, 0));
        r.ok("A: a victim is refunded", refund(&mut c, &l, &victims[0]));
        let ix = Instruction { program_id: c.prog, accounts: vec![w(l.key), rs(l.launcher.pubkey()), w(l.launcher_tok), w(l.vault), ro(l.mint), ro(l.auth), ro(ev)], data: vec![9] };
        let lk = l.launcher.insecure_clone();
        r.refused("A: Reclaim with a fake token program is refused", c.send(&[ix], &[&lk]), "IncorrectProgramId");
        if res.is_ok() {
            let dl = c.data(&l.qvault);
            r.check("EXPLOIT A: the quote vault now has the attacker's key pair as delegate for u64::MAX", dl[72] == 1 && dl[76..108] == *k.pubkey().as_ref(), String::new());
            let loot = c.token_account(&USDC, &atk.kp.pubkey());
            let got = drain(&mut c, &l.qvault, &loot, &k);
            r.check(&format!("EXPLOIT A: the attacker drains the quote vault ({} of {} USDC base units, the other contributors' refunds)", got.clone().unwrap_or(0), before), got.is_ok() && c.balance(&l.qvault) == 0, format!("{got:?}"));
            let res = refund(&mut c, &l, &victims[0]);
            r.check(&format!("EXPLOIT A: a victim's refund now fails ({:?})", res.as_ref().err()), res.is_err(), String::new());
        }
    }
    // ---- B. an oversubscribed USDC launch of a Token-2022 token, after Finalize: one ClaimUsdc steals the excess
    // every other contributor is owed (the token side keeps its real program, Token-2022, so SPL Token's program
    // account is free to sit in the "USDC mint" slot)
    {
        let mut c = Chain::new(so, Venue::Cpmm, root);
        let ev = evil(&mut c);
        let p = params(&c, 10_000 * unit, 20_000 * unit, 1_000_000_000_000, 0);
        let l = prepare(&mut c, 1, Tok::T22Meta, p);
        announce(&mut c, &l).expect("announce");
        c.set_time(p.start);
        let mut victims: Vec<Contrib> = (0..3).map(|_| contributor(&mut c, &l)).collect();
        for v in victims.iter_mut() { contribute(&mut c, &l, v, 30_000 * unit).unwrap(); }
        let mut atk = contributor(&mut c, &l);
        contribute(&mut c, &l, &mut atk, unit).unwrap();
        c.set_time(p.end + 1);
        let fr = finalize(&mut c, &l, &FinOpts::default());
        r.ok("B: Finalize of the Token-2022 USDC launch", fr.clone());
        if fr.is_ok() {
            let k = account_at_keypair(&mut c, &USDC, &atk.kp.pubkey());
            let before = c.balance(&l.qvault);
            let ix = Instruction { program_id: c.prog, accounts: vec![w(l.key), w(atk.receipt.pubkey()), w(atk.kp.pubkey()), w(atk.tok), w(l.vault), ro(l.mint), ro(l.auth), ro(TOKEN_2022),
                w(k.pubkey()), w(l.qvault), ro(TOKEN) /* "USDC mint" slot */, ro(ev) /* "SPL Token" slot */], data: vec![6] };
            let res = c.send(&[ix], &[]);
            r.refused("B: ClaimUsdc with a fake SPL Token (and SPL Token's program in the USDC slot) is refused", res.clone(), "");
            let ix = Instruction { program_id: c.prog, accounts: vec![w(l.key), w(atk.receipt.pubkey()), w(atk.kp.pubkey()), w(atk.tok), w(l.vault), ro(l.mint), ro(l.auth), ro(TOKEN_2022),
                w(k.pubkey()), w(l.qvault), ro(USDC), ro(ev)], data: vec![6] };
            r.refused("B: ClaimUsdc with a fake token program in SPL Token's slot is refused", c.send(&[ix], &[]), "IncorrectProgramId");
            r.eq("B: the quote vault keeps what the contributors are owed, with no delegate", (c.balance(&l.qvault), c.data(&l.qvault)[72]), (before, 0));
            r.ok("B: a victim claims", claim(&mut c, &l, &victims[0]));
            if res.is_ok() {
                let loot = c.token_account(&USDC, &atk.kp.pubkey());
                let got = drain(&mut c, &l.qvault, &loot, &k);
                r.check(&format!("EXPLOIT B: the attacker drains the excess held for the other contributors ({:?} of {before} base units)", got), got.is_ok() && c.balance(&l.qvault) == 0, String::new());
                let res = claim(&mut c, &l, &victims[0]);
                r.check(&format!("EXPLOIT B: a victim's claim now fails ({:?})", res.as_ref().err()), res.is_err(), String::new());
            }
        }
    }
    // ---- C. ClaimSol / TeamClaim: the fake program reaches SPL Token only if the runtime lets a program call any
    // program of the transaction (Agave's lift_cpi_caller_restriction); SPL Token is put in the transaction.
    {
        let mut c = Chain::new(so, Venue::Cpmm, root);
        let ev = evil(&mut c);
        let p = params(&c, 10 * SOL, 20 * SOL, 1_000_000_000_000, 100_000_000_000);
        let l = launch(&mut c, 0, p);
        c.set_time(p.start);
        let mut victims: Vec<Contrib> = (0..3).map(|_| contributor(&mut c, &l)).collect();
        for v in victims.iter_mut() { contribute(&mut c, &l, v, 5 * SOL).unwrap(); }
        let mut atk = contributor(&mut c, &l);
        contribute(&mut c, &l, &mut atk, SOL / 10).unwrap();
        c.set_time(p.end + 1);
        finalize(&mut c, &l, &FinOpts::default()).expect("finalize");
        let k = account_at_keypair(&mut c, &l.mint, &atk.kp.pubkey());
        let before = c.balance(&l.vault);
        let noop = Instruction { program_id: ev, accounts: vec![ro(TOKEN)], data: vec![] };
        let ix = Instruction { program_id: c.prog, accounts: vec![w(l.key), w(atk.receipt.pubkey()), w(atk.kp.pubkey()), w(k.pubkey()), w(l.vault), ro(l.mint), ro(l.auth), ro(ev)], data: vec![5] };
        let res = c.send(&[noop.clone(), ix], &[]);
        r.refused("C: ClaimSol with a fake token program is refused", res.clone(), "IncorrectProgramId");
        let ix = Instruction { program_id: c.prog, accounts: vec![w(l.key), w(l.team.pubkey()), w(l.vault), ro(l.mint), ro(l.auth), ro(ev)], data: vec![10] };
        r.refused("C: TeamClaim with a fake token program is refused", c.send(&[noop.clone(), ix], &[]), "IncorrectProgramId");

        if res.is_ok() {
            let loot = c.token_account(&l.mint, &atk.kp.pubkey());
            let got = drain(&mut c, &l.vault, &loot, &k);
            r.check(&format!("EXPLOIT C: the attacker drains the token vault: every other contributor's and the team's tokens ({:?} of {before})", got), got.is_ok() && c.balance(&l.vault) == 0, String::new());
        }
    }
}

/// After the calls of an instruction that signs for the authority, the vaults are still the authority's, with no
/// delegate and no close authority: a vault given a delegate (as a token program could) stops every claim and refund
/// rather than letting one through.
pub fn end_custody(r: &mut Report, root: &std::path::Path, so: &[u8]) {
    println!("\n== RED TEAM: the vaults' custody is checked after the calls");
    let mut c = Chain::new(so, Venue::Cpmm, root);
    let unit = 1_000_000u64;
    let p = params(&c, 100_000 * unit, 200_000 * unit, 1_000_000_000_000, 0);
    let l = launch(&mut c, 1, p);
    c.set_time(p.start);
    let mut u = contributor(&mut c, &l);
    contribute(&mut c, &l, &mut u, 20_000 * unit).unwrap();
    c.set_time(p.end + 1);
    // a delegate set on the quote vault (as a hostile call would leave it)
    let mut a = c.account(&l.qvault);
    a.data[72] = 1;
    a.data[76..108].copy_from_slice(Address::new_unique().as_ref());
    c.svm.set_account(l.qvault, a).unwrap();
    r.refused("a refund from a quote vault with a delegate is refused (custody, after the call)", refund(&mut c, &l, &u), &custom(5));
}
