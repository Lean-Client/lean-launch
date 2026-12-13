import LeanLaunch.Proofs.Ix.V5Liquidity
import LeanLaunch.Proofs.Ix.V5Guards

open LeanSVM Kit LeanSVM.CPI LeanLaunch FairPresale
namespace LeanLaunch.Proofs.Fin.V5
variable {s t : SvmState} {progId ix : Ptr} {feeKind : UInt8}

def PoolGot (a : FinAccs) (pool qv : AccountView) (off want g0 : UInt64) (t : SvmState) : Prop :=
  ownerOf t pool = keyOf t a.venueProg ∧ keyOf t qv = bytesAt t.mem (pool.dataPtr + off) 32 ∧
  g0.toNat ≤ tokenAmount t qv ∧
  (t.readU8 (a.launch.dataPtr + lQuote) = 0 → tokenMint t qv = keyBytes Keys.nativeMint ∧
    want.toNat ≤ tokenAmount t qv - g0.toNat + 16) ∧
  (t.readU8 (a.launch.dataPtr + lQuote) ≠ 0 → tokenMint t qv = tokenMint t a.quoteSrc ∧
    want.toNat ≤ tokenAmount t qv - g0.toNat + want.toNat / 100000)
theorem slack_ok {w g k : UInt64} (h : (decide (w ≤ g) || decide (w - g ≤ k)) = true) : w.toNat ≤ g.toNat + k.toNat := by
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · have := UInt64.le_iff_toNat_le.mp h; omega
  · by_cases hg : w ≤ g
    · have := UInt64.le_iff_toNat_le.mp hg; omega
    · have hg' : g ≤ w := UInt64.le_of_lt (UInt64.not_le.mp hg)
      have := UInt64.le_iff_toNat_le.mp h
      rw [UInt64.toNat_sub_of_le _ _ hg'] at this; omega

theorem poolGot_ok {a : FinAccs} {pool qv : AccountView} {off want g0 : UInt64} {t t' : SvmState}
    (h : poolGot a pool qv off want g0 t = .ok () t') : t' = t ∧ PoolGot a pool qv off want g0 t := by
  unfold poolGot at h
  obtain ⟨_, t1, h1, h⟩ := bind_ok h
  obtain ⟨e, ko⟩ := requireOwner_ownerOf h1; replace e := e.symm; subst e
  obtain ⟨_, t1, h1, h⟩ := bind_ok h
  obtain ⟨e, kq⟩ := requireKey_keyOf h1; replace e := e.symm; subst e
  obtain ⟨q, t1, h1, h⟩ := bind_ok h
  rw [load8_apply] at h1; cases h1
  obtain ⟨b, t1, h1, h⟩ := bind_ok h
  by_cases hs : t.readU8 (a.launch.dataPtr + lQuote) = 0
  · have hs' : (t.readU8 (a.launch.dataPtr + lQuote) == 0) = true := beq_iff_eq.mpr hs
    rw [ite_eq_left hs'] at h1
    obtain ⟨e, hnb⟩ := keyIs_ok h1; replace e := e.symm; subst e
    obtain ⟨r, t1, h1, h⟩ := bind_ok h
    rw [readDataU64_apply] at h1; cases h1
    obtain ⟨g, t1, h1, h⟩ := bind_ok h
    obtain ⟨eg, hle, e⟩ := checkedSub64_ok h1; subst e
    obtain ⟨_, t2, h2, h⟩ := bind_ok h
    obtain ⟨cb, e⟩ := require_ok h2; replace e := e.symm; subst e
    obtain ⟨cs, e⟩ := require_ok h; replace e := e.symm; subst e
    simp only [hs', ↓reduceIte] at cs
    refine ⟨rfl, ko, kq, by simpa [tokenAmount, word] using hle,
      fun _ => ⟨?_, by have := slack_ok cs; rw [eg] at this; simpa [solDust, tokenAmount, word] using this⟩,
      fun h => absurd hs h⟩
    have := key_eq_bytes (hnb.mp cb)
    show bytesAt _ (qv + 88 + 0) 32 = _; rw [UInt64.add_zero]; exact this
  · have hs' : (t.readU8 (a.launch.dataPtr + lQuote) == 0) = false := by simpa using hs
    rw [hs', ite_eq_right Bool.false_ne_true, pubkeyEq_eq] at h1; cases h1
    obtain ⟨r, t1, h1, h⟩ := bind_ok h
    rw [readDataU64_apply] at h1; cases h1
    obtain ⟨g, t1, h1, h⟩ := bind_ok h
    obtain ⟨eg, hle, e⟩ := checkedSub64_ok h1; subst e
    obtain ⟨_, t2, h2, h⟩ := bind_ok h
    obtain ⟨cb, e⟩ := require_ok h2; replace e := e.symm; subst e
    obtain ⟨cs, e⟩ := require_ok h; replace e := e.symm; subst e
    rw [hs'] at cs
    simp only [Bool.false_eq_true, ite_false] at cs
    refine ⟨rfl, ko, kq, by simpa [tokenAmount, word] using hle, fun h => absurd h hs, fun _ =>
      ⟨?_, by have := slack_ok cs; rw [eg] at this; simpa [dust, UInt64.toNat_div, tokenAmount, word] using this⟩⟩
    show bytesAt _ (qv + 88 + 0) 32 = bytesAt _ (a.quoteSrc + 88 + 0) 32
    rw [UInt64.add_zero, UInt64.add_zero]; exact key_eq_iff.mp (of_decide_eq_true cb)


/-- The LP key and completion byte are separate from the recorded LP mode.
    This holds even for arbitrary 64-bit pointers in the source model. -/
theorem mode_preserved {d src : UInt64} {u : Unit}
    (h : copyKey (d + lLpKey) src (s.writeU8 (d + lLpDone) 1) = .ok u t) :
    t.readU8 (d + lLpLock) = s.readU8 (d + lLpLock) := by
  rw [copyKey_eq] at h
  cases h
  unfold SvmState.readU8
  repeat rw [mem_writeU64_outside' _ _ _ _ (by
    intro k hk he
    have := congrArg UInt64.toNat he
    simp only [lLpKey,lLpLock,UInt64.toNat_add,UInt64.reduceToNat] at this
    omega)]
  exact mem_writeU8_ne _ _ _ _ (by
    intro he
    have := congrArg UInt64.toNat he
    simp only [lLpLock,lLpDone,UInt64.toNat_add,UInt64.reduceToNat] at this
    omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 700000 in
/-- On the locked branch the fee NFT reaches the recorded recipient, and the lock
    records exactly the original LP balance. The other branch checks the mint supply
    or transfer using the post-call mode. No account layout or CPI assumption here. -/
theorem lockLp_mode {launch payer auth venueProg pool lpMint lpAcct vault0 vault1 spl sysProg ataProg rent lpDest lpOut
    lockProg lockAuth nftMint locked lockVault metadata metaProg : AccountView}
    (h : lockLp launch payer auth venueProg pool lpMint lpAcct vault0 vault1 spl sysProg ataProg rent lpDest lpOut
      lockProg lockAuth nftMint locked lockVault metadata metaProg progId s = .ok () t) :
    0 < tokenAmount s lpAcct ∧
    (if byte s launch lLpLock = 0 then
      tokenMint t lpOut = keyOf t nftMint ∧ tokenAmount t lpOut = 1 ∧
      tokenOwner t lpOut = keyAt t launch lLpDest ∧ ownerOf t locked = keyOf t lockProg ∧
      keyAt t locked 64 = keyOf t pool ∧ keyAt t locked 96 = keyOf t nftMint ∧
      keyAt t locked 160 = keyOf t lpMint ∧ word t locked 8 = tokenAmount s lpAcct ∧
      tokenOwner t lockVault = keyOf t lockAuth ∧ tokenMint t lockVault = keyOf t lpMint ∧
      tokenAmount s lpAcct ≤ tokenAmount t lockVault
    else if byte t launch lLpLock = 2 then supplyOf t lpMint = 0
    else tokenMint t lpOut = keyOf t lpMint ∧ tokenOwner t lpOut = keyAt t launch lLpDest ∧
      0 < tokenAmount t lpOut) := by
  unfold lockLp at h
  obtain ⟨_, r, g, h⟩ := bind_ok h
  obtain ⟨e,_⟩ := checkLaunch_ok g
  subst r
  obtain ⟨_, r, g, h⟩ := bind_ok h
  obtain ⟨e,_⟩ := Claims.requireState_ok g
  subst r
  obtain ⟨_, r, g, h⟩ := bind_ok h
  rw [load8_apply] at g; cases g
  obtain ⟨_, r, g, h⟩ := bind_ok h
  rw [load8_apply] at g; cases g
  obtain ⟨_, r, g, h⟩ := bind_ok h
  obtain ⟨_,e⟩ := require_ok g; subst r
  obtain ⟨_, r, g, h⟩ := bind_ok h
  obtain ⟨_,e⟩ := requireSigner_ok g; subst r
  obtain ⟨_, r, g, h⟩ := bind_ok h
  rw [isSigner_apply] at g; cases g
  obtain ⟨_, r, g, h⟩ := bind_ok h
  obtain ⟨_,e⟩ := require_ok g; subst r
  obtain ⟨_, r, g, h⟩ := bind_ok h
  obtain ⟨e,_⟩ := checkSpl_ok g; subst r
  obtain ⟨_, r, g, h⟩ := bind_ok h
  have e := ro_sysProg _ _ _ _ g; subst r
  obtain ⟨_, r, g, h⟩ := bind_ok h
  obtain ⟨e,_⟩ := requireKeyIs_ok g; subst r
  obtain ⟨_, r, g, h⟩ := bind_ok h
  obtain ⟨e,_⟩ := requireKeyIs_ok g; subst r
  obtain ⟨_, r, g, h⟩ := bind_ok h
  obtain ⟨e,_⟩ := requireKey_keyOf g; subst r
  obtain ⟨_, r, g, h⟩ := bind_ok h
  obtain ⟨e,_⟩ := requireOwner_ownerOf g; subst r
  obtain ⟨_, r, g, h⟩ := bind_ok h
  obtain ⟨e,_⟩ := requireKey_keyOf g; subst r
  obtain ⟨_, r, g, h⟩ := bind_ok h
  obtain ⟨e,_⟩ := requireKey_keyOf g; subst r
  obtain ⟨_, r, g, h⟩ := bind_ok h
  obtain ⟨e,_⟩ := requireKey_keyOf g; subst r
  obtain ⟨_, r, g, h⟩ := bind_ok h
  obtain ⟨e,_⟩ := requireOwner_ownerOf g; subst r
  obtain ⟨_, r, g, h⟩ := bind_ok h
  rw [dataLen_apply] at g; cases g
  obtain ⟨_, r, g, h⟩ := bind_ok h
  obtain ⟨_,e⟩ := require_ok g; subst r
  obtain ⟨_, r, g, h⟩ := bind_ok h
  obtain ⟨e,_⟩ := requireKey_keyOf g; subst r
  obtain ⟨_, r, g, h⟩ := bind_ok h
  obtain ⟨e,_⟩ := requireKey_keyOf g; subst r
  obtain ⟨_, r, g, h⟩ := bind_ok h
  rw [readDataU64_apply] at g; cases g
  obtain ⟨_, r, g, h⟩ := bind_ok h
  obtain ⟨pos,e⟩ := require_ok g
  subst r
  have hp := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true pos)
  refine ⟨hp, ?_⟩
  obtain ⟨_, _, g, h⟩ := bind_ok h
  cases g
  obtain ⟨_, _, read0, h⟩ := bind_ok h
  unfold lpLock at read0; rw [load8_apply] at read0; cases read0
  obtain ⟨_, _, g, h⟩ := bind_ok h
  have mode := mode_preserved g
  obtain ⟨_, _, read, h⟩ := bind_ok h
  unfold lpLock at read
  rw [load8_apply, mode] at read
  cases read
  split at h
  next lock =>
    rw [ite_eq_left (show byte s launch lLpLock = 0 from beq_iff_eq.mp lock)]
    obtain ⟨_, _, _, h⟩ := bind_ok h
    obtain ⟨_, _, _, h⟩ := bind_ok h
    obtain ⟨rfl,_,_,owner,n,kp,kn,kl,_,vm,va,amt,_,_,dest,one⟩ := cpmmLocked_ok h
    exact ⟨dest.2.2.2,one,dest.2.2.1,owner,kp,kn,kl,congrArg UInt64.toNat n,va,vm,
      Nat.le.intro (by rw [Nat.add_comm]; exact amt.symm)⟩
  next unlocked =>
    rw [ite_eq_right (show ¬byte s launch lLpLock = 0 from fun e => unlocked (beq_iff_eq.mpr e))]
    obtain ⟨⟨n,out0⟩, _, _, h⟩ := bind_ok h
    obtain ⟨rfl,_,_,_,_,_,_,post⟩ := lpEnd_ok h
    split at post
    next hburn => exact (ite_eq_left hburn).symm ▸ post
    next hsent =>
      obtain ⟨dest,pn,amt,_⟩ := post
      rw [ite_eq_right (show ¬byte _ launch lLpLock = 2 from hsent)]
      exact ⟨dest.2.2.2,dest.2.2.1,Nat.lt_of_lt_of_eq
        (Nat.add_pos_right out0.toNat (UInt64.lt_iff_toNat_lt.mp pn)) amt.symm⟩

theorem lockLp_result {launch payer auth venueProg pool lpMint lpAcct vault0 vault1 spl sysProg ataProg rent lpDest lpOut
    lockProg lockAuth nftMint locked lockVault metadata metaProg : AccountView}
    (h : lockLp launch payer auth venueProg pool lpMint lpAcct vault0 vault1 spl sysProg ataProg rent lpDest lpOut
      lockProg lockAuth nftMint locked lockVault metadata metaProg progId s = .ok () t) :
    byte s launch lState = FINALIZED ∧ byte s launch lLpDone = 0 ∧
    tokenAmount t lpAcct = 0 ∧ ownerOf t pool = keyOf t venueProg ∧
    keyAt t pool 136 = keyOf t lpMint ∧
    (tokenMint t lpOut = keyOf t nftMint ∧ tokenAmount t lpOut = 1 ∧ tokenOwner t lpOut = keyAt t launch lLpDest ∧
      tokenOwner t lockVault = keyOf t lockAuth ∧ tokenMint t lockVault = keyOf t lpMint ∧
      ownerOf t locked = keyOf t lockProg ∨
     supplyOf t lpMint = 0 ∨
     tokenMint t lpOut = keyOf t lpMint ∧ tokenOwner t lpOut = keyAt t launch lLpDest ∧ 0 < tokenAmount t lpOut) := by
  obtain ⟨_,hs,_,hd⟩ := lockLp_state h
  refine ⟨hs,hd,?_⟩
  unfold lockLp at h
  repeat obtain ⟨_, _, _, h⟩ := bind_ok h
  split at h
  · obtain ⟨_, _, _, h⟩ := bind_ok h
    obtain ⟨_, _, _, h⟩ := bind_ok h
    obtain ⟨rfl,venue,mint,owner,_,_,_,_,_,vm,va,_,_,empty,dest,one⟩ := cpmmLocked_ok h
    exact ⟨empty,venue,mint,Or.inl ⟨dest.2.2.2,one,dest.2.2.1,va,vm,owner⟩⟩
  · obtain ⟨⟨n,out0⟩, _, _, h⟩ := bind_ok h
    obtain ⟨rfl,venue,mint,_,_,empty,_,mode⟩ := lpEnd_ok h
    refine ⟨empty,venue,mint,Or.inr ?_⟩
    split at mode
    · exact Or.inl mode
    · obtain ⟨dest,pos,amt,_⟩ := mode
      refine Or.inr ⟨dest.2.2.2,dest.2.2.1,?_⟩
      have := UInt64.lt_iff_toNat_lt.mp pos
      simp only [UInt64.reduceToNat] at this
      exact Nat.lt_of_lt_of_eq (Nat.add_pos_right out0.toNat this) amt.symm

theorem finalizeCpmm_result {launch finalizer auth vault mint tokProg quoteSrc quoteMint spl sysProg treasury buyback
    venueProg config cpmmAuth pool lpMint lpAcct vault0 vault1 feeRecv observation ataProg rent pprog pdata pdest ptok
    pquote : AccountView}
    (h : finalizeCpmm launch finalizer auth vault mint tokProg quoteSrc quoteMint spl sysProg treasury buyback
      venueProg config cpmmAuth pool lpMint lpAcct vault0 vault1 feeRecv observation ataProg rent pprog pdata pdest ptok
      pquote feeKind progId ix s = .ok () t) :
    ownerOf t pool = keyOf t venueProg ∧ keyAt t pool 136 = keyOf t lpMint ∧
    ownerOf t lpAcct = keyOf t spl ∧ tokenMint t lpAcct = keyOf t lpMint ∧ tokenOwner t lpAcct = keyOf t auth ∧
    0 < tokenAmount t lpAcct ∧ tokenAmount t lpAcct = supplyOf t lpMint := by
  unfold finalizeCpmm at h
  iterate 6 obtain ⟨_, _, _, h⟩ := bind_ok h
  obtain ⟨_, u, g, h⟩ := bind_ok h
  obtain ⟨e, venue⟩ := requireOwner_ownerOf g; subst u
  obtain ⟨_, u, g, h⟩ := bind_ok h
  obtain ⟨e, poolMint⟩ := requireKey_keyOf g; subst u
  obtain ⟨_, u, g, h⟩ := bind_ok h
  obtain ⟨e, owner⟩ := requireOwner_ownerOf g; subst u
  obtain ⟨_, u, g, h⟩ := bind_ok h
  rw [dataLen_apply] at g; cases g
  obtain ⟨_, u, g, h⟩ := bind_ok h
  obtain ⟨len, e⟩ := require_ok g; subst u
  obtain ⟨_, u, g, h⟩ := bind_ok h
  obtain ⟨e, lm⟩ := requireKey_keyOf g; subst u
  obtain ⟨_, u, g, h⟩ := bind_ok h
  obtain ⟨e, au⟩ := requireKey_keyOf g; subst u
  obtain ⟨_, u, g, h⟩ := bind_ok h
  rw [readDataU64_apply] at g; cases g
  obtain ⟨_, u, g, h⟩ := bind_ok h
  rw [readDataU64_apply] at g; cases g
  obtain ⟨_, u, g, h⟩ := bind_ok h
  obtain ⟨balance, e⟩ := require_ok g; subst u
  obtain ⟨rfl,_⟩ := poolGot_ok h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at balance
  refine ⟨venue,poolMint.symm,owner,by simpa [tokenMint,keyAt,AccountView.dataPtr] using lm.symm,au.symm,?_,?_⟩
  · exact UInt64.lt_iff_toNat_lt.mp balance.1
  · exact congrArg UInt64.toNat balance.2


theorem finalizeAmm_result {launch finalizer auth vault mint tokProg quoteSrc quoteMint spl sysProg treasury buyback
    venueProg pool ammAuth vaultA vaultB lpMint lpAcct lpDest lpOut pprog pdata pdest ptok pquote : AccountView}
    (h : finalizeAmm launch finalizer auth vault mint tokProg quoteSrc quoteMint spl sysProg treasury buyback
      venueProg pool ammAuth vaultA vaultB lpMint lpAcct lpDest lpOut pprog pdata pdest ptok pquote feeKind progId ix s = .ok () t) :
    ownerOf t pool = keyOf t venueProg ∧ keyAt t pool 144 = keyOf t lpMint ∧
    tokenAmount t lpAcct = 0 ∧ tokenOwner t lpAcct = keyOf t auth ∧ tokenMint t lpAcct = keyOf t lpMint ∧
    82 ≤ dataLen t lpMint ∧
    (if t.readU8 (launch.dataPtr + lLpLock) = 2 then supplyOf t lpMint = 0
    else tokenOwner t lpOut = keyAt t launch lLpDest ∧ tokenMint t lpOut = keyOf t lpMint ∧
      tokenAmount t lpOut = supplyOf t lpMint ∧ 0 < tokenAmount t lpOut) := by
  unfold finalizeAmm at h
  iterate 5 obtain ⟨_, _, _, h⟩ := bind_ok h
  obtain ⟨⟨n,initial⟩, _, _, h⟩ := bind_ok h
  iterate 2 obtain ⟨_, _, _, h⟩ := bind_ok h
  obtain ⟨u, _, checked, h⟩ := bind_ok h
  cases u
  obtain ⟨rfl,_⟩ := poolGot_ok h
  obtain ⟨rfl,venue,mintKey,authLP,mintLP,empty,len,mode⟩ := lpEnd_ok checked
  refine ⟨venue,mintKey,empty,authLP,mintLP,len,?_⟩
  split at mode
  next hburn => exact (ite_eq_left hburn).symm ▸ mode
  next hsent =>
    obtain ⟨dest,pos,amt,allLp⟩ := mode
    simp only at hsent
    rw [ite_eq_right hsent]
    exact ⟨dest.2.2.1,dest.2.2.2,allLp rfl,
      Nat.lt_of_lt_of_eq (Nat.add_pos_right initial.toNat (UInt64.lt_iff_toNat_lt.mp pos)) amt.symm⟩

theorem finalizeDamm_result {launch finalizer auth vault mint tokProg quoteSrc quoteMint spl sysProg treasury buyback
    venueProg nftMint nftAcct dammAuth pool position vaultA vaultB t22 event lpDest lpOut ataProg
    pprog pdata pdest ptok pquote : AccountView}
    (h : finalizeDamm launch finalizer auth vault mint tokProg quoteSrc quoteMint spl sysProg treasury buyback
      venueProg nftMint nftAcct dammAuth pool position vaultA vaultB t22 event lpDest lpOut ataProg
      pprog pdata pdest ptok pquote feeKind progId ix s = .ok () t) :
    PositionFacts t ⟨launch, finalizer, auth, vault, mint, tokProg, quoteSrc, quoteMint, spl, sysProg, treasury,
      buyback, venueProg⟩ ⟨nftMint, nftAcct, dammAuth, pool, position, vaultA, vaultB, t22, event⟩ ⟨lpDest,lpOut⟩ := by
  unfold finalizeDamm at h
  iterate 5 obtain ⟨_, _, _, h⟩ := bind_ok h
  simp only [jp_unit] at h
  iterate 5 obtain ⟨_, _, _, h⟩ := bind_ok h
  obtain ⟨u, _, checked, rest⟩ := bind_ok h
  cases u
  obtain ⟨rfl,_⟩ := poolGot_ok rest
  obtain ⟨rfl,out⟩ := checkPosition_ok checked
  exact out

end LeanLaunch.Proofs.Fin.V5
