import LeanLaunch.Proofs.Ix.FinalizeAll

/-!
# LockLp through the actual v5 dispatcher

LockLp writes the completion flag and the new LP key before the CPI. The frame below
connects those writes to the return state on both the locker and transfer branches.
-/

open LeanSVM Kit LeanSVM.CPI LeanLaunch FairPresale
open LeanLaunch.Proofs.Claims (Kd Kd.word Kd.byte Kd.keyAt)

namespace LeanLaunch.Proofs.Fin.V5

variable {pid : Key} {as : List AccountView} {s t : SvmState} {ix len progId : UInt64}

private theorem ro_heldOr0 (a : AccountView) : ReadOnly (heldOr0 a) := by
  intro s v t h
  rw [heldOr0_apply] at h
  cases h; rfl

macro_rules | `(tactic| keeps_leaf) => `(tactic| exact keeps_readOnly (ro_heldOr0 _))

set_option maxHeartbeats 1500000 in
theorem keeps_cpmmLockCall (pid : Key) (as : List AccountView)
    (launch payer auth sysProg spl pool lpMint lpAcct vault0 vault1 rent ataProg lockProg lockAuth
    nftMint locked lockVault metadata metaProg dest out : AccountView) (n : UInt64) :
    Keeps pid as 1504 (cpmmLockCall launch payer auth sysProg spl pool lpMint lpAcct vault0 vault1 rent ataProg
      lockProg lockAuth nftMint locked lockVault metadata metaProg dest out n) := by
  unfold cpmmLockCall
  -- The allocator rounds the requested 1500 bytes up to a multiple of eight.
  rw [show stackAlloc 1500 = stackAlloc 1504 by rfl]
  keeps

theorem keeps_sendLp (pid : Key) (as : List AccountView) (a : FinAccs) (l : LpAccs) (lp lpMint : AccountView) :
    Keeps pid as 448 (sendLp a l lp lpMint) := by
  unfold sendLp
  refine Keeps.bind0 (keeps_readOnly (fun _ _ _ h => (checkOut_ok h).1)) fun _ => ?_
  refine Keeps.bind0 (keeps_readOnly (requireKey_readOnly _ _ _)) fun _ => ?_
  refine Keeps.bind0 (keeps_readDataU64 _ _) fun n => ?_
  refine Keeps.bind0 (keeps_require _ _) fun _ => ?_
  refine Keeps.bind0 (keeps_readDataU64 _ _) fun out0 => ?_
  refine Keeps.bind0 (keeps_load8 _ _) fun _ => ?_
  exact Keeps.bind_le (B := 448) (keeps_paySigned _ _ _ _ _ _ _ _ _ _ _)
    (fun _ => Keeps.mono (Nat.zero_le _) (keeps_pure _)) (by decide)

abbrev Marked (L : AccountView) (s : SvmState) := s.writeU8 (L.dataPtr + lLpDone) 1

/-- Both branches of LockLp share this write and a CPI that preserves owned data. -/
def LockRun (pid : Key) (as : List AccountView) (L : AccountView) (s t : SvmState) : Prop :=
  ∃ src u, copyKey (L.dataPtr + lLpKey) src (Marked L s) = .ok () u ∧ KeptOwned pid as u t

def Trace (a : FinAccs) (v : CpmmAccs) (k : LockAccs) (l : LpAccs) (s t : SvmState) : Prop :=
  keyOf s v.pool = keyAt s a.launch lPoolKey ∧ ownerOf s v.pool = keyOf s a.venueProg ∧
  keyAt s v.pool 136 = keyOf s v.lpMint ∧ tokenMint s v.lpAcct = keyOf s v.lpMint ∧
  tokenOwner s v.lpAcct = keyOf s a.auth ∧ ¬ Signed s a.auth ∧ 0 < tokenAmount s v.lpAcct ∧
  ∃ src u, copyKey (a.launch.dataPtr + lLpKey) src (Marked a.launch s) = .ok () u ∧
  (if byte s a.launch lLpLock = 0 then
    ∃ base, cpmmLockCall a.launch a.finalizer a.auth a.sysProg a.spl v.pool v.lpMint v.lpAcct v.vault0 v.vault1
      v.rent v.ataProg k.prog k.auth k.nftMint k.locked k.vault k.metadata k.metaProg l.dest l.out
      (s.readU64 (v.lpAcct + 88 + 64)) u = .ok base t ∧
      cpmmLocked a v k l (s.readU64 (v.lpAcct + 88 + 64)) base t = .ok () t
  else
    ∃ n base, sendLp a l v.lpAcct v.lpMint u = .ok (n,base) t ∧ lpEnd a l v.pool 136 v.lpAcct v.lpMint n base false t = .ok () t)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem lockLp_trace {launch payer auth venueProg pool lpMint lpAcct vault0 vault1 spl sysProg ataProg rent lpDest lpOut
    lockProg lockAuth nftMint locked lockVault metadata metaProg : AccountView}
    (h : lockLp launch payer auth venueProg pool lpMint lpAcct vault0 vault1 spl sysProg ataProg rent lpDest lpOut
      lockProg lockAuth nftMint locked lockVault metadata metaProg progId s = .ok () t) :
    Trace ⟨launch, payer, auth, launch, launch, launch, launch, launch, spl, sysProg, launch, launch, venueProg⟩
      ⟨launch, launch, pool, lpMint, lpAcct, vault0, vault1, launch, launch, ataProg, rent⟩
      ⟨lockProg, lockAuth, nftMint, locked, lockVault, metadata, metaProg⟩ ⟨lpDest, lpOut⟩ s t := by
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
  obtain ⟨unsigned,e⟩ := require_ok g; subst r
  obtain ⟨_, r, g, h⟩ := bind_ok h
  obtain ⟨e,_⟩ := checkSpl_ok g; subst r
  obtain ⟨_, r, g, h⟩ := bind_ok h
  have e := ro_sysProg _ _ _ _ g; subst r
  obtain ⟨_, r, g, h⟩ := bind_ok h
  obtain ⟨e,_⟩ := requireKeyIs_ok g; subst r
  obtain ⟨_, r, g, h⟩ := bind_ok h
  obtain ⟨e,_⟩ := requireKeyIs_ok g; subst r
  obtain ⟨_, r, g, h⟩ := bind_ok h
  obtain ⟨e,poolKey⟩ := requireKey_keyOf g; subst r
  obtain ⟨_, r, g, h⟩ := bind_ok h
  obtain ⟨e,venue⟩ := requireOwner_ownerOf g; subst r
  obtain ⟨_, r, g, h⟩ := bind_ok h
  obtain ⟨e,mint⟩ := requireKey_keyOf g; subst r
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
  obtain ⟨e,lp⟩ := requireKey_keyOf g; subst r
  obtain ⟨_, r, g, h⟩ := bind_ok h
  obtain ⟨e,holder⟩ := requireKey_keyOf g; subst r
  obtain ⟨_, r, g, h⟩ := bind_ok h
  rw [readDataU64_apply] at g; cases g
  obtain ⟨_, r, g, h⟩ := bind_ok h
  obtain ⟨pos,e⟩ := require_ok g
  subst r
  obtain ⟨_, _, g, h⟩ := bind_ok h
  cases g
  obtain ⟨_, _, read0, h⟩ := bind_ok h
  unfold lpLock at read0; rw [load8_apply] at read0; cases read0
  obtain ⟨_, u, copy, h⟩ := bind_ok h
  have noSign : ¬ Signed s auth := fun h => by
    simp only [Bool.not_eq_true', bne_eq_false_iff_eq] at unsigned
    exact h (by simpa [SvmState.readU8] using unsigned)
  refine ⟨poolKey, venue, mint.symm, by simpa [tokenMint, keyAt, AccountView.dataPtr] using lp.symm,
    holder.symm, noSign, UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true pos), _, u, copy, ?_⟩
  have mode := mode_preserved copy
  obtain ⟨_, _, read, h⟩ := bind_ok h
  unfold lpLock at read
  rw [load8_apply, mode] at read
  cases read
  split at h
  next lock =>
    rw [ite_eq_left (show byte s launch lLpLock = 0 from eq_of_beq lock)]
    obtain ⟨_, r, g, h⟩ := bind_ok h
    obtain ⟨e, _⟩ := requireKey_keyOf g; subst r
    obtain ⟨base, _, call, h⟩ := bind_ok h
    obtain ⟨rfl, _⟩ := cpmmLocked_ok h
    exact ⟨base, call, h⟩
  next send =>
    rw [ite_eq_right (show byte s launch lLpLock ≠ 0 from fun e => send (beq_iff_eq.mpr e))]
    obtain ⟨⟨n, base⟩, _, call, h⟩ := bind_ok h
    obtain ⟨rfl, _⟩ := lpEnd_ok h
    exact ⟨n, base, call, h⟩

theorem lockLp_writes {launch payer auth venueProg pool lpMint lpAcct vault0 vault1 spl sysProg ataProg rent lpDest lpOut
    lockProg lockAuth nftMint locked lockVault metadata metaProg : AccountView}
    (hl : Laid s pid as ix len progId) (hk : OwnedKept s.cpiHandler pid as)
    (h : lockLp launch payer auth venueProg pool lpMint lpAcct vault0 vault1 spl sysProg ataProg rent lpDest lpOut
      lockProg lockAuth nftMint locked lockVault metadata metaProg progId s = .ok () t) :
    LockRun pid as launch s t := by
  obtain ⟨_, _, _, _, _, _, _, _, u, copy, branch⟩ := lockLp_trace h
  refine ⟨_, u, copy, ?_⟩
  have kept : OwnedKept u.cpiHandler pid as := by rw [copyKey_eq] at copy; cases copy; exact hk
  have sp : u.stackSp = s.stackSp := by rw [copyKey_eq] at copy; cases copy; rfl
  split at branch
  · obtain ⟨_, call, _⟩ := branch
    exact (keeps_cpmmLockCall pid as _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Proofs.Laid.placed hl) kept
      (by unfold StackOk; rw [sp, hl.stack]; decide) call).1
  · obtain ⟨_, _, call, _⟩ := branch
    exact (keeps_sendLp pid as _ _ _ _ _ _ _ (Proofs.Laid.placed hl) kept (by unfold StackOk; rw [sp, hl.stack]; decide) call).1

end LeanLaunch.Proofs.Fin.V5
