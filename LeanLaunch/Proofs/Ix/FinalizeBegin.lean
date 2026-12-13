import LeanLaunch.Proofs.Ix.FinalizeEnd

/-! The beginning of every Finalize (`finalizeBegin`): its checks and the values it reads, on the machine it was
given; the record it writes; then (SOL) the pool's share wrapped. -/

open LeanSVM Kit LeanSVM.CPI LeanLaunch FairPresale

namespace LeanLaunch.Proofs.Fin

/-! ## Read-only steps -/

theorem ReadOnly.bind' {α β : Type} {m : SolanaM α} {f : α → SolanaM β} (hm : ReadOnly m)
    (hf : ∀ a, ReadOnly (f a)) : ReadOnly (m >>= f) := fun s b s' h => by
  obtain ⟨a, s1, h1, h2⟩ := bind_ok h
  rw [hm s a s1 h1] at h2; exact hf a s b s' h2
theorem ro_ite {α : Type} {c : Prop} [Decidable c] {m n : SolanaM α} (hm : ReadOnly m) (hn : ReadOnly n) :
    ReadOnly (if c then m else n) := by split <;> assumption
theorem ro_pure {α : Type} (a : α) : ReadOnly (pure a : SolanaM α) := fun _ _ _ h => (pure_ok h).2
theorem ro_load8 (p o : UInt64) : ReadOnly (loadU8 p o) := fun _ _ _ h => by cases h; rfl
theorem ro_load64 (p o : UInt64) : ReadOnly (loadU64 p o) := fun _ _ _ h => by cases h; rfl
theorem ro_load16 (p o : UInt64) : ReadOnly (loadU16 p o) := fun _ _ _ h => by cases h; rfl
theorem ro_rd8 (a o : UInt64) : ReadOnly (AccountView.readDataU8 a o) := fun _ _ _ h => by cases h; rfl
theorem ro_rd32 (a o : UInt64) : ReadOnly (AccountView.readDataU32 a o) := fun _ _ _ h => by cases h; rfl
theorem ro_rd64 (a o : UInt64) : ReadOnly (AccountView.readDataU64 a o) := fun _ _ _ h => by cases h; rfl
theorem ro_len (a : UInt64) : ReadOnly (AccountView.dataLen a) := fun _ _ _ h => by cases h; rfl
theorem ro_pubkeyEq (p q : Ptr) : ReadOnly (pubkeyEq p q) := fun _ _ _ h => by rw [pubkeyEq_eq] at h; cases h; rfl
theorem ro_keyIs (p : Ptr) (w : Keys.W) : ReadOnly (keyIs p w) := fun _ _ _ h => (keyIs_ok h).1

macro "fro" : tactic => `(tactic| repeat any_goals (with_reducible first
  | exact readOnly_require _ _ | exact ro_pure _ | exact ro_load8 _ _ | exact ro_load64 _ _ | exact ro_load16 _ _ | exact ro_rd8 _ _
  | exact ro_rd32 _ _ | exact ro_rd64 _ _ | exact ro_len _ | exact ro_pubkeyEq _ _ | exact ro_keyIs _ _
  | exact requireKey_readOnly _ _ _ | exact requireOwner_readOnly _ _ _
  | refine ReadOnly.bind' ?_ fun _ => ?_ | refine ro_ite ?_ ?_))

theorem ro_tokenKind (p : Ptr) : ReadOnly (tokenKind p) := by unfold tokenKind; fro
theorem ro_sysProg (a : AccountView) : ReadOnly (checkSystemProg a) := by unfold checkSystemProg; fro
theorem ro_wsol (acc auth spl : AccountView) : ReadOnly (checkWsol acc auth spl) := by unfold checkWsol; fro

theorem checkLaunch_ok {L : AccountView} {pidp : Ptr} {s s' : SvmState} {u : Unit}
    (h : checkLaunch L pidp s = .ok u s') :
    s' = s ∧ ownerOf s L = bytesAt s.mem pidp 32 ∧ s.readU64 (L + 80) = launchSize ∧ s.readU64 (L + 88 + 0) = launchMagic := by
  unfold checkLaunch at h
  obtain ⟨_, s1, h1, h2⟩ := bind_ok h
  obtain ⟨_, e1⟩ := requireWritable_ok h1; subst s1
  obtain ⟨_, s2, h3, h4⟩ := bind_ok h2
  obtain ⟨e2, ho⟩ := requireOwner_ownerOf h3; subst s2
  obtain ⟨_, s3, h5, h6⟩ := bind_ok h4
  rw [dataLen_apply] at h5; cases h5
  obtain ⟨_, s4, h7, h8⟩ := bind_ok h6
  obtain ⟨hl, e3⟩ := require_ok h7; subst s4
  obtain ⟨_, s5, h9, h10⟩ := bind_ok h8
  rw [readDataU64_apply] at h9; cases h9
  obtain ⟨hm, e4⟩ := require_ok h10; subst s'
  exact ⟨rfl, ho, beq_iff_eq.mp hl, beq_iff_eq.mp hm⟩

theorem checkOwnedBy_ok {acc : AccountView} {owner : Ptr} {err : UInt64} {s s' : SvmState} {u : Unit}
    (h : checkOwnedBy acc owner err s = .ok u s') :
    s' = s ∧ bytesAt s.mem (acc + 88 + 32) 32 = bytesAt s.mem owner 32 := by
  unfold checkOwnedBy at h
  obtain ⟨_, s1, h1, h2⟩ := bind_ok h
  rw [dataLen_apply] at h1; cases h1
  obtain ⟨_, s2, h3, h4⟩ := bind_ok h2
  obtain ⟨_, e⟩ := require_ok h3; subst s2
  obtain ⟨_, s3, h5, h6⟩ := bind_ok h4
  rw [pubkeyEq_eq] at h5; cases h5
  obtain ⟨hk, e⟩ := require_ok h6; subst s'
  exact ⟨rfl, key_eq_iff.mp (of_decide_eq_true hk)⟩

/-- lean-svm's multiply-and-divide: the quotient, and only 8 bytes of stack written. -/
theorem mulDiv_ok {a b d q : UInt64} {s s' : SvmState} (hs : 8 ≤ s.stackSp.toNat)
    (h : LeanSVM.Math.mulDiv64 a b d s = .ok q s') :
    q.toNat = a.toNat * b.toNat / d.toNat ∧ (∀ x : UInt64, (x < s.stackSp - 8 ∨ s.stackSp ≤ x) → s'.mem x = s.mem x) ∧
    s'.cpiHandler = s.cpiHandler ∧ s'.unixTimestamp = s.unixTimestamp ∧
    (s'.stackSp = s.stackSp ∨ s'.stackSp = s.stackSp - 8) := by
  obtain ⟨_, hq, hsp, hm⟩ := MD.mulDiv64_ok_spec a b d q s s' hs (MD.slow_eq ▸ h)
  suffices s'.cpiHandler = s.cpiHandler ∧ s'.unixTimestamp = s.unixTimestamp from ⟨hq, hm, this.1, this.2, hsp⟩
  rw [MD.slow_eq] at h
  unfold MD.mulDiv64 at h
  obtain ⟨_, s1, h1, h2⟩ := bind_ok h
  obtain ⟨hd, e⟩ := require_ok h1; subst s1
  split at h2
  · cases h2; exact ⟨rfl, rfl⟩
  split at h2
  · cases h2; exact ⟨rfl, rfl⟩
  obtain ⟨buf, s2, h3, h4⟩ := bind_ok h2
  simp only [stackAlloc, rawStackAlloc] at h3; cases h3
  obtain ⟨_, s3, h5, h6⟩ := bind_ok h4
  obtain ⟨v, e, _⟩ := MD.mulDiv128Slow_ok a b d _ _ _ _ (by simpa using hd) h5
  subst e
  cases h6; exact ⟨rfl, rfl⟩

/-! ## Before the writes: the machine but for the stack -/

/-- From `s` to `t` only the stack changed; `R` bytes of stack are left. -/
def InvH (s : SvmState) (R : Nat) (t : SvmState) : Prop :=
  High s t ∧ t.cpiHandler = s.cpiHandler ∧ t.unixTimestamp = s.unixTimestamp ∧ StackOk R t

/-- An address in the input region, `n` bytes clear of the end of memory. -/
abbrev Pl (p : UInt64) (n : Nat) : Prop := 0x400000000 ≤ p.toNat ∧ p.toNat + n < 2 ^ 64

section
variable {s t : SvmState}

theorem High.u64' (h : High s t) (p : UInt64) (hp : Pl p 8) : t.readU64 p = s.readU64 p := High.u64 h hp.1 hp.2
theorem High.u32' (h : High s t) (p : UInt64) (hp : Pl p 4) : t.readU32 p = s.readU32 p := High.u32 h hp.1 hp.2
theorem High.u8' (h : High s t) (p : UInt64) (hp : Pl p 1) : t.readU8 p = s.readU8 p := h p hp.1
theorem High.bytes' (h : High s t) (p : UInt64) (hp : Pl p 32) : bytesAt t.mem p 32 = bytesAt s.mem p 32 :=
  High.bytes h hp.1 hp.2
theorem High.key' (h : High s t) (p : UInt64) (hp : Pl p 32) : Kit.key t p = Kit.key s p := High.key h hp.1 hp.2
theorem High.keyOf' (h : High s t) (a : UInt64) (hp : Pl (a + 8) 32) : keyOf t a = keyOf s a := High.bytes h hp.1 hp.2

@[simp] theorem isSigner_apply (a : AccountView) (s : SvmState) :
    AccountView.isSigner a s = .ok (s.readU8 (a + 1) != 0) s := rfl

theorem InvH.start {R : Nat} (hs : StackOk R s) : InvH s R s := ⟨fun _ _ => rfl, rfl, rfl, hs⟩

theorem InvH.clock {R : Nat} {v : UInt64} {t1 : SvmState} (hH : InvH s R t) (hR : 40 ≤ R)
    (h1 : clockNow t = .ok v t1) : v = s.unixTimestamp ∧ InvH s (R - 40) t1 := by
  obtain ⟨hh, c, tm, st⟩ := hH
  obtain ⟨e, m, c', tm', l, b⟩ := clockNow_ok ⟨by have := st.1; omega, st.2⟩ h1
  have l' := UInt64.le_iff_toNat_le.mp l
  exact ⟨e.trans tm, fun x hx => (m x (by omega)).trans (hh x hx), c'.trans c, tm'.trans tm,
    by have := st.1; omega, by have := st.2; omega⟩

theorem InvH.mulDiv {R : Nat} {a b d q : UInt64} {t1 : SvmState} (hH : InvH s R t) (hR : 8 ≤ R)
    (h1 : LeanSVM.Math.mulDiv64 a b d t = .ok q t1) : q.toNat = a.toNat * b.toNat / d.toNat ∧ InvH s (R - 8) t1 := by
  obtain ⟨hh, c, tm, st⟩ := hH
  have st1 := st.1; have st2 := st.2
  obtain ⟨hq, m, c', tm', sp⟩ := mulDiv_ok (by omega) h1
  have e8 : (t.stackSp - 8).toNat = t.stackSp.toNat - 8 := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))
  refine ⟨hq, fun x hx => (m x ?_).trans (hh x hx), c'.trans c, tm'.trans tm, ?_, ?_⟩
  · right; exact UInt64.le_iff_toNat_le.mpr (by omega)
  · rcases sp with e | e <;> rw [e] <;> (try rw [e8]) <;> omega
  · rcases sp with e | e <;> rw [e] <;> (try rw [e8]) <;> omega

theorem InvH.ro {R : Nat} {α : Type} {m : SolanaM α} {v : α} {t1 : SvmState} (hm : ReadOnly m)
    (h1 : m t = .ok v t1) : t1 = t := hm _ _ _ h1

end

/-! ## The frozen protocol, as found -/

/-- What `checkFrozen prog pdata hash` finds (`checkFrozen_ok`). -/
def Frozen (s : SvmState) (prog pdata hash : UInt64) : Prop :=
  ownerOf s prog = loaderUpgradeableId ∧ word32 s prog 0 = 2 ∧ keyAt s prog 4 = keyOf s pdata ∧
      ownerOf s pdata = loaderUpgradeableId ∧ word32 s pdata 0 = 3 ∧ byte s pdata 12 = 0 ∧ 45 ≤ dataLen s pdata ∧
      (⟨(Sha256.hash ((List.range (dataLen s pdata - 45)).map fun i => byte s pdata (45 + i.toUInt64))).toArray⟩ :
        ByteArray) = bytesAt s.mem hash 32

section
variable {s t : SvmState}

/-- An account's fields read the same when only the stack changed. -/
theorem High.acct (h : High s t) {a : UInt64} (ha : 0x400000000 ≤ a.toNat ∧ a.toNat + 2 ^ 24 < 2 ^ 64) :
    ownerOf t a = ownerOf s a ∧ keyOf t a = keyOf s a ∧ dataLen t a = dataLen s a ∧
    (∀ o : UInt64, o.toNat ≤ 10485760 → byte t a o = byte s a o ∧ word32 t a o = word32 s a o ∧
      word t a o = word s a o ∧ keyAt t a o = keyAt s a o) := by
  have q : ∀ k : UInt64, k.toNat < 2 ^ 23 + 100 → Pl (a + k) 32 := fun k hk => by
    unfold Pl; rw [Kit.add_toNat (by omega)]; omega
  have q2 : ∀ o : UInt64, o.toNat ≤ 10485760 → Pl (a + 88 + o) 32 := fun o ho => by
    unfold Pl; rw [Kit.add_toNat (by rw [Kit.add_toNat (by fow)]; fow), Kit.add_toNat (by fow)]; fow
  refine ⟨High.bytes' h _ (q 40 (by decide)), High.bytes' h _ (q 8 (by decide)),
    congrArg UInt64.toNat (High.u64' h _ (by have := q 80 (by decide); exact ⟨this.1, by omega⟩)), fun o ho =>
    ⟨High.u8' h _ ⟨(q2 o ho).1, by have := (q2 o ho).2; omega⟩,
     congrArg UInt32.toNat (High.u32' h _ ⟨(q2 o ho).1, by have := (q2 o ho).2; omega⟩),
     congrArg UInt64.toNat (High.u64' h _ ⟨(q2 o ho).1, by have := (q2 o ho).2; omega⟩), High.bytes' h _ (q2 o ho)⟩⟩

theorem Frozen.of_high (h : High s t) {prog pdata hash : UInt64}
    (hp : 0x400000000 ≤ prog.toNat ∧ prog.toNat + 2 ^ 24 < 2 ^ 64) (hlp : dataLen s prog ≤ 10485760)
    (hd : 0x400000000 ≤ pdata.toNat ∧ pdata.toNat + 2 ^ 24 < 2 ^ 64) (hld : dataLen s pdata ≤ 10485760)
    (hh : Pl hash 32) (f : Frozen t prog pdata hash) : Frozen s prog pdata hash := by
  obtain ⟨po, pk, pln, pf⟩ := High.acct h hp
  obtain ⟨do', dk, dl, df⟩ := High.acct h hd
  have hb := High.bytes' h _ hh
  unfold Frozen at f ⊢
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := f
  refine ⟨po ▸ a1, (pf 0 (by decide)).2.1 ▸ a2, by rw [← (pf 4 (by decide)).2.2.2, ← dk]; exact a3, do' ▸ a4,
    (df 0 (by decide)).2.1 ▸ a5, (df 12 (by decide)).1 ▸ a6, dl ▸ a7, ?_⟩
  rw [← hb, ← a8, dl]
  congr 3
  exact List.map_congr_left fun i hi => by
    have := List.mem_range.mp hi
    exact ((df _ (by rw [Kit.add_toNat (by rw [tn (by omega)]; fow), tn (by omega)]; fow)).1).symm

end

theorem InvH.frozen {s t t1 : SvmState} {R : Nat} {prog pdata hash : UInt64} {u : Unit} (hH : InvH s R t) (hR : 48 ≤ R)
    (hp : 0x400000000 ≤ prog.toNat ∧ prog.toNat + 2 ^ 24 < 2 ^ 64) (hlp : dataLen s prog ≤ 10485760)
    (hd : 0x400000000 ≤ pdata.toNat ∧ pdata.toNat + 2 ^ 24 < 2 ^ 64) (hld : dataLen s pdata ≤ 10485760)
    (hh : Pl hash 32) (h1 : checkFrozen prog pdata hash t = .ok u t1) : Frozen s prog pdata hash ∧ InvH s (R - 48) t1 := by
  obtain ⟨hh', c, tm, st⟩ := hH
  have st1 := st.1; have st2 := st.2
  obtain ⟨f, m, c', tm', sp⟩ := checkFrozen_ok ⟨by omega, st2⟩ hp
    (by rw [(High.acct hh' hp).2.2.1]; exact hlp) hd (by rw [(High.acct hh' hd).2.2.1]; exact hld) ⟨by omega, by omega⟩ h1
  exact ⟨Frozen.of_high hh' hp hlp hd hld hh f, fun x hx => (m x (Or.inr (by omega))).trans (hh' x hx),
    c'.trans c, tm'.trans tm, by omega, by omega⟩

/-- An address of the input region, by its account's place (`pX` hypotheses) and the offsets' values. -/
macro "fpl" : tactic => `(tactic| (simp only [Pl, AccountView.dataPtr, AccountView.keyPtr, AccountView.ownerPtr,
  ABI.accDataOffset, ABI.accKeyOffset, ABI.accOwnerOffset, ABI.accIsSignerOffset, ABI.accLamportsOffset,
  lState, lQuote, lBump, lDec, lQDec, lMint, lVault, lQVault, lFill, lEnd, lDeadline, lSoft, lHard, lPool, lRaised, lUsed,
  lOpened, lPaidBack, lPoolKey, lPoolBps, lProtoTok, lMintMode, lLpMode, lProto, lElfHash, lDest,
  UInt64.toNat_add, UInt64.reduceToNat]; omega))

set_option hygiene false in
/-- Reads at `t` become reads at `s` (only the stack changed between them). -/
macro "fhi" : tactic => `(tactic| repeat (first
  | rw [High.u64' hH.1 _ (by fpl)] at * | rw [High.u8' hH.1 _ (by fpl)] at * | rw [High.u32' hH.1 _ (by fpl)] at *
  | rw [High.bytes' hH.1 _ (by fpl)] at * | rw [High.key' hH.1 _ (by fpl)] at * | rw [High.keyOf' hH.1 _ (by fpl)] at *))

set_option hygiene false in
macro "fstepA" : tactic => `(tactic| first
  | (obtain ⟨_, _, h1, hn⟩ := bind_ok h
     clear h
     first
      | (guard_hyp h1 : SolanaM.require _ _ _ = _; obtain ⟨hr, e⟩ := require_ok h1; replace e := e.symm; subst e;
          clear h1)
      | (simp only [load8_apply, load64_apply, readDataU64_apply, readDataU32_apply, lamports_apply,
          dataLen_apply, isSigner_apply, heldOr0_apply, SvmStep.ok.injEq] at h1; obtain ⟨rfl, e⟩ := h1; subst e)
      | (guard_hyp h1 : (pure _ : SolanaM _) _ = _; obtain ⟨rfl, e⟩ := pure_ok h1; replace e := e.symm; subst e)
      | (guard_hyp h1 : requireKey _ _ _ _ = _; obtain ⟨e, hr⟩ := requireKey_keyOf h1; replace e := e.symm;
          subst e; clear h1)
      | (guard_hyp h1 : checkOwnedBy _ _ _ _ = _; obtain ⟨e, hr⟩ := checkOwnedBy_ok h1; replace e := e.symm;
          subst e; clear h1)
      | (guard_hyp h1 : declared _ _ = _; obtain ⟨e, hd⟩ := fdeclared_ok h1; replace e := e.symm; subst e; subst hd;
          clear h1)
      | (guard_hyp h1 : tokenKind _ _ = _; have e := (ro_tokenKind _ _ _ _ h1).symm; subst e; clear h1)
      | (guard_hyp h1 : checkTokProg _ _ _ = _; have e := (checkTokProg_ok h1).1; subst e; clear h1)
      | (guard_hyp h1 : checkCustody _ _ _ = _; obtain ⟨e, hcu⟩ := checkCustody_ok h1; replace e := e.symm; subst e;
          simp only [tokenOwner, keyAt, Custodial, word32] at hcu; clear h1)
      | (guard_hyp h1 : checkSystemProg _ _ = _; have e := (ro_sysProg _ _ _ _ h1).symm; subst e; clear h1)
      | (guard_hyp h1 : checkWsol _ _ _ _ = _; have e := (ro_wsol _ _ _ _ _ _ h1).symm; subst e; clear h1)
      | (guard_hyp h1 : clockNow _ = _; replace hH := InvH.clock hH (by omega) h1; obtain ⟨e, hH⟩ := hH;
          subst e; clear h1)
      | (guard_hyp h1 : checkFrozen _ _ _ _ = _; fhi
         replace hH := InvH.frozen hH (by omega) (by assumption) (by assumption) (by assumption) (by assumption)
           (by fpl) h1
         obtain ⟨hf, hH⟩ := hH; clear h1)
      | (guard_hyp h1 : LeanSVM.Math.mulDiv64 _ _ _ _ = _; fhi
         replace hH := InvH.mulDiv hH (by omega) h1; obtain ⟨hmd, hH⟩ := hH; clear h1)
     revert hn; intro h))

/-! ## The record written -/

/-- The machine after a Finalize writes its record (`FINALIZED`, `used`, the time, the pool's key). -/
@[irreducible] def Wr (w : SvmState) (L pool : AccountView) (used now : UInt64) : SvmState :=
  let w3 := ((w.writeU8 (L.dataPtr + lState) FINALIZED).writeU64 (L.dataPtr + lUsed) used).writeU64
    (L.dataPtr + lOpened) now
  (((w3.writeU64 (L.dataPtr + lPoolKey) (w3.readU64 pool.keyPtr)).writeU64 (L.dataPtr + lPoolKey + 8)
    (w3.readU64 (pool.keyPtr + 8))).writeU64 (L.dataPtr + lPoolKey + 16) (w3.readU64 (pool.keyPtr + 16))).writeU64
    (L.dataPtr + lPoolKey + 24) (w3.readU64 (pool.keyPtr + 24))

theorem Wr_fields (w : SvmState) (L pool : AccountView) (used now : UInt64) :
    (Wr w L pool used now).cpiHandler = w.cpiHandler ∧ (Wr w L pool used now).unixTimestamp = w.unixTimestamp ∧
    (Wr w L pool used now).stackSp = w.stackSp := by
  unfold Wr; exact ⟨rfl, rfl, rfl⟩

theorem Inv.ofWr {pid : Key} {as : List AccountView} {L' : AccountView} {s s0 w W : SvmState} {R : Nat} {L pool : AccountView}
    {used now : UInt64} (hH : InvH s R w) (hk : OwnedKept s.cpiHandler pid as) (hW : Wr w L pool used now = W) :
    Inv pid as L' s0 W R W := by
  subst hW
  obtain ⟨c, t, sp⟩ := Wr_fields w L pool used now
  exact Inv.start (by rw [c, hH.2.1]; exact hk) (by rw [StackOk, sp]; exact hH.2.2.2)

theorem writes_ok {L pool : AccountView} {used now : UInt64} {β : Type} {f : Unit → SolanaM β} {w t : SvmState}
    {b : β} (h : (storeU8 L.dataPtr lState FINALIZED >>= fun _ => storeU64 L.dataPtr lUsed used >>= fun _ =>
      storeU64 L.dataPtr lOpened now >>= fun _ => copyKey (L.dataPtr + lPoolKey) pool.keyPtr >>= f) w = .ok b t) :
    f () (Wr w L pool used now) = .ok b t := by
  obtain ⟨_, w1, hw1, h⟩ := bind_ok h; cases hw1
  obtain ⟨_, w2, hw2, h⟩ := bind_ok h; cases hw2
  obtain ⟨_, w3, hw3, h⟩ := bind_ok h; cases hw3
  obtain ⟨_, w4, hw4, h⟩ := bind_ok h; rw [copyKey_eq] at hw4; cases hw4
  unfold Wr; exact h

/-- What a successful `finalizeBegin` found on the machine `s` it was given, and what it did: the record written on
the machine but for the stack (`Wr w …`), then (SOL) the pool's share wrapped (`Inv`). -/
structure BeginOut (pid : Key) (as : List AccountView) (a : FinAccs) (p : ProtoAccs) (pool : AccountView)
    (feeKind : UInt8) (pidp : Ptr) (s : SvmState) (o : Offer) (t : SvmState) : Prop where
  own : ownerOf s a.launch = bytesAt s.mem pidp 32
  len : s.readU64 (a.launch + 80) = launchSize
  mag : s.readU64 (a.launch + 88 + 0) = launchMagic
  ann : (s.readU8 (a.launch.dataPtr + lState) == ANNOUNCED) = true
  win : ((decide (s.unixTimestamp ≥ s.readU64 (a.launch.dataPtr + lEnd)) ||
      (s.readU8 (a.launch.dataPtr + lFill) != 0 && decide (s.readU64 (a.launch.dataPtr + lRaised) ≥ s.readU64 (a.launch.dataPtr + lHard)))) &&
      decide (s.unixTimestamp < s.readU64 (a.launch.dataPtr + lDeadline)) &&
      decide (s.readU64 (a.launch.dataPtr + lRaised) ≥ s.readU64 (a.launch.dataPtr + lSoft)) &&
      s.readU64 (a.launch.dataPtr + lPaidBack) == 0) = true
  vault : keyOf s a.vault = bytesAt s.mem (a.launch.dataPtr + lVault) 32
  mint : keyOf s a.mint = bytesAt s.mem (a.launch.dataPtr + lMint) 32
  auth : (!s.readU8 (a.auth + 1) != 0) = true
  quote : (s.readU8 (a.launch.dataPtr + lQuote) == feeKind) = true
  qvault : (s.readU8 (a.launch.dataPtr + lQuote) == 0) = false →
    keyOf s a.quoteSrc = bytesAt s.mem (a.launch.dataPtr + lQVault) 32
  bps : decide (s.readU64 (a.launch.dataPtr + lPoolBps) ≤ 9500) = true
  proto : (!decide (Kit.key s (a.launch.dataPtr + lProto) = (0, 0, 0, 0))) = true →
    keyOf s p.prog = bytesAt s.mem (a.launch.dataPtr + lProto) 32 ∧
    Frozen s p.prog p.pdata (a.launch.dataPtr + lElfHash) ∧
    keyOf s p.dest = bytesAt s.mem (a.launch.dataPtr + lDest) 32 ∧
    bytesAt s.mem (p.tok + 88 + 32) 32 = bytesAt s.mem (a.launch.dataPtr + lDest) 32 ∧
    ((s.readU8 (a.launch.dataPtr + lQuote) == 0) = false →
      bytesAt s.mem (p.quote + 88 + 32) 32 = bytesAt s.mem (a.launch.dataPtr + lDest) 32)
  oquote : o.quote.toNat = if (!decide (Kit.key s (a.launch.dataPtr + lProto) = (0, 0, 0, 0))) = true then
      (if s.readU64 (a.launch.dataPtr + lRaised) < s.readU64 (a.launch.dataPtr + lHard) then
        s.readU64 (a.launch.dataPtr + lRaised) else s.readU64 (a.launch.dataPtr + lHard)).toNat *
        (s.readU64 (a.launch.dataPtr + lPoolBps)).toNat / 10000
    else ((if s.readU64 (a.launch.dataPtr + lRaised) < s.readU64 (a.launch.dataPtr + lHard) then
        s.readU64 (a.launch.dataPtr + lRaised) else s.readU64 (a.launch.dataPtr + lHard)) -
      feeOf (if s.readU64 (a.launch.dataPtr + lRaised) < s.readU64 (a.launch.dataPtr + lHard) then
        s.readU64 (a.launch.dataPtr + lRaised) else s.readU64 (a.launch.dataPtr + lHard))).toNat
  otok : o.tokens = s.readU64 (a.launch.dataPtr + lPool)
  oproto : o.proto = (if s.readU64 (a.launch.dataPtr + lRaised) < s.readU64 (a.launch.dataPtr + lHard) then
        s.readU64 (a.launch.dataPtr + lRaised) else s.readU64 (a.launch.dataPtr + lHard)) -
      feeOf (if s.readU64 (a.launch.dataPtr + lRaised) < s.readU64 (a.launch.dataPtr + lHard) then
        s.readU64 (a.launch.dataPtr + lRaised) else s.readU64 (a.launch.dataPtr + lHard)) - o.quote
  ovault : o.vault0 = s.readU64 (a.vault + 88 + 64)
  opurse : o.purse0 = if (s.readU8 (a.launch.dataPtr + lQuote) == 0) = true then s.readU64 (a.launch + 72)
    else s.readU64 (a.quoteSrc + 88 + 64)
  otre : o.treasury0 = if (s.readU8 (a.launch.dataPtr + lQuote) == 0) = true then s.readU64 (a.treasury + 72)
    else s.readU64 (a.treasury + 88 + 64)
  obuy : o.buyback0 = if (s.readU8 (a.launch.dataPtr + lQuote) == 0) = true then s.readU64 (a.buyback + 72)
    else s.readU64 (a.buyback + 88 + 64)
  optok : o.ptok0 = s.readU64 (p.tok + 88 + 64)
  opq : o.pquote0 = if (s.readU8 (a.launch.dataPtr + lQuote) == 0) = true then s.readU64 (p.dest + 72)
    else s.readU64 (p.quote + 88 + 64)
  cvault : tokenOwner s a.vault = keyOf s a.auth ∧ Custodial s a.vault
  cquote : (s.readU8 (a.launch.dataPtr + lQuote) == 0) = false →
    tokenOwner s a.quoteSrc = keyOf s a.auth ∧ Custodial s a.quoteSrc
  run : ∃ w W, InvH s (1000000 - 1000) w ∧ Inv pid as a.launch s W (1000000 - 10000) t ∧
    Wr w a.launch pool (if s.readU64 (a.launch.dataPtr + lRaised) < s.readU64 (a.launch.dataPtr + lHard) then
        s.readU64 (a.launch.dataPtr + lRaised) else s.readU64 (a.launch.dataPtr + lHard)) s.unixTimestamp = W

theorem InvH.weaken {s t : SvmState} {R R' : Nat} (hR : R' ≤ R) (h : InvH s R t) : InvH s R' t :=
  ⟨h.1, h.2.1, h.2.2.1, by have := h.2.2.2.1; omega, h.2.2.2.2⟩

section
variable {pid : Key} {as : List AccountView}

set_option maxHeartbeats 400000 in
theorem finalizeBegin_ok {a : FinAccs} {p : ProtoAccs} {pool : AccountView} {feeKind : UInt8} {pidp : Ptr} {o : Offer}
    {s t : SvmState} (hc : Ctx as s) (hsp : StackOk 1000000 s)
    (pL : 0x400000000 ≤ a.launch.toNat ∧ a.launch.toNat + 2 ^ 24 < 2 ^ 64)
    (pV : 0x400000000 ≤ a.vault.toNat ∧ a.vault.toNat + 2 ^ 24 < 2 ^ 64)
    (pM : 0x400000000 ≤ a.mint.toNat ∧ a.mint.toNat + 2 ^ 24 < 2 ^ 64)
    (pA : 0x400000000 ≤ a.auth.toNat ∧ a.auth.toNat + 2 ^ 24 < 2 ^ 64)
    (pQ : 0x400000000 ≤ a.quoteSrc.toNat ∧ a.quoteSrc.toNat + 2 ^ 24 < 2 ^ 64)
    (pT : 0x400000000 ≤ a.treasury.toNat ∧ a.treasury.toNat + 2 ^ 24 < 2 ^ 64)
    (pB : 0x400000000 ≤ a.buyback.toNat ∧ a.buyback.toNat + 2 ^ 24 < 2 ^ 64)
    (pS : 0x400000000 ≤ a.spl.toNat ∧ a.spl.toNat + 2 ^ 24 < 2 ^ 64)
    (pY : 0x400000000 ≤ a.sysProg.toNat ∧ a.sysProg.toNat + 2 ^ 24 < 2 ^ 64)
    (pPr : 0x400000000 ≤ p.prog.toNat ∧ p.prog.toNat + 2 ^ 24 < 2 ^ 64)
    (pPd : 0x400000000 ≤ p.pdata.toNat ∧ p.pdata.toNat + 2 ^ 24 < 2 ^ 64)
    (pDe : 0x400000000 ≤ p.dest.toNat ∧ p.dest.toNat + 2 ^ 24 < 2 ^ 64)
    (pTo : 0x400000000 ≤ p.tok.toNat ∧ p.tok.toNat + 2 ^ 24 < 2 ^ 64)
    (pQu : 0x400000000 ≤ p.quote.toNat ∧ p.quote.toNat + 2 ^ 24 < 2 ^ 64)
    (pPo : 0x400000000 ≤ pool.toNat ∧ pool.toNat + 2 ^ 24 < 2 ^ 64)
    (lPr : dataLen s p.prog ≤ 10485760) (lPd : dataLen s p.pdata ≤ 10485760)
    (hk : OwnedKept s.cpiHandler pid as) (hLm : a.launch ∈ as) (hAm : a.auth ∈ as)
    (h : finalizeBegin a p pool feeKind pidp s = .ok o t) : BeginOut pid as a p pool feeKind pidp s o t := by
  have hH : InvH s 1000000 s := InvH.start hsp
  unfold finalizeBegin at h
  obtain ⟨_, s1, h1, h2⟩ := bind_ok h; clear h
  obtain ⟨e, hown, hlen, hmag⟩ := checkLaunch_ok h1; subst s1; clear h1
  obtain ⟨_, s1, h1, h3⟩ := bind_ok h2; clear h2
  unfold requireState at h1
  obtain ⟨_, s2, h4, h5⟩ := bind_ok h1; rw [load8_apply] at h4; cases h4
  obtain ⟨hann, e⟩ := require_ok h5; subst s1; clear h5
  revert h3; intro h
  repeat fstepA
  fhi
  cases hq : (s.readU8 (a.launch.dataPtr + lQuote) == 0) <;>
    simp only [hq, bne, Bool.not_false, Bool.not_true, ite_true, ite_false, Bool.false_eq_true, jp_unit, jp_val] at h <;>
    (repeat fstepA) <;> fhi <;>
    cases hd : (!decide (Kit.key s (a.launch.dataPtr + lProto) = (0, 0, 0, 0))) <;>
    simp only [hd, hq, bne, Bool.not_false, Bool.not_true, ite_true, ite_false, Bool.false_eq_true, jp_unit, jp_val] at h <;>
    (repeat fstepA) <;> fhi
  all_goals
    replace h := writes_ok h
  all_goals
    generalize hW : Wr _ _ _ _ _ = W at h
    have hI := Inv.ofWr (L' := a.launch) (s0 := s) hH hk hW
    repeat (any_goals fstep)
  all_goals
    subst hpo
    refine ⟨hown, hlen, hmag, hann, (by with_reducible assumption), (by with_reducible assumption), (by with_reducible assumption), (by with_reducible assumption), (by with_reducible assumption), ?_, (by with_reducible assumption), ?_, ?_, rfl, rfl, rfl, ?_, ?_, ?_, rfl, ?_,
      (by simp only [tokenOwner, keyAt, Custodial, word32]; with_reducible assumption),
      (fun hx => by rw [hq] at hx; first | exact absurd hx (by decide) |
        (simp only [tokenOwner, keyAt, Custodial, word32]; with_reducible assumption)),
      ⟨_, _, InvH.weaken (by omega) hH, Inv.weaken (by omega) hI, hW⟩⟩
    · intro hx; rw [hq] at hx; first | exact absurd hx (by decide) | with_reducible assumption
    · intro hx; rw [hd] at hx; first | exact absurd hx (by decide) | exact ⟨(by with_reducible assumption), (by with_reducible assumption), (by with_reducible assumption), (by with_reducible assumption), fun hy => by
        rw [hq] at hy; first | exact absurd hy (by decide) | with_reducible assumption⟩
    · rw [hd]; first | rfl | exact hmd
    all_goals rw [hq]; rfl


end

end LeanLaunch.Proofs.Fin
