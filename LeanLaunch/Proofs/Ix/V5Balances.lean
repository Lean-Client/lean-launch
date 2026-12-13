import LeanLaunch.Proofs.Ix.V5Venue

/-!
# Exact LP balance changes on the CPMM LockLp path

The lock vault can already hold LP from earlier deposits. The checked increase must be
measured from its balance at instruction entry, before the launch writes or the CPI.
-/

open LeanSVM Kit LeanSVM.CPI LeanLaunch FairPresale

namespace LeanLaunch.Proofs.Fin.V5

variable {s t : SvmState} {as : List AccountView} {pid : Key} {ix len progId : UInt64}

private def StackOnly {α : Type} (m : SolanaM α) : Prop :=
  ∀ s a t, m s = .ok a t → High s t

private theorem StackOnly.bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (h : StackOnly m) (g : ∀ a, StackOnly (f a)) : StackOnly (m >>= f) := by
  intro s b t run
  obtain ⟨a, u, step, rest⟩ := bind_ok run
  exact (h _ _ _ step).trans (g a _ _ _ rest)

private theorem stack8 {p o : UInt64} {v : UInt8} (h : (p + o).toNat < 0x400000000) :
    StackOnly (storeU8 p o v) := fun _ _ _ e => by cases e; exact above_w8 _ h

private theorem stack64 {p o : UInt64} {v : UInt64} (h : (p + o).toNat + 8 ≤ 0x400000000) :
    StackOnly (storeU64 p o v) := fun _ _ _ e => by cases e; exact above_w64 _ h

private theorem stackPut {metas infos : Ptr} {i : UInt64} {acc : AccountView} {w sg : UInt8}
    (h1 : (metas + 16 * i).toNat + 16 ≤ 0x400000000) (h2 : (infos + 56 * i).toNat + 56 ≤ 0x400000000) :
    StackOnly (put metas infos i acc w sg) := by
  unfold put writeMeta writeAccountInfo
  repeat any_goals first
    | with_reducible exact stack8 (by addr)
    | with_reducible exact stack64 (by addr)
    | with_reducible refine StackOnly.bind ?_ fun _ => ?_
    | exact fun _ _ _ e => by cases e; exact fun _ _ => rfl

private theorem high_held {a : AccountView} (high : High s t)
    (placed : 0x400000000 ≤ a.toNat ∧ a.toNat + 2 ^ 24 < 2 ^ 64) : held t a = held s a := by
  unfold held FairPresale.dataLen tokenAmount word
  rw [High.u64 high (p := a + 80) (by addr) (by addr),
      High.u64 high (p := a + 88 + 64) (by addr) (by addr)]

private def Measures (vault : AccountView) (m : SolanaM UInt64) : Prop :=
  ∀ s v t, m s = .ok v t → v.toNat = held s vault

private theorem Measures.bind {vault : AccountView} {α : Type} {m : SolanaM α} {f : α → SolanaM UInt64}
    (placed : 0x400000000 ≤ vault.toNat ∧ vault.toNat + 2 ^ 24 < 2 ^ 64)
    (h : StackOnly m) (g : ∀ a, Measures vault (f a)) : Measures vault (m >>= f) := by
  intro s v t run
  obtain ⟨a, u, step, rest⟩ := bind_ok run
  exact (g a _ _ _ rest).trans (high_held (h _ _ _ step) placed)

private theorem measured {vault : AccountView} {m : SolanaM UInt64} {v : UInt64}
    (run : m s = .ok v t) (h : Measures vault m) : v.toNat = held s vault := h _ _ _ run

set_option maxHeartbeats 1800000 in
private theorem lockCall_measure
    {launch payer auth sysProg spl pool lpMint lpAcct vault0 vault1 rent ataProg lockProg lockAuth
    nftMint locked lockVault metadata metaProg dest out : AccountView} {n v : UInt64}
    (placed : 0x400000000 ≤ lockVault.toNat ∧ lockVault.toNat + 2 ^ 24 < 2 ^ 64)
    (sp : StackOk 1504 s)
    (run : cpmmLockCall launch payer auth sysProg spl pool lpMint lpAcct vault0 vault1 rent ataProg
      lockProg lockAuth nftMint locked lockVault metadata metaProg dest out n s = .ok v t) :
    v.toNat = held s lockVault := by
  unfold cpmmLockCall at run
  obtain ⟨buf, z, alloc, tail⟩ := bind_ok run
  have bound : buf.toNat + 1504 ≤ 0x200001000 := by
    simp only [stackAlloc, rawStackAlloc] at alloc
    cases alloc
    change (s.stackSp - 1504).toNat + 1504 ≤ 0x200001000
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by have := sp.1; fow))]
    have := sp.1; have := sp.2; fow
  have zsame : held z lockVault = held s lockVault := by
    simp only [stackAlloc, rawStackAlloc] at alloc
    cases alloc; rfl
  rw [← zsame]
  refine measured (vault := lockVault) tail ?_
  repeat any_goals first
    | with_reducible refine Measures.bind placed (stack64 (by addr)) fun _ => ?_
    | with_reducible refine Measures.bind placed (stack8 (by addr)) fun _ => ?_
    | with_reducible refine Measures.bind placed (stackPut (by addr) (by addr)) fun _ => ?_
  intro a x b run
  obtain ⟨_, _, g, run⟩ := bind_ok run
  rw [heldOr0_apply] at g; cases g
  obtain ⟨_, _, _, run⟩ := bind_ok run
  obtain ⟨_, _, _, run⟩ := bind_ok run
  obtain ⟨rfl, _⟩ := pure_ok run
  exact held_toNat _ _

private theorem same_amounts {L a : AccountView} {src : Ptr} {u : SvmState}
    (hc : Ctx as s) (hm : L ∈ as) (h744 : dataLen s L = 744)
    (copy : copyKey (L.dataPtr + lLpKey) src (Marked L s) = .ok () u) (ha : a ∈ as) :
    tokenAmount u a = tokenAmount s a ∧ held u a = held s a := by
  have pL := hc.placed L hm
  have pa := hc.placed a ha
  obtain ⟨_, outside, _⟩ := copyKey_ok (by
    rw [UInt64.le_iff_toNat_le]
    simp only [AccountView.dataPtr, ABI.accDataOffset, lLpKey, UInt64.toNat_add, UInt64.reduceToNat]
    omega) copy
  have low {k : UInt64} (hk : k.toNat < 160) : u.mem (a + k) = s.mem (a + k) := by
    rw [outside _ ?_]
    · exact marked_kept hc hm h744 ha (by omega) (fun _ => by omega)
    unfold Outside32
    rw [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
    simp only [AccountView.dataPtr, ABI.accDataOffset, lLpKey, UInt64.toNat_add, UInt64.reduceToNat]
    by_cases e : a = L
    · subst e; omega
    · have := hc.apart a ha L hm e; omega
  have w : ∀ o : UInt64, o.toNat + 8 ≤ 160 → u.readU64 (a + o) = s.readU64 (a + o) := fun o ho =>
    readU64_congr fun k hk => by
      have := UInt64.lt_iff_toNat_lt.mp hk
      rw [entry_add]; exact low (by rw [Kit.add_toNat (by fow)]; fow)
  unfold held FairPresale.dataLen tokenAmount word
  rw [UInt64.add_assoc, w (88 + 64) (by decide), w 80 (by decide)]
  exact ⟨rfl, rfl⟩

private theorem send_measure {a : FinAccs} {l : LpAccs} {lp mint : AccountView} {n base : UInt64}
    (h : sendLp a l lp mint s = .ok (n,base) t) :
    n.toNat = tokenAmount s lp ∧ base.toNat = tokenAmount s l.out := by
  unfold sendLp at h
  obtain ⟨_, z, g, h⟩ := bind_ok h
  obtain ⟨e, _⟩ := checkOut_ok g; subst z
  obtain ⟨_, z, g, h⟩ := bind_ok h
  obtain ⟨e, _⟩ := requireKey_keyOf g; subst z
  obtain ⟨_, _, g, h⟩ := bind_ok h
  rw [readDataU64_apply] at g; cases g
  obtain ⟨_, z, g, h⟩ := bind_ok h
  obtain ⟨_, e⟩ := require_ok g; subst z
  obtain ⟨_, _, g, h⟩ := bind_ok h
  rw [readDataU64_apply] at g; cases g
  obtain ⟨_, _, _, h⟩ := bind_ok h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  obtain ⟨e, _⟩ := pure_ok h
  cases e
  exact ⟨rfl, rfl⟩

set_option maxHeartbeats 1000000 in
/-- A valid CPMM launch chooses permanent lock or unlocked transfer. Announce rejects
the burn mode, but LockLp itself does not recheck this field when reading the record. -/
theorem lockParsed_lp {net : Net} (hl : Laid s pid as ix len progId) (hk : OwnedKept s.cpiHandler pid as)
    (h : lockLpParsed net as ix len progId s = .ok () t) (valid : byte s (acc as 0) lLpLock ≠ 2) :
    F7cpmm.Body adapter (keyBytes net.venueProg) (keyBytes net.lockProg) (keyBytes net.lockAuth)
      (lpOf net.venue) pid s t as := by
  have D := lockParsed_frame hl hk h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, empty, _⟩ := lockLpParsed_result hl h
  unfold lockLpParsed at h
  split at h
  next hv =>
    obtain ⟨_, z, hr, h⟩ := bind_ok h
    obtain ⟨g, e⟩ := require_ok hr; subst z
    simp only [Bool.and_eq_true, beq_iff_eq] at g
    obtain ⟨_, z, hr, h⟩ := bind_ok h
    obtain ⟨e, venue⟩ := requireKeyIs_ok hr; subst z
    obtain ⟨_, z, hr, h⟩ := bind_ok h
    obtain ⟨e, locker⟩ := requireKeyIs_ok hr; subst z
    obtain ⟨_, z, hr, h⟩ := bind_ok h
    obtain ⟨e, auth⟩ := requireKeyIs_ok hr; subst z
    obtain ⟨_, z, hr, h⟩ := bind_ok h
    obtain ⟨e, _⟩ := requireKeyIs_ok hr; subst z
    have n := len_eq g.1 hl.count
    have M : ∀ {i}, i < 22 → acc as i ∈ as := fun {_} hi => acc_mem (by rwa [n])
    have K := fun {i} (hi : i < 22) => D.keyOf (M hi)
    have hc := Fin.Laid.ctx hl
    have h744 : dataLen s (acc as 0) = 744 := by unfold dataLen; rw [D.launch.2.1]; rfl
    have e : net.venue = 2 := eq_of_beq hv
    rw [e]
    refine ⟨fun l hm h hn hf => absurd ((D.state hm h).symm.trans hf) hn, ?_, ?_⟩
    case refine_2 =>
      intro l hm h ne _
      have eq := D.flag hm h
      by_cases same : l = acc as 0
      · subst l; exact absurd D.before ne
      rw [ite_eq_right same] at eq; exact eq
    intro l hm launch _ zero ne
    have same : l = acc as 0 := by
      apply Classical.byContradiction
      intro different
      have eq := D.flag hm launch
      rw [ite_eq_right different] at eq
      exact absurd (eq.trans zero) ne
    subst l
    obtain ⟨pool, owner, mint, lp, holder, unsigned, pos, src, u, copy, branch⟩ := lockLp_trace h
    dsimp only at branch copy
    have sp : u.stackSp = s.stackSp := by rw [copyKey_eq] at copy; cases copy; rfl
    have dst : keyAt t (acc as 0) lLpDest = keyAt s (acc as 0) lLpDest :=
      D.kdL.keyAt (o := lLpDest) (fun k hk => by simp [NotW,lLpDest]; omega) (by decide)
    have mode : t.readU8 ((acc as 0).dataPtr + lLpLock) = byte s (acc as 0) lLpLock :=
      D.kdL.byte (o := lLpLock) (by decide)
    refine ⟨acc as 4, M (by decide), acc as 5, M (by decide), acc as 6, M (by decide), acc as 2, M (by decide),
      pool, owner.trans venue, mint, lp, holder, unsigned, pos, empty, ?_, ?_⟩
    · intro lock
      change byte s (acc as 0) lLpLock = 0 at lock
      rw [ite_eq_left lock] at branch
      obtain ⟨base, call, checks⟩ := branch
      have start := lockCall_measure (hc.placed _ (M (i := 19) (by decide))) (by unfold StackOk; rw [sp, hl.stack]; decide) call
      have old := (same_amounts hc D.memL h744 copy (M (i := 19) (by decide))).2
      obtain ⟨_, _, _, who, qty, pl, nft, m, _, vm, va, gain, _, _, out, one⟩ := cpmmLocked_ok checks
      refine ⟨acc as 18, M (by decide), acc as 19, M (by decide), acc as 14, M (by decide),
        who.trans ((K (i := 15) (by decide)).trans locker), congrArg UInt64.toNat qty,
        pl.trans (K (i := 4) (by decide)), m.trans (K (i := 5) (by decide)), vm.trans (K (i := 5) (by decide)),
        va.trans ((K (i := 16) (by decide)).trans auth), ?_, out.2.2.1.trans dst,
        out.2.2.2.trans nft.symm, one⟩
      rw [start, old] at gain; exact gain
    · intro send
      change byte s (acc as 0) lLpLock ≠ 0 at send
      rw [ite_eq_right send] at branch
      obtain ⟨amount, base, call, checks⟩ := branch
      obtain ⟨src0, out0⟩ := send_measure call
      have source := (same_amounts hc D.memL h744 copy (M (i := 6) (by decide))).1
      have target := (same_amounts hc D.memL h744 copy (M (i := 14) (by decide))).1
      obtain ⟨_, _, _, _, _, _, _, post⟩ := lpEnd_ok checks
      rw [ite_eq_right (fun e => valid (mode.symm.trans e))] at post
      obtain ⟨dest, _, gain, _⟩ := post
      refine ⟨acc as 14, M (by decide), dest.2.2.1.trans dst, dest.2.2.2.trans (K (i := 5) (by decide)), ?_⟩
      exact gain.trans (by rw [out0.trans target, src0.trans source])
  next => cases h

end LeanLaunch.Proofs.Fin.V5
