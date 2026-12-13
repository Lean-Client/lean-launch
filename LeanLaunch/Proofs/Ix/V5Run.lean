import LeanLaunch.Proofs.Ix.V5Lock

/-!
# Standard properties on the full v5 dispatch

Neither Finalize nor LockLp is filtered out. The two instructions share a frame for
other launches and receipts. LockLp additionally preserves the state and amount used,
and moves its own LP completion flag from zero to one.
-/

open LeanSVM Kit LeanSVM.CPI LeanLaunch FairPresale
open LeanLaunch.Proofs.Claims (Kd Kd.word Kd.byte Kd.keyAt ite_fin)

namespace LeanLaunch.Proofs.Fin.V5

variable {pid : Key} {as : List AccountView} {s t : SvmState} {ix len progId : UInt64}
  {net : Net} {L : AccountView}

/-- LockLp writes just one byte before the LP-key copy. -/
theorem marked_kept (hc : Ctx as s) (hLm : L ∈ as) (hlen : dataLen s L = 744)
    {a : AccountView} (ha : a ∈ as) {k : UInt64}
    (hk : k.toNat < 88 + 10240 + dataLen s a) (hkL : a = L → k.toNat < 796) :
    (Marked L s).mem (a + k) = s.mem (a + k) := by
  have pa := hc.placed a ha
  have pL := hc.placed L hLm
  apply mem_w8
  have := hc.len a ha
  simp only [AccountView.dataPtr, ABI.accDataOffset, lLpDone, UInt64.toNat_add, UInt64.reduceToNat]
  by_cases e : a = L
  · subst e; have := hkL rfl; omega
  · have := hc.apart a ha L hLm e; omega

structure Locked (pid : Key) (as : List AccountView) (s t : SvmState) (L : AccountView) : Prop
    extends Shared pid as s t L where
  fin : byte s L lState = FINALIZED
  before : byte s L lLpDone = 0
  done : byte t L lLpDone = 1
  used : usedRec adapter t L = usedRec adapter s L
  bal : lamports s L ≤ lamports t L

theorem locked (hl : Laid s pid as ix len progId) (hLm : L ∈ as)
    (launch : IsLaunch adapter pid s L) (fin : byte s L lState = FINALIZED) (before : byte s L lLpDone = 0)
    (h : LockRun pid as L s t) : Locked pid as s t L := by
  obtain ⟨src, u, copy, kept⟩ := h
  have hc := Fin.Laid.ctx hl
  have hlen : s.readU64 (L + 80) = 744 := launch.2.1
  have h744 : dataLen s L = 744 := by unfold dataLen; rw [hlen]; rfl
  have F := (Prefix.copy (pid := pid) hc hLm h744 copy).trans (Fr.of_keptOwned hc kept).prefix
  have E := fun {a} (ha : a ∈ as) {k} hk hkL => marked_kept hc hLm h744 ha (k := k) hk hkL
  have G : Glob pid as L s t := by
    refine glob_core hc hLm launch.1 hlen F (fun {_} ha {_} hk hkL => E ha hk (fun e => by have := hkL e; omega)) ?_
    intro i hi _
    rw [entry_add]
    exact E hLm (by rw [Kit.add_toNat (by fow)]; fow) (fun _ => by rw [Kit.add_toNat (by fow)]; fow)
  have own : ownerOf (Marked L s) L = pid := by
    rw [← launch.1]
    exact bytesAt_congr fun i hi => by
      rw [entry_add]
      exact E hLm (by rw [Kit.add_toNat (by rw [tn (by omega)]; fow), tn (by omega)]; fow)
        (fun _ => by rw [Kit.add_toNat (by rw [tn (by omega)]; fow), tn (by omega)]; fow)
  have l : (Marked L s).readU64 (L + 80) = 744 := by
    rw [← hlen]
    exact readU64_congr fun k hk => by
      have := UInt64.lt_iff_toNat_lt.mp hk
      rw [entry_add]; exact E hLm (by rw [Kit.add_toNat (by fow)]; fow) (fun _ => by rw [Kit.add_toNat (by fow)]; fow)
  have stay : Kd (Marked L s) t L (fun i => i < 712) := fun i hi =>
    ((F L hLm).1 own).2.2.1 i (by rw [l]; exact UInt64.lt_iff_toNat_lt.mpr (by fow)) (Or.inl (by omega)) (fun _ => hi)
  have kd : Kd s t L (fun i => i < 708) := fun i hi => by
    rw [stay i (by change i.toNat < 712; omega), entry_add]
    exact E hLm (by rw [Kit.add_toNat (by fow)]; fow) (fun _ => by rw [Kit.add_toNat (by fow)]; fow)
  refine
    { memL := hLm, placedL := (hc.placed L hLm).2, launch := launch, distinct := hl.distinct, glob := G,
      fin' := (kd.byte (o := lState) (by decide)).trans fin, fin := fin, before := before,
      done := (stay.byte (o := lLpDone) (by decide)).trans (mem_writeU8_self _ _ _),
      used := kd.word (o := lUsed) (fun k hk => by simp [lUsed]; omega) (by decide), bal := ?_ }
  obtain ⟨_, unchanged, _⟩ := copyKey_ok (by
    have := hc.placed L hLm
    rw [UInt64.le_iff_toNat_le]
    simp only [AccountView.dataPtr, ABI.accDataOffset, lLpKey, UInt64.toNat_add, UInt64.reduceToNat]
    omega) copy
  have outside {k : UInt64} (hk : k.toNat < 88) : u.mem (L + k) = s.mem (L + k) := by
    rw [unchanged _ (Or.inl (by
      have := hc.placed L hLm
      rw [UInt64.lt_iff_toNat_lt]
      simp only [AccountView.dataPtr, ABI.accDataOffset, lLpKey, UInt64.toNat_add, UInt64.reduceToNat]
      omega))]
    exact E hLm (by omega) (fun _ => by omega)
  have ownU : ownerOf u L = ownerOf s L := bytesAt_congr fun i hi => by
    rw [entry_add]; exact outside (by rw [Kit.add_toNat (by rw [tn (by omega)]; fow), tn (by omega)]; fow)
  have money : u.readU64 (L + 72) = s.readU64 (L + 72) := readU64_congr fun k hk => by
    have := UInt64.lt_iff_toNat_lt.mp hk
    rw [entry_add]; exact outside (by rw [Kit.add_toNat (by fow)]; fow)
  unfold lamports
  rw [← money]
  exact ((kept L hLm).1 (ownU.trans launch.1)).2.2.2

theorem lockParsed_frame (hl : Laid s pid as ix len progId) (hk : OwnedKept s.cpiHandler pid as)
    (h : lockLpParsed net as ix len progId s = .ok () t) : Locked pid as s t (acc as 0) := by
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
    obtain ⟨e, metadata⟩ := requireKeyIs_ok hr; subst z
    obtain ⟨isLaunch, state, v, flag⟩ := lockLp_state h
    rw [hl.program] at isLaunch
    have n := len_eq g.1 hl.count
    exact locked hl (acc_mem (show 0 < as.length by rw [n]; decide)) isLaunch state flag (lockLp_writes hl hk h)
  next => cases h

/-- No launch finalizes during LockLp. -/
theorem Locked.state (D : Locked pid as s t L) {l : AccountView} (hl : l ∈ as) (h : IsLaunch adapter pid s l) :
    byte t l adapter.stateAt = byte s l adapter.stateAt := by
  by_cases e : l = L
  · subst e; exact D.fin'.trans D.fin.symm
  · exact D.stateO hl h e

theorem Locked.used_all (D : Locked pid as s t L) {l : AccountView} (hl : l ∈ as) (h : IsLaunch adapter pid s l) :
    usedRec adapter t l = usedRec adapter s l := by
  by_cases e : l = L
  · subst e; exact D.used
  · exact D.wordO hl h e (o := lUsed) (by decide)

theorem Locked.flag (D : Locked pid as s t L) {l : AccountView} (hl : l ∈ as) (h : IsLaunch adapter pid s l) :
    byte t l lLpDone = if l = L then 1 else byte s l lLpDone := by
  split
  · subst l; exact D.done
  · exact (D.other hl h ‹_›).2.1.byte (by decide)

/-- A second successful LockLp cannot immediately follow this one for the same account. -/
theorem Locked.no_repeat (D : Locked pid as s t L) {as' : List AccountView} {u : SvmState}
    (D' : Locked pid as' t u L) : False :=
  absurd (D.done.symm.trans D'.before) (by decide)

/-- These twelve standard properties apply to every successful dispatch, including opcodes 4 and 11. -/
structure Verified (net : Net) (pid : Key) (s t : SvmState) (as : List AccountView) : Prop where
  f1 : F1.Body (consts net) adapter pid s t as
  f3 : F3.Body adapter pid s t as
  f4 : F4.Body (consts net) adapter pid s t as
  f5 : F5.Body (consts net) adapter pid s t as
  f6 : F6.Body (consts net) adapter (keyBytes net.venueProg) (vaOf net.venue) (vbOf net.venue) pid s t as
  f8a : F8a.Body adapter pid s t as
  f8b : F8b.Body adapter pid s t as
  f10 : F10.Body adapter pid s t as
  f12 : F12.Body adapter pid s t as
  f8f : F8f.Body adapter pid s t as
  h2 : H2.Body adapter pid s t as
  f8h : F8h.Body adapter pid s t as

theorem Locked.verified (D : Locked pid as s t L) : Verified net pid s t as := by
  have noFin : ∀ l ∈ as, IsLaunch adapter pid s l → ¬ Finalized adapter s l → Finalized adapter t l → False :=
    fun _ hl h hn hf => hn ((D.state hl h).symm.trans hf)
  refine ⟨D.f1 _, D.f3, fun l hl h hn hf => (noFin l hl h hn hf).elim, D.f5 _,
    fun l hl h hn hf => (noFin l hl h hn hf).elim, ?_, D.f8b_of (fun _ hl h _ => D.used_all hl h),
    D.f10, D.f12, fun l hl h hn hf => (noFin l hl h hn hf).elim, ?_, ?_⟩
  · intro l hl h _
    have hF : Finalized adapter t l ↔ Finalized adapter s l := by unfold Finalized; rw [D.state hl h]
    have owed : owedOf adapter t l = owedOf adapter s l := by
      unfold owedOf; rw [D.raisedO hl h, D.paidO hl h, ite_fin hF (D.used_all hl h)]
    have bal : lamports s l ≤ lamports t l := by
      by_cases e : l = L
      · subst e; exact D.bal
      · exact (D.other hl h e).2.2
    exact ⟨fun _ => by omega, fun _ he => absurd owed he⟩
  · intro l hl h _ _ hch
    rcases hch with hs | hc | ht
    · exact absurd (D.state hl h) hs
    · exact absurd (D.word hl h (o := lClaimed) (fun k hk => by nwt) (by decide)) hc
    · exact absurd (D.word hl h (o := lTeamClaimed) (fun k hk => by nwt) (by decide)) ht
  · intro l hl hy _ hpre
    have h := D.launch_of hl hy
    have e : hardOf adapter t l = hardOf adapter s l :=
      D.word hl h (o := lHard) (fun k hk => by nwt) (by decide)
    rw [D.raisedO hl h, e]; exact hpre h

/-- The opcode 11 result refers to the same initial account list and the final state of the dispatcher. -/
theorem dispatch_lock (hl : Laid s pid as ix len progId) (hk : OwnedKept s.cpiHandler pid as)
    (run : dispatch net as ix len progId s = .ok () t) (op : s.readU8 (ix + 0) = 11) :
    Locked pid as s t (acc as 0) := by
  have h := run
  unfold dispatch at h
  obtain ⟨u, z, hr, h⟩ := bind_ok h
  obtain ⟨hlen, e⟩ := require_ok hr; subst z; cases u
  rw [Claims.bind_of (load8_apply _ _ _)] at h
  have h := req_then h
  rw [op] at h
  exact lockParsed_frame hl hk h

theorem dispatch_verified (venue : KnownVenue net) (h : Run (dispatch net) pid s t as) : Verified net pid s t as := by
  obtain ⟨ix, len, progId, hl, hk, run⟩ := h
  have result := dispatch_result hl hk run
  unfold Result at result
  split at result
  · obtain ⟨_, h1, h3, h4, h5, h6, ha, hb, h10, h12, hf, h2, _, hh⟩ := finalize_slots venue hl hk result
    exact ⟨h1, h3, h4, h5, h6, ha, hb, h10, h12, hf, h2, hh⟩
  split at result
  next op => exact (dispatch_lock hl hk run (eq_of_beq op)).verified
  next =>
    obtain ⟨h1, h3, h4, h5, h6, _, _, _, ha, hb, h10, h12, hf, _, h2, _, hh⟩ := result
    exact ⟨h1, h3, h4, h5, h6, ha, hb, h10, h12, hf, h2, hh⟩

/-- The six named builds require no additional venue hypothesis. -/
theorem ammMain_verified : ∀ pid s t as, Run (dispatch ammMain) pid s t as → Verified ammMain pid s t as :=
  fun _ _ _ _ => dispatch_verified (.inl rfl)
theorem cpmmMain_verified : ∀ pid s t as, Run (dispatch cpmmMain) pid s t as → Verified cpmmMain pid s t as :=
  fun _ _ _ _ => dispatch_verified (.inr (.inl rfl))
theorem dammMain_verified : ∀ pid s t as, Run (dispatch dammMain) pid s t as → Verified dammMain pid s t as :=
  fun _ _ _ _ => dispatch_verified (.inr (.inr rfl))
theorem ammDev_verified : ∀ pid s t as, Run (dispatch ammDev) pid s t as → Verified ammDev pid s t as :=
  fun _ _ _ _ => dispatch_verified (.inl rfl)
theorem cpmmDev_verified : ∀ pid s t as, Run (dispatch cpmmDev) pid s t as → Verified cpmmDev pid s t as :=
  fun _ _ _ _ => dispatch_verified (.inr (.inl rfl))
theorem dammDev_verified : ∀ pid s t as, Run (dispatch dammDev) pid s t as → Verified dammDev pid s t as :=
  fun _ _ _ _ => dispatch_verified (.inr (.inr rfl))

end LeanLaunch.Proofs.Fin.V5
