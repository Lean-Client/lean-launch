import LeanLaunch.Proofs.Ix.V5Record
import LeanLaunch.Proofs.Ix.ClaimsStep

/-! Refund and Claim (SOL, USDC): every slot's body of every run (`AllSlots`). Each instruction is stepped through to
`Done` (ClaimsStep.lean), with what it measures; the slots follow (ClaimsSlots.lean). -/

open LeanSVM Kit LeanSVM.CPI LeanLaunch FairPresale

namespace LeanLaunch.Proofs

namespace Claims

variable {s : SvmState} {pid : Key} {as : List AccountView} {ix len pidp : UInt64}

/-! ## Reads and checks -/

theorem acc_mem {i : Nat} (h : i < as.length) : acc as i ∈ as := by
  unfold acc; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]; exact List.getElem_mem h

/-- Memory unchanged from the input region up. -/
abbrev Hi (t t' : SvmState) : Prop := ∀ x : UInt64, 0x400000000 ≤ x.toNat → t'.mem x = t.mem x

theorem Hi.read64 {t t' : SvmState} (h : Hi t t') (hl : Laid s pid as ix len pidp) {a : AccountView} (ha : a ∈ as)
    {o : UInt64} (ho : o.toNat < 2 ^ 20) : t'.readU64 (a + o) = t.readU64 (a + o) := by
  have f := fits hl ha
  exact readU64_congr fun k hk => by
    have := UInt64.lt_iff_toNat_lt.mp hk; simp at this
    exact h _ (by rw [toNat_add_small (by rw [toNat_add_small (by omega)]; omega), toNat_add_small (by omega)]; omega)

theorem Hi.word {t t' : SvmState} (h : Hi t t') (hl : Laid s pid as ix len pidp) {a : AccountView} (ha : a ∈ as)
    {o : UInt64} (ho : o.toNat < 2 ^ 19) : word t' a o = word t a o := by
  unfold FairPresale.word; rw [UInt64.add_assoc, h.read64 hl ha (by rw [toNat_add_small (by simp; omega)]; simp; omega)]

theorem Hi.byte {t t' : SvmState} (h : Hi t t') (hl : Laid s pid as ix len pidp) {a : AccountView} (ha : a ∈ as)
    {o : UInt64} (ho : o.toNat < 2 ^ 19) : byte t' a o = byte t a o := by
  have f := fits hl ha
  exact h _ (by rw [toNat_add_small (by rw [toNat_add_small (by simp; omega)]; simp; omega),
    toNat_add_small (by simp; omega)]; simp; omega)

theorem checkLaunch_ok {L : AccountView} {pidp : Ptr} {s s1 : SvmState} {u : Unit} {pid : Key}
    (hp : bytesAt s.mem pidp 32 = pid) (h : checkLaunch L pidp s = .ok u s1) :
    s1 = s ∧ IsLaunch adapter pid s L := by
  unfold checkLaunch at h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h; obtain ⟨-, e⟩ := requireWritable_ok h2; rw [e] at h
  obtain ⟨_, s3, h3, h⟩ := bind_ok h; obtain ⟨e, ho⟩ := requireOwner_pid h3 hp; rw [e] at h
  obtain ⟨_, s4, h4, h⟩ := bind_ok h; obtain ⟨rfl, rfl⟩ := ok_inj h4
  obtain ⟨_, s5, h5, h⟩ := bind_ok h; obtain ⟨c1, e⟩ := require_ok h5; rw [e] at h
  obtain ⟨_, s6, h6, h⟩ := bind_ok h; obtain ⟨rfl, rfl⟩ := ok_inj h6
  obtain ⟨c2, e⟩ := require_ok h
  have c1' : s.readU64 (L + ABI.accDataLenOffset) = launchSize := by simpa using c1
  have c2' : s.readU64 (L + ABI.accDataOffset) = launchMagic := by simpa using c2
  exact ⟨e, ho, c1', c2'⟩

theorem checkReceipt_ok {R L O : AccountView} {pidp : Ptr} {s s1 : SvmState} {u : Unit} {pid : Key}
    (hp : bytesAt s.mem pidp 32 = pid) (h : checkReceipt R L O pidp s = .ok u s1) :
    s1 = s ∧ IsReceipt adapter pid s R ∧ keyAt s R rLaunch = keyOf s L ∧ keyAt s R rOwner = keyOf s O := by
  unfold checkReceipt checkReceiptAccount at h
  obtain ⟨_, u1, g1, k1⟩ := bind_ok h
  obtain ⟨_, u2, g2, k2⟩ := bind_ok g1; obtain ⟨-, e2⟩ := requireWritable_ok g2; subst u2
  obtain ⟨_, u3, g3, k3⟩ := bind_ok k2; obtain ⟨e3, ho⟩ := requireOwner_pid g3 hp; subst u3
  obtain ⟨_, u4, g4, k4⟩ := bind_ok k3; obtain ⟨rfl, e4⟩ := ok_inj g4; subst u4
  obtain ⟨c1, e5⟩ := require_ok k4; subst u1
  obtain ⟨_, u6, g6, k6⟩ := bind_ok k1; obtain ⟨rfl, e6⟩ := ok_inj g6; subst u6
  obtain ⟨_, u7, g7, k7⟩ := bind_ok k6; obtain ⟨c2, e7⟩ := require_ok g7; subst u7
  obtain ⟨_, u8, g8, k8⟩ := bind_ok k7; obtain ⟨e8, kl⟩ := requireKey_keyOf g8; subst u8
  obtain ⟨e9, ko⟩ := requireKey_keyOf k8
  have c1' : s.readU64 (R + ABI.accDataLenOffset) = receiptSize := by simpa using c1
  have c2' : s.readU64 (R + ABI.accDataOffset) = receiptMagic := by simpa using c2
  exact ⟨e9, ⟨ho, c1', c2'⟩, kl.symm, ko.symm⟩

theorem requireQuote_ok {L : AccountView} {q : UInt8} {s s1 : SvmState} {u : Unit}
    (h : requireQuote (AccountView.dataPtr L) q s = .ok u s1) : s1 = s ∧ byte s L lQuote = q := by
  unfold requireQuote at h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h; obtain ⟨rfl, rfl⟩ := ok_inj h2
  obtain ⟨c, e⟩ := require_ok h
  have c' : s.readU8 (L.dataPtr + lQuote) = q := by simpa using c
  exact ⟨e, c'⟩

theorem requireState_ok {L : AccountView} {st : UInt8} {s s1 : SvmState} {u : Unit}
    (h : requireState (AccountView.dataPtr L) st s = .ok u s1) : s1 = s ∧ byte s L lState = st := by
  unfold requireState at h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h; obtain ⟨rfl, rfl⟩ := ok_inj h2
  obtain ⟨c, e⟩ := require_ok h
  have c' : s.readU8 (L.dataPtr + lState) = st := by simpa using c
  exact ⟨e, c'⟩

theorem checkOwnedBy_ok {a : AccountView} {owner : Ptr} {err : UInt64} {s s1 : SvmState} {u : Unit}
    (h : checkOwnedBy a owner err s = .ok u s1) : s1 = s ∧ tokenOwner s a = bytesAt s.mem owner 32 := by
  unfold checkOwnedBy at h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h; obtain ⟨rfl, rfl⟩ := ok_inj h2
  obtain ⟨_, s3, h3, h⟩ := bind_ok h; obtain ⟨-, e⟩ := require_ok h3; rw [e] at h
  obtain ⟨_, s4, h4, h⟩ := bind_ok h; rw [pubkeyEq_eq] at h4; obtain ⟨rfl, rfl⟩ := ok_inj h4
  obtain ⟨c2, e⟩ := require_ok h
  have c2' : key s (a.dataPtr + 32) = key s owner := by simpa using c2
  exact ⟨e, key_eq_iff.mp c2'⟩

theorem requireBalance_ok {a : AccountView} {want : UInt64} {s s1 : SvmState} {u : Unit}
    (h : requireBalance a want s = .ok u s1) : s1 = s ∧ tokenAmount s a = want.toNat := by
  unfold requireBalance at h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h; rw [readDataU64_apply] at h2; obtain ⟨rfl, rfl⟩ := ok_inj h2
  obtain ⟨c, e⟩ := require_ok h
  exact ⟨e, by rw [show want = _ from (by simpa using c : s.readU64 (a + 88 + 64) = want).symm]; rfl⟩

theorem requireLamports_ok {a : AccountView} {want : UInt64} {s s1 : SvmState} {u : Unit}
    (h : requireLamports a want s = .ok u s1) : s1 = s ∧ lamports s a = want.toNat := by
  unfold requireLamports at h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h; rw [lamports_apply] at h2; obtain ⟨rfl, rfl⟩ := ok_inj h2
  obtain ⟨c, e⟩ := require_ok h
  exact ⟨e, by rw [show want = _ from (by simpa using c : s.readU64 (a + 72) = want).symm]; rfl⟩

theorem refundable_eq (L : AccountView) (now : UInt64) (t : SvmState) :
    refundable (AccountView.dataPtr L) now t = .ok (!(t.mem (L + 88 + 11) == FINALIZED) &&
      ((now ≥ t.readU64 (L + 88 + 192) && t.readU64 (L + 88 + 256) < t.readU64 (L + 88 + 208)) ||
        now ≥ t.readU64 (L + 88 + 200))) t := rfl

/-- What a refund checks: its launch, of the quote `q`, refundable now, and an open receipt of it. -/
structure RefundChecked (pid : Key) (s s1 : SvmState) (L R O : AccountView) (q : UInt8) (amount : UInt64) : Prop where
  hi : Hi s s1
  handler : s1.cpiHandler = s.cpiHandler
  sp : s1.stackSp.toNat + 40 ≥ s.stackSp.toNat
  sp2 : s1.stackSp.toNat ≤ s.stackSp.toNat
  launch : IsLaunch adapter pid s L
  quote : byte s L lQuote = q
  receipt : ReceiptOf adapter pid s L R
  owner : keyAt s R rOwner = keyOf s O
  notFin : ¬ Finalized adapter s L
  amount : amount.toNat = word s R rAmount

theorem refundChecks_ok (hl : Laid s pid as ix len pidp) {L R O : AccountView} (hLm : L ∈ as) (hR : R ∈ as) {q : UInt8}
    {amount : UInt64} {s1 : SvmState} (h : refundChecks L R O pidp q s = .ok amount s1) :
    RefundChecked pid s s1 L R O q amount := by
  unfold refundChecks at h
  obtain ⟨_, t1, g1, k1⟩ := bind_ok h; obtain ⟨e1, hL⟩ := checkLaunch_ok hl.program g1; subst t1
  obtain ⟨_, t2, g2, k2⟩ := bind_ok k1; obtain ⟨e2, hq⟩ := requireQuote_ok g2; subst t2
  obtain ⟨_, t3, g3, k3⟩ := bind_ok k2; obtain ⟨e3, hr, hk1, hk2⟩ := checkReceipt_ok hl.program g3; subst t3
  obtain ⟨now, t4, g4, k4⟩ := bind_ok k3
  obtain ⟨rfl, hm, hc, -, hsp1, hsp2⟩ := clockNow_ok ⟨by rw [hl.stack]; decide, by rw [hl.stack]; decide⟩ g4
  obtain ⟨b, t5, g5, k5⟩ := bind_ok k4; rw [refundable_eq] at g5; obtain ⟨rfl, e5⟩ := ok_inj g5; subst t5
  obtain ⟨_, t6, g6, k6⟩ := bind_ok k5; obtain ⟨c, e6⟩ := require_ok g6; subst t6
  rw [readDataU64_apply] at k6; obtain ⟨rfl, rfl⟩ := ok_inj k6
  have hi : Hi s t4 := fun x hx => hm x (by omega)
  have fin : ¬ Finalized adapter s L := fun hf => by
    have e : t4.mem (L + 88 + 11) = FINALIZED := (hi.byte hl hLm (o := 11) (by decide)).trans hf
    simp [e] at c
  refine ⟨hi, hc, by omega, UInt64.le_iff_toNat_le.mp hsp1, hL, hq, ⟨hr, hk1⟩, hk2, fin, ?_⟩
  show (t4.readU64 (R + 88 + 72)).toNat = (s.readU64 (R + 88 + 72)).toNat
  rw [UInt64.add_assoc, hi.read64 hl hR (by decide)]

theorem Hi.keyOf {t t' : SvmState} (h : Hi t t') (hl : Laid s pid as ix len pidp) {a : AccountView} (ha : a ∈ as) :
    FairPresale.keyOf t' a = FairPresale.keyOf t a := by
  have f := fits hl ha
  exact bytesAt_congr fun i hi => h _ (by
    rw [toNat_add_small (by rw [toNat_add_small (by simp; omega)]; simp; omega), toNat_add_small (by simp; omega)]
    simp; omega)

theorem Hi.keyAt {t t' : SvmState} (h : Hi t t') (hl : Laid s pid as ix len pidp) {a : AccountView} (ha : a ∈ as)
    {o : UInt64} (ho : o.toNat < 2 ^ 19) : FairPresale.keyAt t' a o = FairPresale.keyAt t a o := by
  have f := fits hl ha
  exact bytesAt_congr fun i hi => h _ (by
    have e1 : (a + 88).toNat = a.toNat + 88 := toNat_add_small (by simp; omega)
    have e2 : (a + 88 + o).toNat = a.toNat + 88 + o.toNat := by rw [toNat_add_small (by omega), e1]
    rw [toNat_add_small (by rw [e2]; simp; omega), e2]; simp; omega)

/-- The settle's counters, in the words of the machine before the run. -/
theorem Settled.base {L R : AccountView} {t t2 : SvmState} {tok back : UInt64} (hl : Laid s pid as ix len pidp)
    (hL : L ∈ as) (hi : Hi s t) (st : Settled s as L R t t2 tok back) :
    word t2 L lClaimed = word s L lClaimed + tok.toNat ∧ word t2 L lPaidBack = word s L lPaidBack + back.toNat ∧
    word s L lPaidBack + back.toNat ≤
      raisedOf adapter s L - (if Finalized adapter s L then usedRec adapter s L else 0) ∧
    (tok.toNat ≠ 0 → word s L lClaimed + tok.toNat ≤ word s L lPresale) := by
  have w : ∀ o : UInt64, o.toNat < 2 ^ 19 → word t L o = word s L o := fun o ho => hi.word hl hL ho
  have b : byte t L lState = byte s L lState := hi.byte hl hL (by decide)
  have c := st.claimed; have p := st.paid; have cap := st.cap; have ct := st.capTok
  rw [w _ (by decide)] at c p
  rw [w _ (by decide), w _ (by decide), w _ (by decide), b] at cap
  refine ⟨c, p, cap, fun h0 => ?_⟩
  have := ct (fun e => h0 (by rw [e]; rfl))
  rwa [w _ (by decide), w _ (by decide)] at this

theorem owedTo_refund {L R : AccountView} (h : ¬ Finalized adapter s L) : owedTo adapter s L R = word s R rAmount := by
  unfold owedTo; rw [ite_eq_right h]; rfl

/-- C1 of a run on `L`: a vault of `L` (not the program's) that the run changes is left custodial, with its holder. -/
def C1At (pid : Key) (as : List AccountView) (s s' : SvmState) (L : AccountView) : Prop :=
  ∀ v ∈ as, ownerOf s v ≠ pid → (FairPresale.keyOf s v = FairPresale.keyAt s L lVault ∨
    (byte s L lQuote ≠ 0 ∧ FairPresale.keyOf s v = FairPresale.keyAt s L lQVault)) → Changed 165 s s' v →
    Custodial s' v ∧ tokenOwner s' v = tokenOwner s v

/-- Every slot's body, from `Done` and what the instruction measured. -/
theorem allSlots_of {net : Net} {s' : SvmState} {L R : AccountView} {tok back outL : Nat}
    (hd : Done pid as s s' L R tok back outL) (h3 : Finalized adapter s L → F3At s s' as L R)
    (hs : isSol adapter s L → outL ≤ back)
    (hu : ¬ isSol adapter s L → back ≠ 0 → ∃ q ∈ as, FairPresale.keyOf s q = FairPresale.keyAt s L adapter.quoteVaultAt ∧
      tokenAmount s q ≤ tokenAmount s' q + back)
    (hv : tok ≠ 0 → Finalized adapter s L ∧ ∃ v ∈ as, FairPresale.keyOf s v = FairPresale.keyAt s L adapter.vaultAt ∧
      tokenAmount s' v + tok = tokenAmount s v) (hc : C1At pid as s s' L) : NFSlots net pid s s' as :=
  ⟨⟨hd.f1 _, hd.f3 h3, hd.f4 _, hd.f5 _, hd.f6 _ _ _ _, fun _ => hd.f7amm _ _, fun _ => hd.f7cpmm _ _ _ _,
    fun _ => hd.f7damm _, hd.f8a hs hu, hd.f8b, hd.f10, hd.f12, hd.f8f, hd.h1 _ _, hd.h2 hv, hd.c1 hc, hd.f8h⟩,
    fun _ hl hn hy => absurd (hd.launch_of hl hy) hn, fun _ hl h => ⟨hd.lpDone hl h, hd.fin_iff hl h⟩⟩

theorem mem_acc {v : AccountView} (h : v ∈ as) : ∃ i < as.length, v = acc as i := by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem h
  exact ⟨i, hi, by unfold acc; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]; exact e.symm⟩

/-- A vault checked held by `au`, with no delegate and no close authority, before the calls (at `t`, the machine
before the run from the input region up) and after the run, keeps its holder. -/
theorem custody_kept {t s' : SvmState} {v au : AccountView} (hl : Laid s pid as ix len pidp) (hi : Hi s t)
    (hv : v ∈ as) (hau : au ∈ as) (hk : FairPresale.keyOf s' au = FairPresale.keyOf s au)
    (b : tokenOwner t v = FairPresale.keyOf t au) (a : tokenOwner s' v = FairPresale.keyOf s' au) (c : Custodial s' v) :
    Custodial s' v ∧ tokenOwner s' v = tokenOwner s v :=
  ⟨c, by rw [a, hk, ← hi.keyOf hl hau, ← b]; exact hi.keyAt hl hv (o := 32) (by decide)⟩

/-- A run that writes only the settle's bytes (`W`) and then lamports leaves the data of every other account. -/
theorem settle_frame (hl : Laid s pid as ix len pidp) {L R v : AccountView} {s2 s' : SvmState}
    (h1 : Only (Allowed s as (W L R)) s s2) (h2 : ∀ x, Lams as x → s'.mem x = s2.mem x) (hv : v ∈ as) (hL : v ≠ L)
    (hR : v ≠ R) : ¬ Changed 165 s s' v := by
  rintro ⟨i, hi, hne⟩
  have fv := fits hl hv
  have ei : (88 + i.toUInt64).toNat = 88 + i := by rw [toNat_add_small] <;> simp <;> omega
  apply hne
  show s'.mem (v + 88 + i.toUInt64) = s.mem (v + 88 + i.toUInt64)
  rw [UInt64.add_assoc]
  have ex : (v + (88 + i.toUInt64)).toNat = v.toNat + 88 + i := by rw [toNat_add_small (by omega), ei]; omega
  refine (h2 _ fun b hb j hj e => ?_).trans (h1 _ ?_)
  · rw [UInt64.add_assoc] at e
    have := congrArg UInt64.toNat (off_ne hl hv hb (by rw [ei]; omega)
      (by rw [toNat_add_small (by simp; omega)]; simp; omega) e).2
    rw [ei, toNat_add_small (by simp; omega)] at this; simp at this; omega
  · rintro (h | ⟨b, hb, i', h3, h4, h5⟩)
    · omega
    · have hbv : b ≠ v := fun e => by subst e; rcases h5 with ⟨e', _⟩ | ⟨e', _⟩ <;> first | exact hL e' | exact hR e'
      have fb := fits hl hb
      rcases hl.apart v hv b hb (Ne.symm hbv) with h6 | h6 <;> omega

theorem launch_ne_receipt {L R : AccountView} (hL : IsLaunch adapter pid s L) (hR : IsReceipt adapter pid s R) :
    L ≠ R := fun e => by
  have h1 := hL.2.1; have h2 := hR.2.1; rw [e] at h1; rw [h1] at h2; exact absurd h2 (by decide)

theorem len600 {L : AccountView} (h : IsLaunch adapter pid s L) : dataLen s L = 744 := congrArg UInt64.toNat h.2.1
theorem len80 {R : AccountView} (h : IsReceipt adapter pid s R) : dataLen s R = 80 := congrArg UInt64.toNat h.2.1

/-! ## RefundSol -/

theorem refundSol_all' {net : Net} {s' : SvmState} (hl : Laid s pid as ix len pidp) (hn : 3 ≤ as.length)
    (h : refundSol (acc as 0) (acc as 1) (acc as 2) pidp s = .ok () s') : NFSlots net pid s s' as := by
  have hL := acc_mem (as := as) (i := 0) (by omega)
  have hR := acc_mem (as := as) (i := 1) (by omega)
  have hO := acc_mem (as := as) (i := 2) (by omega)
  generalize acc as 0 = L at *; generalize acc as 1 = R at *; generalize acc as 2 = O at *
  unfold refundSol at h
  obtain ⟨amount, s1, g1, k1⟩ := bind_ok h
  have rc := refundChecks_ok hl hL hR g1
  have hLR := launch_ne_receipt rc.launch rc.receipt.1
  obtain ⟨_, s2, g2, k2⟩ := bind_ok k1
  have st := settle_ok hl hL hR hLR (len600 rc.launch) (len80 rc.receipt.1) g2
  obtain ⟨c, p, cap, ct⟩ := st.base hl hL rc.hi
  obtain ⟨_, s3, g3, k3⟩ := bind_ok k2
  have m1 := move_ok hl hL hO g3
  obtain ⟨lr, s4, g4, k4⟩ := bind_ok k3; obtain ⟨rfl, e4⟩ := ok_inj g4; subst s4
  have m2 := move_ok hl hR hO k4
  have hd : Done pid as s s' L R 0 amount.toNat amount.toNat :=
    done_of hl hL hR rc.launch rc.receipt (Only.high rc.hi |>.trans st.only) c p st.closed cap ct
      (by rw [owedTo_refund rc.notFin, rc.amount]) (KeptOwned.refl _ _ _) (fun x hx => (m2.1 x hx).trans (m1.1 x hx))
      (fun a ha haL haR => Nat.le_trans (m1.2.1 a ha haL) (m2.2.1 a ha haR))
      (Nat.le_trans m1.2.2.1 (Nat.add_le_add_right (m2.2.1 L hL hLR) _))
  exact allSlots_of hd (fun hf => absurd hf rc.notFin) (fun _ => Nat.le_refl _)
    (fun hs => absurd (show byte s L adapter.quoteAt = 0 from rc.quote) hs) (fun h0 => absurd rfl h0)
    (fun v hv ho _ hch => absurd hch (settle_frame hl (Only.high rc.hi |>.trans st.only)
      (fun x hx => (m2.1 x hx).trans (m1.1 x hx)) hv (fun e => ho (e ▸ rc.launch.1))
      (fun e => ho (e ▸ rc.receipt.1.1))))

/-! ## RefundUsdc -/

theorem keeps_pay {L src mint dst auth tp : AccountView} {amt : UInt64} {dec bump : UInt8} {t t' : SvmState} {u : Unit}
    (hl : Laid s pid as ix len pidp) (hk : OwnedKept s.cpiHandler pid as) (hc : t.cpiHandler = s.cpiHandler)
    (hs : 0x100000000 + 448 ≤ t.stackSp.toNat ∧ t.stackSp.toNat ≤ 0x200001000)
    (h : paySigned tp src mint dst auth amt dec (AccountView.keyPtr L) bump t = .ok u t') :
    KeptOwned pid as t t' ∧ t'.cpiHandler = t.cpiHandler ∧ t'.stackSp ≤ t.stackSp ∧
      t.stackSp.toNat ≤ t'.stackSp.toNat + 448 := by
  obtain ⟨k, c, -, l, b⟩ := keeps_tokenTransferCheckedSigned pid as tp src mint dst auth amt dec tagAuth
    (AccountView.keyPtr L) bump t u t' (Laid.placed hl) (hc ▸ hk) hs h
  exact ⟨k, c, l, b⟩

theorem refundUsdc_all' {net : Net} {s' : SvmState} (hl : Laid s pid as ix len pidp) (hk : OwnedKept s.cpiHandler pid as)
    (hn : as.length = 8)
    (h : refundUsdc (acc as 0) (acc as 1) (acc as 2) (acc as 3) (acc as 4) (acc as 5) (acc as 6) (acc as 7) pidp s =
      .ok () s') : NFSlots net pid s s' as := by
  have hL := acc_mem (as := as) (i := 0) (by omega)
  have hR := acc_mem (as := as) (i := 1) (by omega)
  have hO := acc_mem (as := as) (i := 2) (by omega)
  have hQd := acc_mem (as := as) (i := 3) (by omega)
  have hQv := acc_mem (as := as) (i := 4) (by omega)
  have hU := acc_mem (as := as) (i := 5) (by omega)
  have hA := acc_mem (as := as) (i := 6) (by omega)
  have hS := acc_mem (as := as) (i := 7) (by omega)
  have henum : ∀ v ∈ as, v = acc as 0 ∨ v = acc as 1 ∨ v = acc as 2 ∨ v = acc as 3 ∨ v = acc as 4 ∨ v = acc as 5 ∨
      v = acc as 6 ∨ v = acc as 7 := fun v hv => by
    obtain ⟨i, hi, rfl⟩ := mem_acc hv
    rw [hn] at hi
    match i, hi with
    | 0, _ => simp | 1, _ => simp | 2, _ => simp | 3, _ => simp | 4, _ => simp | 5, _ => simp | 6, _ => simp
    | 7, _ => simp
  generalize acc as 0 = L at *; generalize acc as 1 = R at *; generalize acc as 2 = O at *
  generalize acc as 3 = qd at *; generalize acc as 4 = qv at *; generalize acc as 5 = usdc at *
  generalize acc as 6 = au at *; generalize acc as 7 = spl at *
  unfold refundUsdc at h
  obtain ⟨amount, s1, g1, k1⟩ := bind_ok h
  have rc := refundChecks_ok hl hL hR g1
  have hLR := launch_ne_receipt rc.launch rc.receipt.1
  obtain ⟨_, u1, g1s, k1⟩ := bind_ok k1; obtain ⟨e1s, -⟩ := checkSpl_ok g1s; subst u1
  obtain ⟨_, u2, g2, k2⟩ := bind_ok k1; obtain ⟨e2, kq⟩ := requireKey_keyOf g2; subst u2
  obtain ⟨_, u2c, g2c, k2⟩ := bind_ok k2; obtain ⟨e2c, cb, -⟩ := checkCustody_ok g2c; subst u2c
  obtain ⟨_, u3, g3, k3⟩ := bind_ok k2; obtain ⟨e3, -⟩ := checkOwnedBy_ok g3; subst u3
  have nv : ∀ x ∈ as, ∀ {u : Unit} {t : SvmState}, notVault x (AccountView.dataPtr L) s1 = .ok u t →
      t = s1 ∧ FairPresale.keyOf s x ≠ FairPresale.keyAt s L lVault := fun x hx _ _ g => by
    obtain ⟨e, n, -⟩ := notVault_ok g
    exact ⟨e, by rwa [rc.hi.keyOf hl hx, rc.hi.keyAt hl hL (by decide)] at n⟩
  obtain ⟨_, u3a, g3a, k3⟩ := bind_ok k3; obtain ⟨e3a, n1⟩ := nv qd hQd g3a; subst u3a
  obtain ⟨_, u3b, g3b, k3⟩ := bind_ok k3; obtain ⟨e3b, n2⟩ := nv O hO g3b; subst u3b
  obtain ⟨_, u3c, g3c, k3⟩ := bind_ok k3; obtain ⟨e3c, n3⟩ := nv usdc hU g3c; subst u3c
  obtain ⟨_, u3d, g3d, k3⟩ := bind_ok k3; obtain ⟨e3d, n4⟩ := nv au hA g3d; subst u3d
  obtain ⟨_, u3e, g3e, k3⟩ := bind_ok k3; obtain ⟨e3e, n5⟩ := nv spl hS g3e; subst u3e
  obtain ⟨v0, u4, g4, k4⟩ := bind_ok k3; rw [readDataU64_apply] at g4; obtain ⟨rfl, e4⟩ := ok_inj g4; subst u4
  obtain ⟨qw, u5, g5, k5⟩ := bind_ok k4; obtain ⟨hqw, hqa, e5⟩ := checkedSub64_ok g5; subst u5
  obtain ⟨v1, u6, g6, k6⟩ := bind_ok k5; rw [readDataU64_apply] at g6; obtain ⟨rfl, e6⟩ := ok_inj g6; subst u6
  obtain ⟨qdw, u7, g7, k7⟩ := bind_ok k6; obtain ⟨-, -, e7⟩ := checkedAdd64_ok g7; subst u7
  obtain ⟨lo, u8, g8, k8⟩ := bind_ok k7; obtain ⟨rfl, e8⟩ := ok_inj g8; subst u8
  obtain ⟨lr0, u9, g9, k9⟩ := bind_ok k8; obtain ⟨rfl, e9⟩ := ok_inj g9; subst u9
  obtain ⟨ow, u10, g10, k10⟩ := bind_ok k9; obtain ⟨-, -, e10⟩ := checkedAdd64_ok g10; subst u10
  obtain ⟨_, s2, g11, k11⟩ := bind_ok k10
  have st := settle_ok hl hL hR hLR (len600 rc.launch) (len80 rc.receipt.1) g11
  obtain ⟨c, p, cap, ct⟩ := st.base hl hL rc.hi
  obtain ⟨dec, u12, g12, k12⟩ := bind_ok k11; obtain ⟨rfl, e12⟩ := ok_inj g12; subst u12
  obtain ⟨bump, u13, g13, k13⟩ := bind_ok k12; obtain ⟨rfl, e13⟩ := ok_inj g13; subst u13
  obtain ⟨_, s3, g14, k14⟩ := bind_ok k13
  have sp1 := rc.sp; have sp2 := rc.sp2; have hs0 := hl.stack
  have pay := keeps_pay hl hk (st.handler.trans rc.handler) (by rw [st.sp]; rw [hs0] at sp1 sp2; simp at sp1 sp2 ⊢; omega) g14
  obtain ⟨lr, u15, g15, k15⟩ := bind_ok k14; obtain ⟨rfl, e15⟩ := ok_inj g15; subst u15
  obtain ⟨_, s4, g16, k16⟩ := bind_ok k15
  have m := move_ok hl hR hO g16
  obtain ⟨_, u17, g17, k17⟩ := bind_ok k16; obtain ⟨e17, b1⟩ := requireBalance_ok g17; subst u17
  obtain ⟨_, u18, g18, k18⟩ := bind_ok k17; obtain ⟨e18, -⟩ := requireBalance_ok g18; subst u18
  obtain ⟨_, u19, g19, k19⟩ := bind_ok k18; obtain ⟨e19, -⟩ := requireLamports_ok g19; subst u19
  obtain ⟨e20, ca, cac⟩ := checkCustody_ok k19; subst e20
  have hd : Done pid as s s' L R 0 amount.toNat 0 :=
    done_of hl hL hR rc.launch rc.receipt (Only.high rc.hi |>.trans st.only) c p st.closed cap ct
      (by rw [owedTo_refund rc.notFin, rc.amount]) pay.1 m.1
      (fun a ha haL haR => m.2.1 a ha haR) (m.2.1 L hL hLR)
  have kq' : FairPresale.keyOf s qv = FairPresale.keyAt s L lQVault := by
    rw [← rc.hi.keyOf hl hQv, ← rc.hi.keyAt hl hL (by decide)]; exact kq
  refine allSlots_of hd (fun hf => absurd hf rc.notFin)
    (fun hs => absurd (rc.quote.symm.trans hs) (by decide)) (fun _ _ => ⟨qv, hQv, kq', ?_⟩) (fun h0 => absurd rfl h0)
    (fun v hv ho hk _ => ?_)
  · have w : word s1 qv 64 = word s qv 64 := rc.hi.word hl hQv (by decide)
    show word s qv 64 ≤ word s' qv 64 + amount.toNat
    unfold tokenAmount at b1; rw [b1, hqw, ← w]; unfold FairPresale.word; omega
  · have hq : v = qv := by
      rcases hk with k | ⟨_, k⟩
      · rcases henum v hv with e | e | e | e | e | e | e | e
        · exact (ho (e ▸ rc.launch.1)).elim
        · exact (ho (e ▸ rc.receipt.1.1)).elim
        · exact (n2 (e ▸ k)).elim
        · exact (n1 (e ▸ k)).elim
        · exact e
        · exact (n3 (e ▸ k)).elim
        · exact (n4 (e ▸ k)).elim
        · exact (n5 (e ▸ k)).elim
      · exact hl.distinct v hv qv hQv (k.trans kq'.symm)
    subst hq
    exact custody_kept hl rc.hi hv hA (hd.keyOf hA) cb ca cac

/-! ## Claims: the checks and the shares -/

theorem mulDiv64_fields {a b d q : UInt64} {s s' : SvmState} (hd : d ≠ 0) (h : LeanSVM.Math.mulDiv64 a b d s = .ok q s') :
    s'.cpiHandler = s.cpiHandler ∧ s'.unixTimestamp = s.unixTimestamp := by
  rw [MD.slow_eq] at h
  unfold MD.mulDiv64 at h
  simp only [bind_apply, require_apply] at h
  split at h
  · rename_i hm
    split at hm
    · obtain ⟨-, rfl⟩ := ok_inj hm
      split at h
      · obtain ⟨-, rfl⟩ := ok_inj h; exact ⟨rfl, rfl⟩
      · split at h
        · obtain ⟨-, rfl⟩ := ok_inj h; exact ⟨rfl, rfl⟩
        · obtain ⟨buf, s2, h2, h⟩ := bind_ok h
          obtain ⟨rfl, rfl⟩ := ok_inj h2
          obtain ⟨_, s3, h3, h⟩ := bind_ok h
          obtain ⟨v, rfl, -⟩ := MD.mulDiv128Slow_ok _ _ _ _ _ _ _ hd h3
          cases h; exact ⟨rfl, rfl⟩
    · cases hm
  · cases h

theorem md_ok {a b d q : UInt64} {t t' : SvmState} (h : LeanSVM.Math.mulDiv64 a b d t = .ok q t')
    (h8 : 8 ≤ t.stackSp.toNat) (hs : t.stackSp.toNat ≤ 0x200001000) :
    q.toNat = a.toNat * b.toNat / d.toNat ∧ Hi t t' ∧ t'.cpiHandler = t.cpiHandler ∧
      t'.stackSp.toNat ≤ t.stackSp.toNat ∧ t.stackSp.toNat ≤ t'.stackSp.toNat + 8 := by
  have h' := h; rw [MD.slow_eq] at h'
  obtain ⟨hd, hq, hsp, hm⟩ := MD.mulDiv64_ok_spec a b d q t t' h8 h'
  refine ⟨hq, fun x hx => hm x (Or.inr (UInt64.le_iff_toNat_le.mpr (by omega))),
    (mulDiv64_fields (fun e => by rw [e] at hd; simp at hd) h).1, ?_⟩
  rcases hsp with e | e <;> rw [e]
  · omega
  · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega

theorem shares_ok {L : AccountView} {n : UInt64} {r : UInt64 × UInt64} {t t' : SvmState}
    (h : shares (AccountView.dataPtr L) n t = .ok r t') (h8 : 16 ≤ t.stackSp.toNat)
    (hs : t.stackSp.toNat ≤ 0x200001000) :
    Hi t t' ∧ t'.cpiHandler = t.cpiHandler ∧ t'.stackSp.toNat ≤ t.stackSp.toNat ∧
      t.stackSp.toNat ≤ t'.stackSp.toNat + 16 ∧
      r.1.toNat = n.toNat * word t L lPresale / word t L lRaised ∧
      r.2.toNat = n.toNat * (word t L lRaised - word t L lUsed) / word t L lRaised := by
  unfold shares at h
  obtain ⟨raised, u1, g1, k1⟩ := bind_ok h; obtain ⟨rfl, e1⟩ := ok_inj g1; subst u1
  obtain ⟨used, u2, g2, k2⟩ := bind_ok k1; obtain ⟨rfl, e2⟩ := ok_inj g2; subst u2
  obtain ⟨_, u3, g3, k3⟩ := bind_ok k2; obtain ⟨c, e3⟩ := require_ok g3; subst u3
  obtain ⟨pr, u4, g4, k4⟩ := bind_ok k3; obtain ⟨rfl, e4⟩ := ok_inj g4; subst u4
  obtain ⟨tok, ta, g5, k5⟩ := bind_ok k4
  obtain ⟨q1, hi1, hc1, sa1, sb1⟩ := md_ok g5 (by omega) hs
  obtain ⟨back, tb, g6, k6⟩ := bind_ok k5
  obtain ⟨q2, hi2, hc2, sa2, sb2⟩ := md_ok g6 (by omega) (by omega)
  obtain ⟨rfl, rfl⟩ := ok_inj k6
  have c' := UInt64.le_iff_toNat_le.mp (of_decide_eq_true c)
  refine ⟨fun x hx => (hi2 x hx).trans (hi1 x hx), hc2.trans hc1, by omega, by omega, q1, ?_⟩
  rw [q2, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr c')]; rfl

/-- What a claim checks: its finalized launch of the quote `q`, an open receipt of it, the vault, the destination of
the contributor; and its shares. -/
structure ClaimChecked (pid : Key) (s s1 : SvmState) (L R O dest vault : AccountView) (q : UInt8) (tok back : UInt64) :
    Prop where
  hi : Hi s s1
  handler : s1.cpiHandler = s.cpiHandler
  sp : s1.stackSp.toNat + 16 ≥ s.stackSp.toNat
  sp2 : s1.stackSp.toNat ≤ s.stackSp.toNat
  launch : IsLaunch adapter pid s L
  fin : Finalized adapter s L
  quote : byte s L lQuote = q
  receipt : ReceiptOf adapter pid s L R
  owner : keyAt s R rOwner = keyOf s O
  vault : keyOf s vault = keyAt s L lVault
  destMint : tokenMint s dest = keyAt s L lMint
  dest : tokenOwner s dest = keyOf s O
  tok : tok.toNat = tokensFor (word s R rAmount) (word s L lPresale) (raisedOf adapter s L)
  back : back.toNat = backFor (word s R rAmount) (raisedOf adapter s L) (usedRec adapter s L)

theorem claimChecks_ok (hl : Laid s pid as ix len pidp) {L R O dest vault mint tp : AccountView} {q : UInt8}
    {tok back : UInt64} {s1 : SvmState} (h : claimChecks L R O dest vault mint tp pidp q s = .ok (tok, back) s1) :
    ClaimChecked pid s s1 L R O dest vault q tok back := by
  unfold claimChecks at h
  obtain ⟨_, t1, g1, k1⟩ := bind_ok h; obtain ⟨e1, hL⟩ := checkLaunch_ok hl.program g1; subst t1
  obtain ⟨_, t0, g0, k1⟩ := bind_ok k1; obtain ⟨e0, -⟩ := checkTokProg_ok g0; subst t0
  obtain ⟨_, t2, g2, k2⟩ := bind_ok k1; obtain ⟨e2, hf⟩ := requireState_ok g2; subst t2
  obtain ⟨_, t3, g3, k3⟩ := bind_ok k2; obtain ⟨e3, hq⟩ := requireQuote_ok g3; subst t3
  obtain ⟨_, t4, g4, k4⟩ := bind_ok k3; obtain ⟨e4, hr, hk1, hk2⟩ := checkReceipt_ok hl.program g4; subst t4
  obtain ⟨_, t5, g5, k5⟩ := bind_ok k4; obtain ⟨e5, hv⟩ := requireKey_keyOf g5; subst t5
  obtain ⟨_, t6, g6, k6⟩ := bind_ok k5; obtain ⟨e6, hm⟩ := requireKey_keyOf g6; subst t6
  obtain ⟨_, t7, g7, k7⟩ := bind_ok k6; obtain ⟨e7, hd⟩ := checkOwnedBy_ok g7; subst t7
  obtain ⟨b, t7a, g7a, k7⟩ := bind_ok k7; rw [pubkeyEq_eq] at g7a; obtain ⟨rfl, rfl⟩ := ok_inj g7a
  obtain ⟨_, t7b, g7b, k7⟩ := bind_ok k7; obtain ⟨cm, e7b⟩ := require_ok g7b; subst t7b
  obtain ⟨n, t8, g8, k8⟩ := bind_ok k7; rw [readDataU64_apply] at g8; obtain ⟨rfl, e8⟩ := ok_inj g8; subst t8
  have hs0 := hl.stack
  obtain ⟨hi, hc, sa, sb, ht, hb⟩ := shares_ok k8 (by rw [hs0]; decide) (by rw [hs0]; decide)
  have dm : tokenMint s dest = keyAt s L lMint := by
    show bytesAt _ (dest + 88 + 0) 32 = _; rw [UInt64.add_zero]; exact (key_eq_iff.mp (of_decide_eq_true cm)).trans hm
  exact ⟨hi, hc, by omega, sa, hL, hf, hq, ⟨hr, hk1⟩, hk2, hv, dm, hd, ht, hb⟩

/-! ## ClaimSol -/

theorem claimSol_all' {net : Net} {s' : SvmState} (hl : Laid s pid as ix len pidp) (hk : OwnedKept s.cpiHandler pid as)
    (hn : 8 ≤ as.length)
    (h : claimSol (acc as 0) (acc as 1) (acc as 2) (acc as 3) (acc as 4) (acc as 5) (acc as 6) (acc as 7) pidp s =
      .ok () s') : NFSlots net pid s s' as := by
  have hL := acc_mem (as := as) (i := 0) (by omega)
  have hR := acc_mem (as := as) (i := 1) (by omega)
  have hO := acc_mem (as := as) (i := 2) (by omega)
  have hD := acc_mem (as := as) (i := 3) (by omega)
  have hV := acc_mem (as := as) (i := 4) (by omega)
  have hA := acc_mem (as := as) (i := 6) (by omega)
  generalize acc as 0 = L at *; generalize acc as 1 = R at *; generalize acc as 2 = O at *
  generalize acc as 3 = dst at *; generalize acc as 4 = vlt at *; generalize acc as 6 = au at *
  unfold claimSol at h
  obtain ⟨⟨tok, back⟩, s1, g1, k1⟩ := bind_ok h
  have cc := claimChecks_ok hl g1
  have hLR := launch_ne_receipt cc.launch cc.receipt.1
  obtain ⟨_, u1, g1c, k1⟩ := bind_ok k1; obtain ⟨e1c, cb, -⟩ := checkCustody_ok g1c; subst u1
  obtain ⟨v0, u2, g2, k2⟩ := bind_ok k1; rw [readDataU64_apply] at g2; obtain ⟨rfl, e2⟩ := ok_inj g2; subst u2
  obtain ⟨vw, u3, g3, k3⟩ := bind_ok k2; obtain ⟨hvw, hva, e3⟩ := checkedSub64_ok g3; subst u3
  obtain ⟨v1, u4, g4, k4⟩ := bind_ok k3; rw [readDataU64_apply] at g4; obtain ⟨rfl, e4⟩ := ok_inj g4; subst u4
  obtain ⟨dw, u5, g5, k5⟩ := bind_ok k4; obtain ⟨hdw, -, e5⟩ := checkedAdd64_ok g5; subst u5
  obtain ⟨lo, u6, g6, k6⟩ := bind_ok k5; obtain ⟨rfl, e6⟩ := ok_inj g6; subst u6
  obtain ⟨o1, u7, g7, k7⟩ := bind_ok k6; obtain ⟨ho1, -, e7⟩ := checkedAdd64_ok g7; subst u7
  obtain ⟨lr0, u8, g8, k8⟩ := bind_ok k7; obtain ⟨rfl, e8⟩ := ok_inj g8; subst u8
  obtain ⟨ow, u9, g9, k9⟩ := bind_ok k8; obtain ⟨how, -, e9⟩ := checkedAdd64_ok g9; subst u9
  obtain ⟨_, s2, g10, k10⟩ := bind_ok k9
  have st := settle_ok hl hL hR hLR (len600 cc.launch) (len80 cc.receipt.1) g10
  obtain ⟨c, p, cap, ct⟩ := st.base hl hL cc.hi
  obtain ⟨dec, u11, g11, k11⟩ := bind_ok k10; obtain ⟨rfl, e11⟩ := ok_inj g11; subst u11
  obtain ⟨bump, u12, g12, k12⟩ := bind_ok k11; obtain ⟨rfl, e12⟩ := ok_inj g12; subst u12
  obtain ⟨_, s3, g13, k13⟩ := bind_ok k12
  have sp1 := cc.sp; have sp2 := cc.sp2; have hs0 := hl.stack
  have pay := keeps_pay hl hk (st.handler.trans cc.handler) (by rw [st.sp]; rw [hs0] at sp1 sp2; simp at sp1 sp2 ⊢; omega) g13
  obtain ⟨_, s4, g14, k14⟩ := bind_ok k13
  have m1 := move_ok hl hL hO g14
  obtain ⟨lr, u15, g15, k15⟩ := bind_ok k14; obtain ⟨rfl, e15⟩ := ok_inj g15; subst u15
  obtain ⟨_, s5, g16, k16⟩ := bind_ok k15
  have m2 := move_ok hl hR hO g16
  obtain ⟨_, u17, g17, k17⟩ := bind_ok k16; obtain ⟨e17, b1⟩ := requireBalance_ok g17; subst u17
  obtain ⟨_, u18, g18, k18⟩ := bind_ok k17; obtain ⟨e18, b2⟩ := requireBalance_ok g18; subst u18
  obtain ⟨_, u19, g19, k19⟩ := bind_ok k18; obtain ⟨e19, b3⟩ := requireLamports_ok g19; subst u19
  obtain ⟨e20, ca, cac⟩ := checkCustody_ok k19; subst e20
  have owed : back.toNat = owedTo adapter s L R := by unfold owedTo; rw [ite_eq_left cc.fin]; exact cc.back
  have ctk : tok.toNat = tokensFor (word s R adapter.rAmountAt) (word s L adapter.presaleAt) (raisedOf adapter s L) :=
    cc.tok
  have cbk : back.toNat = backFor (word s R adapter.rAmountAt) (raisedOf adapter s L) (usedRec adapter s L) := cc.back
  have hd : Done pid as s s' L R tok.toNat back.toNat back.toNat :=
    done_of hl hL hR cc.launch cc.receipt (Only.high cc.hi |>.trans st.only) c p st.closed cap ct owed pay.1
      (fun x hx => (m2.1 x hx).trans (m1.1 x hx))
      (fun a ha haL haR => Nat.le_trans (m1.2.1 a ha haL) (m2.2.1 a ha haR))
      (Nat.le_trans m1.2.2.1 (Nat.add_le_add_right (m2.2.1 L hL hLR) _))
  have wv : word s1 vlt 64 = word s vlt 64 := cc.hi.word hl hV (by decide)
  have wd : word s1 dst 64 = word s dst 64 := cc.hi.word hl hD (by decide)
  have lO : (s1.readU64 (O + 72)).toNat = lamports s O := congrArg UInt64.toNat (cc.hi.read64 hl hO (by decide))
  have lR : (s1.readU64 (R + 72)).toNat = lamports s R := congrArg UInt64.toNat (cc.hi.read64 hl hR (by decide))
  have vt : tokenAmount s' vlt + tok.toNat = tokenAmount s vlt := by
    unfold tokenAmount at b1 ⊢; rw [b1, hvw, ← wv]; unfold FairPresale.word; omega
  refine allSlots_of hd (fun _ => ⟨⟨dst, hD, cc.dest.trans cc.owner.symm, cc.destMint, ?_⟩, ⟨vlt, hV, cc.vault, ?_⟩, fun _ =>
      ⟨O, hO, cc.owner.symm, ?_⟩, fun hs => absurd (show byte s L adapter.quoteAt = 0 from cc.quote) hs⟩)
    (fun _ => Nat.le_refl _) (fun hs => absurd (show byte s L adapter.quoteAt = 0 from cc.quote) hs)
    (fun _ => ⟨cc.fin, vlt, hV, cc.vault, vt⟩) (fun v hv ho hk _ => ?_)
  · show tokenAmount s' dst = tokenAmount s dst + tokensFor _ _ _
    rw [← ctk]; unfold tokenAmount at b2 ⊢; rw [b2, hdw, ← wd]; rfl
  · show tokenAmount s' vlt + tokensFor _ _ _ = tokenAmount s vlt
    rw [← ctk]; exact vt
  · show lamports s' O = lamports s O + backFor _ _ _ + lamports s R
    rw [← cbk, b3, how, ho1, ← lO, ← lR]
  · rcases hk with k | ⟨q, _⟩
    · obtain rfl : v = vlt := hl.distinct v hv vlt hV (k.trans cc.vault.symm)
      exact custody_kept hl cc.hi hv hA (hd.keyOf hA) cb ca cac
    · exact absurd cc.quote q

/-! ## ClaimUsdc -/

theorem claimUsdc_all' {net : Net} {s' : SvmState} (hl : Laid s pid as ix len pidp) (hk : OwnedKept s.cpiHandler pid as)
    (hn : 12 ≤ as.length)
    (h : claimUsdc (acc as 0) (acc as 1) (acc as 2) (acc as 3) (acc as 4) (acc as 5) (acc as 6) (acc as 7) (acc as 8)
      (acc as 9) (acc as 10) (acc as 11) pidp s = .ok () s') : NFSlots net pid s s' as := by
  have hL := acc_mem (as := as) (i := 0) (by omega)
  have hR := acc_mem (as := as) (i := 1) (by omega)
  have hO := acc_mem (as := as) (i := 2) (by omega)
  have hD := acc_mem (as := as) (i := 3) (by omega)
  have hV := acc_mem (as := as) (i := 4) (by omega)
  have hQd := acc_mem (as := as) (i := 8) (by omega)
  have hQv := acc_mem (as := as) (i := 9) (by omega)
  have hA := acc_mem (as := as) (i := 6) (by omega)
  generalize acc as 0 = L at *; generalize acc as 1 = R at *; generalize acc as 2 = O at *
  generalize acc as 3 = dst at *; generalize acc as 4 = vlt at *; generalize acc as 6 = au at *
  generalize acc as 8 = qd at *; generalize acc as 9 = qv at *
  unfold claimUsdc at h
  obtain ⟨⟨tok, back⟩, s1, g1, k1⟩ := bind_ok h
  have cc := claimChecks_ok hl g1
  have hLR := launch_ne_receipt cc.launch cc.receipt.1
  obtain ⟨_, u1, g1s, k1⟩ := bind_ok k1; obtain ⟨e1s, -⟩ := checkSpl_ok g1s; subst u1
  obtain ⟨_, u2, g2, k2⟩ := bind_ok k1; obtain ⟨e2, kq⟩ := requireKey_keyOf g2; subst u2
  obtain ⟨_, u2a, g2a, k2⟩ := bind_ok k2; obtain ⟨e2a, cb1, -⟩ := checkCustody_ok g2a; subst u2a
  obtain ⟨_, u2b, g2b, k2⟩ := bind_ok k2; obtain ⟨e2b, cb2, -⟩ := checkCustody_ok g2b; subst u2b
  obtain ⟨_, u3, g3, k3⟩ := bind_ok k2; obtain ⟨e3, hqo⟩ := checkOwnedBy_ok g3; subst u3
  obtain ⟨b, u3a, g3a, k3⟩ := bind_ok k3; rw [pubkeyEq_eq] at g3a; obtain ⟨rfl, rfl⟩ := ok_inj g3a
  obtain ⟨_, u3b, g3b, k3⟩ := bind_ok k3; obtain ⟨cqm, e3b⟩ := require_ok g3b; subst u3b
  obtain ⟨v0, u4, g4, k4⟩ := bind_ok k3; rw [readDataU64_apply] at g4; obtain ⟨rfl, e4⟩ := ok_inj g4; subst u4
  obtain ⟨vw, u5, g5, k5⟩ := bind_ok k4; obtain ⟨hvw, hva, e5⟩ := checkedSub64_ok g5; subst u5
  obtain ⟨v1, u6, g6, k6⟩ := bind_ok k5; rw [readDataU64_apply] at g6; obtain ⟨rfl, e6⟩ := ok_inj g6; subst u6
  obtain ⟨dw, u7, g7, k7⟩ := bind_ok k6; obtain ⟨hdw, -, e7⟩ := checkedAdd64_ok g7; subst u7
  obtain ⟨v2, u8, g8, k8⟩ := bind_ok k7; rw [readDataU64_apply] at g8; obtain ⟨rfl, e8⟩ := ok_inj g8; subst u8
  obtain ⟨qw, u9, g9, k9⟩ := bind_ok k8; obtain ⟨hqw, hqa, e9⟩ := checkedSub64_ok g9; subst u9
  obtain ⟨v3, u10, g10, k10⟩ := bind_ok k9; rw [readDataU64_apply] at g10; obtain ⟨rfl, e10⟩ := ok_inj g10; subst u10
  obtain ⟨qdw, u11, g11, k11⟩ := bind_ok k10; obtain ⟨hqdw, -, e11⟩ := checkedAdd64_ok g11; subst u11
  obtain ⟨lo, u12, g12, k12⟩ := bind_ok k11; obtain ⟨rfl, e12⟩ := ok_inj g12; subst u12
  obtain ⟨lr0, u13, g13, k13⟩ := bind_ok k12; obtain ⟨rfl, e13⟩ := ok_inj g13; subst u13
  obtain ⟨ow, u14, g14, k14⟩ := bind_ok k13; obtain ⟨-, -, e14⟩ := checkedAdd64_ok g14; subst u14
  obtain ⟨_, s2, g15, k15⟩ := bind_ok k14
  have st := settle_ok hl hL hR hLR (len600 cc.launch) (len80 cc.receipt.1) g15
  obtain ⟨c, p, cap, ct⟩ := st.base hl hL cc.hi
  obtain ⟨dec, u16, g16, k16⟩ := bind_ok k15; obtain ⟨rfl, e16⟩ := ok_inj g16; subst u16
  obtain ⟨bump, u17, g17, k17⟩ := bind_ok k16; obtain ⟨rfl, e17⟩ := ok_inj g17; subst u17
  obtain ⟨_, s3, g18, k18⟩ := bind_ok k17
  have sp1 := cc.sp; have sp2 := cc.sp2; have hs0 := hl.stack
  have pay1 := keeps_pay hl hk (st.handler.trans cc.handler)
    (by rw [st.sp]; rw [hs0] at sp1 sp2; simp at sp1 sp2 ⊢; omega) g18
  obtain ⟨dec2, u19, g19, k19⟩ := bind_ok k18; obtain ⟨rfl, e19⟩ := ok_inj g19; subst u19
  obtain ⟨bump2, u20, g20, k20⟩ := bind_ok k19; obtain ⟨rfl, e20⟩ := ok_inj g20; subst u20
  obtain ⟨_, s4, g21, k21⟩ := bind_ok k20
  have pl := UInt64.le_iff_toNat_le.mp pay1.2.2.1; have pb := pay1.2.2.2
  have pay2 := keeps_pay hl hk (pay1.2.1.trans (st.handler.trans cc.handler))
    (by rw [st.sp] at pl pb; rw [hs0] at sp1 sp2; simp at sp1 sp2 ⊢; omega) g21
  obtain ⟨lr, u22, g22, k22⟩ := bind_ok k21; obtain ⟨rfl, e22⟩ := ok_inj g22; subst u22
  obtain ⟨_, s5, g23, k23⟩ := bind_ok k22
  have m := move_ok hl hR hO g23
  obtain ⟨_, u24, g24, k24⟩ := bind_ok k23; obtain ⟨e24, b1⟩ := requireBalance_ok g24; subst u24
  obtain ⟨_, u25, g25, k25⟩ := bind_ok k24; obtain ⟨e25, b2⟩ := requireBalance_ok g25; subst u25
  obtain ⟨_, u26, g26, k26⟩ := bind_ok k25; obtain ⟨e26, b3⟩ := requireBalance_ok g26; subst u26
  obtain ⟨_, u27, g27, k27⟩ := bind_ok k26; obtain ⟨e27, b4⟩ := requireBalance_ok g27; subst u27
  obtain ⟨_, u28, g28, k28⟩ := bind_ok k27; obtain ⟨e28, -⟩ := requireLamports_ok g28; subst u28
  obtain ⟨_, u29, g29, k29⟩ := bind_ok k28; obtain ⟨e29, ca1, cac1⟩ := checkCustody_ok g29; subst u29
  obtain ⟨e30, ca2, cac2⟩ := checkCustody_ok k29; subst e30
  have owed : back.toNat = owedTo adapter s L R := by unfold owedTo; rw [ite_eq_left cc.fin]; exact cc.back
  have ctk : tok.toNat = tokensFor (word s R adapter.rAmountAt) (word s L adapter.presaleAt) (raisedOf adapter s L) :=
    cc.tok
  have cbk : back.toNat = backFor (word s R adapter.rAmountAt) (raisedOf adapter s L) (usedRec adapter s L) := cc.back
  have hd : Done pid as s s' L R tok.toNat back.toNat 0 :=
    done_of hl hL hR cc.launch cc.receipt (Only.high cc.hi |>.trans st.only) c p st.closed cap ct owed
      (pay1.1.trans pay2.1) m.1 (fun a ha haL haR => m.2.1 a ha haR) (m.2.1 L hL hLR)
  have wv : word s1 vlt 64 = word s vlt 64 := cc.hi.word hl hV (by decide)
  have wd : word s1 dst 64 = word s dst 64 := cc.hi.word hl hD (by decide)
  have wq : word s1 qv 64 = word s qv 64 := cc.hi.word hl hQv (by decide)
  have wqd : word s1 qd 64 = word s qd 64 := cc.hi.word hl hQd (by decide)
  have vt : tokenAmount s' vlt + tok.toNat = tokenAmount s vlt := by
    unfold tokenAmount at b1 ⊢; rw [b1, hvw, ← wv]; unfold FairPresale.word; omega
  have qt : tokenAmount s' qv + back.toNat = tokenAmount s qv := by
    unfold tokenAmount at b3 ⊢; rw [b3, hqw, ← wq]; unfold FairPresale.word; omega
  have hq1 : byte s L adapter.quoteAt = 1 := cc.quote
  have kq' : FairPresale.keyOf s qv = FairPresale.keyAt s L lQVault := by
    rw [← cc.hi.keyOf hl hQv, ← cc.hi.keyAt hl hL (by decide)]; exact kq
  have qm : tokenMint s qd = tokenMint s qv := by
    unfold tokenMint; rw [← cc.hi.keyAt hl hQd (o := 0) (by decide), ← cc.hi.keyAt hl hQv (o := 0) (by decide)]
    show bytesAt _ (qd + 88 + 0) 32 = bytesAt _ (qv + 88 + 0) 32
    rw [UInt64.add_zero, UInt64.add_zero]; exact key_eq_iff.mp (of_decide_eq_true cqm)
  refine allSlots_of hd (fun _ => ⟨⟨dst, hD, cc.dest.trans cc.owner.symm, cc.destMint, ?_⟩, ⟨vlt, hV, cc.vault, ?_⟩,
      fun hs => absurd (hq1.symm.trans hs) (by decide), fun _ => ⟨qd, hQd, ?_, ⟨qv, hQv, kq', qm⟩, ?_⟩⟩)
    (fun hs => absurd (hq1.symm.trans hs) (by decide)) (fun _ _ => ⟨qv, hQv, ?_, Nat.le_of_eq qt.symm⟩)
    (fun _ => ⟨cc.fin, vlt, hV, cc.vault, vt⟩) (fun v hv ho hk _ => ?_)
  · show tokenAmount s' dst = tokenAmount s dst + tokensFor _ _ _
    rw [← ctk]; unfold tokenAmount at b2 ⊢; rw [b2, hdw, ← wd]; rfl
  · show tokenAmount s' vlt + tokensFor _ _ _ = tokenAmount s vlt
    rw [← ctk]; exact vt
  · exact (cc.hi.keyAt hl hQd (o := 32) (by decide)).symm.trans (hqo.trans ((cc.hi.keyOf hl hO).trans cc.owner.symm))
  · show tokenAmount s' qd = tokenAmount s qd + backFor _ _ _
    rw [← cbk]; unfold tokenAmount at b4 ⊢; rw [b4, hqdw, ← wqd]; rfl
  · exact kq'
  · rcases hk with k | ⟨_, k⟩
    · obtain rfl : v = vlt := hl.distinct v hv vlt hV (k.trans cc.vault.symm)
      exact custody_kept hl cc.hi hv hA (hd.keyOf hA) cb1 ca1 cac1
    · obtain rfl : v = qv := hl.distinct v hv qv hQv (k.trans kq'.symm)
      exact custody_kept hl cc.hi hv hA (hd.keyOf hA) cb2 ca2 cac2

end Claims

section
variable {net : Net} {pid : Key} {s s' : SvmState} {as : List AccountView} {ix len pidp : UInt64}

theorem refundSol_records (hl : Laid s pid as ix len pidp) (hk : OwnedKept s.cpiHandler pid as) (hn : 3 ≤ as.length)
    (h : refundSol (acc as 0) (acc as 1) (acc as 2) pidp s = .ok () s') : NFSlots net pid s s' as :=
  Claims.refundSol_all' hl hn h

theorem refundUsdc_records (hl : Laid s pid as ix len pidp) (hk : OwnedKept s.cpiHandler pid as) (hn : as.length = 8)
    (h : refundUsdc (acc as 0) (acc as 1) (acc as 2) (acc as 3) (acc as 4) (acc as 5) (acc as 6) (acc as 7) pidp s =
      .ok () s') : NFSlots net pid s s' as :=
  Claims.refundUsdc_all' hl hk hn h

theorem claimSol_records (hl : Laid s pid as ix len pidp) (hk : OwnedKept s.cpiHandler pid as) (hn : 8 ≤ as.length)
    (h : claimSol (acc as 0) (acc as 1) (acc as 2) (acc as 3) (acc as 4) (acc as 5) (acc as 6) (acc as 7) pidp s =
      .ok () s') : NFSlots net pid s s' as :=
  Claims.claimSol_all' hl hk hn h

theorem claimUsdc_records (hl : Laid s pid as ix len pidp) (hk : OwnedKept s.cpiHandler pid as) (hn : 12 ≤ as.length)
    (h : claimUsdc (acc as 0) (acc as 1) (acc as 2) (acc as 3) (acc as 4) (acc as 5) (acc as 6) (acc as 7) (acc as 8)
      (acc as 9) (acc as 10) (acc as 11) pidp s = .ok () s') : NFSlots net pid s s' as :=
  Claims.claimUsdc_all' hl hk hn h

/-! ## Standard slot projections -/

theorem claimSol_all (hl : Laid s pid as ix len pidp) (hk : OwnedKept s.cpiHandler pid as) (hn : 8 ≤ as.length)
    (h : claimSol (acc as 0) (acc as 1) (acc as 2) (acc as 3) (acc as 4) (acc as 5) (acc as 6) (acc as 7) pidp s =
      .ok () s') : AllSlots net pid s s' as :=
  (claimSol_records (net := net) hl hk hn h).slots

theorem claimUsdc_all (hl : Laid s pid as ix len pidp) (hk : OwnedKept s.cpiHandler pid as) (hn : 12 ≤ as.length)
    (h : claimUsdc (acc as 0) (acc as 1) (acc as 2) (acc as 3) (acc as 4) (acc as 5) (acc as 6) (acc as 7) (acc as 8)
      (acc as 9) (acc as 10) (acc as 11) pidp s = .ok () s') : AllSlots net pid s s' as :=
  (claimUsdc_records (net := net) hl hk hn h).slots

theorem refundSol_all (hl : Laid s pid as ix len pidp) (hk : OwnedKept s.cpiHandler pid as) (hn : 3 ≤ as.length)
    (h : refundSol (acc as 0) (acc as 1) (acc as 2) pidp s = .ok () s') : AllSlots net pid s s' as :=
  (refundSol_records (net := net) hl hk hn h).slots

theorem refundUsdc_all (hl : Laid s pid as ix len pidp) (hk : OwnedKept s.cpiHandler pid as) (hn : as.length = 8)
    (h : refundUsdc (acc as 0) (acc as 1) (acc as 2) (acc as 3) (acc as 4) (acc as 5) (acc as 6) (acc as 7) pidp s =
      .ok () s') : AllSlots net pid s s' as :=
  (refundUsdc_records (net := net) hl hk hn h).slots

end

end LeanLaunch.Proofs
