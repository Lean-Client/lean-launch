import LeanLaunch.Proofs.Ix.FinalizeSlots

/-!
# Standard properties of a successful v5 Finalize

The frame allows the extra LP key write at offsets 712–743. The proof connects the fee, vault,
pool and record postconditions to the *original* accounts, before the first venue call.
-/

open LeanSVM Kit LeanSVM.CPI LeanLaunch FairPresale
open LeanLaunch.Proofs.Claims (Kd Kd.word Kd.byte Kd.keyAt readU64_zero)

namespace LeanLaunch.Proofs.Fin

/-! ## Reading the launch -/

theorem zero_bytes : bytesAt (fun _ => (0 : UInt8)) 0 32 = ⟨(List.replicate 32 (0 : UInt8)).toArray⟩ := by decide

theorem key_zero_of {s : SvmState} {p : UInt64} (h : bytesAt s.mem p 32 = ⟨(List.replicate 32 (0 : UInt8)).toArray⟩) :
    Kit.key s p = (0, 0, 0, 0) := by
  let t : SvmState := { s with mem := fun _ => 0 }
  have e : Kit.key s p = Kit.key t 0 := key_eq_iff₂.mpr (h.trans zero_bytes.symm)
  rw [e]
  have z : ∀ q : UInt64, t.readU64 q = 0 := fun q => readU64_zero fun _ _ => rfl
  simp only [Kit.key, z]

theorem declared_iff {s : SvmState} {L : AccountView} :
    (!decide (Kit.key s (L.dataPtr + lProto) = (0, 0, 0, 0))) = true ↔ Declared adapter s L := by
  simp only [Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · intro hk hz; exact hk (key_zero_of hz)
  · intro hd hk
    have := key_eq_bytes hk
    rw [show keyBytes (0, 0, 0, 0) = ⟨(List.replicate 32 (0 : UInt8)).toArray⟩ by decide] at this
    exact hd this

/-- Of the machine after the record is written: the launch's owner and length as at the start. -/
theorem wL {as : List AccountView} {L pool : AccountView} {s w W : SvmState} {R : Nat}
    {used now : UInt64} (hc : Ctx as s) (hH : InvH s R w) (hW : Wr w L pool used now = W) (hLm : L ∈ as)
    (hlen : s.readU64 (L + 80) = 744) : ownerOf W L = ownerOf s L ∧ W.readU64 (L + 80) = s.readU64 (L + 80) := by
  have hl6 : dataLen s L = 744 := by unfold dataLen; rw [hlen]; rfl
  have E := fun {k : UInt64} (hk : k.toNat < 88) => entry_W hc hH hW hLm hl6 hLm (k := k)
    (by have := hc.len L hLm; omega) (fun _ => hk)
  refine ⟨bytesAt_congr fun i hi => ?_, readU64_congr fun k hk => ?_⟩
  · rw [entry_add]; exact E (by rw [Kit.add_toNat (by rw [tn (by omega)]; fow), tn (by omega)]; fow)
  · have := UInt64.lt_iff_toNat_lt.mp hk
    rw [entry_add]; exact E (by rw [Kit.add_toNat (by fow)]; fow)

/-- The launch's record from the record written to a later machine of the run. -/
theorem frL {pid : Key} {as : List AccountView} {L pool : AccountView} {s w W t : SvmState} {R : Nat}
    {used now : UInt64} (hc : Ctx as s) (hH : InvH s R w) (hW : Wr w L pool used now = W) (hLm : L ∈ as)
    (hown : ownerOf s L = pid) (hlen : s.readU64 (L + 80) = 744) (hF : Prefix pid as L s W t) {i : UInt64}
    (hi : i.toNat < 712) : t.mem (L + 88 + i) = W.mem (L + 88 + i) := by
  obtain ⟨o, l⟩ := wL hc hH hW hLm hlen
  exact ((hF L hLm).1 (o.trans hown)).2.2.1 i (by rw [l, hlen]; exact UInt64.lt_iff_toNat_lt.mpr (by fow))
    (Or.inl (by omega)) (fun _ => hi)

theorem frL64 {pid : Key} {as : List AccountView} {L pool : AccountView} {s w W t : SvmState} {R : Nat}
    {used now : UInt64} (hc : Ctx as s) (hH : InvH s R w) (hW : Wr w L pool used now = W) (hLm : L ∈ as)
    (hown : ownerOf s L = pid) (hlen : s.readU64 (L + 80) = 744) (hF : Prefix pid as L s W t) {o : UInt64}
    (ho : o.toNat + 8 ≤ 712) : t.readU64 (L + 88 + o) = W.readU64 (L + 88 + o) :=
  readU64_congr fun k hk => by
    have := UInt64.lt_iff_toNat_lt.mp hk
    rw [UInt64.add_assoc]; exact frL hc hH hW hLm hown hlen hF (by rw [Kit.add_toNat (by fow)]; fow)

theorem glob_kdL {pid : Key} {as : List AccountView} {L : AccountView} {s t : SvmState} (G : Glob pid as L s t)
    (hp : L.toNat + 2 ^ 24 < 2 ^ 64) : Kd s t L NotW := fun i hi => by
  have := G.ldata i hi.1 (by
    unfold WrAt
    rw [Kit.add_toNat (by rw [Kit.add_toNat (by simp; omega)]; simp; omega), Kit.add_toNat (by simp; omega)]
    simp only [UInt64.reduceToNat]; omega)
  exact this

theorem used_toNat (r h : UInt64) : (if r < h then r else h).toNat = usedOf r.toNat h.toNat := by
  unfold usedOf; split
  · rename_i hlt; have := UInt64.lt_iff_toNat_lt.mp hlt; omega
  · rename_i hlt; have := mt UInt64.lt_iff_toNat_lt.mpr hlt; omega

/-! ## The fee, in numbers -/

theorem tc_toNat (u : UInt64) : (LeanLaunch.treasuryCut u).toNat = FairPresale.treasuryCut u.toNat := by
  simp [LeanLaunch.treasuryCut, feeOf, FairPresale.treasuryCut, fee, UInt64.toNat_div]
theorem bc_toNat (u : UInt64) : (LeanLaunch.buybackCut u).toNat = FairPresale.buybackCut u.toNat := by
  unfold LeanLaunch.buybackCut LeanLaunch.treasuryCut FairPresale.buybackCut fee feeOf
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp [UInt64.toNat_div]; omega))]
  simp [UInt64.toNat_div]

/-- The pool's share of the raise, as the program computes it, is the standard's. -/
theorem poolQ_toNat {u bps : UInt64} {dec : Bool} {q : UInt64}
    (h : q.toNat = if dec = true then u.toNat * bps.toNat / 10000 else (u - feeOf u).toNat) :
    q.toNat = poolQuote u.toNat bps.toNat dec := by
  unfold poolQuote fee
  rw [h]; cases dec
  · simp only [Bool.false_eq_true, ite_false]
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp [feeOf, UInt64.toNat_div]; omega))]
    simp [feeOf, UInt64.toNat_div]
  · rfl

/-- F6's last part (the raise reached the pool's vault), of the launch `L`. -/
def PoolAt (K : Consts) (venue : Key) (va vb : UInt64) (s s' : SvmState) (as : List AccountView) (L : AccountView) :
    Prop :=
  ∃ pl ∈ as, ∃ qv ∈ as, FairPresale.keyOf s pl = keyAt s' L adapter.poolAt ∧ ownerOf s' pl = venue ∧
    (keyAt s' pl va = FairPresale.keyOf s qv ∨ keyAt s' pl vb = FairPresale.keyOf s qv) ∧
    held s qv ≤ tokenAmount s' qv ∧
    (isSol adapter s L → tokenMint s' qv = nativeMintId ∧
      poolQuote (usedOf (raisedOf adapter s L) (hardOf adapter s L)) (FairPresale.word s L adapter.bpsAt)
        (decide (Declared adapter s L)) ≤ tokenAmount s' qv - held s qv + K.solDust) ∧
    (¬ isSol adapter s L → (∃ q ∈ as, FairPresale.keyOf s q = keyAt s L adapter.quoteVaultAt ∧
        tokenMint s' qv = tokenMint s' q) ∧
      poolQuote (usedOf (raisedOf adapter s L) (hardOf adapter s L)) (FairPresale.word s L adapter.bpsAt)
          (decide (Declared adapter s L)) ≤
        tokenAmount s' qv - held s qv + K.dust (poolQuote (usedOf (raisedOf adapter s L) (hardOf adapter s L))
          (FairPresale.word s L adapter.bpsAt) (decide (Declared adapter s L))))

theorem FD.eqL {pid : Key} {as : List AccountView} {s s' : SvmState} {L : AccountView} (D : FD pid as s s' L)
    {l : AccountView} (hl : l ∈ as) (h : IsLaunch adapter pid s l) (hn : ¬ Finalized adapter s l)
    (hf : Finalized adapter s' l) : l = L := D.only (P := fun l => l = L) rfl l hl h hn hf

/-- Fields as numbers, the same way on both sides. -/
macro "fnorm" : tactic => `(tactic| (simp only [tokenAmount, FairPresale.word, FairPresale.lamports, AccountView.dataPtr,
  ABI.accDataOffset, adapter, lProtoTok, lPool, lRaised, lHard, lPaidBack, lUsed, lPoolBps, Consts.dust, consts,
  raisedOf, hardOf, usedRec, paidBackOf, UInt64.toNat_div, dust, UInt64.reduceToNat] at *))
macro "fom" : tactic => `(tactic| (simp only [tokenAmount, FairPresale.word, FairPresale.lamports, AccountView.dataPtr,
  ABI.accDataOffset, adapter, lProtoTok, lPool, lRaised, lHard, lPaidBack, lUsed, lPoolBps, Consts.dust, consts,
  raisedOf, hardOf, usedRec, paidBackOf, UInt64.toNat_div, dust, UInt64.reduceToNat] at *; omega))

/-- The protocol's share, as the program computes it (`used − fee − pool's`, no wrap), is the standard's. -/
theorem protoQ_toNat {u bps q : UInt64} (hb : bps.toNat ≤ 9500)
    (h : q.toNat = u.toNat * bps.toNat / 10000) :
    (u - feeOf u - q).toNat = protoQuote u.toNat bps.toNat true := by
  have hq : q.toNat ≤ u.toNat - u.toNat / 20 := by
    rw [h]
    calc u.toNat * bps.toNat / 10000 ≤ u.toNat * 9500 / 10000 := Nat.div_le_div_right (Nat.mul_le_mul_left _ hb)
      _ ≤ u.toNat - u.toNat / 20 := by omega
  have hf : (feeOf u).toNat = u.toNat / 20 := by simp [feeOf, UInt64.toNat_div]
  have e1 : (u - feeOf u).toNat = u.toNat - u.toNat / 20 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hf]
  unfold protoQuote poolQuote fee
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), e1, h]
  simp

namespace V5

section
variable {pid : Key} {as : List AccountView} {s s' : SvmState} {a : FinAccs} {p : ProtoAccs} {pool : AccountView}
  {feeKind : UInt8} {pidp : Ptr} {o : Offer} {t : SvmState}

theorem notSigned (B : BeginOut pid as a p pool feeKind pidp s o t) : ¬ Signed s a.auth := fun h => by
  have := B.auth; simp only [Bool.not_eq_true', bne_eq_false_iff_eq] at this
  exact h (by simpa [SvmState.readU8] using this)

/-- F6's last part: the raise reached the pool's vault on the quote side. -/
theorem pool_part {net : Net} (D : FD pid as s s' a.launch) (B : BeginOut pid as a p pool feeKind pidp s o t)
    {x y : AccountView} {va vb : UInt64} (hx : x ∈ as) (hy : y ∈ as) (hpool : pool ∈ as) (hvp : a.venueProg ∈ as)
    (hqs : a.quoteSrc ∈ as) (poolK : keyAt s' a.launch adapter.poolAt = FairPresale.keyOf s pool)
    (kv : FairPresale.keyOf s a.venueProg = keyBytes net.venueProg) (F : PoolFacts a pool x y va vb o.quote s s') :
    PoolAt (consts net) (keyBytes net.venueProg) va vb s s' as a.launch := by
  obtain ⟨qv, hqv, f1, f2, f0, f3, f4⟩ := F
  have mq : qv ∈ as := by rcases hqv with rfl | rfl <;> assumption
  have qs : s'.readU8 (a.launch.dataPtr + lQuote) = s.readU8 (a.launch.dataPtr + lQuote) :=
    D.kdL.byte (o := 9) (by nwt)
  have hdec := @declared_iff s a.launch
  have decB : (!decide (Kit.key s (a.launch.dataPtr + lProto) = (0, 0, 0, 0))) = decide (Declared adapter s a.launch) :=
    Bool.eq_iff_iff.mpr (hdec.trans decide_eq_true_iff.symm)
  have pq := poolQ_toNat B.oquote
  rw [decB, used_toNat] at pq
  replace pq : o.quote.toNat = poolQuote (usedOf (raisedOf adapter s a.launch) (hardOf adapter s a.launch))
      (FairPresale.word s a.launch adapter.bpsAt) (decide (Declared adapter s a.launch)) := pq
  refine ⟨pool, hpool, qv, mq, poolK.symm, f1.trans ((D.keyOf hvp).trans kv), ?_, f0, fun hs => ?_, fun hs => ?_⟩
  · rcases f2 with e | e
    · exact Or.inl (e.symm.trans (D.keyOf mq))
    · exact Or.inr (e.symm.trans (D.keyOf mq))
  · obtain ⟨m, w⟩ := f3 (qs.trans hs)
    refine ⟨m.trans keyBytes_nativeMint, ?_⟩
    rw [← pq]; simpa [consts, solDust] using w
  · have hq : (s.readU8 (a.launch.dataPtr + lQuote) == 0) = false := by
      cases h' : (s.readU8 (a.launch.dataPtr + lQuote) == 0)
      · rfl
      · exact absurd (beq_iff_eq.mp h') hs
    obtain ⟨m, w⟩ := f4 (fun e => hs (qs.symm.trans e))
    refine ⟨⟨a.quoteSrc, hqs, B.qvault hq, m⟩, ?_⟩
    rw [← pq]; simpa [consts, Consts.dust] using w

end

/-- Standard bodies established on the Finalize path. The LP and protocol results are stated separately. -/
def FinalizeSlots (net : Net) (pid : Key) (s s' : SvmState) (as : List AccountView) : Prop :=
  F1.Body (consts net) adapter pid s s' as ∧ F3.Body adapter pid s s' as ∧ F4.Body (consts net) adapter pid s s' as ∧
  F5.Body (consts net) adapter pid s s' as ∧
  F6.Body (consts net) adapter (keyBytes net.venueProg) (vaOf net.venue) (vbOf net.venue) pid s s' as ∧
  F8a.Body adapter pid s s' as ∧ F8b.Body adapter pid s s' as ∧ F10.Body adapter pid s s' as ∧
  F12.Body adapter pid s s' as ∧ F8f.Body adapter pid s s' as ∧ H2.Body adapter pid s s' as ∧
  C1.Body adapter pid s s' as ∧ F8h.Body adapter pid s s' as

/-- The account links shared by all three venue-specific LP statements. Announce requires
the legacy LP mode byte (465) to be zero. Finalize reads the v5 LP terms instead, so the
legacy H1 implication is conditional on that stored value. -/
structure Final (net : Net) (pid : Key) (as : List AccountView) (a : FinAccs) (pool : AccountView)
    (s t : SvmState) : Prop where
  step : FD pid as s t a.launch
  poolKey : keyAt t a.launch adapter.poolAt = keyOf s pool
  vault : keyOf s a.vault = keyAt s a.launch adapter.vaultAt
  custody : tokenOwner t a.vault = keyOf s a.auth
  unsigned : ¬ Signed s a.auth
  flag : byte t a.launch lLpDone = byte s a.launch lLpDone
  handover : (Declared adapter s a.launch → byte s a.launch adapter.lpModeAt = 0) →
    H1.Body adapter (keyBytes net.venueProg) (lpOf net.venue) pid s t as

set_option maxHeartbeats 4000000 in
theorem settled_slots {pid : Key} {as : List AccountView} {net : Net} {a : FinAccs} {p : ProtoAccs} {pool : AccountView}
    {feeKind : UInt8} {pidp ix len : UInt64} {s s' : SvmState} {x y : AccountView}
    (hl : Laid s pid as ix len pidp) (H : Hyp pid as a p pool s) (hx : x ∈ as) (hy : y ∈ as)
    (keys : Destinations net a s feeKind)
    (O : Settled pid as a p pool x y (vaOf net.venue) (vbOf net.venue) feeKind pidp s s') :
    Final net pid as a pool s s' ∧ FinalizeSlots net pid s s' as := by
  obtain ⟨o, t, w, W, tE, left, B, hH, hW, ⟨pre, before, copy⟩, after, hlf, E, poolF⟩ := O
  obtain ⟨hkV, hk0, hk1⟩ := keys
  have hc := H.ctx
  have hLm : a.launch ∈ as := H.mem _ (by fmem)
  have hpl := H.pl (x := a.launch) (by fmem)
  have hown : ownerOf s a.launch = pid := B.own.trans hl.program
  have hFE : Prefix pid as a.launch s W tE := by
    rcases copy with rfl | ⟨k, h⟩
    · exact before.prefix
    · exact before.prefix.trans (Prefix.copy hc hLm (by unfold dataLen; rw [B.len]; rfl) h)
  have hF' := hFE.trans after.prefix
  have G' := glob_of hc hH hW hLm hown B.len hF'
  have GE := glob_of hc hH hW hLm hown B.len hFE
  have kE := glob_kdL GE hpl.2
  have k' := glob_kdL G' hpl.2
  have uW : W.readU64 (a.launch + 88 + 272) = (if s.readU64 (a.launch.dataPtr + lRaised) <
      s.readU64 (a.launch.dataPtr + lHard) then s.readU64 (a.launch.dataPtr + lRaised) else
      s.readU64 (a.launch.dataPtr + lHard)) := by rw [← hW]; exact Wr_used hpl.2
  have uE : tE.readU64 (a.launch.dataPtr + lUsed) = _ :=
    (frL64 hc hH hW hLm hown B.len hFE (o := 272) (by decide)).trans uW
  have u' := (frL64 hc hH hW hLm hown B.len hF' (o := 272) (by decide)).trans uW
  have st' : s'.mem (a.launch + 88 + 11) = FINALIZED :=
    (frL hc hH hW hLm hown B.len hF' (i := 11) (by decide)).trans (by rw [← hW]; exact Wr_state hpl.2)
  have poolK : keyAt s' a.launch adapter.poolAt = FairPresale.keyOf s pool := by
    have pP := H.pl (x := pool) (by fmem)
    have e1 : keyAt s' a.launch 320 = bytesAt W.mem (a.launch + 88 + 320) 32 := bytesAt_congr fun i hi => by
      rw [UInt64.add_assoc]
      exact frL hc hH hW hLm hown B.len hF' (by rw [Kit.add_toNat (by rw [tn (by omega)]; simp; omega), tn (by omega)]; simp; omega)
    have hpool : ∀ k : Nat, k < 32 → ¬ WrAt a.launch (pool + 8 + k.toUInt64) := fun k hk => by
      unfold WrAt
      rw [Kit.add_toNat (by rw [tn (by omega)]; rw [Kit.add_toNat (by simp; omega)]; simp; omega), tn (by omega),
        Kit.add_toNat (by simp; omega)]
      simp only [UInt64.reduceToNat]
      by_cases e : pool = a.launch
      · subst e; omega
      · have := hc.apart pool (H.mem _ (by fmem)) a.launch hLm e; omega
    rw [show keyAt s' a.launch adapter.poolAt = keyAt s' a.launch 320 from rfl, e1, ← hW, Wr_pool hpl.2 pP.2 hpool]
    exact High.keyOf' hH.1 pool ⟨by rw [Kit.add_toNat (by simp; omega)]; simp; omega,
      by rw [Kit.add_toNat (by simp; omega)]; simp; omega⟩
  have win := B.win
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at win
  obtain ⟨⟨⟨-, -⟩, -⟩, hpb⟩ := win
  have D : FD pid as s s' a.launch :=
    { memL := hLm, placedL := hpl.2, launch := ⟨hown, B.len, by have := B.mag; rwa [UInt64.add_zero] at this⟩, ann := beq_iff_eq.mp B.ann,
      distinct := hl.distinct, glob := G', fin' := st',
      used' := by
        show (s'.readU64 (a.launch + 88 + 272)).toNat = _
        rw [u', used_toNat]; rfl
      paid0 := by show (s.readU64 (a.launch + 88 + 288)).toNat = 0; rw [show s.readU64 (a.launch + 88 + 288) = 0 from hpb]; rfl }
  -- the launch's fields at the start of `finalizeEnd` and at the end are the ones at the start
  have qE : tE.readU8 (a.launch.dataPtr + lQuote) = s.readU8 (a.launch.dataPtr + lQuote) := kE.byte (o := 9) (by nwt)
  have tE' : tE.readU64 (a.launch.dataPtr + lProtoTok) = s.readU64 (a.launch.dataPtr + lProtoTok) :=
    UInt64.toNat_inj.mp (kE.word (o := 456) (fun k hk => by nwt) (by decide))
  have dE : Kit.key tE (a.launch.dataPtr + lProto) = Kit.key s (a.launch.dataPtr + lProto) :=
    key_eq_iff₂.mpr (kE.keyAt (o := 472) (fun k hk => by nwt) (by decide))
  have mm' : s'.readU8 (a.launch.dataPtr + lMintMode) = s.readU8 (a.launch.dataPtr + lMintMode) :=
    k'.byte (o := 464) (by nwt)
  have de' : bytesAt s'.mem (a.launch.dataPtr + lDest) 32 = bytesAt s.mem (a.launch.dataPtr + lDest) 32 :=
    k'.keyAt (o := 536) (fun k hk => by nwt) (by decide)
  unfold EndFacts at E
  simp only [] at E
  rw [qE, tE', dE, uE] at E
  obtain ⟨⟨Cv, Cq⟩, Ev, Ep, Et, Eb, Eh⟩ := E
  have hdec := @declared_iff s a.launch
  have ptq : ∀ x : UInt64, (if (!decide (Kit.key s (a.launch.dataPtr + lProto) = (0, 0, 0, 0))) = true then x
      else 0).toNat = if Declared adapter s a.launch then x.toNat else 0 := by
    intro x; by_cases hd : Declared adapter s a.launch
    · rw [ite_eq_left (hdec.mpr hd), ite_eq_left hd]
    · rw [ite_eq_right (mt hdec.mp hd), ite_eq_right hd]; rfl
  have fq := beq_iff_eq.mp B.quote
  have qsol : isSol adapter s a.launch ↔ s.readU8 (a.launch.dataPtr + lQuote) = 0 := Iff.rfl
  have mA : a.auth ∈ as := H.mem _ (by fmem)
  -- the quote, as a Boolean of the start
  have q0T : isSol adapter s a.launch → (s.readU8 (a.launch.dataPtr + lQuote) == 0) = true :=
    fun hs => beq_iff_eq.mpr (qsol.mp hs)
  have q0F : ¬ isSol adapter s a.launch → (s.readU8 (a.launch.dataPtr + lQuote) == 0) = false := fun hs => by
    cases h' : (s.readU8 (a.launch.dataPtr + lQuote) == 0)
    · rfl
    · exact absurd (qsol.mpr (beq_iff_eq.mp h')) hs
  have decB : (!decide (Kit.key s (a.launch.dataPtr + lProto) = (0, 0, 0, 0))) = decide (Declared adapter s a.launch) :=
    Bool.eq_iff_iff.mpr (hdec.trans decide_eq_true_iff.symm)
  rw [used_toNat] at Ep
  have cv : tokenOwner s' a.vault = FairPresale.keyOf s a.auth := Cv.1.trans (D.keyOf mA)
  -- what the vault and the purse paid, in the standard's words
  have vaultF : ∃ v ∈ as, FairPresale.keyOf s v = keyAt s a.launch adapter.vaultAt ∧
      tokenAmount s' v + (if Declared adapter s a.launch then FairPresale.word s a.launch adapter.protoTokensAt else 0) ≤
        tokenAmount s v ∧
      tokenAmount s v - tokenAmount s' v -
        (if Declared adapter s a.launch then FairPresale.word s a.launch adapter.protoTokensAt else 0) ≤
        FairPresale.word s a.launch adapter.poolTokensAt ∧
      FairPresale.word s a.launch adapter.poolTokensAt - (tokenAmount s v - tokenAmount s' v -
        (if Declared adapter s a.launch then FairPresale.word s a.launch adapter.protoTokensAt else 0)) ≤
        (consts net).dust (FairPresale.word s a.launch adapter.poolTokensAt) := by
    rw [B.ovault, B.otok, ptq] at Ev
    obtain ⟨e1, e2, e3, e4⟩ := Ev
    refine ⟨a.vault, H.mem _ (by fmem), B.vault, ?_⟩
    by_cases hd : Declared adapter s a.launch
    · simp only [ite_eq_left hd] at e1 e2 e3 e4 ⊢; fom
    · simp only [ite_eq_right hd] at e1 e2 e3 e4 ⊢; fom
  have purseS : isSol adapter s a.launch →
      lamports s' a.launch + usedOf (raisedOf adapter s a.launch) (hardOf adapter s a.launch) = lamports s a.launch :=
    fun hs => by
      rw [ite_eq_left (q0T hs), B.opurse, ite_eq_left (q0T hs), ite_eq_left (q0T hs)] at Ep
      obtain ⟨e1, e2, e3⟩ := Ep
      fom
  have purseU : ¬ isSol adapter s a.launch → ∃ q ∈ as, FairPresale.keyOf s q = keyAt s a.launch adapter.quoteVaultAt ∧
      tokenAmount s' q ≤ tokenAmount s q ∧
      tokenAmount s q - tokenAmount s' q ≤ usedOf (raisedOf adapter s a.launch) (hardOf adapter s a.launch) ∧
      usedOf (raisedOf adapter s a.launch) (hardOf adapter s a.launch) - (tokenAmount s q - tokenAmount s' q) ≤
        (consts net).dust (poolQuote (usedOf (raisedOf adapter s a.launch) (hardOf adapter s a.launch))
          (FairPresale.word s a.launch adapter.bpsAt) (decide (Declared adapter s a.launch))) := fun hs => by
    have hq := q0F hs
    rw [ite_eq_right (Bool.ne_true_of_eq_false hq), B.opurse, ite_eq_right (Bool.ne_true_of_eq_false hq),
      ite_eq_right (Bool.ne_true_of_eq_false hq)] at Ep
    obtain ⟨e1, e2, e3⟩ := Ep
    have pq := poolQ_toNat B.oquote
    rw [decB, used_toNat] at pq
    refine ⟨a.quoteSrc, H.mem _ (by fmem), B.qvault hq, ?_⟩
    have e4 : (dust o.quote).toNat = o.quote.toNat / 100000 := by simp [dust, UInt64.toNat_div]
    rw [e4, pq] at e3
    fom
  have flag : byte s' a.launch lLpDone = byte s a.launch lLpDone := by
    unfold byte
    rw [frL hc hH hW hLm hown B.len hF' (i := lLpDone) (by decide), ← hW]
    rw [Wr_out hpl.2 (by unfold WrAt lLpDone; wr_tn), hH.1 _ (by
      simp only [lLpDone, UInt64.toNat_add, UInt64.reduceToNat]
      omega)]
  refine ⟨⟨D, poolK, B.vault, cv, notSigned B, flag, ?h1⟩, ?_⟩
  case h1 =>
    intro legacy l hl h hn hf hd; obtain rfl := D.eqL hl h hn hf
    have hd' := hdec.mpr hd
    obtain ⟨kp, fz, kd, kt, kq⟩ := B.proto hd'
    obtain ⟨Etok, Epq, Emint⟩ := Eh hd'
    have oq := B.oquote
    rw [ite_eq_left hd'] at oq
    have pq := protoQ_toNat (by have := UInt64.le_iff_toNat_le.mp (of_decide_eq_true B.bps); simpa using this) oq
    rw [used_toNat] at pq
    refine ⟨⟨p.prog, H.mem _ (by fmem), kp, ?_⟩, ⟨p.tok, H.mem _ (by fmem), kt, ?_⟩, fun hs => ?_, fun hs => ?_,
      fun hm => ?_, fun e => absurd (legacy hd) e⟩
    · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := fz
      exact ⟨a1, a2, p.pdata, H.mem _ (by fmem), a3, a4, a5, a6, a7, a8⟩
    · rw [B.optok] at Etok; fom
    · rw [ite_eq_left (q0T hs), B.opq, ite_eq_left (q0T hs), B.oproto, pq] at Epq
      exact ⟨p.dest, H.mem _ (by fmem), kd, by fom⟩
    · have hq := q0F hs
      rw [ite_eq_right (Bool.ne_true_of_eq_false hq), B.opq, ite_eq_right (Bool.ne_true_of_eq_false hq), B.oproto, pq] at Epq
      exact ⟨p.quote, H.mem _ (by fmem), kq hq, by fom⟩
    · rw [mm'] at Emint
      have c : (!s.readU8 (a.launch.dataPtr + lMintMode) == 0) = true := by
        simp only [Bool.not_eq_true', beq_eq_false_iff_ne]; exact hm
      obtain ⟨m1, m2⟩ := Emint c
      exact ⟨a.mint, H.mem _ (by fmem), B.mint,
        by show (s'.readU32 (a.mint + 88 + 0)).toNat = 1; rw [m1]; rfl, (key_eq_iff.mp m2).trans de'⟩
  refine ⟨D.f1 _, D.f3, ?f4, D.f5 _, ?f6, ?f8a, D.f8b, D.f10, D.f12, ?f8f, ?h2, ?c1, ?f8h⟩
  case f4 =>
    intro l hl h hn hf; obtain rfl := D.eqL hl h hn hf
    refine ⟨D.used', fun hs => ?_, fun hs => ?_⟩
    · have hq0 : (s.readU8 (a.launch.dataPtr + lQuote) == 0) = true := beq_iff_eq.mpr (qsol.mp hs)
      obtain ⟨kt, kb⟩ := hk0 (fq.symm.trans (qsol.mp hs))
      rw [ite_eq_left hq0, B.otre, ite_eq_left hq0] at Et
      rw [ite_eq_left hq0, B.obuy, ite_eq_left hq0, ite_eq_left hq0] at Eb
      refine ⟨a.treasury, H.mem _ (by fmem), a.buyback, H.mem _ (by fmem), kt, kb, ?_, left.toNat, hlf, ?_⟩
      · unfold lamports; rw [Et, tc_toNat, used_toNat]; rfl
      · have bl : ∀ u : UInt64, (LeanLaunch.buybackCut u + left).toNat = (LeanLaunch.buybackCut u).toNat + left.toNat :=
          fun u => by
            rw [UInt64.toNat_add]; apply Nat.mod_eq_of_lt
            have := bc_toNat u; have := u.toNat_lt; unfold FairPresale.buybackCut fee at *; omega
        unfold lamports; rw [Eb, bl, bc_toNat, used_toNat, Nat.add_assoc]; rfl
    · have hq0 : (s.readU8 (a.launch.dataPtr + lQuote) == 0) = false := by
        cases h' : (s.readU8 (a.launch.dataPtr + lQuote) == 0)
        · rfl
        · exact absurd (qsol.mpr (beq_iff_eq.mp h')) hs
      obtain ⟨kt, kb⟩ := hk1 (fun e => hs (qsol.mpr (fq.trans e)))
      rw [ite_eq_right (Bool.ne_true_of_eq_false hq0), B.otre, ite_eq_right (Bool.ne_true_of_eq_false hq0)] at Et
      rw [ite_eq_right (Bool.ne_true_of_eq_false hq0), B.obuy, ite_eq_right (Bool.ne_true_of_eq_false hq0),
        ite_eq_right (Bool.ne_true_of_eq_false hq0), UInt64.add_zero] at Eb
      refine ⟨a.treasury, H.mem _ (by fmem), a.buyback, H.mem _ (by fmem), kt, kb, ?_, ?_⟩
      · unfold tokenAmount FairPresale.word; rw [Et, tc_toNat, used_toNat]; rfl
      · unfold tokenAmount FairPresale.word; rw [Eb, bc_toNat, used_toNat]; rfl
  case f6 =>
    intro l hl h hn hf; obtain rfl := D.eqL hl h hn hf
    exact ⟨vaultF, purseS, purseU, pool_part D B hx hy (H.mem _ (by fmem)) (H.mem _ (by fmem))
      (H.mem _ (by fmem)) poolK hkV poolF⟩
  case f8a =>
    exact D.f8a purseS fun hs => by obtain ⟨q, hq, k, e1, e2, -⟩ := purseU hs; exact ⟨q, hq, k, e1, e2⟩
  case h2 =>
    exact D.h2 (by obtain ⟨v, hv, k, e1, e2, -⟩ := vaultF; exact ⟨v, hv, k, e1, e2⟩)
  case f8f =>
    intro l hl h hn hf; obtain rfl := D.eqL hl h hn hf
    refine ⟨D.paid0, ?_, D.raisedO hLm D.launch, by rw [D.paidO hLm D.launch, D.paid0]⟩
    show FairPresale.word s' a.launch adapter.usedAt ≤ _
    rw [show FairPresale.word s' a.launch adapter.usedAt = _ from D.used']
    exact Nat.min_le_left _ _
  case c1 =>
    intro l hl v hvm hkv
    refine ⟨fun h1 h2 => absurd (D.launch_of hl h2) h1, fun h1 _ _ hch _ => ?_⟩
    by_cases hL : l = a.launch
    · subst hL
      have kv' : keyAt s' a.launch adapter.vaultAt = keyAt s a.launch adapter.vaultAt :=
        k'.keyAt (o := 48) (fun k hk => by nwt) (by decide)
      have kq' : keyAt s' a.launch adapter.quoteVaultAt = keyAt s a.launch adapter.quoteVaultAt :=
        k'.keyAt (o := 80) (fun k hk => by nwt) (by decide)
      have qs' : byte s' a.launch adapter.quoteAt = byte s a.launch adapter.quoteAt := k'.byte (o := 9) (by nwt)
      rcases hkv with hk | ⟨hs, hk⟩
      · rw [kv'] at hk
        obtain rfl := D.distinct v hvm a.vault (H.mem _ (by fmem)) (hk.trans B.vault.symm)
        exact ⟨Cv.2, Cv.1.trans ((D.keyOf mA).trans B.cvault.1.symm)⟩
      · rw [kq'] at hk
        have hs0 : ¬ isSol adapter s a.launch := fun e => hs (qs'.trans e)
        obtain rfl := D.distinct v hvm a.quoteSrc (H.mem _ (by fmem)) (hk.trans (B.qvault (q0F hs0)).symm)
        obtain ⟨c1, c2⟩ := Cq (q0F hs0)
        exact ⟨c2, c1.trans ((D.keyOf mA).trans (B.cquote (q0F hs0)).1.symm)⟩
    · obtain ⟨i, hi, hne⟩ := hch
      have hi' : i < 744 := by have : adapter.launchLen.toNat = 744 := rfl; omega
      exact absurd ((D.other hl h1 hL).2.1 i.toUInt64 (by rw [tn (by omega)]; exact hi')) hne
  case f8h =>
    intro l hl hy _ hpre
    have h := D.launch_of hl hy
    have e1 : FairPresale.word s' l lRaised = FairPresale.word s l lRaised := D.raisedO hl h
    have e2 : FairPresale.word s' l lHard = FairPresale.word s l lHard :=
      D.word hl h (o := lHard) (fun k hk => by nwt) (by decide)
    have e3 : FairPresale.word s l lRaised ≤ FairPresale.word s l lHard := hpre h
    show FairPresale.word s' l lRaised ≤ FairPresale.word s' l lHard
    omega

/-- Only the three venue tags correspond to deployable builds. The parsed dispatcher's
fallback branch is CPMM, while the standard's offset fallback is DAMM. -/
def KnownVenue (net : Net) : Prop := net.venue = 1 ∨ net.venue = 2 ∨ net.venue = 3

abbrev poolIndex (net : Net) : Nat := if net.venue == 1 then 13 else if net.venue == 3 then 16 else 15

theorem finalize_slots {pid : Key} {as : List AccountView} {net : Net} {pidp ix len : UInt64} {s t : SvmState}
    (venue : KnownVenue net) (hl : Laid s pid as ix len pidp) (hk : OwnedKept s.cpiHandler pid as)
    (out : FinalizeResult net pid as len pidp s t) :
    Final net pid as (common as) (acc as (poolIndex net)) s t ∧ FinalizeSlots net pid s t as := by
  obtain ⟨kind, keys, h⟩ := out
  unfold poolIndex
  rcases venue with v | v | v <;> rw [v] at h ⊢
  · obtain ⟨_, n, settled, -⟩ := h
    apply settled_slots (x := acc as 15) (y := acc as 16) hl (inputs hl hk 21 13 _ n (by decide) (by decide))
      (acc_mem (by omega)) (acc_mem (by omega)) keys
    rw [v]; exact settled
  · obtain ⟨_, n, settled, -⟩ := h
    apply settled_slots (x := acc as 18) (y := acc as 19) hl (inputs hl hk 24 15 _ n (by decide) (by decide))
      (acc_mem (by omega)) (acc_mem (by omega)) keys
    rw [v]; exact settled
  · obtain ⟨_, n, settled, -⟩ := h
    apply settled_slots (x := acc as 18) (y := acc as 19) hl (inputs hl hk 25 16 _ n (by decide) (by decide))
      (acc_mem (by omega)) (acc_mem (by omega)) keys
    rw [v]; exact settled

end V5
end LeanLaunch.Proofs.Fin
