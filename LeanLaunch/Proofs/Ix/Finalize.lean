import LeanLaunch.Proofs.Ix.FinalizeAll

/-! Finalize, on each venue: every slot's body of every run (`AllSlots`). -/

open LeanSVM Kit LeanSVM.CPI LeanLaunch FairPresale
open LeanLaunch.Proofs.Claims (Kd Kd.word Kd.byte Kd.keyAt)

namespace LeanLaunch.Proofs

open Fin

/-- The build's addresses a Finalize checks: the venue's program, and the fee destinations of the quote it answers. -/
theorem finalizeKeys_ok {net : Net} {qm tr bb vp v0 v1 v7 : AccountView} {s s' : SvmState} {k : UInt8}
    (h : finalizeKeys net qm tr bb vp v0 v1 v7 s = .ok k s') :
    s' = s ∧ FairPresale.keyOf s vp = keyBytes net.venueProg ∧
    (k = 0 → FairPresale.keyOf s tr = keyBytes net.treasury ∧ FairPresale.keyOf s bb = keyBytes net.buyback) ∧
    (k ≠ 0 → FairPresale.keyOf s tr = keyBytes net.treasuryUsdc ∧ FairPresale.keyOf s bb = keyBytes net.buybackUsdc) := by
  unfold finalizeKeys at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨e, kv⟩ := requireKeyIs_ok h1; replace e := e.symm; subst e
  by_cases v2 : (net.venue == 2) = true <;> simp only [v2, ite_true, ite_false, Bool.false_eq_true] at h
  · obtain ⟨_, s2, h2, h⟩ := bind_ok h
    obtain ⟨e, -⟩ := requireKeyIs_ok h2; replace e := e.symm; subst e
    obtain ⟨_, s2, h2, h⟩ := bind_ok h
    obtain ⟨e, -⟩ := requireKeyIs_ok h2; replace e := e.symm; subst e
    obtain ⟨_, s2, h2, h⟩ := bind_ok h
    obtain ⟨e, -⟩ := requireKeyIs_ok h2; replace e := e.symm; subst e
    obtain ⟨b, s1, h1, h⟩ := bind_ok h
    obtain ⟨e, -⟩ := keyIs_ok h1; replace e := e.symm; subst e
    split at h
    · obtain ⟨_, s2, h2, h⟩ := bind_ok h
      obtain ⟨e, kt⟩ := requireKeyIs_ok h2; replace e := e.symm; subst e
      obtain ⟨_, s2, h2, h⟩ := bind_ok h
      obtain ⟨e, kb⟩ := requireKeyIs_ok h2; replace e := e.symm; subst e
      obtain ⟨e1, e2⟩ := pure_ok h
      subst e1 e2
      exact ⟨rfl, kv, fun _ => ⟨kt, kb⟩, fun h0 => absurd rfl h0⟩
    · obtain ⟨_, s2, h2, h⟩ := bind_ok h
      obtain ⟨e, -⟩ := requireKeyIs_ok h2; replace e := e.symm; subst e
      obtain ⟨_, s2, h2, h⟩ := bind_ok h
      obtain ⟨e, kt⟩ := requireKeyIs_ok h2; replace e := e.symm; subst e
      obtain ⟨_, s2, h2, h⟩ := bind_ok h
      obtain ⟨e, kb⟩ := requireKeyIs_ok h2; replace e := e.symm; subst e
      obtain ⟨e1, e2⟩ := pure_ok h
      subst e1 e2
      exact ⟨rfl, kv, fun h0 => absurd h0 (by decide), fun _ => ⟨kt, kb⟩⟩
  · skip
    obtain ⟨b, s1, h1, h⟩ := bind_ok h
    obtain ⟨e, -⟩ := keyIs_ok h1; replace e := e.symm; subst e
    split at h
    · obtain ⟨_, s2, h2, h⟩ := bind_ok h
      obtain ⟨e, kt⟩ := requireKeyIs_ok h2; replace e := e.symm; subst e
      obtain ⟨_, s2, h2, h⟩ := bind_ok h
      obtain ⟨e, kb⟩ := requireKeyIs_ok h2; replace e := e.symm; subst e
      obtain ⟨e1, e2⟩ := pure_ok h
      subst e1 e2
      exact ⟨rfl, kv, fun _ => ⟨kt, kb⟩, fun h0 => absurd rfl h0⟩
    · obtain ⟨_, s2, h2, h⟩ := bind_ok h
      obtain ⟨e, -⟩ := requireKeyIs_ok h2; replace e := e.symm; subst e
      obtain ⟨_, s2, h2, h⟩ := bind_ok h
      obtain ⟨e, kt⟩ := requireKeyIs_ok h2; replace e := e.symm; subst e
      obtain ⟨_, s2, h2, h⟩ := bind_ok h
      obtain ⟨e, kb⟩ := requireKeyIs_ok h2; replace e := e.symm; subst e
      obtain ⟨e1, e2⟩ := pure_ok h
      subst e1 e2
      exact ⟨rfl, kv, fun h0 => absurd h0 (by decide), fun _ => ⟨kt, kb⟩⟩

section
variable {pid : Key} {as : List AccountView} {s s' : SvmState} {a : FinAccs} {p : ProtoAccs} {pool : AccountView}
  {feeKind : UInt8} {pidp : Ptr} {o : Offer} {t : SvmState}

theorem notSigned (B : BeginOut pid as a p pool feeKind pidp s o t) : ¬ Signed s a.auth := fun h => by
  have := B.auth; simp only [Bool.not_eq_true', bne_eq_false_iff_eq, beq_iff_eq] at this
  exact h (by simpa [SvmState.readU8] using this)

theorem declared_key (hd : Declared adapter s a.launch) : Kit.key s (a.launch.dataPtr + lProto) ≠ (0, 0, 0, 0) := by
  have := declared_iff.mpr hd; simpa using this

/-- No LP handed over (DAMM v2 refuses it before anything moves). -/
theorem lp_none {as : List AccountView} {s' : SvmState} {v : Key} {o : UInt64} (nh : ¬ HandedAt s a.launch.dataPtr) :
    LpAt v o s s' as a.launch :=
  fun hd hm => (nh ⟨declared_key hd, hm⟩).elim

/-- The LP's part, on the Lean AMM and CPMM: burned (F7), or handed over (H1). -/
theorem lp_parts (D : FD pid as s s' a.launch) (B : BeginOut pid as a p pool feeKind pidp s o t)
    {lp lpMint : AccountView} {lpOff : UInt64} {venue : Key} (hlp : lp ∈ as) (hA : a.auth ∈ as) (hP : p.lp ∈ as)
    (hm : lpMint ∈ as) (hV : a.vault ∈ as) (hpool : pool ∈ as) (hvp : a.venueProg ∈ as)
    (poolK : keyAt s' a.launch adapter.poolAt = FairPresale.keyOf s pool)
    (kv : FairPresale.keyOf s a.venueProg = venue)
    (cv : tokenOwner s' a.vault = FairPresale.keyOf s a.auth) (F : LpFacts a p o pool lpOff lp lpMint s') :
    F7burnAt venue lpOff s s' as a.launch ∧ LpAt venue lpOff s s' as a.launch := by
  obtain ⟨kpo, kpl, k1, k2, k3, k4, k5, k6⟩ := F
  have PT : ∃ pl ∈ as, FairPresale.keyOf s pl = keyAt s' a.launch adapter.poolAt ∧ ownerOf s' pl = venue ∧
      keyAt s' pl lpOff = FairPresale.keyOf s lpMint :=
    ⟨pool, hpool, poolK.symm, kpo.trans ((D.keyOf hvp).trans kv), kpl.symm.trans (D.keyOf hm)⟩
  have hk : Kit.key s' (a.launch.dataPtr + lProto) = Kit.key s (a.launch.dataPtr + lProto) :=
    key_eq_iff₂.mpr (D.kdL.keyAt (o := 472) (fun k hk => by nwt) (by decide))
  have hb : s'.readU8 (a.launch.dataPtr + lLpMode) = s.readU8 (a.launch.dataPtr + lLpMode) := D.kdL.byte (o := 465) (by nwt)
  refine ⟨fun hn => ⟨lp, hlp, a.auth, hA, lpMint, hm, a.vault, hV, k1.symm.trans (D.keyOf hA), notSigned B,
    by simp [tokenAmount, word, k2], B.vault, cv, k3.trans (D.keyOf hm), k4, k6 fun ⟨h1, h2⟩ => ?_, PT⟩, fun hd hm' => ?_⟩
  · rw [hk] at h1; rw [hb] at h2
    rcases hn with nd | z
    · exact nd (declared_iff.mp (by simpa using h1))
    · exact h2 z
  obtain ⟨e1, e2, e3, e4⟩ := k5 ⟨by rw [hk]; exact declared_key hd, by rw [hb]; exact hm'⟩
  refine ⟨p.lp, hP, lpMint, hm, e1.trans (D.kdL.keyAt (o := 536) (fun k hk => by nwt) (by decide)),
    e3.trans (D.keyOf hm), k4, ?_, e4, PT⟩
  rw [B.oplp] at e2
  show (if 72 ≤ (s.readU64 (p.lp + 80)).toNat then (s.readU64 (p.lp + 88 + 64)).toNat else 0) <
    (s'.readU64 (p.lp + 88 + 64)).toNat
  have hc : 72 ≤ s.readU64 (p.lp + 80) ↔ 72 ≤ (s.readU64 (p.lp + 80)).toNat := UInt64.le_iff_toNat_le
  by_cases hl : 72 ≤ s.readU64 (p.lp + 80)
  · rw [if_pos hl] at e2; rw [if_pos (hc.mp hl)]; exact e2
  · rw [if_neg hl] at e2; rw [if_neg (mt hc.mpr hl)]; simpa using e2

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

variable {net : Net} {pid : Key} {s s' : SvmState} {as : List AccountView} {ix len pidp : UInt64}

theorem stack_ok (hl : Laid s pid as ix len pidp) : StackOk 1000000 s := by unfold StackOk; rw [hl.stack]; decide

theorem acc_in {i : Nat} (h : i < as.length) : acc as i ∈ as := by
  unfold acc; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact List.getElem_mem h

set_option hygiene false in
/-- A Finalize's account `i` is one of the run's: the venue's, or a protocol's (when the launch pins one). -/
macro "pmem" : tactic => `(tactic| first | exact acc_in (by omega) |
  ((try dsimp only); split; (apply acc_in; have := hbp ‹_›; simp_all; omega); exact acc_in (by omega)))

set_option maxHeartbeats 2000000 in
/-- Finalize, on the build's venue, with the six protocol accounts after the venue's when the launch pins one. -/
theorem finalize_all (hl : Laid s pid as ix len pidp) (hk : OwnedKept s.cpiHandler pid as)
    (hn : (accountsOf net.venue 4).toNat ≤ as.length)
    (hp : protoOf s as = true → (accountsOf net.venue 4).toNat + 6 ≤ as.length)
    (hv : net.venue = 1 ∨ net.venue = 2 ∨ net.venue = 3)
    (h : finalizeParsed net as ix len pidp s = .ok () s') : AllSlots net pid s s' as := by
  unfold finalizeParsed at h
  obtain ⟨b, s1, h1, h⟩ := bind_ok h
  obtain ⟨e, hb⟩ := fdeclared_ok h1; replace e := e.symm; subst e
  have hbp : b = true → (accountsOf net.venue 4).toNat + 6 ≤ as.length := fun e => hp (by rw [protoOf, ← hb]; exact e)
  have pm : ∀ base i, i < 6 → (b = true → base + 6 ≤ as.length) → 0 < as.length →
      (if b = true then acc as (base + i) else acc as 0) ∈ as := fun base i hi hB h0 => by
    split
    · exact acc_in (by have := hB ‹_›; omega)
    · exact acc_in h0
  by_cases v1 : net.venue = 1
  · have n19 : (accountsOf net.venue 4).toNat = 19 := by unfold accountsOf; simp [v1]
    rw [if_pos (by simp [v1])] at h
    obtain ⟨_, s2, h2, h⟩ := bind_ok h
    obtain ⟨_, e⟩ := require_ok h2; replace e := e.symm; subst e
    obtain ⟨k, s2, h2, h⟩ := bind_ok h
    obtain ⟨e, kv, k0, k1⟩ := finalizeKeys_ok h2; replace e := e.symm; subst e
    exact (fun H => match finalizeAmm_ok H h with
      | ⟨_, O⟩ => out_slots hl H O k0 k1 fun o t D B V poolK cv => by
        have L := lp_parts D B (acc_in (by omega)) (acc_in (by omega)) (H.mem _ (by fmem)) (acc_in (by omega))
          (acc_in (by omega)) (H.mem _ (by fmem)) (H.mem _ (by fmem)) poolK kv cv V.1
        have P := pool_part D B (acc_in (by omega)) (acc_in (by omega)) (H.mem _ (by fmem)) (H.mem _ (by fmem))
          (H.mem _ (by fmem)) poolK kv V.2
        rw [show lpOf net.venue = 144 by simp [lpOf, v1], show vaOf net.venue = 80 by simp [vaOf, v1],
          show vbOf net.venue = 112 by simp [vbOf, vaOf, v1]]
        exact ⟨fun h3 => absurd (v1 ▸ h3) (by decide), fun _ => L.1, L.2, P⟩)
      ⟨LeanLaunch.Proofs.Fin.Laid.ctx hl, stack_ok hl, hk, fun x hx => by
        simp only [fa, List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> pmem⟩
  rw [if_neg (by simp [v1])] at h
  by_cases v3 : net.venue = 3
  · have n22 : (accountsOf net.venue 4).toNat = 22 := by unfold accountsOf; simp [v3]
    rw [if_pos (by simp [v3])] at h
    obtain ⟨_, s2, h2, h⟩ := bind_ok h
    obtain ⟨_, e⟩ := require_ok h2; replace e := e.symm; subst e
    obtain ⟨k, s2, h2, h⟩ := bind_ok h
    obtain ⟨e, kv, k0, k1⟩ := finalizeKeys_ok h2; replace e := e.symm; subst e
    exact (fun H => match finalizeDamm_ok H h with
      | ⟨_, O⟩ => out_slots hl H O k0 k1 fun o t D B V poolK cv => by
        obtain ⟨⟨o0, o1, o2, o3, o4, o5, w1, w2, w3, w4, w5, a1⟩, nh, G⟩ := V
        have P := pool_part D B (acc_in (by omega)) (acc_in (by omega)) (H.mem _ (by fmem)) (H.mem _ (by fmem))
          (H.mem _ (by fmem)) poolK kv G
        rw [show vaOf net.venue = 232 by simp [vaOf, v3], show vbOf net.venue = 264 by simp [vbOf, vaOf, v3]]
        exact ⟨fun _ => ⟨acc as 17, acc_in (by omega), acc as 14, acc_in (by omega), acc as 2, acc_in (by omega),
            o1.trans ((D.keyOf (acc_in (by omega))).trans kv), o2.symm.trans ((D.keyOf (acc_in (by omega))).trans poolK.symm),
            w1, w2, w3, w4, w5, o3.symm.trans o4, o5.symm.trans (D.keyOf (acc_in (by omega))), notSigned B, a1,
            ⟨acc as 3, acc_in (by omega), B.vault, cv⟩, acc as 16, acc_in (by omega), poolK.symm,
            o0.trans ((D.keyOf (acc_in (by omega))).trans kv)⟩,
          fun h3 => absurd v3 h3, lp_none nh, P⟩)
      ⟨LeanLaunch.Proofs.Fin.Laid.ctx hl, stack_ok hl, hk, fun x hx => by
        simp only [fa, List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> pmem⟩
  · have v2 : net.venue = 2 := by rcases hv with e | e | e <;> simp_all
    have n24 : (accountsOf net.venue 4).toNat = 24 := by unfold accountsOf; simp [v2]
    rw [if_neg (by simp [v3])] at h
    obtain ⟨_, s2, h2, h⟩ := bind_ok h
    obtain ⟨_, e⟩ := require_ok h2; replace e := e.symm; subst e
    obtain ⟨k, s2, h2, h⟩ := bind_ok h
    obtain ⟨e, kv, k0, k1⟩ := finalizeKeys_ok h2; replace e := e.symm; subst e
    exact (fun H => match finalizeCpmm_ok H h with
      | ⟨_, O⟩ => out_slots hl H O k0 k1 fun o t D B V poolK cv => by
        have L := lp_parts D B (acc_in (by omega)) (acc_in (by omega)) (H.mem _ (by fmem)) (acc_in (by omega))
          (acc_in (by omega)) (H.mem _ (by fmem)) (H.mem _ (by fmem)) poolK kv cv V.1
        have P := pool_part D B (acc_in (by omega)) (acc_in (by omega)) (H.mem _ (by fmem)) (H.mem _ (by fmem))
          (H.mem _ (by fmem)) poolK kv V.2
        rw [show lpOf net.venue = 136 by simp [lpOf, v2], show vaOf net.venue = 72 by simp [vaOf, v2],
          show vbOf net.venue = 104 by simp [vbOf, vaOf, v2]]
        exact ⟨fun h3 => absurd h3 v3, fun _ => L.1, L.2, P⟩)
      ⟨LeanLaunch.Proofs.Fin.Laid.ctx hl, stack_ok hl, hk, fun x hx => by
        simp only [fa, List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> pmem⟩

end LeanLaunch.Proofs
