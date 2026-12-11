import LeanLaunch.Proofs.Ix.FinalizeRec

/-! Each venue's Finalize, walked block by block: the venue's read-only checks, `finalizeBegin`, the venue's calls,
`finalizeEnd`, and what the end of the instruction read (the LP burned or handed over; the position locked). -/

open LeanSVM Kit LeanSVM.CPI LeanLaunch FairPresale

namespace LeanLaunch.Proofs.Fin

/-- `measureWsol` reads only, and what the venue left of a SOL offer is at most `solDust`. -/
theorem measureWsol_ok {a : FinAccs} {s s' : SvmState} {v : UInt64} (h : measureWsol a s = .ok v s') :
    s' = s ∧ v.toNat ≤ 16 := by
  unfold measureWsol at h
  obtain ⟨q, s1, h1, h⟩ := bind_ok h
  rw [load8_apply] at h1; cases h1
  split at h
  · obtain ⟨x, s2, h2, h⟩ := bind_ok h
    rw [readDataU64_apply] at h2; cases h2
    obtain ⟨_, s3, h3, h⟩ := bind_ok h
    obtain ⟨c, e⟩ := require_ok h3; subst e
    obtain ⟨e1, e2⟩ := pure_ok h; subst e1 e2
    exact ⟨rfl, by have := UInt64.le_iff_toNat_le.mp (of_decide_eq_true c); simpa [solDust] using this⟩
  · obtain ⟨e1, e2⟩ := pure_ok h; subst e1 e2; exact ⟨rfl, by decide⟩
theorem ro_ammPool (a : FinAccs) (v : AmmAccs) (ix : Ptr) : ReadOnly (ammPool a v ix) := by
  unfold ammPool; simp only [side]; fro
theorem ro_cpmmPre (v : CpmmAccs) (ix : Ptr) : ReadOnly (cpmmPre v ix) := by unfold cpmmPre requireKeyIs; fro
theorem ro_lpHanded (d : Ptr) : ReadOnly (lpHanded d) := by unfold lpHanded declared; fro

/-- The launch hands its LP to its protocol: it pins one, and its LP mode is not 0. -/
def HandedAt (s : SvmState) (d : Ptr) : Prop := Kit.key s (d + lProto) ≠ (0, 0, 0, 0) ∧ s.readU8 (d + lLpMode) ≠ 0

theorem lpHanded_ok {d : Ptr} {s s' : SvmState} {b : Bool} (h : lpHanded d s = .ok b s') :
    s' = s ∧ (b = true ↔ HandedAt s d) := by
  unfold lpHanded at h
  obtain ⟨c, s1, h1, h⟩ := bind_ok h
  obtain ⟨e, hc⟩ := fdeclared_ok h1
  replace e := e.symm; subst e hc
  by_cases hk : Kit.key s (d + lProto) = (0, 0, 0, 0)
  · simp only [hk, decide_true, Bool.not_true, Bool.false_eq_true, ite_false] at h
    obtain ⟨e1, e2⟩ := pure_ok h
    replace e2 := e2.symm; subst e1 e2
    exact ⟨rfl, by simp [HandedAt, hk]⟩
  · simp only [hk, decide_false, Bool.not_false, ite_true] at h
    obtain ⟨v, s2, h2, h⟩ := bind_ok h
    rw [load8_apply] at h2; cases h2
    obtain ⟨e1, e2⟩ := pure_ok h
    replace e2 := e2.symm; subst e1 e2
    exact ⟨rfl, by simp [HandedAt, hk]⟩

theorem dammPre_ok {a : FinAccs} {v : DammAccs} {ix : Ptr} {s s' : SvmState} {q : Bool}
    (h : dammPre a v ix s = .ok q s') : s' = s ∧ ¬ HandedAt s a.launch.dataPtr := by
  unfold dammPre at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨e, -⟩ := requireKeyIs_ok h1; replace e := e.symm; subst e
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨e, -⟩ := requireKeyIs_ok h1; replace e := e.symm; subst e
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  have e := ro_tokenKind _ _ _ _ h1; replace e := e.symm; subst e
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨_, e⟩ := require_ok h1; replace e := e.symm; subst e
  obtain ⟨b, s1, h1, h⟩ := bind_ok h
  obtain ⟨e, hb⟩ := lpHanded_ok h1; replace e := e.symm; subst e
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hn, e⟩ := require_ok h1; replace e := e.symm; subst e
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  rw [load8_apply] at h1; cases h1
  obtain ⟨_, e⟩ := pure_ok h; replace e := e.symm; subst e
  refine ⟨rfl, fun hh => ?_⟩
  have := hb.mpr hh; subst this; exact absurd hn (by decide)

/-- What the end of a Lean AMM or CPMM Finalize read: the pool is the venue's and its record names the LP mint (at
`lpOff`); the LP account the venue minted to is the authority's, of the LP mint, and empty; when the LP is handed
over, the protocol's LP account is the destination's, of the LP mint, holds more than before and the whole supply;
burned, the supply is 0. -/
def LpFacts (a : FinAccs) (p : ProtoAccs) (o : Offer) (pool : AccountView) (lpOff : UInt64) (lp lpMint : AccountView)
    (t : SvmState) : Prop :=
  ownerOf t pool = keyOf t a.venueProg ∧ keyOf t lpMint = bytesAt t.mem (pool.dataPtr + lpOff) 32 ∧
  keyOf t a.auth = bytesAt t.mem (lp + 88 + 32) 32 ∧ t.readU64 (lp + 88 + 64) = 0 ∧
  tokenMint t lp = keyOf t lpMint ∧ 82 ≤ dataLen t lpMint ∧
  (HandedAt t a.launch.dataPtr → bytesAt t.mem (p.lp + 88 + 32) 32 = bytesAt t.mem (a.launch.dataPtr + lDest) 32 ∧
    o.plp0.toNat < (t.readU64 (p.lp + 88 + 64)).toNat ∧ tokenMint t p.lp = keyOf t lpMint ∧
    tokenAmount t p.lp = supplyOf t lpMint) ∧
  (¬ HandedAt t a.launch.dataPtr → supplyOf t lpMint = 0)

theorem mint_of {t : SvmState} {x m : AccountView} (h : keyOf t m = bytesAt t.mem x.dataPtr 32) :
    tokenMint t x = keyOf t m := (h.trans (by show _ = bytesAt _ (x + 88 + 0) 32; rw [UInt64.add_zero]; rfl)).symm

theorem lpBurned_ok {a : FinAccs} {p : ProtoAccs} {o : Offer} {pool : AccountView} {lpOff : UInt64}
    {lp lpMint : AccountView} {n : UInt64} {t t' : SvmState} (h : lpBurned a p o pool lpOff lp lpMint n t = .ok () t') :
    t' = t ∧ LpFacts a p o pool lpOff lp lpMint t := by
  unfold lpBurned at h
  obtain ⟨_, t1, h1, h⟩ := bind_ok h
  obtain ⟨e, kpo⟩ := requireOwner_ownerOf h1; replace e := e.symm; subst e
  obtain ⟨_, t1, h1, h⟩ := bind_ok h
  obtain ⟨e, kpl⟩ := requireKey_keyOf h1; replace e := e.symm; subst e
  obtain ⟨_, t1, h1, h⟩ := bind_ok h
  obtain ⟨e, k1⟩ := requireKey_keyOf h1; replace e := e.symm; subst e
  obtain ⟨_, t1, h1, h⟩ := bind_ok h
  obtain ⟨e, km⟩ := requireKey_keyOf h1; replace e := e.symm; subst e
  obtain ⟨v, t2, h2, h⟩ := bind_ok h
  rw [readDataU64_apply] at h2; cases h2
  obtain ⟨_, t3, h3, h⟩ := bind_ok h
  obtain ⟨z, e⟩ := require_ok h3; replace e := e.symm; subst e
  obtain ⟨_, t3, h3, h⟩ := bind_ok h
  rw [dataLen_apply] at h3; cases h3
  obtain ⟨_, t3, h3, h⟩ := bind_ok h
  obtain ⟨c82, e⟩ := require_ok h3; replace e := e.symm; subst e
  obtain ⟨_, t3, h3, h⟩ := bind_ok h
  rw [readDataU64_apply] at h3; cases h3
  obtain ⟨b, t4, h4, h⟩ := bind_ok h
  obtain ⟨e, hb⟩ := lpHanded_ok h4; replace e := e.symm; subst e
  have l82 : 82 ≤ dataLen t lpMint := by
    have := UInt64.le_iff_toNat_le.mp (of_decide_eq_true c82); simpa [dataLen] using this
  by_cases hb' : b = true
  · rw [if_pos hb'] at h
    obtain ⟨_, t5, h5, h⟩ := bind_ok h
    obtain ⟨e, k2⟩ := checkOwnedBy_ok h5; replace e := e.symm; subst e
    obtain ⟨_, t5, h5, h⟩ := bind_ok h
    obtain ⟨e, km2⟩ := requireKey_keyOf h5; replace e := e.symm; subst e
    obtain ⟨v2, t6, h6, h⟩ := bind_ok h
    rw [readDataU64_apply] at h6; cases h6
    obtain ⟨c, e⟩ := require_ok h; replace e := e.symm; subst e
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at c
    obtain ⟨⟨c1, c2⟩, c3⟩ := c
    refine ⟨rfl, kpo, kpl, k1, beq_iff_eq.mp z, mint_of km, l82, fun _ => ⟨k2, ?_, mint_of km2, by
      simp only [tokenAmount, supplyOf, FairPresale.word, c3]⟩, fun hh => absurd (hb.mp hb') hh⟩
    have h1 := m_rose c2
    have h2 := UInt64.lt_iff_toNat_lt.mp c1
    simp only [UInt64.reduceToNat] at h2
    omega
  · rw [if_neg hb'] at h
    obtain ⟨c, e⟩ := require_ok h; replace e := e.symm; subst e
    exact ⟨rfl, kpo, kpl, k1, beq_iff_eq.mp z, mint_of km, l82, fun hh => absurd (hb.mpr hh) hb',
      fun _ => by simp [supplyOf, FairPresale.word, beq_iff_eq.mp c]⟩

/-- What the end of a DAMM v2 Finalize read of the pool, the position and its NFT. -/
def LockFacts (a : FinAccs) (v : DammAccs) (t : SvmState) : Prop :=
  ownerOf t v.pool = keyOf t a.venueProg ∧ ownerOf t v.position = keyOf t a.venueProg ∧ keyOf t v.pool = keyAt t v.position 8 ∧
  keyOf t v.nftMint = keyAt t v.position 40 ∧ keyOf t v.nftMint = tokenMint t v.nftAcct ∧
  keyOf t a.auth = tokenOwner t v.nftAcct ∧
  word t v.position 152 = 0 ∧ word t v.position 160 = 0 ∧ word t v.position 168 = 0 ∧ word t v.position 176 = 0 ∧
  (word t v.position 184 ≠ 0 ∨ word t v.position 192 ≠ 0) ∧ tokenAmount t v.nftAcct = 1

theorem checkLocked_ok {a : FinAccs} {v : DammAccs} {t t' : SvmState} (h : checkLocked a v t = .ok () t') :
    t' = t ∧ LockFacts a v t := by
  unfold checkLocked at h
  obtain ⟨_, t1, h1, h⟩ := bind_ok h
  obtain ⟨e, k0⟩ := requireOwner_ownerOf h1; replace e := e.symm; subst e
  obtain ⟨_, t1, h1, h⟩ := bind_ok h
  obtain ⟨e, k1⟩ := requireOwner_ownerOf h1; replace e := e.symm; subst e
  obtain ⟨_, t1, h1, h⟩ := bind_ok h
  rw [dataLen_apply] at h1; cases h1
  obtain ⟨_, t1, h1, h⟩ := bind_ok h
  obtain ⟨_, e⟩ := require_ok h1; replace e := e.symm; subst e
  obtain ⟨_, t1, h1, h⟩ := bind_ok h
  obtain ⟨e, k2⟩ := requireKey_keyOf h1; replace e := e.symm; subst e
  obtain ⟨_, t1, h1, h⟩ := bind_ok h
  obtain ⟨e, k3⟩ := requireKey_keyOf h1; replace e := e.symm; subst e
  obtain ⟨_, t1, h1, h⟩ := bind_ok h
  obtain ⟨e, -⟩ := requireOwner_ownerOf h1; replace e := e.symm; subst e
  obtain ⟨_, t1, h1, h⟩ := bind_ok h
  obtain ⟨e, k4⟩ := requireKey_keyOf h1; replace e := e.symm; subst e
  obtain ⟨_, t1, h1, h⟩ := bind_ok h
  rw [dataLen_apply] at h1; cases h1
  obtain ⟨_, t1, h1, h⟩ := bind_ok h
  obtain ⟨_, e⟩ := require_ok h1; replace e := e.symm; subst e
  obtain ⟨_, t1, h1, h⟩ := bind_ok h
  obtain ⟨e, k5⟩ := requireKey_keyOf h1; replace e := e.symm; subst e
  simp only [load64_apply, readDataU64_apply, bind_apply] at h
  obtain ⟨_, t1, h1, h⟩ := bind_ok h
  obtain ⟨c1, e⟩ := require_ok h1; replace e := e.symm; subst e
  obtain ⟨c2, e⟩ := require_ok h; replace e := e.symm; subst e
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at c1 c2
  obtain ⟨⟨⟨⟨w1, w2⟩, w3⟩, w4⟩, w5⟩ := c1
  have nz : ∀ {x : UInt64}, x ≠ 0 → x.toNat ≠ 0 := fun w e => w (UInt64.toNat_inj.mp (by rw [e]; rfl))
  refine ⟨rfl, k0, k1, k2, k3, k4.trans (by show _ = bytesAt _ (v.nftAcct + 88 + 0) 32; rw [UInt64.add_zero]; rfl), k5, by show (t.readU64 (v.position.dataPtr + 152)).toNat = 0; rw [w1]; rfl, by show (t.readU64 (v.position.dataPtr + 160)).toNat = 0; rw [w2]; rfl,
    by show (t.readU64 (v.position.dataPtr + 168)).toNat = 0; rw [w3]; rfl, by show (t.readU64 (v.position.dataPtr + 176)).toNat = 0; rw [w4]; rfl, ?_, by simp [tokenAmount, word, c2]⟩
  rcases w5 with w | w
  · exact Or.inl (show (t.readU64 (v.position.dataPtr + 184)).toNat ≠ 0 from nz w)
  · exact Or.inr (show (t.readU64 (v.position.dataPtr + 192)).toNat ≠ 0 from nz w)

/-! ## The blocks after `finalizeBegin`, as frames -/

/-- What the end of a Finalize read of the pool and its vault on the quote side (`qv`, named at `off`; it held `g0`
before the venue's call). -/
def PoolGot (a : FinAccs) (pool qv : AccountView) (off want g0 : UInt64) (t : SvmState) : Prop :=
  ownerOf t pool = keyOf t a.venueProg ∧ keyOf t qv = bytesAt t.mem (pool.dataPtr + off) 32 ∧
  g0.toNat ≤ tokenAmount t qv ∧
  (t.readU8 (a.launch.dataPtr + lQuote) = 0 → tokenMint t qv = keyBytes Keys.nativeMint ∧
    want.toNat ≤ tokenAmount t qv - g0.toNat + 16) ∧
  (t.readU8 (a.launch.dataPtr + lQuote) ≠ 0 → tokenMint t qv = tokenMint t a.quoteSrc ∧
    want.toNat ≤ tokenAmount t qv - g0.toNat + want.toNat / 100000)

/-- The same, with the vault one of the pool's two (`x` named at `offA`, `y` at `offB`), and what it held at `s0`. -/
def PoolFacts (a : FinAccs) (pool x y : AccountView) (offA offB want : UInt64) (s0 t : SvmState) : Prop :=
  ∃ qv, (qv = x ∨ qv = y) ∧ ownerOf t pool = keyOf t a.venueProg ∧
    (keyOf t qv = bytesAt t.mem (pool.dataPtr + offA) 32 ∨ keyOf t qv = bytesAt t.mem (pool.dataPtr + offB) 32) ∧
    held s0 qv ≤ tokenAmount t qv ∧
    (t.readU8 (a.launch.dataPtr + lQuote) = 0 → tokenMint t qv = keyBytes Keys.nativeMint ∧
      want.toNat ≤ tokenAmount t qv - held s0 qv + 16) ∧
    (t.readU8 (a.launch.dataPtr + lQuote) ≠ 0 → tokenMint t qv = tokenMint t a.quoteSrc ∧
      want.toNat ≤ tokenAmount t qv - held s0 qv + want.toNat / 100000)

theorem held_toNat (s : SvmState) (x : AccountView) :
    (if 72 ≤ s.readU64 (x + 80) then s.readU64 (x + 88 + 64) else 0).toNat = held s x := by
  unfold held FairPresale.dataLen tokenAmount word
  by_cases hl : 72 ≤ s.readU64 (x + 80)
  · rw [if_pos hl, if_pos (by simpa using UInt64.le_iff_toNat_le.mp hl)]
  · rw [if_neg hl, if_neg (fun h => hl (UInt64.le_iff_toNat_le.mpr (by simpa using h)))]; rfl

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
    rw [if_pos hs'] at h1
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
    rw [hs', if_neg Bool.false_ne_true, pubkeyEq_eq] at h1; cases h1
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

theorem poolFacts_of {a : FinAccs} {pool x y : AccountView} {offA offB want g0 : UInt64} {s0 t : SvmState} {q : Bool}
    (h : PoolGot a pool (if q then x else y) (if q then offA else offB) want g0 t)
    (hg : g0.toNat = held s0 (if q then x else y)) : PoolFacts a pool x y offA offB want s0 t := by
  cases q
  · obtain ⟨g1, g2, g3, g4, g5⟩ := h; rw [hg] at g3 g4 g5; exact ⟨y, Or.inr rfl, g1, Or.inr g2, g3, g4, g5⟩
  · obtain ⟨g1, g2, g3, g4, g5⟩ := h; rw [hg] at g3 g4 g5; exact ⟨x, Or.inl rfl, g1, Or.inl g2, g3, g4, g5⟩

section
variable {pid : Key} {as : List AccountView} {L : AccountView} {s0 : SvmState} (hc : Ctx as s0)
include hc

theorem kl_ro {α : Type} {m : SolanaM α} (h : ReadOnly m) : KeepsL pid as L s0 2000 m :=
  KeepsL.mono (Nat.zero_le _) (Keeps.toL hc (keeps_readOnly h))

theorem kl_lpOut (a : FinAccs) (p : ProtoAccs) (lp lpMint : AccountView) :
    KeepsL pid as L s0 2000 (lpOut a p lp lpMint) := by
  refine KeepsL.mono (by decide : 448 ≤ 2000) (Keeps.toL hc ?_)
  unfold lpOut handLp burnLp paySigned
  refine Keeps.bind0 (keeps_readOnly (ro_lpHanded _)) fun b => keeps_ite ?_ ?_
  · refine Keeps.bind0 (keeps_readOnly (requireKey_readOnly _ _ _)) fun _ => ?_
    refine Keeps.bind0 (keeps_readDataU64 _ _) fun n => ?_
    refine Keeps.bind0 (keeps_require _ _) fun _ => ?_
    refine Keeps.bind0 (keeps_load8 _ _) fun _ => ?_
    simpa using (keeps_tokenTransferCheckedSigned pid as _ _ _ _ _ _ _ _ _ _).bind fun _ => keeps_pure n
  · refine Keeps.bind_le (B := 344) ?_ (fun _ => Keeps.mono (Nat.zero_le _) (keeps_pure _)) (by decide)
    refine Keeps.bind0 (keeps_readOnly (requireOwner_readOnly _ _ _)) fun _ => ?_
    refine Keeps.bind0 (keeps_dataLen _) fun _ => ?_
    refine Keeps.bind0 (keeps_require _ _) fun _ => ?_
    refine Keeps.bind0 (keeps_readOnly (requireKey_readOnly _ _ _)) fun _ => ?_
    refine Keeps.bind0 (keeps_readOnly (requireKey_readOnly _ _ _)) fun _ => ?_
    refine Keeps.bind0 (keeps_readDataU64 _ _) fun _ => ?_
    refine Keeps.bind0 (keeps_require _ _) fun _ => ?_
    refine Keeps.bind0 (keeps_load8 _ _) fun _ => ?_
    exact keeps_burnSigned _ _ _ _ _ _ _ _ _

theorem kl_cpmmLpAcct (a : FinAccs) (p : ProtoAccs) (v : CpmmAccs) : KeepsL pid as L s0 2000 (cpmmLpAcct a p v) := by
  refine KeepsL.mono (by decide : 600 ≤ 2000) (Keeps.toL hc ?_)
  unfold cpmmLpAcct
  refine Keeps.bind0 (keeps_readOnly (ro_lpHanded _)) fun b => keeps_ite ?_ (Keeps.mono (Nat.zero_le _) (keeps_pure _))
  exact Keeps.bind0 (keeps_load8 _ _) fun _ => keeps_ataCreateSigned _ _ _ _ _ _ _ _ _ _ _
end

/-! ## A venue's Finalize, in one statement -/

/-- What a run of a venue's Finalize from `s` to `s'` gives, for its common accounts `a`, its protocol's `p` and the
pool it records: what `finalizeBegin` found and the record it wrote (`Wr w … = W`, `w` the machine but for the
stack); the frame from there to the start of `finalizeEnd` (`tE`) and to the end; and what `finalizeEnd` measured. -/
def Out (pid : Key) (as : List AccountView) (a : FinAccs) (p : ProtoAccs) (pool : AccountView) (feeKind : UInt8)
    (pidp : Ptr) (s tE s' : SvmState) (V : Offer → Prop) : Prop :=
  ∃ o t w W, BeginOut pid as a p pool feeKind pidp s o t ∧ InvH s (1000000 - 1000) w ∧
    Wr w a.launch pool (if s.readU64 (a.launch.dataPtr + lRaised) < s.readU64 (a.launch.dataPtr + lHard) then
      s.readU64 (a.launch.dataPtr + lRaised) else s.readU64 (a.launch.dataPtr + lHard)) s.unixTimestamp = W ∧
    Fr pid as a.launch s W tE ∧ Fr pid as a.launch s W s' ∧ (∃ left : UInt64, left.toNat ≤ 16 ∧ EndFacts a p o left tE s') ∧
    OwnedKept s'.cpiHandler pid as ∧ V o

/-- The hypotheses every venue's walk needs: the machine, and the accounts of `a` and `p` among the run's. -/
structure Hyp (pid : Key) (as : List AccountView) (a : FinAccs) (p : ProtoAccs) (pool : AccountView) (s : SvmState) :
    Prop where
  ctx : Ctx as s
  sp : StackOk 1000000 s
  kept : OwnedKept s.cpiHandler pid as
  mem : ∀ x ∈ [a.launch, a.finalizer, a.auth, a.vault, a.mint, a.tokProg, a.quoteSrc, a.quoteMint, a.spl, a.sysProg,
    a.treasury, a.buyback, a.venueProg, p.prog, p.pdata, p.dest, p.tok, p.quote, p.lp, pool], x ∈ as

theorem Hyp.pl {pid : Key} {as : List AccountView} {a : FinAccs} {p : ProtoAccs} {pool : AccountView} {s : SvmState}
    (H : Hyp pid as a p pool s) {x : AccountView} (hx : x ∈ [a.launch, a.finalizer, a.auth, a.vault, a.mint, a.tokProg,
      a.quoteSrc, a.quoteMint, a.spl, a.sysProg, a.treasury, a.buyback, a.venueProg, p.prog, p.pdata, p.dest, p.tok,
      p.quote, p.lp, pool]) : 0x400000000 ≤ x.toNat ∧ x.toNat + 2 ^ 24 < 2 ^ 64 :=
  H.ctx.placed _ (H.mem _ hx)

set_option hygiene false in
macro "fmem" : tactic => `(tactic| simp only [List.mem_cons, true_or, or_true])

set_option maxHeartbeats 400000 in
theorem begin_ok {pid : Key} {as : List AccountView} {a : FinAccs} {p : ProtoAccs} {pool : AccountView}
    {feeKind : UInt8} {pidp : Ptr} {s t : SvmState} {o : Offer} (H : Hyp pid as a p pool s)
    (h : finalizeBegin a p pool feeKind pidp s = .ok o t) : BeginOut pid as a p pool feeKind pidp s o t :=
  finalizeBegin_ok H.ctx H.sp (H.pl (by fmem)) (H.pl (by fmem)) (H.pl (by fmem)) (H.pl (by fmem)) (H.pl (by fmem))
    (H.pl (by fmem)) (H.pl (by fmem)) (H.pl (by fmem)) (H.pl (by fmem)) (H.pl (by fmem)) (H.pl (by fmem))
    (H.pl (by fmem)) (H.pl (by fmem)) (H.pl (by fmem)) (H.pl (by fmem)) (H.pl (by fmem))
    (H.ctx.len _ (H.mem _ (by fmem))) (H.ctx.len _ (H.mem _ (by fmem))) H.kept (H.mem _ (by fmem)) (H.mem _ (by fmem)) h

/-- The end: `finalizeEnd` from an `Inv` of the record written. -/
theorem end_ok {pid : Key} {as : List AccountView} {a : FinAccs} {p : ProtoAccs} {pool : AccountView} {feeKind : UInt8}
    {pidp : Ptr} {s t tE t' w W : SvmState} {o : Offer} {R : Nat} (H : Hyp pid as a p pool s)
    (B : BeginOut pid as a p pool feeKind pidp s o t) (hH : InvH s (1000000 - 1000) w)
    (hW : Wr w a.launch pool (if s.readU64 (a.launch.dataPtr + lRaised) < s.readU64 (a.launch.dataPtr + lHard) then
      s.readU64 (a.launch.dataPtr + lRaised) else s.readU64 (a.launch.dataPtr + lHard)) s.unixTimestamp = W)
    (hI : Inv pid as a.launch s W R tE) (hR : 100000 ≤ R) {left : UInt64} (hlf : left.toNat ≤ 16)
    (h : finalizeEnd a p o left tE = .ok () t') {V : Offer → Prop}
    (hV : V o) : Out pid as a p pool feeKind pidp s tE t' V := by
  obtain ⟨hI', E⟩ := finalizeEnd_ok H.ctx hI hR (H.mem _ (by fmem)) (H.mem _ (by fmem)) (H.mem _ (by fmem))
    (H.mem _ (by fmem)) h
  exact ⟨o, t, w, W, B, hH, hW, hI.1, hI'.1, ⟨left, hlf, E⟩, hI'.2.1, hV⟩

end LeanLaunch.Proofs.Fin

namespace LeanLaunch.Proofs.Fin

variable {pid : Key} {as : List AccountView}

abbrev fa (launch finalizer auth vault mint tokProg quoteSrc quoteMint spl sysProg treasury buyback venueProg :
    AccountView) : FinAccs :=
  ⟨launch, finalizer, auth, vault, mint, tokProg, quoteSrc, quoteMint, spl, sysProg, treasury, buyback, venueProg⟩

set_option maxHeartbeats 1000000 in
theorem finalizeAmm_ok {launch finalizer auth vault mint tokProg quoteSrc quoteMint spl sysProg treasury buyback
    venueProg pool ammAuth vaultA vaultB lpMint lpAcct pprog pdata pdest ptok pquote plp : AccountView} {feeKind : UInt8}
    {pidp ix : Ptr} {s s' : SvmState}
    (H : Hyp pid as (fa launch finalizer auth vault mint tokProg quoteSrc quoteMint spl sysProg treasury buyback
      venueProg) ⟨pprog, pdata, pdest, ptok, pquote, plp⟩ pool s)
    (h : finalizeAmm launch finalizer auth vault mint tokProg quoteSrc quoteMint spl sysProg treasury buyback
      venueProg pool ammAuth vaultA vaultB lpMint lpAcct pprog pdata pdest ptok pquote plp feeKind pidp ix s = .ok () s') :
    ∃ tE, Out pid as (fa launch finalizer auth vault mint tokProg quoteSrc quoteMint spl sysProg treasury buyback
      venueProg) ⟨pprog, pdata, pdest, ptok, pquote, plp⟩ pool feeKind pidp s tE s'
      (fun o => LpFacts (fa launch finalizer auth vault mint tokProg quoteSrc quoteMint spl sysProg treasury buyback
        venueProg) ⟨pprog, pdata, pdest, ptok, pquote, plp⟩ o pool 144 lpAcct lpMint s' ∧
        PoolFacts (fa launch finalizer auth vault mint tokProg quoteSrc quoteMint
          spl sysProg treasury buyback venueProg) pool vaultA vaultB 80 112 o.quote s s') := by
  unfold finalizeAmm at h
  obtain ⟨q, s1, h1, h⟩ := bind_ok h
  have e := ro_ammPool _ _ _ _ _ _ h1; replace e := e.symm; subst e
  obtain ⟨g0, s1, h1, h⟩ := bind_ok h
  rw [heldOr0_apply] at h1; cases h1
  obtain ⟨o, t, h2, h⟩ := bind_ok h
  have B := begin_ok H h2
  obtain ⟨w, W, hH, hI, hW⟩ := B.run
  obtain ⟨_, t3, h3, h⟩ := bind_ok h
  have hI3 := Inv.step hI (kl_amm H.ctx _ _ _ _) h3 (by omega)
  dsimp only at h
  obtain ⟨left, t4, h4, h⟩ := bind_ok h
  obtain ⟨e, hlf⟩ := measureWsol_ok h4; replace e := e.symm; subst e
  obtain ⟨n, t5, h5, h⟩ := bind_ok h
  have hI5 := Inv.step hI3 (kl_lpOut H.ctx _ _ _ _) h5 (by omega)
  obtain ⟨_, t6, h6, h⟩ := bind_ok h
  obtain ⟨_, t7, h7, h⟩ := bind_ok h
  obtain ⟨e, F⟩ := lpBurned_ok h7; replace e := e.symm; subst e
  obtain ⟨e, G⟩ := poolGot_ok h; subst e
  have G := poolFacts_of G (s0 := s) (held_toNat _ _)
  exact ⟨t5, end_ok H B hH hW hI5 (by omega) hlf h6 ⟨F, G⟩⟩

set_option maxHeartbeats 1000000 in
theorem finalizeCpmm_ok {launch finalizer auth vault mint tokProg quoteSrc quoteMint spl sysProg treasury buyback
    venueProg config cpmmAuth pool lpMint lpAcct vault0 vault1 feeRecv observation ataProg rent pprog pdata pdest ptok
    pquote plp : AccountView} {feeKind : UInt8} {pidp ix : Ptr} {s s' : SvmState}
    (H : Hyp pid as (fa launch finalizer auth vault mint tokProg quoteSrc quoteMint spl sysProg treasury buyback
      venueProg) ⟨pprog, pdata, pdest, ptok, pquote, plp⟩ pool s)
    (h : finalizeCpmm launch finalizer auth vault mint tokProg quoteSrc quoteMint spl sysProg treasury buyback
      venueProg config cpmmAuth pool lpMint lpAcct vault0 vault1 feeRecv observation ataProg rent pprog pdata pdest ptok
      pquote plp feeKind pidp ix s = .ok () s') :
    ∃ tE, Out pid as (fa launch finalizer auth vault mint tokProg quoteSrc quoteMint spl sysProg treasury buyback
      venueProg) ⟨pprog, pdata, pdest, ptok, pquote, plp⟩ pool feeKind pidp s tE s'
      (fun o => LpFacts (fa launch finalizer auth vault mint tokProg quoteSrc quoteMint spl sysProg treasury buyback
        venueProg) ⟨pprog, pdata, pdest, ptok, pquote, plp⟩ o pool 136 lpAcct lpMint s' ∧
        PoolFacts (fa launch finalizer auth vault mint tokProg quoteSrc quoteMint
          spl sysProg treasury buyback venueProg) pool vault0 vault1 72 104 o.quote s s') := by
  unfold finalizeCpmm at h
  obtain ⟨q, s1, h1, h⟩ := bind_ok h
  have e := ro_cpmmPre _ _ _ _ _ h1; replace e := e.symm; subst e
  obtain ⟨g0, s1, h1, h⟩ := bind_ok h
  rw [heldOr0_apply] at h1; cases h1
  obtain ⟨o, t, h2, h⟩ := bind_ok h
  have B := begin_ok H h2
  obtain ⟨w, W, hH, hI, hW⟩ := B.run
  obtain ⟨_, t3, h3, h⟩ := bind_ok h
  have hI3 := Inv.step hI (kl_cpmm H.ctx _ _ _ _) h3 (by omega)
  dsimp only at h
  obtain ⟨left, t4, h4, h⟩ := bind_ok h
  obtain ⟨e, hlf⟩ := measureWsol_ok h4; replace e := e.symm; subst e
  obtain ⟨_, t5, h5, h⟩ := bind_ok h
  have hI5 := Inv.step hI3 (kl_cpmmLpAcct H.ctx _ _ _) h5 (by omega)
  obtain ⟨n, t6, h6, h⟩ := bind_ok h
  have hI6 := Inv.step hI5 (kl_lpOut H.ctx _ _ _ _) h6 (by omega)
  obtain ⟨_, t7, h7, h⟩ := bind_ok h
  obtain ⟨_, t8, h8, h⟩ := bind_ok h
  obtain ⟨e, F⟩ := lpBurned_ok h8; replace e := e.symm; subst e
  obtain ⟨e, G⟩ := poolGot_ok h; subst e
  have G := poolFacts_of G (s0 := s) (held_toNat _ _)
  exact ⟨t6, end_ok H B hH hW hI6 (by omega) hlf h7 ⟨F, G⟩⟩

set_option maxHeartbeats 1000000 in
theorem finalizeDamm_ok {launch finalizer auth vault mint tokProg quoteSrc quoteMint spl sysProg treasury buyback
    venueProg nftMint nftAcct dammAuth pool position vaultA vaultB t22 event pprog pdata pdest ptok pquote plp :
    AccountView} {feeKind : UInt8} {pidp ix : Ptr} {s s' : SvmState}
    (H : Hyp pid as (fa launch finalizer auth vault mint tokProg quoteSrc quoteMint spl sysProg treasury buyback
      venueProg) ⟨pprog, pdata, pdest, ptok, pquote, plp⟩ pool s)
    (h : finalizeDamm launch finalizer auth vault mint tokProg quoteSrc quoteMint spl sysProg treasury buyback
      venueProg nftMint nftAcct dammAuth pool position vaultA vaultB t22 event pprog pdata pdest ptok pquote plp
      feeKind pidp ix s = .ok () s') :
    ∃ tE, Out pid as (fa launch finalizer auth vault mint tokProg quoteSrc quoteMint spl sysProg treasury buyback
      venueProg) ⟨pprog, pdata, pdest, ptok, pquote, plp⟩ pool feeKind pidp s tE s'
      (fun o => LockFacts (fa launch finalizer auth vault mint tokProg quoteSrc quoteMint spl sysProg treasury buyback
        venueProg) ⟨nftMint, nftAcct, dammAuth, pool, position, vaultA, vaultB, t22, event⟩ s' ∧
        ¬ HandedAt s launch.dataPtr ∧
        PoolFacts (fa launch finalizer auth vault mint tokProg quoteSrc quoteMint
          spl sysProg treasury buyback venueProg) pool vaultA vaultB 232 264 o.quote s s') := by
  unfold finalizeDamm at h
  obtain ⟨q, s1, h1, h⟩ := bind_ok h
  obtain ⟨e, hnh⟩ := dammPre_ok h1; replace e := e.symm; subst e
  obtain ⟨g0, s1, h1, h⟩ := bind_ok h
  rw [heldOr0_apply] at h1; cases h1
  obtain ⟨o, t, h2, h⟩ := bind_ok h
  have B := begin_ok H h2
  obtain ⟨w, W, hH, hI, hW⟩ := B.run
  obtain ⟨_, t3, h3, h⟩ := bind_ok h
  have hI3 := Inv.step hI (kl_dammInit H.ctx _ _ _ _) h3 (by omega)
  obtain ⟨_, t4, h4, h⟩ := bind_ok h
  have hI4 := Inv.step hI3 (kl_dammLock H.ctx _ _ _) h4 (by omega)
  dsimp only at h
  obtain ⟨left, t5, h5, h⟩ := bind_ok h
  obtain ⟨e, hlf⟩ := measureWsol_ok h5; replace e := e.symm; subst e
  obtain ⟨_, t6, h6, h⟩ := bind_ok h
  obtain ⟨_, t7, h7, h⟩ := bind_ok h
  obtain ⟨e, F⟩ := checkLocked_ok h7; replace e := e.symm; subst e
  obtain ⟨e, G⟩ := poolGot_ok h; subst e
  have G := poolFacts_of G (s0 := s) (held_toNat _ _)
  exact ⟨t4, end_ok H B hH hW hI4 (by omega) hlf h6 ⟨F, hnh, G⟩⟩

end LeanLaunch.Proofs.Fin
