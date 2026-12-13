import LeanLaunch.Proofs.Ix.V5Handlers

/-!
# v5 Finalize on the three venues

These statements use the actual successful source executions. They relate the launch terms at
entry, the quote offered, the vault balance before the venue call and its final balance. Each
venue must also pass the shared settlement checks on the same offer. The two venues that write
an LP key explicitly account for that write between the call and settlement.
-/

open LeanSVM Kit LeanSVM.CPI LeanLaunch FairPresale

namespace LeanLaunch.Proofs.Fin.V5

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

theorem ro_cpmmPre (a : FinAccs) (v : CpmmAccs) (ix : Ptr) : ReadOnly (cpmmPre a v ix) := by
  unfold cpmmPre requireKeyIs configShape; fro

theorem ro_dammPre (a : FinAccs) (v : DammAccs) (ataProg : AccountView) (ix : Ptr) :
    ReadOnly (dammPre a v ataProg ix) := by
  unfold dammPre requireKeyIs tokenKind; fro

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
  · rw [ite_eq_left hl, ite_eq_left (by simpa using UInt64.le_iff_toNat_le.mp hl)]
  · rw [ite_eq_right hl, ite_eq_right (fun h => hl (UInt64.le_iff_toNat_le.mpr (by simpa using h)))]; rfl
theorem poolFacts_of {a : FinAccs} {pool x y : AccountView} {offA offB want g0 : UInt64} {s0 t : SvmState} {q : Bool}
    (h : PoolGot a pool (if q then x else y) (if q then offA else offB) want g0 t)
    (hg : g0.toNat = held s0 (if q then x else y)) : PoolFacts a pool x y offA offB want s0 t := by
  cases q
  · obtain ⟨g1, g2, g3, g4, g5⟩ := h; rw [hg] at g3 g4 g5; exact ⟨y, Or.inr rfl, g1, Or.inr g2, g3, g4, g5⟩
  · obtain ⟨g1, g2, g3, g4, g5⟩ := h; rw [hg] at g3 g4 g5; exact ⟨x, Or.inl rfl, g1, Or.inl g2, g3, g4, g5⟩
section
variable {pid : Key} {as : List AccountView} {L : AccountView} {s0 : SvmState} (hc : Ctx as s0)
include hc

theorem kl_ammLpOut (a : FinAccs) (l : LpAccs) (lp lpMint : AccountView) :
    KeepsL pid as L s0 2000 (ammLpOut a l lp lpMint) := by
  refine KeepsL.mono (by decide : 448 ≤ 2000) (Keeps.toL hc ?_)
  unfold ammLpOut lpLock burnLp sendLp
  refine Keeps.bind0 (keeps_load8 _ _) fun b => keeps_ite ?_ ?_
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
  · refine Keeps.bind0 (keeps_readOnly (fun _ _ _ h => (checkOut_ok h).1)) fun _ => ?_
    refine Keeps.bind0 (keeps_readOnly (requireKey_readOnly _ _ _)) fun _ => ?_
    refine Keeps.bind0 (keeps_readDataU64 _ _) fun n => ?_
    refine Keeps.bind0 (keeps_require _ _) fun _ => ?_
    refine Keeps.bind0 (keeps_readDataU64 _ _) fun out0 => ?_
    refine Keeps.bind0 (keeps_load8 _ _) fun _ => ?_
    exact Keeps.bind_le (B := 448) (keeps_paySigned _ _ _ _ _ _ _ _ _ _ _)
      (fun _ => Keeps.mono (Nat.zero_le _) (keeps_pure _)) (by decide)

theorem kl_dammSend (a : FinAccs) (v : DammAccs) (l : LpAccs) (ataProg : AccountView) :
    KeepsL pid as L s0 2000 (dammSend a v l ataProg) := by
  refine KeepsL.mono (by decide : 1048 ≤ 2000) (Keeps.toL hc ?_)
  unfold dammSend
  refine Keeps.bind0 (keeps_load8 _ _) fun _ => ?_
  refine Keeps.bind0 (keeps_readOnly (requireKey_readOnly _ _ _)) fun _ => ?_
  exact (keeps_ataCreateSigned _ _ _ _ _ _ _ _ _ _ _).bind fun _ =>
    keeps_tokenTransferCheckedSigned _ _ _ _ _ _ _ _ _ _ _ _

end

/-- The hypotheses every venue's walk needs: the machine, and the accounts of `a` and `p` among the run's. -/
structure Hyp (pid : Key) (as : List AccountView) (a : FinAccs) (p : ProtoAccs) (pool : AccountView) (s : SvmState) :
    Prop where
  ctx : Ctx as s
  sp : StackOk 1000000 s
  kept : OwnedKept s.cpiHandler pid as
  mem : ∀ x ∈ [a.launch, a.finalizer, a.auth, a.vault, a.mint, a.tokProg, a.quoteSrc, a.quoteMint, a.spl, a.sysProg,
    a.treasury, a.buyback, a.venueProg, p.prog, p.pdata, p.dest, p.tok, p.quote, pool], x ∈ as

theorem Hyp.pl {pid : Key} {as : List AccountView} {a : FinAccs} {p : ProtoAccs} {pool : AccountView} {s : SvmState}
    (H : Hyp pid as a p pool s) {x : AccountView} (hx : x ∈ [a.launch, a.finalizer, a.auth, a.vault, a.mint, a.tokProg,
      a.quoteSrc, a.quoteMint, a.spl, a.sysProg, a.treasury, a.buyback, a.venueProg, p.prog, p.pdata, p.dest, p.tok,
      p.quote, pool]) : 0x400000000 ≤ x.toNat ∧ x.toNat + 2 ^ 24 < 2 ^ 64 :=
  H.ctx.placed _ (H.mem _ hx)

set_option hygiene false in
macro "fmem" : tactic => `(tactic| simp only [List.mem_cons, true_or, or_true])

set_option maxHeartbeats 400000 in
theorem begin_ok {pid : Key} {as : List AccountView} {a : FinAccs} {p : ProtoAccs} {pool : AccountView}
    {feeKind : UInt8} {pidp : Ptr} {s t : SvmState} {o : Offer} (H : Hyp pid as a p pool s)
    (h : finalizeBegin a p pool feeKind pidp s = .ok o t) : BeginOut pid as a p pool feeKind pidp s o t :=
  finalizeBegin_ok H.ctx H.sp (H.pl (by fmem)) (H.pl (by fmem)) (H.pl (by fmem)) (H.pl (by fmem)) (H.pl (by fmem))
    (H.pl (by fmem)) (H.pl (by fmem)) (H.pl (by fmem)) (H.pl (by fmem)) (H.pl (by fmem)) (H.pl (by fmem))
    (H.pl (by fmem)) (H.pl (by fmem)) (H.pl (by fmem)) (H.pl (by fmem))
    (H.ctx.len _ (H.mem _ (by fmem))) (H.ctx.len _ (H.mem _ (by fmem))) H.kept (H.mem _ (by fmem)) (H.mem _ (by fmem)) h

abbrev fa (launch finalizer auth vault mint tokProg quoteSrc quoteMint spl sysProg treasury buyback venueProg :
    AccountView) : FinAccs :=
  ⟨launch, finalizer, auth, vault, mint, tokProg, quoteSrc, quoteMint, spl, sysProg, treasury, buyback, venueProg⟩

variable {pid : Key} {as : List AccountView}

/-- The segment from the first record writes through the venue calls and the LP key write. -/
def ToEnd (pid : Key) (as : List AccountView) (L : AccountView) (s W tE : SvmState) : Prop :=
  ∃ pre, Fr pid as L s W pre ∧
    (pre = tE ∨ ∃ k, copyKey (L.dataPtr + lLpKey) k pre = .ok () tE)

/-- The quote bound, shared entry and settlement statements and the two frame segments all
refer to the same offer, launch, pre-call account state and final account state. -/
def Settled (pid : Key) (as : List AccountView) (a : FinAccs) (p : ProtoAccs)
    (pool x y : AccountView) (offA offB : UInt64) (kind : UInt8) (pidp : Ptr) (s t : SvmState) : Prop :=
  ∃ o start w W tE left,
    BeginOut pid as a p pool kind pidp s o start ∧
    InvH s (1000000 - 1000) w ∧
    Wr w a.launch pool (if s.readU64 (a.launch.dataPtr + lRaised) < s.readU64 (a.launch.dataPtr + lHard) then
      s.readU64 (a.launch.dataPtr + lRaised) else s.readU64 (a.launch.dataPtr + lHard)) s.unixTimestamp = W ∧
    ToEnd pid as a.launch s W tE ∧
    Fr pid as a.launch s tE t ∧ left.toNat ≤ 16 ∧
    EndFacts a p o left tE t ∧ PoolFacts a pool x y offA offB o.quote s t

private theorem settle {a : FinAccs} {p : ProtoAccs} {pool x y : AccountView}
    {offA offB : UInt64} {kind : UInt8} {pidp : Ptr} {s start w W pre tE t : SvmState} {R : Nat}
    {o : Offer} {left : UInt64} (H : Hyp pid as a p pool s)
    (B : BeginOut pid as a p pool kind pidp s o start)
    (hH : InvH s (1000000 - 1000) w)
    (hW : Wr w a.launch pool (if s.readU64 (a.launch.dataPtr + lRaised) < s.readU64 (a.launch.dataPtr + lHard) then
      s.readU64 (a.launch.dataPtr + lRaised) else s.readU64 (a.launch.dataPtr + lHard)) s.unixTimestamp = W)
    (hI : Inv pid as a.launch s W R pre) (hR : 100000 ≤ R)
    (hc : pre = tE ∨ ∃ k, copyKey (a.launch.dataPtr + lLpKey) k pre = .ok () tE)
    (bound : left.toNat ≤ 16) (done : finalizeEnd a p o left tE = .ok () t)
    (poolgot : PoolFacts a pool x y offA offB o.quote s t) :
    Settled pid as a p pool x y offA offB kind pidp s t := by
  have he : Inv pid as a.launch s tE R tE := by
    apply Inv.start
    · rcases hc with rfl | ⟨_, h⟩
      · exact hI.2.1
      · rw [copyKey_eq] at h; cases h; exact hI.2.1
    · rcases hc with rfl | ⟨_, h⟩
      · exact hI.2.2.2
      · rw [copyKey_eq] at h; cases h; exact hI.2.2.2
  obtain ⟨post, E⟩ := finalizeEnd_ok H.ctx he hR (H.mem _ (by fmem)) (H.mem _ (by fmem))
    (H.mem _ (by fmem)) (H.mem _ (by fmem)) done
  exact ⟨o, start, w, W, tE, left, B, hH, hW, ⟨pre, hI.1, hc⟩, post.1, bound, E, poolgot⟩

set_option maxHeartbeats 1200000 in
theorem settleAmm {launch finalizer auth vault mint tokProg quoteSrc quoteMint spl sysProg treasury buyback
    venueProg pool ammAuth vaultA vaultB lpMint lpAcct lpDest lpOut
    pprog pdata pdest ptok pquote : AccountView} {feeKind : UInt8} {pidp ix : Ptr} {s t : SvmState}
    (H : Hyp pid as (fa launch finalizer auth vault mint tokProg quoteSrc quoteMint spl sysProg treasury buyback
      venueProg) ⟨pprog, pdata, pdest, ptok, pquote⟩ pool s)
    (h : finalizeAmm launch finalizer auth vault mint tokProg quoteSrc quoteMint spl sysProg treasury buyback
      venueProg pool ammAuth vaultA vaultB lpMint lpAcct lpDest lpOut
      pprog pdata pdest ptok pquote feeKind pidp ix s = .ok () t) :
    Settled pid as (fa launch finalizer auth vault mint tokProg quoteSrc quoteMint spl sysProg treasury buyback
      venueProg) ⟨pprog, pdata, pdest, ptok, pquote⟩ pool vaultA vaultB 80 112 feeKind pidp s t := by
  unfold finalizeAmm at h
  obtain ⟨q, s1, h1, h⟩ := bind_ok h
  have e := ro_ammPool _ _ _ _ _ _ h1; subst s1
  obtain ⟨g0, s1, h1, h⟩ := bind_ok h
  rw [heldOr0_apply] at h1; cases h1
  obtain ⟨o, start, h2, h⟩ := bind_ok h
  have B := begin_ok H h2
  obtain ⟨w, W, hH, hI, hW⟩ := B.run
  obtain ⟨_, t3, h3, h⟩ := bind_ok h
  have invStart := Inv.step hI (kl_amm H.ctx _ _ _ _) h3 (by decide)
  obtain ⟨left, z, measured, h⟩ := bind_ok h
  obtain ⟨e, hlf⟩ := measureWsol_ok measured; subst z
  obtain ⟨⟨n, out0⟩, _, lp, h⟩ := bind_ok h
  have inv := Inv.step invStart (kl_ammLpOut H.ctx _ _ _ _) lp (by decide)
  obtain ⟨_, _, cp, h⟩ := bind_ok h
  obtain ⟨_, _, done, h⟩ := bind_ok h
  obtain ⟨u, _, checked, last⟩ := bind_ok h; cases u
  obtain ⟨rfl, _⟩ := lpEnd_ok checked
  obtain ⟨rfl, got⟩ := poolGot_ok last
  exact settle H B hH hW inv (by decide) (Or.inr ⟨_, cp⟩) hlf done
    (poolFacts_of got (held_toNat _ _))

set_option maxHeartbeats 1200000 in
theorem settleCpmm {launch finalizer auth vault mint tokProg quoteSrc quoteMint spl sysProg treasury buyback
    venueProg config cpmmAuth pool lpMint lpAcct vault0 vault1 feeRecv observation ataProg rent
    pprog pdata pdest ptok pquote : AccountView} {feeKind : UInt8} {pidp ix : Ptr} {s t : SvmState}
    (H : Hyp pid as (fa launch finalizer auth vault mint tokProg quoteSrc quoteMint spl sysProg treasury buyback
      venueProg) ⟨pprog, pdata, pdest, ptok, pquote⟩ pool s)
    (h : finalizeCpmm launch finalizer auth vault mint tokProg quoteSrc quoteMint spl sysProg treasury buyback
      venueProg config cpmmAuth pool lpMint lpAcct vault0 vault1 feeRecv observation ataProg rent
      pprog pdata pdest ptok pquote feeKind pidp ix s = .ok () t) :
    Settled pid as (fa launch finalizer auth vault mint tokProg quoteSrc quoteMint spl sysProg treasury buyback
      venueProg) ⟨pprog, pdata, pdest, ptok, pquote⟩ pool vault0 vault1 72 104 feeKind pidp s t := by
  unfold finalizeCpmm at h
  obtain ⟨q, s1, h1, h⟩ := bind_ok h
  have e := ro_cpmmPre _ _ _ _ _ _ h1; subst s1
  obtain ⟨g0, s1, h1, h⟩ := bind_ok h
  rw [heldOr0_apply] at h1; cases h1
  obtain ⟨o, start, h2, h⟩ := bind_ok h
  have B := begin_ok H h2
  obtain ⟨w, W, hH, hI, hW⟩ := B.run
  obtain ⟨_, t3, h3, h⟩ := bind_ok h
  have invStart := Inv.step hI (kl_cpmm H.ctx _ _ _ _) h3 (by decide)
  obtain ⟨left, z, measured, h⟩ := bind_ok h
  obtain ⟨e, hlf⟩ := measureWsol_ok measured; subst z
  obtain ⟨_, _, done, h⟩ := bind_ok h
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
  obtain ⟨rfl, got⟩ := poolGot_ok h
  exact settle H B hH hW invStart (by decide) (Or.inl rfl) hlf done
    (poolFacts_of got (held_toNat _ _))

set_option maxHeartbeats 1200000 in
theorem settleDamm {launch finalizer auth vault mint tokProg quoteSrc quoteMint spl sysProg treasury buyback
    venueProg nftMint nftAcct dammAuth pool position vaultA vaultB t22 event lpDest lpOut ataProg
    pprog pdata pdest ptok pquote : AccountView} {feeKind : UInt8} {pidp ix : Ptr} {s t : SvmState}
    (H : Hyp pid as (fa launch finalizer auth vault mint tokProg quoteSrc quoteMint spl sysProg treasury buyback
      venueProg) ⟨pprog, pdata, pdest, ptok, pquote⟩ pool s)
    (h : finalizeDamm launch finalizer auth vault mint tokProg quoteSrc quoteMint spl sysProg treasury buyback
      venueProg nftMint nftAcct dammAuth pool position vaultA vaultB t22 event lpDest lpOut ataProg
      pprog pdata pdest ptok pquote feeKind pidp ix s = .ok () t) :
    Settled pid as (fa launch finalizer auth vault mint tokProg quoteSrc quoteMint spl sysProg treasury buyback
      venueProg) ⟨pprog, pdata, pdest, ptok, pquote⟩ pool vaultA vaultB 232 264 feeKind pidp s t := by
  unfold finalizeDamm at h
  obtain ⟨q, s1, h1, h⟩ := bind_ok h
  have e := ro_dammPre _ _ _ _ _ _ _ h1; subst s1
  obtain ⟨g0, s1, h1, h⟩ := bind_ok h
  rw [heldOr0_apply] at h1; cases h1
  obtain ⟨o, start, h2, h⟩ := bind_ok h
  have B := begin_ok H h2
  obtain ⟨w, W, hH, hI, hW⟩ := B.run
  obtain ⟨_, t3, h3, h⟩ := bind_ok h
  have invStart := Inv.step hI (kl_dammInit H.ctx _ _ _ _) h3 (by decide)
  simp only [jp_unit] at h
  obtain ⟨_, _, mode, h⟩ := bind_ok h
  unfold lpLock at mode; rw [load8_apply] at mode; cases mode
  obtain ⟨_, _, hh, h⟩ := bind_ok h
  have invLock := Inv.step invStart (keepsL_ite (kl_dammLock H.ctx _ _ _) (kl_pure H.ctx ())) hh (by decide)
  obtain ⟨left, z, measured, h⟩ := bind_ok h
  obtain ⟨e, hlf⟩ := measureWsol_ok measured; subst z
  obtain ⟨_, _, lp, h⟩ := bind_ok h
  have inv := Inv.step invLock (kl_dammSend H.ctx _ _ _ _) lp (by decide)
  obtain ⟨_, _, cp, h⟩ := bind_ok h
  obtain ⟨_, _, done, h⟩ := bind_ok h
  obtain ⟨u, _, checked, last⟩ := bind_ok h; cases u
  obtain ⟨rfl, _⟩ := checkPosition_ok checked
  obtain ⟨rfl, got⟩ := poolGot_ok last
  exact settle H B hH hW inv (by decide) (Or.inr ⟨_, cp⟩) hlf done
    (poolFacts_of got (held_toNat _ _))

end LeanLaunch.Proofs.Fin.V5
