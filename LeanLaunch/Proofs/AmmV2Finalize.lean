import LeanLaunch.Proofs.AmmV2Settlement
import LeanLaunch.Proofs.Ix.V5Dispatch

open LeanSVM Kit LeanSVM.CPI LeanLaunch FairPresale
open LeanLaunch.AmmV2 LeanLaunch.Proofs.Fin LeanLaunch.Proofs.Fin.V5

namespace LeanLaunch.Proofs.Venue4

/-!
The venue-4 call site links a single concrete offer to creation, lock choice,
NFT transfer and settlement. The source frame relies on the same runtime CPI
ownership rule as the v5 handlers. A venue-4 SOL launch writes two record
keys, including the former quote-vault field. A v5 immutable-record theorem
cannot simply be applied across these writes.
-/

variable {pid : Key} {as : List AccountView} {a : FinAccs} {v : Pool} {p : ProtoAccs} {l : LpAccs}
  {pd clock : AccountView} {progId ix : Ptr} {dev : Bool} {s t : SvmState}

/-- Record projection only. The executable remains the actual venue-4 source. -/
abbrev handler (a : FinAccs) (v : Pool) (l : LpAccs) (pd clock : AccountView) (p : ProtoAccs)
    (progId ix : Ptr) (dev : Bool) : SolanaM Unit :=
  AmmV2.finalize a.launch a.finalizer a.auth a.vault a.mint a.tokProg a.quoteSrc a.quoteMint
    a.spl a.sysProg a.treasury a.buyback a.venueProg v.state v.auth v.vaultA v.vaultB v.position
    v.nft v.receipt l.dest l.out pd clock p.prog p.pdata p.dest p.tok p.quote progId ix dev

private theorem stackZero {b n : UInt64} (bound : b.toNat + 8 * n.toNat ≤ 0x400000000) :
    Keeps pid as 0 (zeroWords b 0 n) := by
  apply Keeps.of_high
  intro x out y run
  obtain ⟨h, _, rest⟩ := Ann.zeroWords_ok n.toNat b 0 n x y out rfl (by simp; omega) run
  exact ⟨fun z hz => h z (by unfold Ann.InR; simp; omega), rest⟩

local macro_rules | `(tactic| keeps_leaf) => `(tactic| exact stackZero (by addr))

set_option maxHeartbeats 1600000 in
theorem create_frame (a : FinAccs) (v : Pool) (o : Offer) (bump : UInt8) :
    Keeps pid as 1288 (AmmV2.create a v o bump) := by
  unfold AmmV2.create
  keeps

set_option maxHeartbeats 600000 in
theorem lock_frame (a : FinAccs) (v : Pool) (liq : UInt64) (locked : Bool) :
    Keeps pid as 456 (if locked then lockAll a v liq else (pure () : SolanaM Unit)) := by
  unfold lockAll
  keeps

abbrev net4 (dev : Bool) := if dev then devnet venue devProgram else LeanLaunch.Scheduled.network venue program

/-- Each state below is a boundary of the executable, in order. In
particular the pool verification is for the same offer consumed by Create
and the same liquidity value read immediately after it. -/
structure Trace (a : FinAccs) (v : Pool) (l : LpAccs) (pd clock : AccountView) (p : ProtoAccs)
    (progId ix : Ptr) (dev : Bool) (s t : SvmState) where
  prep : SvmState
  start : SvmState
  made : SvmState
  locked : SvmState
  sent : SvmState
  closed : SvmState
  recorded : SvmState
  settle : SvmState
  offer : Offer
  liq : UInt64
  lock : Bool
  currency : UInt8
  signed : s.readU8 (a.finalizer + 1) ≠ 0 ∧ prep.readU8 (v.state + 1) ≠ 0 ∧
    prep.readU8 (v.position + 1) ≠ 0
  deploy : checkDeployment a.venueProg pd clock dev s = .ok () prep
  keys : finalizeKeys (net4 dev) a.quoteMint a.treasury a.buyback a.venueProg v.state v.state prep = .ok currency prep
  venue4 : byte prep a.launch lVenue = 4
  lockValid : byte prep a.launch lLpLock ≤ 1
  before : Destination prep a l v.nft ∧ Custodial prep l.out ∧ tokenAmount prep l.out = 0 ∧
    tokenAmount prep v.receipt = 0
  beginCall : finalizeBegin a p v.state currency progId prep = .ok offer start
  createCall : AmmV2.create a v offer (start.readU8 (ix + 1)) start = .ok () made
  amount : liq = made.readU64 (v.state + 88 + 208)
  choice : lock = (byte made a.launch lLpLock == 0)
  lockCall : (if lock then lockAll a v liq else (pure () : SolanaM Unit)) made = .ok () locked
  pay : paySigned a.spl v.receipt v.nft l.out a.auth 1 0 a.launch.keyPtr
    (byte locked a.launch lBump) locked = .ok () sent
  empty : tokenAmount sent v.receipt = 0
  close : closeSigned a.spl v.receipt a.finalizer a.auth a.launch.keyPtr
    (byte locked a.launch lBump) sent = .ok () closed
  positionKey : copyKey (a.launch.dataPtr + (if currency == 0 then lQVault else lConfig)) v.position.keyPtr closed = .ok () recorded
  nftKey : copyKey (a.launch.dataPtr + lLpKey) v.nft.keyPtr recorded = .ok () settle
  noDust : measureWsol a settle = .ok 0 settle
  finish : finalizeEnd a p offer 0 settle = .ok () t
  verified : verifyPool a v offer liq lock t = .ok () t
  delivered : Destination t a l v.nft ∧ Custodial t l.out ∧
    word32 t v.nft 0 = 0 ∧ word t v.nft 36 = 1 ∧ word32 t v.nft 46 = 0 ∧
    lamports t v.receipt = 0 ∧ tokenAmount t l.out = 1

set_option maxHeartbeats 2400000 in
theorem trace_ok (run : handler a v l pd clock p progId ix dev s = .ok () t) :
    Nonempty (Trace a v l pd clock p progId ix dev s t) := by
  unfold handler AmmV2.finalize at run
  obtain ⟨_, s₁, sign, h⟩ := bind_ok run
  obtain ⟨signer, es⟩ := requireSigner_ok sign; subst s₁
  obtain ⟨⟨⟩, prep, dep, h⟩ := bind_ok h
  simp only [jp_val, jp_unit] at h
  obtain ⟨k, z, keys, h⟩ := bind_ok h
  have fk : finalizeKeys (net4 dev) a.quoteMint a.treasury a.buyback a.venueProg v.state v.state prep =
      .ok k z := by cases dev <;> exact keys
  have ez := (finalizeKeys_ok fk).1; subst z
  obtain ⟨_, z, check, h⟩ := bind_ok h
  obtain ⟨eqz, _⟩ := Fin.checkLaunch_ok check; subst z
  iterate 2
    obtain ⟨_, z, load, h⟩ := bind_ok h
    cases load
  obtain ⟨_, z, g, h⟩ := bind_ok h
  obtain ⟨valid, eqz⟩ := require_ok g; subst z
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at valid
  obtain ⟨_, z, g, h⟩ := bind_ok h
  obtain ⟨poolSign, eqz⟩ := requireSigner_ok g; subst z
  obtain ⟨_, z, g, h⟩ := bind_ok h
  obtain ⟨positionSign, eqz⟩ := requireSigner_ok g; subst z
  obtain ⟨_, z, g, h⟩ := bind_ok h
  obtain ⟨eqz, dest0⟩ := checkOut_ok g; subst z
  obtain ⟨_, z, g, h⟩ := bind_ok h
  obtain ⟨eqz, _, cust0⟩ := checkCustody_ok g; subst z
  obtain ⟨_, z, g, h⟩ := bind_ok h
  obtain ⟨eqz, _⟩ := requireOwner_ownerOf g; subst z
  obtain ⟨_, z, g, h⟩ := bind_ok h
  obtain ⟨eqz, _⟩ := checkOwnedBy_ok g; subst z
  obtain ⟨_, z, g, h⟩ := bind_ok h
  obtain ⟨eqz, _⟩ := requireKey_keyOf g; subst z
  obtain ⟨_, z, g, h⟩ := bind_ok h
  obtain ⟨eqz, _⟩ := checkCustody_ok g; subst z
  iterate 2
    obtain ⟨_, z, load, h⟩ := bind_ok h
    cases load
  obtain ⟨_, z, g, h⟩ := bind_ok h
  obtain ⟨zero, eqz⟩ := require_ok g; subst z
  simp only [Bool.and_eq_true, beq_iff_eq] at zero
  obtain ⟨o, start, beginCall, h⟩ := bind_ok h
  obtain ⟨_, z, load, h⟩ := bind_ok h
  cases load
  obtain ⟨⟨⟩, made, createCall, h⟩ := bind_ok h
  iterate 2
    obtain ⟨_, z, load, h⟩ := bind_ok h
    cases load
  obtain ⟨⟨⟩, locked, lockCall, h⟩ := bind_ok h
  obtain ⟨_, z, load, h⟩ := bind_ok h
  cases load
  obtain ⟨⟨⟩, sent, pay, h⟩ := bind_ok h
  obtain ⟨_, z, load, h⟩ := bind_ok h
  cases load
  obtain ⟨_, z, g, h⟩ := bind_ok h
  obtain ⟨emptied, eqz⟩ := require_ok g; subst z
  obtain ⟨⟨⟩, closed, close, h⟩ := bind_ok h
  obtain ⟨⟨⟩, recorded, pos, h⟩ := bind_ok h
  obtain ⟨⟨⟩, settle, nft, h⟩ := bind_ok h
  obtain ⟨left, z, measured, h⟩ := bind_ok h
  obtain ⟨eqz, _⟩ := measureWsol_ok measured; subst z
  obtain ⟨_, z, g, h⟩ := bind_ok h
  obtain ⟨dust, eqz⟩ := require_ok g; subst z
  have : left = 0 := beq_iff_eq.mp dust
  rw [this] at measured
  obtain ⟨⟨⟩, _, done, h⟩ := bind_ok h
  obtain ⟨⟨⟩, z, check, h⟩ := bind_ok h
  have ez := (verifyPool_ok check).1; subst z
  iterate 5
    obtain ⟨_, _, load, h⟩ := bind_ok h
    cases load
  obtain ⟨_, z, g, h⟩ := bind_ok h
  obtain ⟨ok, ez⟩ := require_ok g; subst z
  obtain ⟨_, z, g, h⟩ := bind_ok h
  obtain ⟨ez, dest⟩ := checkOut_ok g; subst z
  obtain ⟨rfl, _, custody⟩ := checkCustody_ok h
  simp only [Bool.and_eq_true, beq_iff_eq, ABI.accDataOffset, ← UInt64.add_assoc] at ok
  obtain ⟨⟨⟨⟨revoked, supply⟩, freeze⟩, drained⟩, delivered⟩ := ok
  simp only [ABI.accDataOffset, ← UInt64.add_assoc] at valid zero emptied lockCall check
  refine ⟨⟨prep, start, made, locked, sent, closed, recorded, settle, o, made.readU64 (v.state + 88 + 208),
    byte made a.launch lLpLock == 0, k, ⟨signer, poolSign, positionSign⟩, dep, fk, valid.1, valid.2,
    ⟨dest0, cust0, congrArg UInt64.toNat zero.2, congrArg UInt64.toNat zero.1⟩,
    beginCall, createCall, rfl, rfl, lockCall, pay, congrArg UInt64.toNat (beq_iff_eq.mp emptied),
    close, pos, nft, measured, done, check,
    dest, custody, congrArg UInt32.toNat revoked, congrArg UInt64.toNat supply, congrArg UInt32.toNat freeze,
    congrArg UInt64.toNat drained, congrArg UInt64.toNat delivered⟩⟩

private theorem copyKeeps {R : Nat} {src dst : Ptr} (h : copyKey dst src s = .ok () t)
    (hk : OwnedKept s.cpiHandler pid as) (hp : StackOk R s) :
    OwnedKept t.cpiHandler pid as ∧ StackOk R t := by
  rw [copyKey_eq] at h
  cases h
  exact ⟨hk, hp⟩

private theorem unwritten {L : AccountView} {i : UInt64}
    (hi : i = lLpLock ∨ i = lQuote) :
    ¬ WrAt L (L + 88 + i) := by
  unfold WrAt
  rcases hi with rfl | rfl <;> simp only [lLpLock, lQuote, UInt64.toNat_add, UInt64.reduceToNat] <;> omega

private theorem copyHeader {L : AccountView} {src offset : Ptr} (b : L.toNat + 2 ^ 24 < 2 ^ 64)
    (o : (offset = lQVault ∨ offset = lConfig) ∨ offset = lLpKey)
    (h : copyKey (L.dataPtr + offset) src s = .ok () t) :
    ownerOf t L = ownerOf s L ∧
    t.readU64 (L + 80) = s.readU64 (L + 80) ∧
    byte t L lState = byte s L lState := by
  obtain ⟨_, keep, _⟩ := copyKey_ok (by
    rw [UInt64.le_iff_toNat_le]
    rcases o with (rfl | rfl) | rfl <;>
      simp only [AccountView.dataPtr, ABI.accDataOffset, lLpKey, lConfig, lQVault, UInt64.toNat_add, UInt64.reduceToNat] <;> omega) h
  have near : ∀ k : UInt64, k.toNat < 100 → t.mem (L + k) = s.mem (L + k) := by
    intro k hk
    apply keep
    unfold Outside32
    rw [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
    rcases o with (rfl | rfl) | rfl <;>
      simp only [AccountView.dataPtr, ABI.accDataOffset, lLpKey, lConfig, lQVault, UInt64.toNat_add, UInt64.reduceToNat] <;> omega
  refine ⟨bytesAt_congr fun i hi => ?_, readU64_congr fun i hi => ?_, ?_⟩
  · rw [entry_add]
    apply near
    rw [UInt64.toNat_add, tn (by omega)]
    simp only [UInt64.reduceToNat]
    omega
  · rw [entry_add]
    apply near
    have : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi
    simp only [UInt64.toNat_add, UInt64.reduceToNat]
    omega
  · unfold byte
    rw [entry_add]
    exact near _ (by decide)

private theorem stateFrame {L : AccountView} {s₀ : SvmState} (mem : L ∈ as) (fr : Fr pid as L s₀ s t)
    (own : ownerOf s L = pid) (len : s.readU64 (L + 80) = 744) :
    byte t L lState = byte s L lState :=
  ((fr L mem).1 own).2.2.1 _ (by rw [len]; decide) (Or.inl (by decide))

private theorem copySafe {L : AccountView} {src offset : Ptr} (b : L.toNat + 2 ^ 24 < 2 ^ 64)
    (o : (offset = lQVault ∨ offset = lConfig) ∨ offset = lLpKey)
    (h : copyKey (L.dataPtr + offset) src s = .ok () t) :
    t.readU64 (L.dataPtr + lUsed) = s.readU64 (L.dataPtr + lUsed) ∧
    t.readU8 (L.dataPtr + lQuote) = s.readU8 (L.dataPtr + lQuote) := by
  obtain ⟨_, keep, _⟩ := copyKey_ok (by
    rw [UInt64.le_iff_toNat_le]
    rcases o with (rfl | rfl) | rfl <;>
      simp only [AccountView.dataPtr, ABI.accDataOffset, lLpKey, lConfig, lQVault, UInt64.toNat_add, UInt64.reduceToNat] <;> omega) h
  constructor
  · apply readU64_congr
    intro i hi
    have : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi
    apply keep
    unfold Outside32
    rw [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
    rcases o with (rfl | rfl) | rfl <;>
      simp only [AccountView.dataPtr, ABI.accDataOffset, lLpKey, lConfig, lQVault, lUsed, UInt64.toNat_add, UInt64.reduceToNat] <;> omega
  · apply keep
    unfold Outside32
    rw [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
    rcases o with (rfl | rfl) | rfl <;>
      simp only [AccountView.dataPtr, ABI.accDataOffset, lLpKey, lConfig, lQVault, lQuote, UInt64.toNat_add, UInt64.reduceToNat] <;> omega

private theorem usedFrame {L : AccountView} {s₀ : SvmState} (mem : L ∈ as) (fr : Fr pid as L s₀ s t)
    (own : ownerOf s L = pid) (len : s.readU64 (L + 80) = 744) :
    t.readU64 (L.dataPtr + lUsed) = s.readU64 (L.dataPtr + lUsed) := by
  apply readU64_congr
  intro i hi
  have : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi
  rw [UInt64.add_assoc]
  apply ((fr L mem).1 own).2.2.1
  · rw [len, UInt64.lt_iff_toNat_lt]
    simp only [lUsed, UInt64.toNat_add, UInt64.reduceToNat]
    omega
  · left
    simp only [lUsed, UInt64.toNat_add, UInt64.reduceToNat]
    omega

abbrev capped (s : SvmState) (L : AccountView) : UInt64 :=
  if s.readU64 (L.dataPtr + lRaised) < s.readU64 (L.dataPtr + lHard) then
    s.readU64 (L.dataPtr + lRaised) else s.readU64 (L.dataPtr + lHard)

variable (x : Trace a v l pd clock p progId ix dev s t)

set_option maxHeartbeats 650000 in
/-- The host hypotheses apply at the actual state after checkDeployment.
The common Begin and End facts are linked through the venue-specific calls.
Both record writes preserve the settlement currency and the capped raise. -/
theorem Trace.settled (H : V5.Hyp pid as a p v.state x.prep)
    (id : bytesAt x.prep.mem progId 32 = pid) :
    BeginOut pid as a p v.state x.currency progId x.prep x.offer x.start ∧
    x.lock = (byte x.prep a.launch lLpLock == 0) ∧
    x.settle.readU64 (a.launch.dataPtr + lUsed) = capped x.prep a.launch ∧
    x.settle.readU8 (a.launch.dataPtr + lQuote) = x.prep.readU8 (a.launch.dataPtr + lQuote) ∧
    EndFacts a p x.offer 0 x.settle t ∧
    byte t a.launch lState = FINALIZED ∧ t.readU64 (a.launch.dataPtr + lUsed) = capped x.prep a.launch := by
  have B := V5.begin_ok H x.beginCall
  obtain ⟨w, W, hH, hI, hW⟩ := B.run
  have hm := Fin.Inv.step hI (Keeps.toL H.ctx (create_frame _ _ _ _)) x.createCall (by decide)
  have hl := Fin.Inv.step hm (Keeps.toL H.ctx (lock_frame _ _ _ _)) x.lockCall (by decide)
  have hs := Fin.Inv.step hl (kl_pay H.ctx _ _ _ _ _ _ _ _ _) x.pay (by decide)
  have hc := Fin.Inv.step hs (kl_close H.ctx _ _ _ _ _ _) x.close (by decide)
  have hL : a.launch ∈ as := H.mem _ (by fmem)
  have b := (H.ctx.placed _ hL).2
  have own := B.own.trans id
  have gm := glob_of H.ctx hH hW hL own B.len hm.1.prefix
  have gc := glob_of H.ctx hH hW hL own B.len hc.1.prefix
  have gw := glob_of H.ctx hH hW hL own B.len (Fr.refl W).prefix
  have gl := gm.ldata lLpLock (by decide) (unwritten (.inl rfl))
  have gq := gc.ldata lQuote (by decide) (unwritten (.inr rfl))
  obtain ⟨u₁, q₁⟩ := copySafe b (.inl (by split <;> simp)) x.positionKey
  obtain ⟨u₂, q₂⟩ := copySafe b (.inr rfl) x.nftKey
  have used := usedFrame hL hc.1 gw.lown gw.llen
  obtain ⟨k₁, sp₁⟩ := copyKeeps x.positionKey hc.2.1 hc.2.2.2
  obtain ⟨k₂, sp₂⟩ := copyKeeps x.nftKey k₁ sp₁
  have he : Fin.Inv pid as a.launch x.prep x.settle _ x.settle := Fin.Inv.start k₂ sp₂
  have endOk := finalizeEnd_ok H.ctx he (by decide) hL (H.mem _ (by fmem)) (H.mem _ (by fmem))
    (H.mem _ (by fmem)) x.finish
  obtain ⟨o₁, len₁, state₁⟩ := copyHeader b (.inl (by split <;> simp)) x.positionKey
  obtain ⟨o₂, len₂, state₂⟩ := copyHeader b (.inr rfl) x.nftKey
  have os := o₂.trans (o₁.trans gc.lown)
  have ls := len₂.trans (len₁.trans gc.llen)
  have state := stateFrame hL hc.1 gw.lown gw.llen
  have usedSettle : x.settle.readU64 (a.launch.dataPtr + lUsed) = capped x.prep a.launch := by
    rw [u₂, u₁, used, ← hW]
    exact Wr_used b
  refine ⟨B, x.choice.trans (congrArg (fun z : UInt8 => z == 0) gl), usedSettle, ?_, endOk.2, ?_,
    (usedFrame hL endOk.1.1 os ls).trans usedSettle⟩
  · rw [q₂, q₁]
    exact gq
  · rw [stateFrame hL endOk.1.1 os ls, state₂, state₁, state, ← hW]
    exact Wr_state b

private theorem feeSplit (u : UInt64) :
    (treasuryCut u).toNat + (buybackCut u).toNat = u.toNat / 20 := by
  have le : treasuryCut u ≤ feeOf u := by
    rw [UInt64.le_iff_toNat_le]
    simp only [treasuryCut, UInt64.toNat_div, UInt64.reduceToNat]
    omega
  rw [buybackCut, UInt64.toNat_sub_of_le _ _ le]
  have h := UInt64.le_iff_toNat_le.mp le
  simp only [feeOf, UInt64.toNat_div, UInt64.reduceToNat] at *
  omega

/-- Measure the sale currency in native lamports or SPL token base units. -/
def balance (prep : SvmState) (a : FinAccs) (atState : SvmState) (sol spl : AccountView) : Nat :=
  (if (prep.readU8 (a.launch.dataPtr + lQuote) == 0) = true then atState.readU64 (sol + 72)
   else atState.readU64 (spl + 88 + 64)).toNat

/-- Balances use raw units. The fee is the sum of both credits in
the sale currency, rounded down once on the capped raise. The pool receives the
entire advertised pool token allocation. The quote allocation may differ
when the sale also funds a declared protocol, as specified by BeginOut. -/
structure Result (a : FinAccs) (v : Pool) (l : LpAccs)
    (prep t : SvmState) (o : Offer) (liq : UInt64) : Prop where
  announced : byte prep a.launch lState = ANNOUNCED
  soft : word prep a.launch lSoft ≤ word prep a.launch lRaised
  unrefunded : word prep a.launch lPaidBack = 0
  beforeDeadline : prep.unixTimestamp.toNat < word prep a.launch lDeadline
  poolBps : word prep a.launch lPoolBps ≤ 9500
  finalized : byte t a.launch lState = FINALIZED
  used : t.readU64 (a.launch.dataPtr + lUsed) = capped prep a.launch
  debit :
    let before := balance prep a prep a.launch a.quoteSrc
    let after := balance prep a t a.launch a.quoteSrc
    let allowance : UInt64 := if (prep.readU8 (a.launch.dataPtr + lQuote) == 0) = true then 0 else dust o.quote
    after ≤ before ∧ before - after ≤ (capped prep a.launch).toNat ∧
      (capped prep a.launch).toNat - (before - after) ≤ allowance.toNat
  treasury : balance prep a t a.treasury a.treasury =
    balance prep a prep a.treasury a.treasury + (treasuryCut (capped prep a.launch)).toNat
  buyback : balance prep a t a.buyback a.buyback =
    balance prep a prep a.buyback a.buyback + (buybackCut (capped prep a.launch)).toNat
  fee : balance prep a t a.treasury a.treasury + balance prep a t a.buyback a.buyback =
    balance prep a prep a.treasury a.treasury + balance prep a prep a.buyback a.buyback +
      (capped prep a.launch).toNat / 20
  base : word t v.state 176 = word prep a.launch lPool
  quote : word t v.state 184 = o.quote.toNat
  allocation : o.quote.toNat =
    if (!decide (Kit.key prep (a.launch.dataPtr + lProto) = (0, 0, 0, 0))) = true then
      (capped prep a.launch).toNat * word prep a.launch lPoolBps / 10000
    else (capped prep a.launch).toNat - (capped prep a.launch).toNat / 20
  vaultA : tokenAmount t v.vaultA = word prep a.launch lPool
  vaultB : tokenAmount t v.vaultB = o.quote.toNat
  minimum : 1000 ≤ liq.toNat
  total : word t v.state 208 = liq.toNat
  lockedTotal : word t v.state 216 = word t v.position 80
  available : word t v.position 72 = (if byte prep a.launch lLpLock == 0 then 0 else liq.toNat)
  permanent : word t v.position 80 = (if byte prep a.launch lLpLock == 0 then liq.toNat else 0)
  vesting : word t v.position 88 = 0
  nft : Destination t a l v.nft ∧ Custodial t l.out ∧
    word32 t v.nft 0 = 0 ∧ word t v.nft 36 = 1 ∧ word32 t v.nft 46 = 0 ∧
    lamports t v.receipt = 0 ∧ tokenAmount t l.out = 1

set_option maxHeartbeats 650000 in
theorem Trace.result (H : V5.Hyp pid as a p v.state x.prep)
    (id : bytesAt x.prep.mem progId 32 = pid) :
    Result a v l x.prep t x.offer x.liq := by
  obtain ⟨B, choice, used, quote, E, finalized, usedFinal⟩ := x.settled H id
  have purse := B.opurse
  have treasury := B.otre
  have buyback := B.obuy
  simp only [EndFacts, quote, used, ite_self, UInt64.add_zero,
    purse, treasury, buyback] at E
  obtain ⟨_, _, debit, ht, hb, _⟩ := E
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ra, rb, _, _, _, _, _, _, _, _, va, vb,
    minimum, total, lockedTotal, available, permanent, vesting⟩ := verifyPool_ok x.verified
  rw [choice] at available permanent
  have tokens := congrArg UInt64.toNat B.otok
  have net (u : UInt64) : (u - feeOf u).toNat = u.toNat - u.toNat / 20 := by
    have le : feeOf u ≤ u := by
      rw [UInt64.le_iff_toNat_le]
      simp only [feeOf, UInt64.toNat_div, UInt64.reduceToNat]
      omega
    rw [UInt64.toNat_sub_of_le _ _ le]
    simp only [feeOf, UInt64.toNat_div, UInt64.reduceToNat]
  have allocation := B.oquote
  rw [net] at allocation
  have win := B.win
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at win
  obtain ⟨⟨⟨_, deadline⟩, soft⟩, paid⟩ := win
  refine ⟨beq_iff_eq.mp B.ann, UInt64.le_iff_toNat_le.mp soft, congrArg UInt64.toNat paid,
    UInt64.lt_iff_toNat_lt.mp deadline, UInt64.le_iff_toNat_le.mp (of_decide_eq_true B.bps),
    finalized, usedFinal, debit, ht, hb, ?_, ra.trans tokens, rb, allocation, va.trans tokens, vb, minimum, total, lockedTotal,
    available, permanent, vesting, x.delivered⟩
  have := feeSplit (capped x.prep a.launch)
  unfold balance
  rw [ht, hb]
  omega

/-- Successful handler execution supplies an actual trace, independent of
the host assumptions. The quantitative conclusions require the runtime
layout, stack, CPI ownership and program identity at the post-deployment
boundary. This theorem starts at the handler. It does not prove entrypoint
parsing, the deployment hash implementation or future custody. -/
theorem finalize_settlement (run : handler a v l pd clock p progId ix dev s = .ok () t) :
    ∃ y : Trace a v l pd clock p progId ix dev s t,
      keyOf y.prep a.venueProg = keyBytes (net4 dev).venueProg ∧
      (y.currency = 0 → keyOf y.prep a.treasury = keyBytes (net4 dev).treasury ∧
        keyOf y.prep a.buyback = keyBytes (net4 dev).buyback) ∧
      (y.currency ≠ 0 → keyOf y.prep a.treasury = keyBytes (net4 dev).treasuryUsdc ∧
        keyOf y.prep a.buyback = keyBytes (net4 dev).buybackUsdc) ∧
      ∀ (pid : Key) (as : List AccountView), V5.Hyp pid as a p v.state y.prep →
        bytesAt y.prep.mem progId 32 = pid → Result a v l y.prep t y.offer y.liq := by
  obtain ⟨y⟩ := trace_ok run
  obtain ⟨_, venueKey, fees, usdcFees⟩ := finalizeKeys_ok y.keys
  exact ⟨y, venueKey, fees, usdcFees, fun _ _ => y.result⟩

#print axioms trace_ok
#print axioms Trace.settled
#print axioms Trace.result
#print axioms finalize_settlement

end LeanLaunch.Proofs.Venue4
