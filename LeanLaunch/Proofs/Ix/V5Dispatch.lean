import LeanLaunch.Proofs.Ix.V5Finalize
import LeanLaunch.Proofs.Slots

/-!
# Successful runs of the parsed v5 dispatcher

The opcode read from the initial instruction bytes selects the postcondition. Finalize checks
the full entry, pool funding, settlement and venue-specific LP results. LockLp checks the
initial state, pinned programs, empty authority LP account and output branch. All other
instructions inherit the standard slot conjunction. This contract uses the same `Laid` and
`OwnedKept` runtime assumptions as `Run`.
-/

open LeanSVM Kit LeanSVM.CPI LeanLaunch FairPresale

namespace LeanLaunch.Proofs.Fin.V5

/-- Finalize pins the venue program and both fee destinations for the selected quote. -/
theorem finalizeKeys_ok {net : Net} {qm tr bb vp v1 v7 : AccountView} {s s' : SvmState} {k : UInt8}
    (h : finalizeKeys net qm tr bb vp v1 v7 s = .ok k s') :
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
  · obtain ⟨b, s1, h1, h⟩ := bind_ok h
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

abbrev common (as : List AccountView) : FinAccs :=
  let a := acc as
  fa (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10) (a 11) (a 12)

abbrev protocol (as : List AccountView) (base : Nat) (b : Bool) : ProtoAccs :=
  let p := fun i => if b then acc as (base + i) else acc as 0
  ⟨p 0, p 1, p 2, p 3, p 4⟩

variable {pid : Key} {net : Net} {as : List AccountView} {ix len pidp : UInt64} {s t : SvmState}

theorem inputs (hl : Laid s pid as ix len pidp) (hk : OwnedKept s.cpiHandler pid as)
    (base i : Nat) (b : Bool) (n : as.length = base + (if b then 5 else 0))
    (hbase : 13 ≤ base) (hi : i < base) :
    Hyp pid as (common as) (protocol as base b) (acc as i) s := by
  have h0 : 0 < as.length := by omega
  have proto (j : Nat) (h : j < 5) :
      (if b then acc as (base + j) else acc as 0) ∈ as := by
    split
    · apply acc_mem; rw [ite_eq_left ‹_›] at n; omega
    · exact acc_mem h0
  refine ⟨Fin.Laid.ctx hl, by unfold StackOk; rw [hl.stack]; decide, hk, fun x hx => ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | exact acc_mem (by omega) | exact proto _ (by decide)

/-- The dispatcher checks the venue and the exact fee recipients for the quote kind. -/
def Destinations (net : Net) (a : FinAccs) (s : SvmState) (kind : UInt8) : Prop :=
  keyOf s a.venueProg = keyBytes net.venueProg ∧
  (kind = 0 → keyOf s a.treasury = keyBytes net.treasury ∧ keyOf s a.buyback = keyBytes net.buyback) ∧
  (kind ≠ 0 → keyOf s a.treasury = keyBytes net.treasuryUsdc ∧ keyOf s a.buyback = keyBytes net.buybackUsdc)

def FinalizeResult (net : Net) (pid : Key) (as : List AccountView) (len pidp : UInt64)
    (s t : SvmState) : Prop :=
  let a := acc as
  let b := protoOf s as
  ∃ kind, Destinations net (common as) s kind ∧
  (if net.venue == 1 then
    len = 2 ∧ as.length = 21 + (if b then 5 else 0) ∧
    Settled pid as (common as) (protocol as 21 b) (a 13) (a 15) (a 16) 80 112 kind pidp s t ∧
    ownerOf t (a 13) = keyOf t (a 12) ∧ keyAt t (a 13) 144 = keyOf t (a 17) ∧
    tokenAmount t (a 18) = 0 ∧ tokenOwner t (a 18) = keyOf t (a 2) ∧ tokenMint t (a 18) = keyOf t (a 17) ∧
    82 ≤ dataLen t (a 17) ∧
    (if t.readU8 ((a 0).dataPtr + lLpLock) = 2 then supplyOf t (a 17) = 0
    else tokenOwner t (a 20) = keyAt t (a 0) lLpDest ∧ tokenMint t (a 20) = keyOf t (a 17) ∧
      tokenAmount t (a 20) = supplyOf t (a 17) ∧ 0 < tokenAmount t (a 20))
  else if net.venue == 3 then
    len = 34 ∧ as.length = 25 + (if b then 5 else 0) ∧
    Settled pid as (common as) (protocol as 25 b) (a 16) (a 18) (a 19) 232 264 kind pidp s t ∧
    PositionFacts t (common as) ⟨a 13, a 14, a 15, a 16, a 17, a 18, a 19, a 20, a 21⟩ ⟨a 22, a 23⟩
  else
    len = 2 ∧ as.length = 24 + (if b then 5 else 0) ∧
    Settled pid as (common as) (protocol as 24 b) (a 15) (a 18) (a 19) 72 104 kind pidp s t ∧
    ownerOf t (a 15) = keyOf t (a 12) ∧ keyAt t (a 15) 136 = keyOf t (a 16) ∧
    ownerOf t (a 17) = keyOf t (a 8) ∧ tokenMint t (a 17) = keyOf t (a 16) ∧ tokenOwner t (a 17) = keyOf t (a 2) ∧
    0 < tokenAmount t (a 17) ∧ tokenAmount t (a 17) = supplyOf t (a 16))

set_option maxHeartbeats 800000 in
theorem finalizeParsed_result (hl : Laid s pid as ix len pidp) (hk : OwnedKept s.cpiHandler pid as)
    (n : as.length = (accountsOf net.venue 4).toNat + (if protoOf s as then 5 else 0))
    (h : finalizeParsed net as ix len pidp s = .ok () t) :
    FinalizeResult net pid as len pidp s t := by
  unfold finalizeParsed at h
  obtain ⟨b, u, p, h⟩ := bind_ok h
  obtain ⟨e, hb⟩ := declared_ok p
  subst u
  change b = protoOf s as at hb
  subst b
  rw [accountsOf_four] at n
  unfold FinalizeResult
  dsimp only
  by_cases v1 : (net.venue == 1) = true
  · simp only [v1, ite_true] at h n ⊢
    obtain ⟨_, z, hr, h⟩ := bind_ok h
    obtain ⟨lenok, e⟩ := require_ok hr; subst z
    obtain ⟨k, z, g, h⟩ := bind_ok h
    obtain ⟨e, dest⟩ := finalizeKeys_ok g; subst z
    exact ⟨k, dest, eq_of_beq lenok, n, settleAmm (inputs hl hk 21 13 _ n (by decide) (by decide)) h,
      finalizeAmm_result h⟩
  simp only [ite_eq_right v1] at h n ⊢
  by_cases v3 : (net.venue == 3) = true
  · simp only [v3, ite_true] at h n ⊢
    obtain ⟨_, z, hr, h⟩ := bind_ok h
    obtain ⟨lenok, e⟩ := require_ok hr; subst z
    obtain ⟨k, z, g, h⟩ := bind_ok h
    obtain ⟨e, dest⟩ := finalizeKeys_ok g; subst z
    exact ⟨k, dest, eq_of_beq lenok, n, settleDamm (inputs hl hk 25 16 _ n (by decide) (by decide)) h,
      finalizeDamm_result h⟩
  · simp only [ite_eq_right v3] at h n ⊢
    obtain ⟨_, z, hr, h⟩ := bind_ok h
    obtain ⟨lenok, e⟩ := require_ok hr; subst z
    obtain ⟨k, z, g, h⟩ := bind_ok h
    obtain ⟨e, dest⟩ := finalizeKeys_ok g; subst z
    exact ⟨k, dest, eq_of_beq lenok, n, settleCpmm (inputs hl hk 24 15 _ n (by decide) (by decide)) h,
      finalizeCpmm_result h⟩

def LockResult (net : Net) (pid : Key) (as : List AccountView) (len : UInt64)
    (s t : SvmState) : Prop :=
  let a := acc as
  net.venue = 2 ∧ len = 1 ∧ as.length = 22 ∧
  keyOf s (a 3) = keyBytes net.venueProg ∧ keyOf s (a 15) = keyBytes net.lockProg ∧
  keyOf s (a 16) = keyBytes net.lockAuth ∧ keyOf s (a 21) = keyBytes Keys.metaplex ∧
  IsLaunch adapter pid s (a 0) ∧ byte s (a 0) lState = FINALIZED ∧
  byte s (a 0) lVenue = 2 ∧ byte s (a 0) lLpDone = 0 ∧
  tokenAmount t (a 6) = 0 ∧ ownerOf t (a 4) = keyOf t (a 3) ∧
  keyAt t (a 4) 136 = keyOf t (a 5) ∧ 0 < tokenAmount s (a 6) ∧
  (if byte s (a 0) lLpLock = 0 then
    tokenMint t (a 14) = keyOf t (a 17) ∧ tokenAmount t (a 14) = 1 ∧
    tokenOwner t (a 14) = keyAt t (a 0) lLpDest ∧ ownerOf t (a 18) = keyOf t (a 15) ∧
    keyAt t (a 18) 64 = keyOf t (a 4) ∧ keyAt t (a 18) 96 = keyOf t (a 17) ∧
    keyAt t (a 18) 160 = keyOf t (a 5) ∧ word t (a 18) 8 = tokenAmount s (a 6) ∧
    tokenOwner t (a 19) = keyOf t (a 16) ∧ tokenMint t (a 19) = keyOf t (a 5) ∧
    tokenAmount s (a 6) ≤ tokenAmount t (a 19)
  else if byte t (a 0) lLpLock = 2 then supplyOf t (a 5) = 0
  else tokenMint t (a 14) = keyOf t (a 5) ∧ tokenOwner t (a 14) = keyAt t (a 0) lLpDest ∧
    0 < tokenAmount t (a 14))

theorem lockLpParsed_result (hl : Laid s pid as ix len pidp)
    (h : lockLpParsed net as ix len pidp s = .ok () t) :
    LockResult net pid as len s t := by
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
    obtain ⟨_, _, empty, pool, mint, _⟩ := lockLp_result h
    exact ⟨eq_of_beq hv, g.2, len_eq g.1 hl.count, venue, locker, auth, metadata,
      isLaunch, state, v, flag, empty, pool, mint, lockLp_mode h⟩
  next => cases h

/-- An opcode-indexed contract. The original standard still applies to every other instruction. -/
def Result (net : Net) (pid : Key) (as : List AccountView) (ix len pidp : UInt64)
    (s t : SvmState) : Prop :=
  if s.readU8 (ix + 0) == 4 then FinalizeResult net pid as len pidp s t
  else if s.readU8 (ix + 0) == 11 then LockResult net pid as len s t
  else AllSlots net pid s t as

theorem dispatch_result (hl : Laid s pid as ix len pidp) (hk : OwnedKept s.cpiHandler pid as)
    (run : dispatch net as ix len pidp s = .ok () t) :
    Result net pid as ix len pidp s t := by
  have h := run
  unfold dispatch at h
  obtain ⟨u, z, hr, h⟩ := bind_ok h
  obtain ⟨hlen, e⟩ := require_ok hr; subst z; cases u
  rw [Claims.bind_of (load8_apply _ _ _)] at h
  have h := req_then h
  unfold Result
  by_cases fin : (s.readU8 (ix + 0) == 4) = true
  · rw [ite_eq_left fin] at h ⊢
    obtain ⟨b, z, d, h⟩ := bind_ok h
    obtain ⟨e, hb⟩ := declared_ok d
    subst z
    obtain ⟨_, z, hr, h⟩ := bind_ok h
    obtain ⟨count, e⟩ := require_ok hr; subst z
    apply finalizeParsed_result hl hk _ h
    change b = protoOf s as at hb
    subst b
    rw [len_eq (eq_of_beq count) hl.count, acc4_add _ _ (by split <;> decide)]
    split <;> rfl
  rw [ite_eq_right fin] at h ⊢
  by_cases lock : (s.readU8 (ix + 0) == 11) = true
  · rw [ite_eq_left lock] at h ⊢
    exact lockLpParsed_result hl h
  rw [ite_eq_right lock]
  apply dispatch_all net
  refine ⟨ix, len, pidp, hl, hk, ?_⟩
  have hn : (s.readU8 (ix + 0) != 4 && s.readU8 (ix + 0) != 11) = true := by
    rw [Bool.and_eq_true]; exact ⟨bne_iff_ne.mpr (mt beq_iff_eq.mpr fin), bne_iff_ne.mpr (mt beq_iff_eq.mpr lock)⟩
  unfold dispatchNF
  simp only [bind_apply, require_apply, hlen, load8_apply, hn, ite_true]
  exact run

theorem run_result (h : Run (dispatch net) pid s t as) :
    ∃ ix len pidp, Laid s pid as ix len pidp ∧ Result net pid as ix len pidp s t := by
  obtain ⟨ix, len, pidp, hl, hk, run⟩ := h
  exact ⟨ix, len, pidp, hl, dispatch_result hl hk run⟩

end LeanLaunch.Proofs.Fin.V5
