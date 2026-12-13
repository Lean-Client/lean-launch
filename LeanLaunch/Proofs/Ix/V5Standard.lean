import LeanLaunch.Proofs.Ix.V5Balances

/-!
# Full-dispatch statements and explicit record assumptions

`Fin.V5.dispatch_verified` requires only the normal runtime
model for the six supported builds. The two single-step F7 theorems below also use
only that model. The last theorem states exactly which additional conditions suffice
to cover all of the per-step standard on the real dispatcher.
-/

open LeanSVM Kit LeanSVM.CPI LeanLaunch FairPresale
open LeanLaunch.Proofs.Claims (Kd Kd.word Kd.byte Kd.keyAt)

namespace LeanLaunch.Proofs.Fin.V5

variable {pid : Key} {as : List AccountView} {s t : SvmState} {ix len progId : UInt64}
  {net : Net} {L : AccountView}

/-- Neither the sale vault nor its USDC quote vault is supplied to LockLp as a foreign
account. This is a check on the initial account list. LockLp uses pool and LP vaults. -/
def SeparateVaults (pid : Key) (as : List AccountView) (s : SvmState) (L : AccountView) : Prop :=
  ∀ v ∈ as, ownerOf s v ≠ pid → keyOf s v ≠ keyAt s L adapter.vaultAt ∧
    (¬ isSol adapter s L → keyOf s v ≠ keyAt s L adapter.quoteVaultAt)

theorem Locked.c1 (D : Locked pid as s t L) (sep : SeparateVaults pid as s L) : C1.Body adapter pid s t as := by
  intro l hl v hv named
  refine ⟨fun h1 h2 => absurd (D.launch_of hl h2) h1, fun h1 _ foreign changed _ => ?_⟩
  by_cases same : l = L
  · subst l
    obtain ⟨sale, quote⟩ := sep v hv foreign
    rcases named with key | ⟨usdc, key⟩
    · exact absurd (key.trans (D.kdL.keyAt (o := lVault) (fun k hk => by nwt) (by decide))) sale
    · have usdc' : ¬ isSol adapter s L := fun sol => usdc ((D.kdL.byte (o := lQuote) (by nwt)).trans sol)
      exact absurd (key.trans (D.kdL.keyAt (o := lQVault) (fun k hk => by nwt) (by decide))) (quote usdc')
  · obtain ⟨i, hi, hne⟩ := changed
    have hi' : i < 744 := hi
    exact absurd ((D.other hl h1 same).2.1 i.toUInt64 (by rw [tn (by omega)]; exact hi')) hne

theorem dispatch_amm_lp (v : net.venue = 1) :
    F7amm adapter (dispatch net) (keyBytes net.venueProg) (lpOf net.venue) := by
  intro pid s t as run
  obtain ⟨ix, len, progId, hl, hk, run⟩ := run
  have out := dispatch_result hl hk run
  unfold Result at out
  split at out
  · exact finalize_amm_lp v hl hk out
  split at out
  · exact absurd (v.symm.trans out.1) (by decide)
  · exact out.2.2.2.2.2.1 v

theorem dispatch_damm_lp (v : net.venue = 3) :
    F7damm adapter (dispatch net) (keyBytes net.venueProg) := by
  intro pid s t as run
  obtain ⟨ix, len, progId, hl, hk, run⟩ := run
  have out := dispatch_result hl hk run
  unfold Result at out
  split at out
  · exact finalize_damm_lp v hl hk out
  split at out
  · exact absurd (v.symm.trans out.1) (by decide)
  · exact out.2.2.2.2.2.2.2.1 v

theorem dispatch_lock_lp (hl : Laid s pid as ix len progId) (hk : OwnedKept s.cpiHandler pid as)
    (run : dispatch net as ix len progId s = .ok () t) (op : s.readU8 (ix + 0) = 11)
    (valid : byte s (acc as 0) lLpLock ≠ 2) :
    F7cpmm.Body adapter (keyBytes net.venueProg) (keyBytes net.lockProg) (keyBytes net.lockAuth)
      (lpOf net.venue) pid s t as := by
  have h := run
  unfold dispatch at h
  obtain ⟨u, z, hr, h⟩ := bind_ok h
  obtain ⟨hlen, e⟩ := require_ok hr; subst z; cases u
  rw [Claims.bind_of (load8_apply _ _ _)] at h
  have h := req_then h
  rw [op] at h
  exact lockParsed_lp hl hk h valid

theorem dispatch_cpmm_lp (v : net.venue = 2) (hl : Laid s pid as ix len progId)
    (hk : OwnedKept s.cpiHandler pid as) (run : dispatch net as ix len progId s = .ok () t)
    (pending : s.readU8 (ix + 0) = 4 → byte s (acc as 0) lLpDone = 0)
    (mode : s.readU8 (ix + 0) = 11 → byte s (acc as 0) lLpLock ≠ 2) :
    F7cpmm.Body adapter (keyBytes net.venueProg) (keyBytes net.lockProg) (keyBytes net.lockAuth)
      (lpOf net.venue) pid s t as := by
  have out := dispatch_result hl hk run
  unfold Result at out
  split at out
  next op => exact finalize_cpmm_lp v hl hk out (pending (eq_of_beq op))
  split at out
  next op => exact dispatch_lock_lp hl hk run (eq_of_beq op) (mode (eq_of_beq op))
  next => exact out.2.2.2.2.2.2.1 v

theorem dispatch_handover (venue : KnownVenue net) (hl : Laid s pid as ix len progId)
    (hk : OwnedKept s.cpiHandler pid as) (run : dispatch net as ix len progId s = .ok () t)
    (legacy : s.readU8 (ix + 0) = 4 → Declared adapter s (acc as 0) → byte s (acc as 0) lLpMode = 0) :
    H1.Body adapter (keyBytes net.venueProg) (lpOf net.venue) pid s t as := by
  have out := dispatch_result hl hk run
  unfold Result at out
  split at out
  next op => exact (finalize_slots venue hl hk out).1.handover (legacy (eq_of_beq op))
  split at out
  next op =>
    have D := dispatch_lock hl hk run (eq_of_beq op)
    exact fun _ hm h hn hf => absurd ((D.state hm h).symm.trans hf) hn
  next => exact out.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem dispatch_custody (venue : KnownVenue net) (hl : Laid s pid as ix len progId)
    (hk : OwnedKept s.cpiHandler pid as) (run : dispatch net as ix len progId s = .ok () t)
    (separate : s.readU8 (ix + 0) = 11 → SeparateVaults pid as s (acc as 0)) :
    C1.Body adapter pid s t as := by
  have out := dispatch_result hl hk run
  unfold Result at out
  split at out
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, c1, _⟩ := finalize_slots venue hl hk out
    exact c1
  split at out
  next op => exact (dispatch_lock hl hk run (eq_of_beq op)).c1 (separate (eq_of_beq op))
  next => exact out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The required input conditions refer only to the pre-state. No assumption about a
successful operation's outputs or amounts is made. -/
def RecordConditions (net : Net) (pid : Key) (as : List AccountView) (s : SvmState) (ix : Ptr) : Prop :=
  let L := acc as 0
  (s.readU8 (ix + 0) = 4 →
    (Declared adapter s L → byte s L lLpMode = 0) ∧ (net.venue = 2 → byte s L lLpDone = 0)) ∧
  (s.readU8 (ix + 0) = 11 → byte s L lLpLock ≠ 2 ∧ SeparateVaults pid as s L)

theorem dispatch_slots (venue : KnownVenue net)
    (hl : Laid s pid as ix len progId) (hk : OwnedKept s.cpiHandler pid as)
    (run : dispatch net as ix len progId s = .ok () t) (terms : RecordConditions net pid as s ix) :
    AllSlots net pid s t as := by
  have R : Run (dispatch net) pid s t as := ⟨ix, len, progId, hl, hk, run⟩
  have V := dispatch_verified venue R
  exact ⟨V.f1, V.f3, V.f4, V.f5, V.f6, fun v => dispatch_amm_lp v _ _ _ _ R,
    fun v => dispatch_cpmm_lp v hl hk run (fun op => (terms.1 op).2 v) (fun op => (terms.2 op).1),
    fun v => dispatch_damm_lp v _ _ _ _ R, V.f8a, V.f8b, V.f10, V.f12, V.f8f,
    dispatch_handover venue hl hk run (fun op => (terms.1 op).1), V.h2,
    dispatch_custody venue hl hk run (fun op => (terms.2 op).2), V.f8h⟩

end LeanLaunch.Proofs.Fin.V5
