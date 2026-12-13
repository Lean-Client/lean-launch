import LeanLaunch.Proofs.Ix.V5Run

/-!
# LP disposition on Finalize

The v5 fee destination, LP destination and legacy protocol destination are separate fields.
The witnesses below are actual members of the original account list.
-/

open LeanSVM Kit LeanSVM.CPI LeanLaunch FairPresale
open LeanLaunch.Proofs.Claims (Kd Kd.word Kd.byte Kd.keyAt)

namespace LeanLaunch.Proofs.Fin.V5

variable {pid : Key} {as : List AccountView} {s t : SvmState} {ix len progId : UInt64}
  {net : Net} {L : AccountView}

private theorem count {n : Nat} {b : Bool} (h : as.length = n + (if b then 5 else 0)) {i : Nat} (hi : i < n) :
    acc as i ∈ as := acc_mem (by omega)

theorem finalize_amm_lp (v : net.venue = 1) (hl : Laid s pid as ix len progId) (hk : OwnedKept s.cpiHandler pid as)
    (out : FinalizeResult net pid as len progId s t) :
    F7amm.Body adapter (keyBytes net.venueProg) (lpOf net.venue) pid s t as := by
  obtain ⟨F, _⟩ := finalize_slots (.inl v) hl hk out
  unfold poolIndex at F
  rw [v] at F
  obtain ⟨_, ⟨kv, _⟩, h⟩ := out
  rw [v] at h
  obtain ⟨_, n, _, own, mint, empty, auth, m, size, mode⟩ := h
  have D := F.step
  intro l hmem h hn hf
  obtain rfl := D.eqL hmem h hn hf
  have K := fun {i} (hi : i < 21) => D.keyOf (count n hi)
  have dest : keyAt t (acc as 0) lLpDest = keyAt s (acc as 0) lLpDest :=
    D.kdL.keyAt (o := lLpDest) (fun k hk => by simp [NotW,lLpDest]; omega) (by decide)
  have flag : t.readU8 ((acc as 0).dataPtr + lLpLock) = byte s (acc as 0) adapter.lpLockAt :=
    D.kdL.byte (o := lLpLock) (by decide)
  rw [flag] at mode
  rw [v]
  refine ⟨acc as 18, count n (by decide), acc as 2, count n (by decide), acc as 17, count n (by decide),
    acc as 3, count n (by decide), auth.trans (K (by decide)), F.unsigned, empty, F.vault, F.custody,
    m.trans (K (by decide)), size, ⟨acc as 13, count n (by decide), F.poolKey.symm,
      own.trans ((K (by decide)).trans kv), mint.trans (K (by decide))⟩, fun burn => ?_, fun send => ?_⟩
  · rw [ite_eq_left burn] at mode
    exact mode
  · rw [ite_eq_right send] at mode
    exact ⟨acc as 20, count n (by decide), mode.1.trans dest, mode.2.1.trans (K (by decide)),
      mode.2.2.2, mode.2.2.1⟩

private theorem nz_false {a : AccountView} {o : UInt64} (h : nonzeroAt t a.dataPtr o = false) :
    word t a o = 0 ∧ word t a (o + 8) = 0 := by
  simp only [nonzeroAt, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h
  exact ⟨congrArg UInt64.toNat h.1, congrArg UInt64.toNat h.2⟩

private theorem nz_true {a : AccountView} {o : UInt64} (h : nonzeroAt t a.dataPtr o = true) :
    word t a o ≠ 0 ∨ word t a (o + 8) ≠ 0 := by
  simp only [nonzeroAt, Bool.or_eq_true, bne_iff_ne] at h
  rcases h with h | h
  · exact Or.inl (fun e => h (UInt64.toNat_inj.mp e))
  · exact Or.inr (fun e => h (UInt64.toNat_inj.mp e))

theorem finalize_damm_lp (v : net.venue = 3) (hl : Laid s pid as ix len progId) (hk : OwnedKept s.cpiHandler pid as)
    (out : FinalizeResult net pid as len progId s t) :
    F7damm.Body adapter (keyBytes net.venueProg) pid s t as := by
  obtain ⟨F, _⟩ := finalize_slots (.inr (.inr v)) hl hk out
  unfold poolIndex at F
  rw [v] at F
  obtain ⟨_, ⟨kv, _⟩, h⟩ := out
  rw [v] at h
  obtain ⟨_, n, _, own, pos, pool, mint, vest, mode, _, _, _, nft, dest, one⟩ := h
  have D := F.step
  intro l hmem h hn hf
  obtain rfl := D.eqL hmem h hn hf
  have K := fun {i} (hi : i < 25) => D.keyOf (count n hi)
  have dst : keyAt t (acc as 0) lLpDest = keyAt s (acc as 0) lLpDest :=
    D.kdL.keyAt (o := lLpDest) (fun k hk => by simp [NotW,lLpDest]; omega) (by decide)
  have flag : t.readU8 ((acc as 0).dataPtr + lLpLock) = byte s (acc as 0) adapter.lpLockAt :=
    D.kdL.byte (o := lLpLock) (by decide)
  rw [flag] at mode
  obtain ⟨z0, z1⟩ := nz_false vest
  refine ⟨acc as 17, count n (by decide), acc as 23, count n (by decide), pos.trans ((K (i := 12) (by decide)).trans kv),
    pool.trans ((K (i := 16) (by decide)).trans F.poolKey.symm), z0, z1, fun lock => ?_, fun send => ?_,
    mint.trans nft.symm, dest.trans dst, one, acc as 16, count n (by decide), F.poolKey.symm,
    own.trans ((K (i := 12) (by decide)).trans kv)⟩
  · rw [ite_eq_left lock] at mode
    exact ⟨(nz_false mode.1).1, (nz_false mode.1).2, nz_true mode.2⟩
  · rw [ite_eq_right send] at mode
    exact ⟨nz_true mode.1, nz_false mode.2⟩

theorem finalize_cpmm_lp (v : net.venue = 2) (hl : Laid s pid as ix len progId) (hk : OwnedKept s.cpiHandler pid as)
    (out : FinalizeResult net pid as len progId s t) (pending : byte s (acc as 0) lLpDone = 0) :
    F7cpmm.Body adapter (keyBytes net.venueProg) (keyBytes net.lockProg) (keyBytes net.lockAuth)
      (lpOf net.venue) pid s t as := by
  obtain ⟨F, _⟩ := finalize_slots (.inr (.inl v)) hl hk out
  unfold poolIndex at F
  rw [v] at F
  obtain ⟨_, ⟨kv, _⟩, h⟩ := out
  rw [v] at h
  obtain ⟨_, n, _, own, mint, _, m, auth, pos, all⟩ := h
  have D := F.step
  have K := fun {i} (hi : i < 24) => D.keyOf (count n hi)
  have flag : ∀ l ∈ as, IsLaunch adapter pid s l → byte t l adapter.lpDoneAt = byte s l adapter.lpDoneAt := by
    intro l hm h
    by_cases e : l = (common as).launch
    · subst e; exact F.flag
    · exact (D.other hm h e).2.1.byte (by decide)
  refine ⟨?_, fun l hm h _ z ne => absurd ((flag l hm h).trans z) ne, fun l hm h _ _ => flag l hm h⟩
  intro l hm h hn hf
  obtain rfl := D.eqL hm h hn hf
  rw [v]
  exact ⟨F.flag.trans pending, acc as 15, count n (by decide), acc as 16, count n (by decide),
    acc as 17, count n (by decide), acc as 2, count n (by decide), acc as 3, count n (by decide),
    F.poolKey.symm, own.trans ((K (by decide)).trans kv), mint.trans (K (by decide)), m.trans (K (by decide)),
    auth.trans (K (by decide)), F.unsigned, F.vault, F.custody, pos, all⟩

end LeanLaunch.Proofs.Fin.V5
