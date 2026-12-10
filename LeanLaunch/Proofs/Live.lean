import LeanLaunch.Proofs.Ix.Claims

/-!
# F8r: a refund of SOL always goes through

On any machine that holds a RefundSol (data `[7]`) of an open receipt of a refundable SOL launch, sent by anyone,
the program's run succeeds and pays the contributor the receipt's amount and its lamports (`FairPresale.F8r`).
No call is made: nothing is assumed of any other program. The run is computed forward: every check passes
(`checkLaunch_eq` …), the settle succeeds (`settle_some`), both moves succeed (`move_exact`); its effects are read
with the lemmas of the instruction's `AllSlots` proof (ClaimsStep.lean, Claims.lean).
-/

open LeanSVM Kit LeanSVM.CPI LeanLaunch FairPresale

namespace LeanLaunch.Proofs.Claims

theorem bind_of {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s t : SvmState} {a : α} (h : m s = .ok a t) :
    (m >>= f) s = f a t := by simp only [bind_apply, h]

theorem settle_some {L R : AccountView} {amt : UInt64} {t : SvmState}
    (h1 : (t.readU64 (L + 88 + 288)).toNat + amt.toNat ≤ (t.readU64 (L + 88 + 256)).toNat)
    (h2 : t.mem (L + 88 + 11) ≠ FINALIZED) (h3 : 1 ≤ (t.readU64 (L + 88 + 264)).toNat) :
    ∃ t2, settle (AccountView.dataPtr L) R 0 amt t = .ok () t2 := by
  have hr := (t.readU64 (L + 88 + 256)).toNat_lt
  have hfin : (t.readU8 (L + 88 + 11) == FINALIZED) = false := by simpa [SvmState.readU8] using h2
  have a1 : (t.readU64 (L + 88 + 288)).toNat + amt.toNat < 2 ^ 64 := by omega
  have a2 : decide (t.readU64 (L + 88 + 288) + amt ≤ t.readU64 (L + 88 + 256) - 0) = true := by
    rw [decide_eq_true_iff, UInt64.le_iff_toNat_le, add_toNat a1, UInt64.sub_zero]; exact h1
  have a5 : (t.readU64 (L + 88 + 296)).toNat + 0 < 2 ^ 64 := by
    have := (t.readU64 (L + 88 + 296)).toNat_lt; omega
  have a4 : UInt64.toNat 1 ≤ (t.readU64 (L + 88 + 264)).toNat := h3
  have r1 : ∀ a b : UInt64, ((t.writeU64 (L + 88 + 296) a).writeU64 (L + 88 + 288) b).readU64 (L + 88 + 264) =
      t.readU64 (L + 88 + 264) := fun a b => by
    apply UInt64.toNat_inj.mp
    have e1 := w64_word_L (t := t.writeU64 (L + 88 + 296) a) (L := L) (o := 264) (p := 288) (v := b) (by decide)
      (by decide) (by decide)
    have e2 := w64_word_L (t := t) (L := L) (o := 264) (p := 296) (v := a) (by decide) (by decide) (by decide)
    exact e1.trans e2
  unfold settle
  simp only [AccountView.dataPtr, ABI.accDataOffset, bind_apply, loadU64, loadU8, rawLoadU64_apply,
    rawLoadU8_apply, lPaidBack, lRaised, lUsed, lState, lClaimed, lPresale, lOpen]
  simp only [checkedAdd64_eq, checkedSub64_eq, require_apply, a1, ite_true, hfin, Bool.false_eq_true, ite_false]
  simp only [UInt64.toNat_zero, Nat.zero_le, ite_true, a2, a5, beq_self_eq_true, Bool.true_or, storeU64,
    rawStoreU64, r1, a4, Spec.zeroWords_apply]
  exact ⟨_, rfl⟩

theorem checkLaunch_eq {L : AccountView} {pidp : Ptr} {s : SvmState} {pid : Key} (hp : bytesAt s.mem pidp 32 = pid)
    (hw : s.mem (L + 2) ≠ 0) (h : IsLaunch adapter pid s L) : checkLaunch L pidp s = .ok () s := by
  have ho : key s (L + 40) = key s pidp := key_eq_iff.mpr (h.1.trans hp.symm)
  have hl : s.readU64 (L + 80) = launchSize := h.2.1
  have hm : s.readU64 (L + 88 + 0) = launchMagic := by rw [UInt64.add_zero]; exact h.2.2
  unfold checkLaunch
  simp only [bind_apply, requireWritable_eq, requireOwner_eq, dataLen_apply, readDataU64_apply, require_apply,
    SvmState.readU8, hw, ho, hl, hm, ne_eq, not_false_eq_true, ite_true, beq_self_eq_true]

theorem checkReceipt_eq {R L O : AccountView} {pidp : Ptr} {s : SvmState} {pid : Key} (hp : bytesAt s.mem pidp 32 = pid)
    (hw : s.mem (R + 2) ≠ 0) (h : IsReceipt adapter pid s R) (hk1 : keyAt s R rLaunch = keyOf s L)
    (hk2 : keyAt s R rOwner = keyOf s O) : checkReceipt R L O pidp s = .ok () s := by
  have ho : key s (R + 40) = key s pidp := key_eq_iff.mpr (h.1.trans hp.symm)
  have hl : s.readU64 (R + 80) = receiptSize := h.2.1
  have hm : s.readU64 (R + 88 + 0) = receiptMagic := by rw [UInt64.add_zero]; exact h.2.2
  have k1 : key s (L + 8) = key s (R + 88 + rLaunch) := key_eq_iff.mpr hk1.symm
  have k2 : key s (O + 8) = key s (R + 88 + rOwner) := key_eq_iff.mpr hk2.symm
  unfold checkReceipt checkReceiptAccount
  simp only [bind_apply, requireWritable_eq, requireOwner_eq, requireKey_eq, dataLen_apply, readDataU64_apply,
    require_apply, SvmState.readU8, hw, ho, hl, hm, AccountView.dataPtr,
    ABI.accDataOffset, k1, k2, ne_eq, not_false_eq_true, ite_true, beq_self_eq_true]

theorem requireQuote_eq {L : AccountView} {q : UInt8} {s : SvmState} (h : byte s L lQuote = q) :
    requireQuote (AccountView.dataPtr L) q s = .ok () s := by
  have h' : s.readU8 (L + 88 + lQuote) = q := h
  unfold requireQuote
  simp only [bind_apply, loadU8, rawLoadU8_apply, AccountView.dataPtr, ABI.accDataOffset, h', require_apply,
    beq_self_eq_true, ite_true]

theorem clockNow_some {s : SvmState} (hs : StackOk 40 s) : ∃ t, clockNow s = .ok s.unixTimestamp t := by
  cases hc : clockNow s with
  | ok v t => exact ⟨t, by rw [← (clockNow_ok hs hc).1]⟩
  | err c t =>
    exfalso
    have hs1 := hs.1; have hs2 := hs.2
    have e : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))
    have nz : (s.stackSp - 40 == 0) = false := by
      rw [beq_eq_false_iff_ne, ne_eq, ← UInt64.toNat_inj, e]; simp; omega
    unfold clockNow at hc
    simp only [bind_apply, stackAlloc, rawStackAlloc, show ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 by decide,
      getClock, sysGetClock, nz, Bool.false_eq_true, ite_false, loadU64, rawLoadU64_apply] at hc
    cases hc

variable {s : SvmState} {pid : Key} {as : List AccountView} {ix len pidp : UInt64}

/-- A move between two accounts of the run, when the source holds the amount and the destination has room. -/
theorem move_exact (hl : Laid s pid as ix len pidp) {src dst : AccountView} (hs : src ∈ as) (hd : dst ∈ as)
    {amt : UInt64} {t : SvmState} (h1 : amt.toNat ≤ lamports t src)
    (h2 : lamports t dst + amt.toNat < 2 ^ 64) : ∃ t', moveLamports src dst amt t = .ok () t' ∧
      lamports t' dst = lamports t dst + amt.toNat ∧ (∀ a ∈ as, a ≠ src → a ≠ dst → lamports t' a = lamports t a) ∧
      (∀ x, Lams as x → t'.mem x = t.mem x) := by
  have h1' : amt.toNat ≤ (bal t src).toNat := h1
  have h2' : (bal t dst).toNat + amt.toNat < 2 ^ 64 := h2
  rw [moveLamports_eq, ite_eq_left h1', ite_eq_left h2']
  refine ⟨_, rfl, ?_, fun a ha has had => ?_, fun x hx => ?_⟩
  · unfold lamports; simp only [bal, ABI.accLamportsOffset]; rw [readU64_writeU64_same]; exact add_toNat h2'
  · unfold lamports; simp only [bal, ABI.accLamportsOffset]
    rw [readU64_congr fun k hk => ?_]
    have hk' : k.toNat < 8 := by have := UInt64.lt_iff_toNat_lt.mp hk; simpa using this
    rw [mem_writeU64_outside' _ _ _ _ fun j hj => lam_ne hl ha hd had hk' hj,
      mem_writeU64_outside' _ _ _ _ fun j hj => lam_ne hl ha hs has hk' hj]
  · simp only [bal, ABI.accLamportsOffset]
    rw [mem_writeU64_outside' _ _ _ _ (hx dst hd), mem_writeU64_outside' _ _ _ _ (hx src hs)]

/-- A data byte (within the runtime's 10 KiB of room) is no account's lamports. -/
theorem lams_data (hl : Laid s pid as ix len pidp) {a : AccountView} (ha : a ∈ as) {i : UInt64}
    (hi : i.toNat < 10240) : Lams as (a + 88 + i) := fun b hb j hj e => by
  have f := fits hl ha
  rw [UInt64.add_assoc, UInt64.add_assoc] at e
  have e2 := (off_ne hl ha hb (by rw [toNat_add_small (by simp; omega)]; simp; omega)
    (by rw [toNat_add_small (by simp; omega)]; simp; omega) e).2
  have := congrArg UInt64.toNat e2
  rw [toNat_add_small (by simp; omega), toNat_add_small (by simp; omega)] at this; simp at this; omega

end LeanLaunch.Proofs.Claims

namespace LeanLaunch.Proofs
open Claims

theorem f8r (net : Net) : F8r adapter (dispatch net) 7 := by
  intro pid s l r o ix len pidp hl hlen hop hlr hro hlo hL hsol hrec hko hwl hwr hnf hrf hamt hov hpb hopen
  subst hlen
  have ml : l ∈ [l, r, o] := by simp
  have mr : r ∈ [l, r, o] := by simp
  have mo : o ∈ [l, r, o] := by simp
  have hs0 := hl.stack
  -- the checks pass
  obtain ⟨t4, hc⟩ := clockNow_some (s := s) ⟨by rw [hs0]; decide, by rw [hs0]; decide⟩
  have hm := (clockNow_ok ⟨by rw [hs0]; decide, by rw [hs0]; decide⟩ hc).2.1
  have hi4 : Hi s t4 := fun x hx => hm x (by omega)
  have rd : ∀ o' : UInt64, o'.toNat < 2 ^ 19 → t4.readU64 (l + 88 + o') = s.readU64 (l + 88 + o') := fun o' ho' => by
    rw [UInt64.add_assoc]
    exact hi4.read64 hl ml (by rw [toNat_add_small (by simp; omega)]; simp; omega)
  have b11 : t4.mem (l + 88 + 11) = s.mem (l + 88 + 11) := hi4.byte hl ml (o := 11) (by decide)
  have hb : (!(t4.mem (l + 88 + 11) == FINALIZED) && ((s.unixTimestamp ≥ t4.readU64 (l + 88 + 192) &&
      t4.readU64 (l + 88 + 256) < t4.readU64 (l + 88 + 208)) || s.unixTimestamp ≥ t4.readU64 (l + 88 + 200))) = true := by
    rw [b11, rd 192 (by decide), rd 256 (by decide), rd 208 (by decide), rd 200 (by decide)]
    have hnf' : ¬ s.mem (l + 88 + 11) = FINALIZED := hnf
    simp only [Bool.not_eq_true', Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      ge_iff_le, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]
    refine ⟨by simpa using hnf', ?_⟩
    exact hrf
  have e1 : refundChecks l r o pidp 0 s = .ok (t4.readU64 (r + 88 + 72)) t4 := by
    unfold refundChecks
    rw [bind_of (checkLaunch_eq hl.program hwl hL), bind_of (requireQuote_eq hsol),
      bind_of (checkReceipt_eq hl.program hwr hrec.1 hrec.2 hko.symm), bind_of hc, bind_of (refundable_eq _ _ _), hb]
    simp only [bind_apply, require_apply, ite_true, readDataU64_apply]
  have rc := refundChecks_ok hl ml mr e1
  -- the settle
  have hamt' : (t4.readU64 (r + 88 + 72)).toNat = word s r adapter.rAmountAt := rc.amount
  obtain ⟨t2, e2⟩ := settle_some (R := r) (amt := t4.readU64 (r + 88 + 72)) (t := t4)
    (by rw [rd 288 (by decide), rd 256 (by decide), hamt']; exact hpb)
    (by rw [b11]; exact hnf) (by rw [rd 264 (by decide)]; exact hopen)
  have st := settle_ok hl ml mr hlr (len600 hL) (len80 hrec.1) e2
  have only := (Only.high rc.hi).trans st.only
  have lam2 : ∀ a ∈ [l, r, o], lamports t2 a = lamports s a := fun a ha => congrArg UInt64.toNat
    (readU64_congr fun k hk => by
      have := UInt64.lt_iff_toNat_lt.mp hk; simp at this
      rw [UInt64.add_assoc]
      exact only.entry hl ha (by rw [toNat_add_small (by simp; omega)]; simp; omega)
        (fun h => absurd h (by rw [toNat_add_small (by simp; omega)]; simp; omega)))
  -- the two moves
  obtain ⟨t3, e3, l3o, l3, f3⟩ := move_exact hl ml mo (amt := t4.readU64 (r + 88 + 72)) (t := t2)
    (by rw [lam2 l ml, hamt']; exact hamt) (by rw [lam2 o mo, hamt']; omega)
  obtain ⟨t5, e5, l5o, -, f5⟩ := move_exact hl mr mo (amt := t3.readU64 (r + 72)) (t := t3) (Nat.le_refl _)
    (by show lamports t3 o + lamports t3 r < 2 ^ 64
        rw [l3o, l3 r mr (Ne.symm hlr) hro, lam2 o mo, lam2 r mr, hamt']; omega)
  refine ⟨t5, ?_, ?_, ?_⟩
  · unfold dispatch
    have h11 : (1 : UInt64) ≥ 1 := by decide
    simp only [bind_apply, require_apply, loadU8, rawLoadU8_apply, SvmState.readU8, UInt64.add_zero, hop, h11,
      decide_true, ite_true, List.length_cons, List.length_nil, accountsOf, Nat.reduceAdd]
    simp (config := {decide := true}) only [ite_true, ite_false]
    rw [bind_of (show SolanaM.require ((1 : UInt64) == 1) Err.invalidInstructionData s = .ok () s from rfl)]
    show refundSol l r o pidp s = .ok () t5
    unfold refundSol
    rw [bind_of e1, bind_of e2, bind_of e3]
    exact e5
  · rw [l5o]; show lamports t3 o + lamports t3 r = _
    rw [l3o, l3 r mr (Ne.symm hlr) hro, lam2 o mo, lam2 r mr, hamt']
  · intro h'
    have e : t5.readU64 (r + 88) = t2.readU64 (r + 88) := readU64_congr fun k hk => by
      have := UInt64.lt_iff_toNat_lt.mp hk; simp at this
      rw [f5 _ (lams_data hl mr (by omega)), f3 _ (lams_data hl mr (by omega))]
    have := h'.2.2; rw [e, st.closed] at this; exact absurd this (by decide)

end LeanLaunch.Proofs
