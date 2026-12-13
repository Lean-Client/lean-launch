import LeanLaunch.Scheduled
import LeanLaunch.Proofs.CappedSettlement

/-!
# When a scheduled Fair Launch can settle

The chain clock must reach the first account's recorded close before the venue
handler can run. This statement is independent of the fill mode, quote, wallet
limit and amount raised. Passing the time check alone cannot open a pool.
These are source execution results under the kit's clock and memory semantics.
The recorded close refers to the input state of this instruction. Connecting it
to the original announcement across a history is a separate proof obligation.
-/

open LeanSVM Kit LeanSVM.CPI LeanLaunch FairPresale
open LeanLaunch.Scheduled

namespace LeanLaunch.Proofs.Scheduled

variable {s t : SvmState} {a : AccountView} {id : Ptr} {net : Net} {n p len : UInt64}

/-- Unix timestamp stored at offset 192 in the launch's data. -/
def closes (s : SvmState) (a : AccountView) : UInt64 :=
  s.readU64 (a.dataPtr + lEnd)

/-- The clock buffer is on the stack. None of its writes change the close in
the input region. Account and stack placement are the only layout premises. -/
theorem clock_keeps_close (stack : StackOk 40 s) (place : Placed [a])
    {now : UInt64} (clock : clockNow s = .ok now t) :
    now = s.unixTimestamp ∧ closes t a = closes s a := by
  obtain ⟨timestamp, frame, _⟩ := clockNow_ok stack clock
  obtain ⟨lo, hi⟩ := place a (by simp)
  refine ⟨timestamp, readU64_eq_of_mem ?_⟩
  intro j hj
  apply frame
  change 0x200001000 ≤ (a + 88 + 192 + j.toUInt64).toNat
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.toUInt64, UInt64.toNat_ofNat']
  omega

/-- Exact state and error code for a launch that passed its account checks. -/
theorem gate (stack : StackOk 40 s) (place : Placed [a])
    (checked : checkLaunch a id s = .ok () s) :
    ∃ u, clockNow s = .ok s.unixTimestamp u ∧
      onSchedule a id s =
        if closes s a ≤ s.unixTimestamp then .ok () u else .err E.notNow u := by
  obtain ⟨u, clock⟩ := Claims.clockNow_some stack
  have same := (clock_keeps_close stack place clock).2
  have read : loadU64 a.dataPtr lEnd u = .ok (closes s a) u := by rw [← same]; rfl
  refine ⟨u, clock, ?_⟩
  unfold onSchedule
  rw [Claims.bind_of checked, Claims.bind_of clock, Claims.bind_of read]
  simp only [require_apply, decide_eq_true_eq, ge_iff_le]

/-- Before the close the venue code is skipped, even on a full sale. -/
theorem before_close (stack : StackOk 40 s) (place : Placed [a])
    (checked : checkLaunch a id s = .ok () s) (early : s.unixTimestamp < closes s a) :
    ∃ u, clockNow s = .ok s.unixTimestamp u ∧
      finalize net a n p len id s = .err E.notNow u := by
  obtain ⟨u, clock, step⟩ := gate stack place checked
  have ne : ¬ closes s a ≤ s.unixTimestamp := UInt64.not_le.mpr early
  rw [ite_eq_right ne] at step
  exact ⟨u, clock, by simp only [finalize, bind_apply, step]⟩

/-- Equality is allowed. The actual venue handler still checks the minimum,
deadline, refund status and the other requirements for settlement. -/
theorem at_close (stack : StackOk 40 s) (place : Placed [a])
    (checked : checkLaunch a id s = .ok () s) (boundary : s.unixTimestamp = closes s a) :
    ∃ u, clockNow s = .ok s.unixTimestamp u ∧
      finalize net a n p len id s = finalizeRun net a n p len id u := by
  obtain ⟨u, clock, step⟩ := gate stack place checked
  have eq : closes s a ≤ s.unixTimestamp := by rw [boundary]; exact UInt64.le_refl _
  rw [ite_eq_left eq] at step
  exact ⟨u, clock, by unfold finalize; rw [Claims.bind_of step]⟩

/-- A successful call itself supplies account validation. In particular this
does not assume a successful check, a successful clock read or a valid launch. -/
theorem finalize_time (stack : StackOk 40 s) (place : Placed [a])
    (success : finalize net a n p len id s = .ok () t) :
    closes s a ≤ s.unixTimestamp ∧
    ∃ u, clockNow s = .ok s.unixTimestamp u ∧ finalizeRun net a n p len id u = .ok () t := by
  unfold finalize at success
  obtain ⟨_, u, check, rest⟩ := bind_ok success
  unfold onSchedule at check
  obtain ⟨_, s₁, first, after⟩ := bind_ok check
  have e := (Claims.checkLaunch_ok rfl first).1
  subst s₁
  obtain ⟨now, s₂, read, next⟩ := bind_ok after
  obtain ⟨rfl, same⟩ := clock_keeps_close stack place read
  have get : loadU64 a.dataPtr lEnd s₂ = .ok (closes s a) s₂ := by rw [← same]; rfl
  rw [Claims.bind_of get] at next
  obtain ⟨ok, rfl⟩ := require_ok next
  exact ⟨of_decide_eq_true ok, _, read, rest⟩

/-- A successful contribution must be strictly before the close. First-come
sales must also have room. They take exactly the smaller of the request
and the remaining capacity, measured against the original account values.
Both receipt families use this helper, including the path with a reduced
minimum for the final deposit. -/
theorem deposit_window (stack : StackOk 40 s) (place : Placed [a])
    {q : UInt8} {amount minimum taken : UInt64}
    (success : contributeChecks a id q amount minimum s = .ok taken t) :
    s.unixTimestamp < closes s a ∧
    (byte s a lFill ≠ 0 → word s a lRaised < word s a lHard ∧
     taken.toNat = min amount.toNat (word s a lHard - word s a lRaised)) := by
  unfold contributeChecks at success
  dsimp only at success
  obtain ⟨_, _, first, success⟩ := bind_ok success
  rw [(Claims.checkLaunch_ok rfl first).1] at success
  obtain ⟨_, _, state, success⟩ := bind_ok success
  rw [(Ann.requireState_ok state).1] at success
  obtain ⟨_, _, quote, success⟩ := bind_ok success
  rw [(Ann.requireQuote_ok quote).1] at success
  simp only [loadU64, loadU8] at success
  obtain ⟨_, _, paid, success⟩ := bind_ok (load64_ok success)
  rw [(require_ok paid).2] at success
  obtain ⟨_, u, clock, success⟩ := bind_ok success
  obtain ⟨rfl, end_eq⟩ := clock_keeps_close stack place clock
  obtain ⟨_, frame, _⟩ := clockNow_ok stack clock
  obtain ⟨lo, hi⟩ := place a (by simp)
  have success := load64_ok success
  have success := load64_ok success
  obtain ⟨_, _, window, success⟩ := bind_ok success
  obtain ⟨times, eq⟩ := require_ok window
  rw [eq] at success
  refine ⟨?_, ?_⟩
  · rw [← end_eq]
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp times).2
  intro strict
  obtain ⟨_, _, minCheck, success⟩ := bind_ok success
  rw [(require_ok minCheck).2] at success
  have fill : u.readU8 (a.dataPtr + lFill) = byte s a lFill := by
    apply frame
    change 0x200001000 ≤ (a + 88 + 600).toNat
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat]
    omega
  have same (o : UInt64) (bound : o.toNat < 744) :
      (u.readU64 (a.dataPtr + o)).toNat = word s a o := by
    apply congrArg UInt64.toNat
    apply readU64_eq_of_mem
    intro j hj
    apply frame
    change 0x200001000 ≤ (a + 88 + o + j.toUInt64).toNat
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.toUInt64, UInt64.toNat_ofNat']
    omega
  have rejected : ¬ (u.readU8 (a.dataPtr + lFill) == 0) = true := by simpa [fill] using strict
  have next := load8_ok success
  rw [ite_eq_right rejected] at next
  have next := load64_ok next
  have next := load64_ok next
  obtain ⟨_, _, free, ret⟩ := bind_ok next
  rw [← same lRaised (by decide), ← same lHard (by decide)]
  have room : u.readU64 (a.dataPtr + lRaised) < u.readU64 (a.dataPtr + lHard) :=
    of_decide_eq_true (require_ok free).1
  refine ⟨UInt64.lt_iff_toNat_lt.mp room, ?_⟩
  rw [← (pure_ok ret).1, ← UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt room)]
  split <;> rename_i lt
  · exact (Nat.min_eq_left (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp lt))).symm
  · exact (Nat.min_eq_right (UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp lt))).symm

/-- Between filling and the recorded close a first-come sale accepts
neither deposits nor finalization. -/
theorem full_waits (stack : StackOk 40 s) (place : Placed [a])
    (strict : byte s a lFill ≠ 0) (full : word s a lHard ≤ word s a lRaised)
    (early : s.unixTimestamp < closes s a) :
    (∀ q amount minimum taken u, contributeChecks a id q amount minimum s ≠ .ok taken u) ∧
    (∀ net n p len u, finalize net a n p len id s ≠ .ok () u) := by
  constructor
  · intro q amount minimum taken u ok
    exact Nat.not_lt.mpr full ((deposit_window stack place ok).2 strict).1
  · intro net n p len u ok
    exact UInt64.not_le.mpr early (finalize_time stack place ok).1

/-- An opcode read after a successful parse at the canonical SVM input base.
No assumption about purity of parsing or about the first address is needed. -/
def FinalizeInput (s : SvmState) : Prop :=
  ∃ n a, ∃ (ix : LeanSVM.ByteSlice), ∃ id u,
    Input.parseIxOnly 0x400000000 s = .ok (n, a, ix, id) u ∧ u.readU8 (ix.ptr + 0) = 4

theorem parsed {u : SvmState} {ix : LeanSVM.ByteSlice}
    (h : Input.parseIxOnly 0x400000000 s = .ok (n, a, ix, id) u) :
    u = s ∧ a = 0x400000008 := by
  unfold Input.parseIxOnly Input.numAccounts at h
  simp only [bind_apply, rawLoadU64_apply] at h
  cases step : Input.skipAccounts _ _ s with
  | err _ _ => rw [step] at h; cases h
  | ok _ u' =>
    rw [step] at h
    have same := Input.skipAccounts_preserves_state _ _ _ _ _ step
    subst u'
    cases h
    exact ⟨rfl, rfl⟩

private theorem nondup {u : SvmState}
    (h : AccountView.requireNonDup a Err.invalidAccountData s = .ok () u) : u = s := by
  unfold AccountView.requireNonDup at h
  obtain ⟨_, s₁, read, guard⟩ := bind_ok h
  cases read
  exact (require_ok guard).2

abbrev Handler := AccountView → UInt64 → UInt64 → UInt64 → Ptr → SolanaM Unit

set_option maxHeartbeats 900000 in
theorem dispatchThrough {lp fin : Handler} (op : FinalizeInput s)
    (gateTime : ∀ {n ix len id}, Placed [0x400000008] →
      fin 0x400000008 n ix len id s = .ok () t → closes s 0x400000008 ≤ s.unixTimestamp)
    (success : LeanLaunch.run net fin lp 0x400000000 s = .ok () t) :
    closes s 0x400000008 ≤ s.unixTimestamp := by
  obtain ⟨n, a, ix, id, u, parse, tag⟩ := op
  obtain ⟨e₁, e₂⟩ := parsed parse
  subst u a
  unfold LeanLaunch.run at success
  rw [Claims.bind_of parse] at success
  dsimp only at success
  obtain ⟨_, v, len, success⟩ := bind_ok success
  obtain ⟨_, e₃⟩ := require_ok len
  subst v
  have read : loadU8 ix.ptr 0 s = .ok 4 s := by rw [← tag]; rfl
  rw [Claims.bind_of read] at success
  obtain ⟨_, w, count, success⟩ := bind_ok success
  obtain ⟨_, e₄⟩ := require_ok count
  subst w
  obtain ⟨result, y, first, success⟩ := bind_ok success
  cases result
  have eq := nondup first
  subst y
  simp only [beq_self_eq_true, ite_true] at success
  have place : Placed [0x400000008] := by
    intro x mem
    simp only [List.mem_singleton] at mem
    subst x
    decide
  exact gateTime place success

private theorem dispatch {lp : Handler} (stack : StackOk 40 s) (op : FinalizeInput s)
    (success : LeanLaunch.run net (finalize net) lp 0x400000000 s = .ok () t) :
    closes s 0x400000008 ≤ s.unixTimestamp :=
  dispatchThrough op (fun place h => (finalize_time stack place h).1) success

private theorem dispatch_capped {lp : Handler} (stack : StackOk 40 s) (op : FinalizeInput s)
    (success : LeanLaunch.Capped.runCapped net (finalize net) lp 0x400000000 s = .ok () t) :
    closes s 0x400000008 ≤ s.unixTimestamp := by
  have tag : Proofs.Capped.RawSettlement 0x400000000 s := by
    obtain ⟨n, a, ix, id, u, parse, opcode⟩ := op
    exact ⟨n, a, ix, id, u, parse, by rw [opcode]; simp [Proofs.Capped.Settlement]⟩
  rw [Proofs.Capped.runCapped_eq _ _ _ tag] at success
  exact dispatch stack op success

/-- Successful tag 4 execution by any of the six new entry points requires
the chain time at instruction entry to reach the original recorded close. -/
theorem entrypoints_time (stack : StackOk 40 s) (op : FinalizeInput s)
    (success :
      LeanLaunch.Scheduled.entrypointAmm 0x400000000 s = .ok () t ∨
      LeanLaunch.Scheduled.entrypointCpmm 0x400000000 s = .ok () t ∨
      LeanLaunch.Scheduled.entrypointDamm 0x400000000 s = .ok () t ∨
      LeanLaunch.Scheduled.entrypointAmmCapped 0x400000000 s = .ok () t ∨
      LeanLaunch.Scheduled.entrypointCpmmCapped 0x400000000 s = .ok () t ∨
      LeanLaunch.Scheduled.entrypointDammCapped 0x400000000 s = .ok () t) :
    closes s 0x400000008 ≤ s.unixTimestamp := by
  rcases success with h|h|h|h|h|h
  · exact dispatch (net := network 1 Keys.ammMain) (lp := noLockLp) stack op h
  · exact dispatch (net := network 2 Keys.cpmmMain) (lp := lockCpmm) stack op h
  · exact dispatch (net := network 3 Keys.damm) (lp := noLockLp) stack op h
  · exact dispatch_capped (net := network 1 Keys.ammMain) (lp := noLockLp) stack op h
  · exact dispatch_capped (net := network 2 Keys.cpmmMain) (lp := lockCpmm) stack op h
  · exact dispatch_capped (net := network 3 Keys.damm) (lp := noLockLp) stack op h

end LeanLaunch.Proofs.Scheduled
