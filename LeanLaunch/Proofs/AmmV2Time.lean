import LeanLaunch.Proofs.Scheduled
import LeanLaunch.AmmV2

open LeanSVM Kit LeanSVM.CPI LeanLaunch FairPresale
open LeanLaunch.AmmV2 LeanLaunch.Scheduled LeanLaunch.Proofs.Scheduled

namespace LeanLaunch.Proofs.Venue4

variable {s t : SvmState} {a : AccountView} {id : Ptr} {n p len : UInt64}

theorem native_time (stack : StackOk 40 s) (place : Placed [a])
    (success : fin a n p len id s = .ok () t) :
    closes s a ≤ s.unixTimestamp ∧
    ∃ u, clockNow s = .ok s.unixTimestamp u ∧ finBody false a n p len id u = .ok () t := by
  unfold fin at success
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

/-- The quote minimum guard for Announce does not alter Finalize's inputs. -/
theorem admission_keeps (op : FinalizeInput s)
    (run : admission 0x400000000 s = .ok () t) : t = s := by
  obtain ⟨n, a, ix, id, u, parse, tag⟩ := op
  obtain ⟨e₁, e₂⟩ := parsed parse
  subst u a
  unfold admission at run
  rw [Claims.bind_of parse] at run
  dsimp only at run
  obtain ⟨_, v, len, run⟩ := bind_ok run
  obtain ⟨_, e⟩ := require_ok len
  subst v
  have read : loadU8 ix.ptr 0 s = .ok 4 s := by rw [← tag]; rfl
  rw [Claims.bind_of read] at run
  symm
  simpa using run

/-- Both mainnet entry points enforce the recorded close time, including
fully subscribed first-come sales in either currency. -/
theorem entrypoints_time (stack : StackOk 40 s) (op : FinalizeInput s)
    (success : AmmV2.entrypoint 0x400000000 s = .ok () t ∨
               AmmV2.entrypointCapped 0x400000000 s = .ok () t) :
    closes s 0x400000008 ≤ s.unixTimestamp := by
  have raw : Proofs.Capped.RawSettlement 0x400000000 s := by
    obtain ⟨n, a, ix, id, u, parse, opcode⟩ := op
    exact ⟨n, a, ix, id, u, parse, by rw [opcode]; simp [Proofs.Capped.Settlement]⟩
  rcases success with h|h
  · unfold AmmV2.entrypoint at h
    obtain ⟨⟨⟩, u, check, run⟩ := bind_ok h
    have e := admission_keeps op check
    subst u
    exact dispatchThrough op (fun place ok => (native_time stack place ok).1) run
  · unfold AmmV2.entrypointCapped at h
    obtain ⟨⟨⟩, u, check, run⟩ := bind_ok h
    have e := admission_keeps op check
    subst u
    rw [Proofs.Capped.runCapped_eq _ _ _ raw] at run
    exact dispatchThrough op (fun place ok => (native_time stack place ok).1) run

end LeanLaunch.Proofs.Venue4
