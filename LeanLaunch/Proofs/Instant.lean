import LeanLaunch.Instant
import LeanLaunch.Proofs.Split

/-!
# Resolving the funding window

These results describe successful execution of the source timing helper
at announcement. They concern the input words and the supplied clock,
settlement interval and spendable supply. They do not establish bytecode
equivalence, later account history, venue behavior or eventual settlement.
-/

open LeanSVM Kit LeanSVM.Math

namespace LeanLaunch.Proofs.Instant

variable {d ix now window supply opens closes deadline : UInt64} {native : Bool} {s t : SvmState}

/-- Extract the upper bounds from the existing checker with zero advance
notice. Both subtractions are ordinary natural differences on success. -/
private theorem upper_bounds
    (h : LeanLaunch.Split.terms d ix now 0 window supply native s = .ok deadline t) :
    now.toNat ≤ (s.readU64 (ix+2)).toNat ∧
    (s.readU64 (ix+2)).toNat ≤ now.toNat + 2592000 ∧
    (s.readU64 (ix+2)).toNat < (s.readU64 (ix+10)).toNat ∧
    (s.readU64 (ix+10)).toNat ≤ (s.readU64 (ix+2)).toNat + 2592000 := by
  unfold LeanLaunch.Split.terms at h
  simp only [loadU64] at h
  have h := load64_ok h; have h := load64_ok h; have h := load64_ok h; have h := load64_ok h; have h := load64_ok h
  obtain ⟨first, _, add, h⟩ := bind_ok h
  obtain ⟨op, -, eq⟩ := checkedAdd64_ok add
  rw [eq] at h
  obtain ⟨_, _, guard, -⟩ := bind_ok h
  have timing := (require_ok guard).1
  simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, gt_iff_lt,
    UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at timing
  simp only [UInt64.toNat_zero, Nat.add_zero] at op
  obtain ⟨⟨⟨a,b⟩,c⟩,e⟩ := timing
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (op ▸ a))] at c
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt b))] at e
  change _ ≤ 2592000 at c e
  omega

/-- A zero start opens on the supplied timestamp and adds exactly the duration.
A nonzero start preserves both supplied absolute dates. Every successful result
has a 24-hour to 30-day funding window and a full settlement interval. -/
theorem dates_ok
    (h : LeanLaunch.Split.instantDates d ix now window supply native s = .ok (opens,closes,deadline) t) :
    t = s ∧ now.toNat ≤ opens.toNat ∧ opens.toNat ≤ now.toNat + 2592000 ∧
    opens.toNat + 86400 ≤ closes.toNat ∧ closes.toNat ≤ opens.toNat + 2592000 ∧
    deadline.toNat = closes.toNat + window.toNat ∧
    (s.readU64 (ix+2) = 0 → opens = now ∧ closes.toNat = now.toNat + (s.readU64 (ix+10)).toNat) ∧
    (s.readU64 (ix+2) ≠ 0 → opens = s.readU64 (ix+2) ∧ closes = s.readU64 (ix+10)) := by
  unfold LeanLaunch.Split.instantDates at h
  simp only [loadU64] at h
  have h := load64_ok h; have h := load64_ok h
  obtain ⟨dl, _, check, h⟩ := bind_ok h
  obtain ⟨a,b,c,e⟩ := upper_bounds check
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, dl_ok, same⟩ := Split.terms_ok check
  rw [same] at h
  obtain ⟨_, _, guard, h⟩ := bind_ok h
  obtain ⟨duration, same'⟩ := require_ok guard
  rw [same'] at h
  have minimum := UInt64.le_iff_toNat_le.mp (of_decide_eq_true duration)
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt c))] at minimum
  change 86400 ≤ _ at minimum
  by_cases zero : s.readU64 (ix+2) = 0
  · simp only [zero, beq_self_eq_true, ite_true, UInt64.toNat_zero] at h e minimum
    obtain ⟨endTime, _, add, h⟩ := bind_ok h
    obtain ⟨added, -, same''⟩ := checkedAdd64_ok add
    rw [same''] at h
    obtain ⟨expire, _, add, h⟩ := bind_ok h
    obtain ⟨expiry, -, same'''⟩ := checkedAdd64_ok add
    rw [same'''] at h
    obtain ⟨eq, st⟩ := pure_ok h
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl, rfl⟩ := eq
    exact ⟨st, Nat.le_refl _, by omega, by omega, by omega, by omega,
      fun _ => ⟨rfl, added⟩, fun hz => absurd zero hz⟩
  · simp only [beq_iff_eq, zero, ite_false] at h a b
    obtain ⟨eq, st⟩ := pure_ok h
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl, rfl⟩ := eq
    exact ⟨st, a, b, by omega, e, dl_ok, fun hz => absurd hz zero, fun _ => ⟨rfl, rfl⟩⟩

/-- Either encoding still checks the entire token allocation and quote share. -/
theorem allocation_ok
    (h : LeanLaunch.Split.instantDates d ix now window supply native s = .ok (opens,closes,deadline) t) :
    (s.readU64 (d+lPresale)).toNat + (s.readU64 (d+lPool)).toNat +
      (s.readU64 (d+lTeamAmt)).toNat + (s.readU64 (d+lProtoTok)).toNat = supply.toNat ∧
    1000000 ≤ (s.readU64 (d+lPresale)).toNat ∧ 10000 ≤ (s.readU64 (d+lPool)).toNat ∧
    (s.readU64 (d+lTeamAmt)).toNat ≤ supply.toNat / 10 ∧
    0 < (s.readU64 (ix+34)).toNat ∧ (s.readU64 (ix+34)).toNat ≤ 9500 := by
  unfold LeanLaunch.Split.instantDates at h
  simp only [loadU64] at h
  have h := load64_ok h; have h := load64_ok h
  obtain ⟨_, _, check, -⟩ := bind_ok h
  obtain ⟨a,b,c,e,f,g,-⟩ := Split.terms_ok check
  exact ⟨a,b,c,e,f,g⟩

end LeanLaunch.Proofs.Instant
