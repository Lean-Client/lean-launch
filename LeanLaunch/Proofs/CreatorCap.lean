import LeanLaunch.CreatorCap
import Kit.MulDiv

/-!
# Growth and rounding of a percentage wallet limit

Source arithmetic for the percentage branch of `Creator.recordLimited`.
The proofs concern the actual basis selector, multiply/divide helper, gross
receipt check and minimum exception. They assume successful arithmetic with
the stated stack space, a previously recorded gross amount, and no overflow
of the aggregate raised. Receipt identity, parsing, CPI and deployment are
outside these statements.
-/

open LeanSVM LeanSVM.Math LeanLaunch.Creator

namespace LeanLaunch.Proofs.CreatorCap

/-- The allowance at the start of a contribution, in quote base units. -/
def limit (soft raised bps : Nat) : Nat :=
  max soft raised * bps / 10000

theorem capBasis_eq (soft raised : UInt64) :
    (capBasis soft raised).toNat = max soft.toNat raised.toNat := by
  unfold capBasis
  simp only [gt_iff_lt, UInt64.lt_iff_toNat_lt]
  split <;> omega

/-- A successful call to the exact helper used by `recordLimited` computes
the unbounded integer quotient even when the product does not fit 64 bits. -/
theorem quotient {soft raised q : UInt64} {bps : UInt16} {s t : SvmState}
    (space : 8 ≤ s.stackSp.toNat)
    (run : mulDiv64 (capBasis soft raised) bps.toUInt64 10000 s = .ok q t) :
    q.toNat = limit soft.toNat raised.toNat bps.toNat := by
  obtain ⟨_, hq, _, _⟩ := Kit.MD.mulDiv64_ok_spec _ _ _ _ _ _ space (Kit.MD.slow_eq ▸ run)
  rw [hq, capBasis_eq, UInt16.toNat_toUInt64]
  rfl

theorem opening {soft raised bps : Nat} (h : raised ≤ soft) :
    limit soft raised bps = soft * bps / 10000 := by
  simp [limit, Nat.max_eq_left h]

/-- The allowance rounds down. Its shortfall is strictly below one base unit. -/
theorem rounding (soft raised bps : Nat) :
    limit soft raised bps * 10000 ≤ max soft raised * bps ∧
    max soft raised * bps < (limit soft raised bps + 1) * 10000 := by
  unfold limit
  omega

theorem bounded (soft raised : Nat) {bps : Nat} (h : bps ≤ 10000) :
    limit soft raised bps ≤ max soft raised := by
  have := Nat.mul_le_mul_left (max soft raised) h
  unfold limit
  omega

/-- Deposits never lower the limit. Increasing gross deposits by `n`
can increase the limit by at most `n`, including across the soft cap. -/
theorem growth (soft raised n : Nat) {bps : Nat} (h : bps ≤ 10000) :
    limit soft raised bps ≤ limit soft (raised + n) bps ∧
    limit soft (raised + n) bps ≤ limit soft raised bps + n := by
  have lo : max soft raised ≤ max soft (raised + n) := by omega
  have hi : max soft (raised + n) ≤ max soft raised + n := by omega
  have bound := Nat.mul_le_mul_right bps hi
  rw [Nat.add_mul] at bound
  have := Nat.mul_le_mul_left n h
  unfold limit
  exact ⟨Nat.div_le_div_right (Nat.mul_le_mul_right _ lo), by omega⟩

/-- The on-chain wallet guard is equivalent to a positive, non-wrapping
new gross receipt amount at most the limit before the deposit. -/
theorem allowed_iff (q old taken : UInt64) :
    LeanLaunch.Capped.allowed q old taken = true ↔
      0 < taken.toNat ∧ old.toNat + taken.toNat ≤ q.toNat := by
  simp only [LeanLaunch.Capped.allowed, Bool.and_eq_true, decide_eq_true_eq]
  by_cases h : old ≤ q
  · simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ h,
      UInt64.reduceToNat]
    omega
  · simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le] at h ⊢
    omega

/-- This wallet cannot increase its own unused allowance by depositing.
The effective limit is computed before charging the clipped amount. -/
theorem accepted {soft raised old taken q : UInt64} {bps : UInt16} {s t : SvmState}
    (valid : bps.toNat ≤ 10000) (space : 8 ≤ s.stackSp.toNat)
    (run : mulDiv64 (capBasis soft raised) bps.toUInt64 10000 s = .ok q t)
    (ok : LeanLaunch.Capped.allowed q old taken = true)
    (fits : raised.toNat + taken.toNat < 2^64) :
    (old + taken).toNat = old.toNat + taken.toNat ∧
    (old + taken).toNat ≤ limit soft.toNat raised.toNat bps.toNat ∧
    (old + taken).toNat ≤ limit soft.toNat (raised + taken).toNat bps.toNat ∧
    limit soft.toNat (raised + taken).toNat bps.toNat - (old + taken).toNat ≤
      limit soft.toNat raised.toNat bps.toNat - old.toNat := by
  obtain ⟨_, bound⟩ := (allowed_iff ..).mp ok
  have exactQ := quotient space run
  have fit : old.toNat + taken.toNat < 2^64 := Nat.lt_of_le_of_lt bound q.toNat_lt
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt fit, UInt64.toNat_add, Nat.mod_eq_of_lt fits]
  obtain ⟨lo, hi⟩ := growth soft.toNat raised.toNat taken.toNat valid
  omega

/-- The sole exception below the effective minimum is to request the
whole remaining wallet allowance. The global hard cap may then clip it. -/
theorem minimum_iff (normal openingCap remaining requested : UInt64) :
    LeanLaunch.Capped.requestMinimum (if openingCap < normal then openingCap else normal)
      remaining requested ≤ requested ↔
    min normal.toNat openingCap.toNat ≤ requested.toNat ∨ requested = remaining := by
  unfold LeanLaunch.Capped.requestMinimum
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, UInt64.lt_iff_toNat_lt,
    UInt64.le_iff_toNat_le, ← UInt64.toNat_inj]
  split <;> split <;> omega

/-- At the default 200 bps, 49 additional units from an exact 50-unit
boundary are insufficient to raise the allowance by one. -/
theorem two_percent (soft raised : Nat) :
    limit soft raised 200 = max soft raised / 50 := by
  unfold limit
  omega

/-- If a list contains one cumulative amount per contributing wallet at
close, each within the default cap, a funded sale requires at least 50
wallets. Distinct wallets need not belong to distinct people. -/
theorem funded_wallets {soft raised : Nat} (wallets : List Nat)
    (positive : 0 < soft) (funded : soft ≤ raised) (total : wallets.sum = raised)
    (within : ∀ a ∈ wallets, a ≤ limit soft raised 200) : 50 ≤ wallets.length := by
  have sum_bound : ∀ xs : List Nat, (∀ a ∈ xs, a ≤ limit soft raised 200) →
      xs.sum ≤ xs.length * limit soft raised 200 := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro all
      have hx := all x (List.mem_cons_self ..)
      have tail := ih (fun a ha => all a (List.mem_cons_of_mem x ha))
      rw [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  have bound := sum_bound wallets within
  rw [total, two_percent, Nat.max_eq_right funded] at bound
  by_cases small : wallets.length ≤ 49
  · have := Nat.mul_le_mul_right (raised / 50) small
    omega
  · omega

end LeanLaunch.Proofs.CreatorCap
