import LeanLaunch.Dlmm
import Kit.MulDiv
import Lean.Elab.Tactic

/-!
Arithmetic properties of DLMM settlement at the Lean source level. The price
test assumes the Q64.64 words supplied by the venue, the two reserve amounts,
and a positive token allocation. This does not verify Meteora or the compiler.
-/
open LeanLaunch.Dlmm
namespace LeanLaunch.Proofs.Dlmm

-- The pinned kit already proves the identical four-limb multiplication.
-- Reference the private theorem as a kernel constant, so a change to either
-- the theorem or the helper breaks this build instead of trusting new code.
theorem product_exact (a b : UInt64) :
    (highProduct a b).toNat * 18446744073709551616 + (a*b).toNat = a.toNat * b.toNat := by
  have split : ∃ lo : UInt64, (highProduct a b).toNat * 18446744073709551616 + lo.toNat = a.toNat * b.toNat := by
    let p0 := (a &&& (0xffffffff : UInt64)) * (b &&& (0xffffffff : UInt64))
    let p1 := (a &&& (0xffffffff : UInt64)) * (b >>> (32 : UInt64))
    let p2 := (a >>> (32 : UInt64)) * (b &&& (0xffffffff : UInt64))
    let mid := (p0 >>> (32 : UInt64)) + (p1 &&& (0xffffffff : UInt64)) + (p2 &&& (0xffffffff : UInt64))
    refine ⟨(p0 &&& (0xffffffff : UInt64)) ||| (mid <<< (32 : UInt64)), ?_⟩
    run_tac
      let name := Lean.Name.append (Lean.Name.num `_private.Kit.MulDiv 0) `Kit.MD.mul128_split_exact
      let a := (← Lean.Meta.getLocalDeclFromUserName `a).toExpr
      let b := (← Lean.Meta.getLocalDeclFromUserName `b).toExpr
      Lean.Elab.Tactic.closeMainGoalUsing `split fun _ _ => pure (Lean.mkApp2 (Lean.mkConst name) a b)
  obtain ⟨lo,h⟩ := split
  rw [UInt64.toNat_mul]
  have := lo.toNat_lt
  omega

theorem price_comparison (whole frac x y : UInt64) (hx : 0 < x.toNat) :
    atMost whole frac x y = true ↔
      (whole.toNat * 18446744073709551616 + frac.toNat) * x.toNat ≤ y.toNat * 18446744073709551616 := by
  have hp := product_exact frac x
  have hl := (frac*x).toNat_lt
  have hn : x ≠ 0 := fun h => by subst x; exact Nat.lt_irrefl 0 hx
  unfold atMost
  rw [Nat.add_mul, Nat.mul_right_comm whole.toNat]
  simp only [beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq, hn, false_or, gt_iff_lt,
    UInt64.lt_iff_toNat_lt, UInt64.toNat_div]
  split
  · have bad : ¬whole.toNat ≤ y.toNat / x.toNat := by omega
    rw [Nat.le_div_iff_mul_le hx] at bad
    simp only [Bool.false_eq_true, false_iff]
    omega
  · have fits : whole.toNat ≤ y.toNat / x.toNat := by omega
    rw [Nat.le_div_iff_mul_le hx] at fits
    have hw : (whole*x).toNat = whole.toNat * x.toNat := by
      rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by have := y.toNat_lt; omega)]
    have le : whole*x ≤ y := UInt64.le_iff_toNat_le.mpr (by omega)
    rw [UInt64.toNat_sub_of_le _ _ le, hw]
    simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, UInt64.toNat_inj.symm, UInt64.toNat_sub_of_le _ _ le, hw, show (0 : UInt64).toNat = 0 from rfl]
    omega

theorem array_span (id : UInt32) (lo : 9 ≤ biased id) (hi : biased id < 71671) :
    (lower id).toNat ≤ (upper id).toNat ∧ (upper id).toNat ≤ (lower id).toNat + 1 ∧
    (upper id).toNat < 1024 := by
  have hlo := UInt64.le_iff_toNat_le.mp lo
  have hhi := UInt64.lt_iff_toNat_lt.mp hi
  unfold lower upper
  simp only [UInt64.toNat_div, UInt64.toNat_sub_of_le _ _ lo, UInt64.toNat_add]
  change 9 ≤ (biased id).toNat at hlo
  change (biased id).toNat < 71671 at hhi
  change ((biased id).toNat - 9) / 70 ≤ ((biased id).toNat + 9) % 18446744073709551616 / 70 ∧ ((biased id).toNat + 9) % 18446744073709551616 / 70 ≤ ((biased id).toNat - 9) / 70 + 1 ∧ ((biased id).toNat + 9) % 18446744073709551616 / 70 < 1024
  omega

theorem allocation_totals :
    ((List.range width.toNat).map (fun i => (xShare i.toUInt32).toNat)).sum = 10000 ∧
    ((List.range width.toNat).map (fun i => (yShare i.toUInt32).toNat)).sum = 10000 ∧
    width.toNat = 2 * radius.toNat + 1 := by decide

theorem fee_exact (step fee : UInt64) (h : validTerms step fee = true) :
    (baseFactor step fee).toNat ≤ 40000 ∧
    (baseFactor step fee).toNat * step.toNat = fee.toNat * 1000 := by
  simp only [validTerms, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have hf := UInt64.le_iff_toNat_le.mp h.2
  change fee.toNat ≤ 1000 at hf
  rcases h.1.1 with ((h|h)|h)|h
  all_goals
    subst step
    simp only [baseFactor, UInt64.toNat_div, UInt64.toNat_mul,
      show (1000:UInt64).toNat = 1000 from rfl, show (25:UInt64).toNat = 25 from rfl,
      show (50:UInt64).toNat = 50 from rfl, show (100:UInt64).toNat = 100 from rfl,
      show (200:UInt64).toNat = 200 from rfl]
    rw [Nat.mod_eq_of_lt (show fee.toNat * 1000 < 2 ^ 64 by omega)]
    omega

end LeanLaunch.Proofs.Dlmm
