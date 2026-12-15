import LeanLaunch.Split
import LeanLaunch.Proofs.Read
import Kit.Math

/-!
# Independent allocations

`terms_ok` concerns successful runs of the actual source checker, on the words
it reads, with the supplied spendable supply. It does not assume a price ratio.
The remaining statements model the client calculation on natural numbers.
No equivalence with the JavaScript or compiled program, validity of inputs to
the checker, external pool behavior or ability to settle is established here.
-/

open LeanSVM Kit LeanSVM.Math

namespace LeanLaunch.Proofs.Split

/-- The four token amounts partition the entire supplied amount without overflow.
The two floors, team ceiling, quote rules, notice and deadline still apply. -/
theorem terms_ok {d ix now notice window supply deadline : UInt64} {s t : SvmState} {native : Bool}
    (h : LeanLaunch.Split.terms d ix now notice window supply native s = .ok deadline t) :
    (s.readU64 (d + lPresale)).toNat + (s.readU64 (d + lPool)).toNat +
      (s.readU64 (d + lTeamAmt)).toNat + (s.readU64 (d + lProtoTok)).toNat = supply.toNat ∧
    1000000 ≤ (s.readU64 (d + lPresale)).toNat ∧ 10000 ≤ (s.readU64 (d + lPool)).toNat ∧
    (s.readU64 (d + lTeamAmt)).toNat ≤ supply.toNat / 10 ∧
    0 < (s.readU64 (ix + 34)).toNat ∧ (s.readU64 (ix + 34)).toNat ≤ 9500 ∧
    (Kit.key s (ix + 100) = (0, 0, 0, 0) →
      s.readU64 (d + lProtoTok) = 0 ∧ s.readU64 (ix + 34) = 9500 ∧ s.mem (ix + 42) ≠ 1) ∧
    0 < s.readU64 (ix + 18) ∧ s.readU64 (ix + 18) ≤ s.readU64 (ix + 26) ∧
    now.toNat + notice.toNat ≤ (s.readU64 (ix + 2)).toNat ∧ s.readU64 (ix + 2) < s.readU64 (ix + 10) ∧
    deadline.toNat = (s.readU64 (ix + 10)).toNat + window.toNat ∧ t = s := by
  unfold LeanLaunch.Split.terms at h
  simp only [loadU64, loadU8] at h
  have h := load64_ok h; have h := load64_ok h; have h := load64_ok h; have h := load64_ok h; have h := load64_ok h
  obtain ⟨opens, _, h1, h⟩ := bind_ok h; obtain ⟨ho, -, rfl⟩ := checkedAdd64_ok h1
  obtain ⟨_, _, h1, h⟩ := bind_ok h; obtain ⟨times, rfl⟩ := require_ok h1
  obtain ⟨dl, _, h1, h⟩ := bind_ok h; obtain ⟨hd, -, rfl⟩ := checkedAdd64_ok h1
  obtain ⟨_, _, h1, h⟩ := bind_ok h; obtain ⟨caps, rfl⟩ := require_ok h1
  have h := load64_ok h; have h := load64_ok h; have h := load64_ok h; have h := load64_ok h
  obtain ⟨_, _, h1, h⟩ := bind_ok h; obtain ⟨floors, rfl⟩ := require_ok h1
  obtain ⟨a1, _, h1, h⟩ := bind_ok h; obtain ⟨ha1, -, rfl⟩ := checkedAdd64_ok h1
  obtain ⟨a2, _, h1, h⟩ := bind_ok h; obtain ⟨ha2, -, rfl⟩ := checkedAdd64_ok h1
  obtain ⟨a3, _, h1, h⟩ := bind_ok h; obtain ⟨ha3, -, rfl⟩ := checkedAdd64_ok h1
  obtain ⟨_, _, h1, h⟩ := bind_ok h; obtain ⟨total, rfl⟩ := require_ok h1
  obtain ⟨_, _, h1, h⟩ := bind_ok h; obtain ⟨bps, rfl⟩ := require_ok h1
  have h := load8_ok h
  obtain ⟨none, _, h1, h⟩ := bind_ok h; obtain ⟨rfl, key⟩ := keyIs_ok h1
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at times caps floors total bps
  have limits := UInt64.le_iff_toNat_le.mp total.2
  rw [UInt64.toNat_div] at limits
  refine ⟨by rw [← ha1, ← ha2, ← ha3, total.1], UInt64.le_iff_toNat_le.mp floors.1,
    UInt64.le_iff_toNat_le.mp floors.2, limits, UInt64.lt_iff_toNat_lt.mp bps.1,
    UInt64.le_iff_toNat_le.mp bps.2, ?_, caps.1, caps.2, ?_, times.1.1.2, ?_⟩
  · intro empty
    rw [key.mpr empty] at h
    simp only [ite_true] at h
    obtain ⟨_, _, h1, _⟩ := bind_ok h
    have c := (require_ok h1).1
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at c
    exact ⟨c.1.1, c.1.2, c.2⟩
  · rw [← ho]
    exact UInt64.le_iff_toNat_le.mp times.1.1.1
  · rw [← hd, UInt64.toNat_inj, eq_comm (a := deadline)]
    split at h
    · obtain ⟨_, _, h1, h⟩ := bind_ok h
      rw [(require_ok h1).2] at h
      split at h
      · have h := load8_ok h
        obtain ⟨_, _, h1, h⟩ := bind_ok h
        rw [(require_ok h1).2] at h
        exact pure_ok h
      · exact pure_ok h
    · have h := load8_ok h
      obtain ⟨_, _, h1, h⟩ := bind_ok h
      rw [(require_ok h1).2] at h
      split at h
      · have h := load8_ok h
        obtain ⟨_, _, h1, h⟩ := bind_ok h
        rw [(require_ok h1).2] at h
        exact pure_ok h
      · exact pure_ok h

/-- Basis points apply to what remains after the team and protocol amounts. -/
def buyers (remaining bps : Nat) := remaining * bps / 10000

theorem conservation {supply team protocol bps : Nat}
    (fits : team + protocol ≤ supply) (hi : bps ≤ 10000) :
    let free := supply - team - protocol
    buyers free bps + (free - buyers free bps) + team + protocol = supply := by
  have := Nat.mul_le_mul_left (supply - team - protocol) hi
  unfold buyers
  omega

/-- The floor rounds down by less than one token base unit. Its entire
remainder goes to the pool, without altering any other allocation. -/
theorem rounding (remaining bps : Nat) :
    buyers remaining bps * 10000 ≤ remaining * bps ∧
    remaining * bps < (buyers remaining bps + 1) * 10000 := by
  unfold buyers
  omega

theorem both_positive {remaining bps : Nat}
    (hi : bps < 10000) (enough : 10000 ≤ remaining * bps) :
    0 < buyers remaining bps ∧ 0 < remaining - buyers remaining bps := by
  have r : 0 < remaining := Nat.pos_of_mul_pos_right (by omega : 0 < remaining * bps)
  have := Nat.mul_lt_mul_of_pos_left hi r
  unfold buyers
  omega

/-- Exact criterion for meeting both token minima. Use a pool minimum of
one million for DLMM. Quote-side reserve checks are independent. -/
theorem meets_minima {remaining bps floor : Nat} (positive : 0 < floor) :
    (1000000 ≤ buyers remaining bps ∧ floor ≤ remaining - buyers remaining bps) ↔
    (10000000000 ≤ remaining * bps ∧ remaining * bps + floor * 10000 < (remaining + 1) * 10000) := by
  unfold buyers
  omega

end LeanLaunch.Proofs.Split
