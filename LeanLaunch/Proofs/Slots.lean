import LeanLaunch.Proofs.Ix.Announce
import LeanLaunch.Proofs.Ix.Claims
import LeanLaunch.Proofs.Ix.Finalize
import LeanLaunch.Proofs.Live

/-!
# The program meets the Fair Presale Standard, at source level

`AllSlots net pid s s' as`: every per-step slot's body of one run from `s` to `s'` on the parsed accounts `as`. Each
instruction proves it of its runs (`refundSol_all` … `finalize_all`, in `LeanLaunch/Proofs/Ix/`); `dispatch_all`
puts them together for any run of the program, whatever its data and accounts; the slots follow (`f1` … `f12`).
-/

open LeanSVM Kit LeanSVM.CPI LeanLaunch FairPresale

namespace LeanLaunch.Proofs

/-! ## Any run of the program -/

/-- The number of accounts the dispatcher found is the instruction's, up to 2^64. -/
theorem len_of {as : List AccountView} {n : UInt64} (h : as.length.toUInt64 = n) : n.toNat ≤ as.length := by
  subst h
  simp only [Nat.toUInt64]
  exact Nat.mod_le _ _

/-- An instruction's checks of the data length: they read nothing and change nothing. -/
theorem req_then {α : Type} {c : Bool} {e : UInt64} {m : SolanaM α} {s s' : SvmState} {a : α}
    (h : (SolanaM.require c e >>= fun _ => m) s = .ok a s') : m s = .ok a s' := by
  obtain ⟨_, s1, h1, h2⟩ := bind_ok h; obtain ⟨-, hs⟩ := require_ok h1; rw [hs] at h2; exact h2

theorem accountsOf_four (v : UInt8) :
    (accountsOf v 4).toNat = if v == 1 then 19 else if v == 3 then 22 else 24 := by
  unfold accountsOf; by_cases h1 : v == 1 <;> by_cases h3 : v == 3 <;> simp [h1, h3]

/-- A count the dispatcher accepted is at least `n` when the instruction's count is `n`, or when its count is 0
(then the list's length is a nonzero multiple of 2^64). -/
theorem count_ge {as : List AccountView} {c : UInt64} {n : Nat} (hc : as.length.toUInt64 = c) (h0 : as.length ≠ 0)
    (hn : c.toNat = n ∨ c = 0) (hsmall : n < 2 ^ 64) : n ≤ as.length := by
  have hl := len_of hc
  rcases hn with hn | hn
  · omega
  · subst hn
    have : as.length % 2 ^ 64 = 0 := by
      have := congrArg UInt64.toNat hc; simpa [Nat.toUInt64] using this
    have := Nat.pos_of_ne_zero h0
    have : 2 ^ 64 ≤ as.length := Nat.le_of_mod_lt (by omega) |>.elim (fun h => by omega) (fun h => h) <;> omega
    omega

theorem dispatch_all (net : Net) (hv : net.venue = 1 ∨ net.venue = 2 ∨ net.venue = 3) {pid : Key} {s s' : SvmState}
    {as : List AccountView} (hr : Run (dispatch net) pid s s' as) : AllSlots net pid s s' as := by
  obtain ⟨ix, len, pidp, hl, hk, h0⟩ := hr
  unfold dispatch at h0
  have h1 := req_then h0
  unfold loadU8 at h1
  have h2 := load8_ok h1
  obtain ⟨_, s1, h3, h4⟩ := bind_ok h2
  obtain ⟨hc, hs⟩ := require_ok h3
  rw [hs] at h4
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
  obtain ⟨hcount, hnz⟩ := hc
  generalize s.readU8 (ix + 0) = op at h4 hcount
  have hn : ∀ n : Nat, (accountsOf net.venue op).toNat = n → n < 2 ^ 64 → n ≤ as.length :=
    fun n e hs => count_ge hcount hnz (Or.inl e) hs
  split at h4
  · rename_i e; simp only [beq_iff_eq] at e; subst e
    exact finalize_all hl hk (hn _ (accountsOf_four _) (by split <;> [omega; split <;> omega])) hv h4
  split at h4
  · rename_i e; simp only [beq_iff_eq] at e; subst e
    exact refundSol_all hl hk (hn 3 rfl (by omega)) (req_then h4)
  split at h4
  · rename_i e; simp only [beq_iff_eq] at e; subst e
    have h5 := req_then h4; unfold loadU64 at h5
    exact contributeSol_all hl hk (hn 4 rfl (by omega)) _ (load64_ok h5)
  split at h4
  · rename_i e; simp only [beq_iff_eq] at e; subst e
    exact teamClaim_all hl hk (hn 6 rfl (by omega)) (req_then h4)
  split at h4
  · rename_i e; simp only [beq_iff_eq] at e; subst e
    have h5 := req_then h4; unfold loadU64 at h5
    exact contributeUsdc_all hl hk (hn 7 rfl (by omega)) _ (load64_ok h5)
  split at h4
  · rename_i e; simp only [beq_iff_eq] at e; subst e
    exact reclaim_all hl hk (hn 7 rfl (by omega)) (req_then h4)
  split at h4
  · rename_i e; simp only [beq_iff_eq] at e; subst e
    have h8 : 8 ≤ as.length := hn 8 rfl (by omega)
    have m0 : acc as 0 ∈ as := List.getD_mem (by omega)
    exact announce_all hl hk h8 _ _ ⟨m0, m0⟩ _ (req_then h4)
  split at h4
  · rename_i e; simp only [beq_iff_eq] at e; subst e
    exact claimSol_all hl hk (hn 8 rfl (by omega)) (req_then h4)
  split at h4
  · rename_i e; simp only [beq_iff_eq] at e; subst e
    exact refundUsdc_all hl hk (hn 8 rfl (by omega)) (req_then h4)
  split at h4
  · rename_i e; simp only [beq_iff_eq] at e; subst e
    have h10 : 10 ≤ as.length := hn 10 rfl (by omega)
    have h5 := req_then h4
    obtain ⟨_, s2, h6, h7⟩ := bind_ok h5
    have hs2 : s2 = s := by
      unfold requireKeyIs at h6; obtain ⟨b, s3, h8, h9⟩ := bind_ok h6
      obtain ⟨e3, -⟩ := keyIs_ok h8; rw [e3] at h9; exact (require_ok h9).2
    rw [hs2] at h7
    exact announce_all hl hk (by omega) _ _ ⟨List.getD_mem (by omega), List.getD_mem (by omega)⟩ _ h7
  · rename_i e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
    simp only [beq_iff_eq] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
    have h12 : 12 ≤ as.length := by
      by_cases e11 : op = 6
      · subst e11; exact hn 12 rfl (by omega)
      · refine count_ge hcount hnz (Or.inr ?_) (by omega)
        unfold accountsOf; simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]
    exact claimUsdc_all hl hk h12 (req_then h4)

/-! ## The slots -/

section
variable (net : Net) (hv : net.venue = 1 ∨ net.venue = 2 ∨ net.venue = 3)
include hv

theorem f1 : F1 (consts net) adapter (dispatch net) := fun _ _ _ _ h => (dispatch_all net hv h).1
theorem f3 : F3 adapter (dispatch net) := fun _ _ _ _ h => (dispatch_all net hv h).2.1
theorem f4 : F4 (consts net) adapter (dispatch net) := fun _ _ _ _ h => (dispatch_all net hv h).2.2.1
theorem f5 : F5 (consts net) adapter (dispatch net) := fun _ _ _ _ h => (dispatch_all net hv h).2.2.2.1
theorem f6 : F6 (consts net) adapter (dispatch net) := fun _ _ _ _ h => (dispatch_all net hv h).2.2.2.2.1
theorem f7lock (h3 : net.venue = 3) : F7lock adapter (dispatch net) (keyBytes net.venueProg) :=
  fun _ _ _ _ h => (dispatch_all net hv h).2.2.2.2.2.1 h3
theorem f7burn (h3 : net.venue ≠ 3) : F7burn adapter (dispatch net) :=
  fun _ _ _ _ h => (dispatch_all net hv h).2.2.2.2.2.2.1 h3
theorem f8a : F8a adapter (dispatch net) := fun _ _ _ _ h => (dispatch_all net hv h).2.2.2.2.2.2.2.1
theorem f8b : F8b adapter (dispatch net) := fun _ _ _ _ h => (dispatch_all net hv h).2.2.2.2.2.2.2.2.1
theorem f10 : F10 adapter (dispatch net) := fun _ _ _ _ h => (dispatch_all net hv h).2.2.2.2.2.2.2.2.2.1
theorem f12 : F12 adapter (dispatch net) := fun _ _ _ _ h => (dispatch_all net hv h).2.2.2.2.2.2.2.2.2.2

end

end LeanLaunch.Proofs
