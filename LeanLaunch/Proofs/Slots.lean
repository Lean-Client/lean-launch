import LeanLaunch.Proofs.Ix.Announce
import LeanLaunch.Proofs.Ix.Claims
import LeanLaunch.Proofs.Live

/-!
# The program meets the Fair Presale Standard, at source level

`AllSlots net pid s s' as`: every per-step slot's body of one run from `s` to `s'` on the parsed accounts `as`. Each
instruction proves it of its runs (`refundSol_all` … `claimUsdc_all`, in `LeanLaunch/Proofs/Ix/`); `dispatch_all`
puts them together for any run of the program, whatever its data and accounts; the slots follow (`f1` … `f12`).

**v5: Finalize (4) and LockLp (11) are not yet proven.** Their theorems (`finalize_all`, and one for LockLp) are not
done for v5's Finalize (its LP handling, the fill mode's early Finalize, DAMM v2's fees from the record) nor for the
new LockLp; `LeanLaunch/Proofs/Ix/Finalize*.lean` are v4's, left out of the build. So the slots here are proven of
`dispatchNF net`: the program refusing those two instructions, that is, of every run of the program whose
instruction is not Finalize or LockLp.
-/

open LeanSVM Kit LeanSVM.CPI LeanLaunch FairPresale

namespace LeanLaunch.Proofs

/-- The program with Finalize (4) and LockLp (11) refused: its runs are exactly the program's runs of every other
instruction. -/
def dispatchNF (net : Net) : FairPresale.Prog := fun as ix len pidp => do
  SolanaM.require (len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix 0
  SolanaM.require (op != 4 && op != 11) E.notNow
  dispatch net as ix len pidp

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

theorem acc_mem {as : List AccountView} {i : Nat} (h : i < as.length) : acc as i ∈ as := by
  unfold acc; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact List.getElem_mem h

theorem count_bool {N A : UInt64} {op : UInt8}
    (hc : ((N == A || (op == 4 && N == A + 5) || ((op == 0 || op == 1) && N == A + 2)) && N != 0) = true) :
    (N = A ∨ (op = 4 ∧ N = A + 5) ∨ ((op = 0 ∨ op = 1) ∧ N = A + 2)) ∧ N ≠ 0 := by
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hc
  obtain ⟨(h | h) | h, hz⟩ := hc
  · exact ⟨Or.inl h, hz⟩
  · exact ⟨Or.inr (Or.inl h), hz⟩
  · exact ⟨Or.inr (Or.inr h), hz⟩

/-- The number of accounts the dispatcher counted is the list's (fewer than 2^64: `Laid.count`). -/
theorem len_eq {as : List AccountView} {n : UInt64} (h : as.length.toUInt64 = n) (hc : as.length < 2 ^ 64) :
    as.length = n.toNat := by
  subst h; simp only [Nat.toUInt64, UInt64.toNat_ofNat]; exact (Nat.mod_eq_of_lt hc).symm

/-- Announce's protocol accounts are accounts of the run, and finding them changes nothing. -/
theorem announceParsed_ok {as : List AccountView} {want ix : UInt64} {s s' : SvmState} {p : AccountView × AccountView}
    (hc : as.length < 2 ^ 64) (hw : want.toNat + 2 < 2 ^ 64) (h0 : 0 < as.length)
    (h : announceParsed as as.length.toUInt64 want ix s = .ok p s') : s' = s ∧ p.1 ∈ as ∧ p.2 ∈ as := by
  unfold announceParsed at h
  obtain ⟨b, s1, h1, h⟩ := bind_ok h; obtain ⟨e, -⟩ := keyIs_ok h1; subst s1
  split at h
  · obtain ⟨_, s2, h2, h⟩ := bind_ok h; obtain ⟨c, e⟩ := require_ok h2; subst s2
    obtain ⟨hp, e⟩ := pure_ok h; subst hp
    have hl := len_eq (eq_of_beq c) hc
    simp only [UInt64.toNat_add, UInt64.reduceToNat] at hl
    exact ⟨e, acc_mem (by omega), acc_mem (by omega)⟩
  · obtain ⟨_, s2, h2, h⟩ := bind_ok h; obtain ⟨-, e⟩ := require_ok h2; subst s2
    obtain ⟨hp, e⟩ := pure_ok h; subst hp
    exact ⟨e, acc_mem h0, acc_mem h0⟩

/-- A `requireKeyIs` changes nothing. -/
theorem requireKeyIs_then {α : Type} {acc : AccountView} {w : Keys.W} {e : UInt64} {m : SolanaM α} {s s' : SvmState}
    {a : α} (h : (requireKeyIs acc w e >>= fun _ => m) s = .ok a s') : m s = .ok a s' := by
  obtain ⟨_, s1, h1, h2⟩ := bind_ok h
  unfold requireKeyIs at h1; obtain ⟨b, s3, h8, h9⟩ := bind_ok h1
  obtain ⟨e3, -⟩ := keyIs_ok h8; rw [e3] at h9; rw [(require_ok h9).2] at h2; exact h2

theorem accountsOf_four (v : UInt8) :
    (accountsOf v 4).toNat = if v == 1 then 21 else if v == 3 then 25 else 24 := by
  unfold accountsOf; by_cases h1 : v == 1 <;> by_cases h3 : v == 3 <;> simp [h1, h3]

theorem acc4_add (v : UInt8) (c : UInt64) (hc : c.toNat ≤ 5) :
    (accountsOf v 4 + c).toNat = (accountsOf v 4).toNat + c.toNat := by
  have h := accountsOf_four v
  have : (accountsOf v 4).toNat ≤ 25 := by rw [h]; split <;> (try split) <;> omega
  rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)

/-- `declared` reads the launch's protocol field and changes nothing. -/
theorem declared_ok {d : Ptr} {s s' : SvmState} {b : Bool} (h : declared d s = .ok b s') :
    s' = s ∧ b = !(decide (Kit.key s (d + lProto) = (0, 0, 0, 0))) := by
  unfold declared at h
  obtain ⟨c, s1, h1, h2⟩ := bind_ok h
  obtain ⟨e1, e2⟩ := keyIs_ok h1
  rw [e1] at h2
  obtain ⟨e3, e4⟩ := pure_ok h2
  refine ⟨e4, ?_⟩
  rw [← e3]
  by_cases hk : Kit.key s (d + lProto) = (0, 0, 0, 0)
  · rw [e2.mpr hk, decide_eq_true hk]
  · have hc : c = false := by cases c; rfl; exact absurd (e2.mp rfl) hk
    rw [hc, decide_eq_false hk]

theorem accountsOf_01 (v op : UInt8) (h : op = 0 ∨ op = 1) : (accountsOf v op).toNat ≤ 11 ∧ 8 ≤ (accountsOf v op).toNat := by
  rcases h with e | e <;> subst e <;> unfold accountsOf <;> by_cases h2 : v == 2 <;> simp [h2]

theorem dispatch_all (net : Net) {pid : Key} {s s' : SvmState}
    {as : List AccountView} (hr : Run (dispatchNF net) pid s s' as) : AllSlots net pid s s' as := by
  obtain ⟨ix, len, pidp, hl, hk, h0⟩ := hr
  unfold dispatchNF at h0
  have h0 := req_then h0
  unfold loadU8 at h0
  have h0 := load8_ok h0
  obtain ⟨_, s0, hnf, h0⟩ := bind_ok h0
  obtain ⟨hnf, e⟩ := require_ok hnf; rw [e] at h0
  unfold dispatch at h0
  have h1 := req_then h0
  unfold loadU8 at h1
  have h2 := load8_ok h1
  obtain ⟨_, s1, h3, h4⟩ := bind_ok h2
  obtain ⟨hc, hs⟩ := require_ok h3
  rw [hs] at h4
  generalize s.readU8 (ix + 0) = op at h4 hc hnf
  have n4 : op ≠ 4 := fun e => by subst e; simp at hnf
  have n11 : op ≠ 11 := fun e => by subst e; simp at hnf
  obtain ⟨hcount, hnz⟩ := count_bool hc
  have hcnt := hl.count
  -- an instruction other than Finalize and Announce: exactly the count `accountsOf` gives
  have hn : op ≠ 0 → op ≠ 1 → ∀ n : Nat, (accountsOf net.venue op).toNat = n → as.length = n :=
    fun h0 h1 n e => by
      rcases hcount with hc | ⟨e4, -⟩ | ⟨e01, -⟩
      · rw [← e]; exact len_eq hc hcnt
      · exact absurd e4 n4
      · rcases e01 with e0 | e1; exact absurd e0 h0; exact absurd e1 h1
  have h8 : op = 0 ∨ op = 1 → accountsOf net.venue op ≤ as.length.toUInt64 ∧ (accountsOf net.venue op).toNat ≤ as.length := fun e01 => by
    have hA := (accountsOf_01 net.venue op e01).1
    rcases hcount with hc | ⟨e4, -⟩ | ⟨-, hc⟩
    · have := len_eq hc hcnt; exact ⟨UInt64.le_iff_toNat_le.mpr (by rw [← hc]; omega), by omega⟩
    · exact absurd e4 n4
    · have := len_eq hc hcnt; simp only [UInt64.toNat_add, UInt64.reduceToNat] at this
      exact ⟨UInt64.le_iff_toNat_le.mpr (by rw [hc]; simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega), by omega⟩
  have e4 : ¬ (op == 4) = true := fun e => n4 (eq_of_beq e)
  rw [if_neg e4] at h4
  have e11 : ¬ (op == 11) = true := fun e => n11 (eq_of_beq e)
  rw [if_neg e11] at h4
  by_cases e7 : (op == 7) = true
  · rw [if_pos e7] at h4; have e := eq_of_beq e7; subst e
    exact refundSol_all hl hk (by have := hn (by decide) (by decide) 3 rfl; omega) (req_then h4)
  rw [if_neg e7] at h4
  by_cases e2 : (op == 2) = true
  · rw [if_pos e2] at h4; have e := eq_of_beq e2; subst e
    have h5 := req_then h4; unfold loadU64 at h5
    exact contributeSol_all hl hk (hn (by decide) (by decide) 4 rfl) _ (load64_ok h5)
  rw [if_neg e2] at h4
  by_cases e10 : (op == 10) = true
  · rw [if_pos e10] at h4; have e := eq_of_beq e10; subst e
    exact teamClaim_all hl hk (hn (by decide) (by decide) 6 rfl) (req_then h4)
  rw [if_neg e10] at h4
  by_cases e3 : (op == 3) = true
  · rw [if_pos e3] at h4; have e := eq_of_beq e3; subst e
    have h5 := requireKeyIs_then (req_then h4); unfold loadU64 at h5
    exact contributeUsdc_all hl hk (hn (by decide) (by decide) 7 rfl) _ (load64_ok h5)
  rw [if_neg e3] at h4
  by_cases e9 : (op == 9) = true
  · rw [if_pos e9] at h4; have e := eq_of_beq e9; subst e
    exact reclaim_all hl hk (hn (by decide) (by decide) 7 rfl) (req_then h4)
  rw [if_neg e9] at h4
  by_cases e0 : (op == 0) = true
  · rw [if_pos e0] at h4; have e := eq_of_beq e0; subst e
    obtain ⟨-, h8⟩ := h8 (Or.inl rfl)
    have h8' := (accountsOf_01 net.venue 0 (Or.inl rfl))
    have m0 : acc as 0 ∈ as := acc_mem (by omega)
    have h5 := req_then h4
    split at h5
    · obtain ⟨u, s2, g, h5⟩ := bind_ok h5
      rw [Ann.keyIs_ro _ _ _ _ _ g] at h5
      obtain ⟨u, s2, g, h5⟩ := bind_ok h5
      rw [readOnly_require _ _ _ _ _ g] at h5
      obtain ⟨p, s2, h6, h7⟩ := bind_ok h5
      obtain ⟨e, hp1, hp2⟩ := announceParsed_ok hcnt (by omega) (by omega) h6
      subst e
      exact announce_all hl hk (by omega) _ _ _ _ _ ⟨m0, m0⟩ ⟨hp1, hp2⟩ _ h7
    · obtain ⟨p, s2, h6, h7⟩ := bind_ok h5
      obtain ⟨e, hp1, hp2⟩ := announceParsed_ok hcnt (by omega) (by omega) h6
      subst e
      exact announce_all hl hk (by omega) _ _ _ _ _ ⟨m0, m0⟩ ⟨hp1, hp2⟩ _ h7
  rw [if_neg e0] at h4
  by_cases e5 : (op == 5) = true
  · rw [if_pos e5] at h4; have e := eq_of_beq e5; subst e
    exact claimSol_all hl hk (by have := hn (by decide) (by decide) 8 rfl; omega) (req_then h4)
  rw [if_neg e5] at h4
  by_cases e8 : (op == 8) = true
  · rw [if_pos e8] at h4; have e := eq_of_beq e8; subst e
    exact refundUsdc_all hl hk (hn (by decide) (by decide) 8 rfl) (requireKeyIs_then (req_then h4))
  rw [if_neg e8] at h4
  by_cases e1 : (op == 1) = true
  · rw [if_pos e1] at h4; have e := eq_of_beq e1; subst e
    obtain ⟨-, h10⟩ := h8 (Or.inr rfl)
    have h10' := (accountsOf_01 net.venue 1 (Or.inr rfl))
    have h10'' : 10 ≤ as.length := by
      have : (accountsOf net.venue 1).toNat = if net.venue == 2 then 11 else 10 := by
        unfold accountsOf; by_cases h2 : net.venue == 2 <;> simp [h2]
      rw [this] at h10; split at h10 <;> omega
    have h5 := requireKeyIs_then (req_then (req_then h4))
    split at h5
    · obtain ⟨u, s2, g, h5⟩ := bind_ok h5
      rw [Ann.keyIs_ro _ _ _ _ _ g] at h5
      obtain ⟨u, s2, g, h5⟩ := bind_ok h5
      rw [readOnly_require _ _ _ _ _ g] at h5
      obtain ⟨p, s2, h6, h7⟩ := bind_ok h5
      obtain ⟨e, hp1, hp2⟩ := announceParsed_ok hcnt (by omega) (by omega) h6
      subst e
      exact announce_all hl hk (by omega) _ _ _ _ _ ⟨acc_mem (by omega), acc_mem (by omega)⟩ ⟨hp1, hp2⟩ _ h7
    · obtain ⟨p, s2, h6, h7⟩ := bind_ok h5
      obtain ⟨e, hp1, hp2⟩ := announceParsed_ok hcnt (by omega) (by omega) h6
      subst e
      exact announce_all hl hk (by omega) _ _ _ _ _ ⟨acc_mem (by omega), acc_mem (by omega)⟩ ⟨hp1, hp2⟩ _ h7
  rw [if_neg e1] at h4
  · -- every other tag
    have ne : ∀ {k : UInt8}, ¬ (op == k) = true → op ≠ k := fun h e => h (beq_iff_eq.mpr e)
    have n7 := ne e7; have n2 := ne e2; have n10 := ne e10; have n3 := ne e3; have n9 := ne e9
    have n0 := ne e0; have n5 := ne e5; have n8 := ne e8; have n1 := ne e1
    have h12 : 12 ≤ as.length := by
      by_cases e6 : op = 6
      · subst e6; have := hn (by decide) (by decide) 12 rfl; omega
      · exfalso
        have h0 : accountsOf net.venue op = 0 := by
          unfold accountsOf; simp [n4, n7, n2, n10, n3, n9, n0, n5, n8, n1, n11, e6]
        rcases hcount with hc | ⟨e4', -⟩ | ⟨e01, -⟩
        · exact hnz (hc.trans h0)
        · exact n4 e4'
        · rcases e01 with e | e; exact n0 e; exact n1 e
    exact claimUsdc_all hl hk h12 (requireKeyIs_then (req_then h4))

/-! ## The slots

Of every run of the program but Finalize and LockLp (`dispatchNF`, above). -/

section
variable (net : Net)

theorem f1 : F1 (consts net) adapter (dispatchNF net) := fun _ _ _ _ h => (dispatch_all net h).1
theorem f3 : F3 adapter (dispatchNF net) := fun _ _ _ _ h => (dispatch_all net h).2.1
theorem f4 : F4 (consts net) adapter (dispatchNF net) := fun _ _ _ _ h => (dispatch_all net h).2.2.1
theorem f5 : F5 (consts net) adapter (dispatchNF net) := fun _ _ _ _ h => (dispatch_all net h).2.2.2.1
theorem f6 : F6 (consts net) adapter (dispatchNF net) (keyBytes net.venueProg) (vaOf net.venue) (vbOf net.venue) :=
  fun _ _ _ _ h => (dispatch_all net h).2.2.2.2.1
theorem f7amm (h1 : net.venue = 1) : F7amm adapter (dispatchNF net) (keyBytes net.venueProg) (lpOf net.venue) :=
  fun _ _ _ _ h => (dispatch_all net h).2.2.2.2.2.1 h1
theorem f7cpmm (h2 : net.venue = 2) :
    F7cpmm adapter (dispatchNF net) (keyBytes net.venueProg) (keyBytes net.lockProg) (keyBytes net.lockAuth)
      (lpOf net.venue) :=
  fun _ _ _ _ h => (dispatch_all net h).2.2.2.2.2.2.1 h2
theorem f7damm (h3 : net.venue = 3) : F7damm adapter (dispatchNF net) (keyBytes net.venueProg) :=
  fun _ _ _ _ h => (dispatch_all net h).2.2.2.2.2.2.2.1 h3
theorem f8a : F8a adapter (dispatchNF net) := fun _ _ _ _ h => (dispatch_all net h).2.2.2.2.2.2.2.2.1
theorem f8b : F8b adapter (dispatchNF net) := fun _ _ _ _ h => (dispatch_all net h).2.2.2.2.2.2.2.2.2.1
theorem f10 : F10 adapter (dispatchNF net) := fun _ _ _ _ h => (dispatch_all net h).2.2.2.2.2.2.2.2.2.2.1
theorem f12 : F12 adapter (dispatchNF net) := fun _ _ _ _ h => (dispatch_all net h).2.2.2.2.2.2.2.2.2.2.2.1
theorem f8f : F8f adapter (dispatchNF net) := fun _ _ _ _ h => (dispatch_all net h).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem h1 : H1 adapter (dispatchNF net) (keyBytes net.venueProg) (lpOf net.venue) :=
  fun _ _ _ _ h => (dispatch_all net h).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem h2 : H2 adapter (dispatchNF net) := fun _ _ _ _ h => (dispatch_all net h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem c1 : C1 adapter (dispatchNF net) := fun _ _ _ _ h => (dispatch_all net h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem f8h : F8h adapter (dispatchNF net) := fun _ _ _ _ h => (dispatch_all net h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end

end LeanLaunch.Proofs
