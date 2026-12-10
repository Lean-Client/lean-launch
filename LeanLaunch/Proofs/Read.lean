import LeanLaunch.Proofs.Frame

/-!
# Reading the program's checks in the standard's words

The program compares keys as four words (`Kit.key`) and reads fields with `AccountView.readDataU64` and friends; the
standard reads bytes (`bytesAt`) and words at `a + 88 + o`. These lemmas relate the two.
-/

open LeanSVM Kit LeanSVM.CPI LeanLaunch FairPresale

namespace LeanLaunch.Proofs

theorem readData64 (s : SvmState) (a o : UInt64) : s.readU64 (a + (ABI.accDataOffset + o)) = s.readU64 (a + 88 + o) := by
  sorry

theorem word_def (s : SvmState) (a o : UInt64) : word s a o = (s.readU64 (a + 88 + o)).toNat := rfl

/-- Two keys compared as four words are the same 32 bytes. -/
theorem key_eq_iff {s : SvmState} {p q : UInt64} : Kit.key s p = Kit.key s q ↔ bytesAt s.mem p 32 = bytesAt s.mem q 32 := by
  sorry

/-- A key compared with a build's constant is that constant's bytes. -/
theorem key_eq_bytes {s : SvmState} {p : UInt64} {w : Keys.W} (h : Kit.key s p = w) : bytesAt s.mem p 32 = keyBytes w := by
  sorry

/-- `keyIs` answers whether the key at `p` is `w`, and reads only. -/
theorem keyIs_ok {p : Ptr} {w : Keys.W} {s s' : SvmState} {b : Bool} (h : keyIs p w s = .ok b s') :
    s' = s ∧ (b = true ↔ Kit.key s p = w) := by
  sorry

end LeanLaunch.Proofs
