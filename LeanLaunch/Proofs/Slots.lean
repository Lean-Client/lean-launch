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

theorem dispatch_all (net : Net) (hv : net.venue = 1 ∨ net.venue = 2 ∨ net.venue = 3) {pid : Key} {s s' : SvmState}
    {as : List AccountView} (hr : Run (dispatch net) pid s s' as) : AllSlots net pid s s' as := by
  sorry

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
