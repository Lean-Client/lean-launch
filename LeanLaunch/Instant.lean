import LeanLaunch.Split

/-!
Instant and scheduled Fair Launches with a minimum 24-hour funding window.
The venue handlers and account layouts are shared with the split release.
The timing flag is fixed at compile time, never read from an account.
-/

open LeanSVM Kit LeanSVM.CPI LeanSVM.Math
namespace LeanLaunch.Instant

def entrypointCreator (input : Ptr) : SolanaM Unit :=
  Split.dispatch (Scheduled.network AmmV2.venue AmmV2.program) true false true Split.nativeFinish noLockLp input
def entrypointCpmm (input : Ptr) : SolanaM Unit :=
  Split.dispatch (Scheduled.network 2 Keys.cpmmMain) false false true Scheduled.finCpmm Scheduled.lockCpmm input
def entrypointDamm (input : Ptr) : SolanaM Unit :=
  Split.dispatch (Scheduled.network 3 Keys.damm) false false true Scheduled.finDamm noLockLp input
def entrypointDlmm (input : Ptr) : SolanaM Unit :=
  Split.dispatch Dlmm.net false true true Dlmm.settle noLockLp input

end LeanLaunch.Instant
