import LeanLaunch.Capped

/-!
# Scheduled Fair Launch

New release entry points only. The original programs retain their published behavior.
The contribution code in both families already clips first-come deposits at the hard
cap and refuses the next deposit. Before forwarding a Finalize to that same code, read
the recorded close from the launch account and require the chain clock to reach it.
No client timestamp, extra account, keeper or special signer can override the close.
-/

open LeanSVM Kit LeanSVM.CPI LeanSVM.Math

namespace LeanLaunch.Scheduled

-- Canonical SPL associated accounts for the two existing SOL fee recipients.
-- scripts/check-scheduled-fees.mjs independently derives both from the USDC mint.
abbrev treasuryATA : Keys.W := (0xa132b1b37d7f5a7a, 0x958578358dc55f31, 0xea11a69dfcece3be, 0xe3d8267f66a676e5)
abbrev buybackATA : Keys.W := (0x5337b709ca98645f, 0x7707d812188adbdf, 0xe4ca322e71f1a85c, 0x4bd2bf4545703ba5)

@[inline] def network (venue : UInt8) (prog : Keys.W) : Net :=
  { mainnet venue prog with usdcOn := true, treasuryUsdc := treasuryATA, buybackUsdc := buybackATA }

@[inline] def onSchedule (launch : AccountView) (id : Ptr) : SolanaM Unit := do
  checkLaunch launch id
  let now ← clockNow
  let closes ← loadU64 launch.dataPtr lEnd
  SolanaM.require (now >= closes) E.notNow

@[inline] def finalize (net : Net) (a0 : AccountView) (n p l : UInt64) (id : Ptr) : SolanaM Unit := do
  onSchedule a0 id
  finalizeRun net a0 n p l id

@[noinline] def finAmm (a0 : AccountView) (n p l : UInt64) (id : Ptr) :=
  finalize (network 1 Keys.ammMain) a0 n p l id
@[noinline] def finCpmm (a0 : AccountView) (n p l : UInt64) (id : Ptr) :=
  finalize (network 2 Keys.cpmmMain) a0 n p l id
@[noinline] def finDamm (a0 : AccountView) (n p l : UInt64) (id : Ptr) :=
  finalize (network 3 Keys.damm) a0 n p l id
@[noinline] def lockCpmm (a0 : AccountView) (n p l : UInt64) (id : Ptr) :=
  lockLpRun (network 2 Keys.cpmmMain) a0 n p l id

def entrypointAmm (input : Ptr) : SolanaM Unit := run (network 1 Keys.ammMain) finAmm noLockLp input
def entrypointCpmm (input : Ptr) : SolanaM Unit := run (network 2 Keys.cpmmMain) finCpmm lockCpmm input
def entrypointDamm (input : Ptr) : SolanaM Unit := run (network 3 Keys.damm) finDamm noLockLp input
def entrypointAmmCapped (input : Ptr) : SolanaM Unit :=
  Capped.runCapped (network 1 Keys.ammMain) finAmm noLockLp input
def entrypointCpmmCapped (input : Ptr) : SolanaM Unit :=
  Capped.runCapped (network 2 Keys.cpmmMain) finCpmm lockCpmm input
def entrypointDammCapped (input : Ptr) : SolanaM Unit :=
  Capped.runCapped (network 3 Keys.damm) finDamm noLockLp input

end LeanLaunch.Scheduled
