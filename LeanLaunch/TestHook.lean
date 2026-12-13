import LeanSVM

/-!
# Offline transfer hook fixture for LiteSVM

Token-2022 calls it on every transfer of a mint that names it: `Execute` (its 8-byte discriminator, then the
amount) with the source, mint, destination, owner, the validation account, then the extra accounts that account
lists. This one counts: its sixth account (the extra account the tests list, owned by this program) gets the count of
transfers at 0 and the last amount at 8; it refuses a transfer of exactly 13 units, so that the tests see a hook's
refusal reach the pool's instruction.
-/

open LeanSVM

namespace LeanLaunch.TestHook

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (n, a0, ix, progId) ← Input.parseIxOnly input
  SolanaM.require (ix.len >= 16) Err.invalidInstructionData
  -- sha256("spl-transfer-hook-interface:execute")[..8]
  SolanaM.require ((← loadU64 ix.ptr 0) == 0x1a66fb4bc5652569) Err.invalidInstructionData
  let amount ← loadU64 ix.ptr 8
  SolanaM.require (amount != 13) (Err.custom 77)
  SolanaM.require (n >= 6) Err.notEnoughAccountKeys
  let a1 ← AccountView.nextCursor a0
  let a2 ← AccountView.nextCursor a1
  let a3 ← AccountView.nextCursor a2
  let a4 ← AccountView.nextCursor a3
  let counter ← AccountView.nextCursor a4
  AccountView.requireNonDup counter
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr counter) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen counter) >= 16) Err.invalidAccountData
  let d := AccountView.dataPtr counter
  storeU64 d 0 ((← loadU64 d 0) + 1)
  storeU64 d 8 amount

end LeanLaunch.TestHook
