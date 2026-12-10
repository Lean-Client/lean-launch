import Kit
import LeanLaunch.Keys

/-!
# Calls the kit does not have

Each is a `SolanaM` block in lean-svm's style (stack buffers, `sol_invoke_signed_c`), signed for the launch's
authority `["auth", launch, bump]` where it must be. They are the helpers DESIGN.md §3.1 lists as missing:

* `syncNative`: SPL Token `SyncNative` (opcode 17), one account;
* `burnSigned`: `Burn` (opcode 8) of the authority's tokens;
* `closeSigned`: `CloseAccount` (opcode 9) of the authority's token account;
* `transferSigned`: System `Transfer` (opcode 2) from the authority, naming the launch as a third writable account
  so that the runtime sees both sides of a lamport move the program made just before (DESIGN.md §3.1, the Agave
  `UnbalancedInstruction` trap);
* `put`, `invokeAuth`: the meta and info of one account of a call, and the call itself, for the venue calls
  (`LeanLaunch/Venue*.lean`); `copy16`: the 16-byte argument writer (DAMM v2's u128 arguments, passed through as
  bytes: the program does no 128-bit arithmetic).
-/

open LeanSVM Kit LeanSVM.CPI

namespace LeanLaunch

/-- "auth": the first seed of a launch's authority. -/
abbrev tagAuth : UInt32 := 0x68747561

/-- The key at `p` is the four words `w`. -/
@[noinline] def keyIs4 (p : Ptr) (w0 w1 w2 w3 : UInt64) : SolanaM Bool := do
  let a0 ← loadU64 p 0
  let a1 ← loadU64 p 8
  let a2 ← loadU64 p 16
  let a3 ← loadU64 p 24
  return (a0 == w0 && a1 == w1 && a2 == w2 && a3 == w3)

@[inline] def keyIs (p : Ptr) (w : Keys.W) : SolanaM Bool := keyIs4 p w.1 w.2.1 w.2.2.1 w.2.2.2

/-- The account's key is `w`. -/
@[inline] def requireKeyIs (acc : AccountView) (w : Keys.W) (err : UInt64) : SolanaM Unit := do
  SolanaM.require (← keyIs acc.keyPtr w) err

/-- One account meta and its account info, for the call's `i`-th account. -/
@[inline] def put (metas infos : Ptr) (i : UInt64) (acc : AccountView) (writable signer : UInt8) : SolanaM Unit := do
  writeMeta (metas + 16 * i) acc writable signer
  writeAccountInfo (infos + 56 * i) acc

/-- The 16 bytes at `src` copied to `dst`: a u128 argument passed through. -/
@[inline] def copy16 (dst src : Ptr) : SolanaM Unit := do
  storeU64 dst 0 (← loadU64 src 0)
  storeU64 dst 8 (← loadU64 src 8)

/-- The signer seeds `["auth", key at keySeed, bump]` written into the 72 bytes at `sbuf`; returns the address of
the one-element signer list. -/
@[inline] def authSeeds (sbuf keySeed : Ptr) (bump : UInt8) : SolanaM Ptr := do
  storeU32 sbuf 0 tagAuth
  storeU8 sbuf 4 bump
  storeU64 sbuf 8 sbuf
  storeU64 sbuf 16 4
  storeU64 sbuf 24 keySeed
  storeU64 sbuf 32 32
  storeU64 sbuf 40 (sbuf + 4)
  storeU64 sbuf 48 1
  storeU64 sbuf 56 (sbuf + 8)
  storeU64 sbuf 64 3
  return sbuf + 56

/-- The call whose instruction header is at `buf` (to `prog`, `n` metas at `metas`, data of `len` bytes at
`data`) and whose `n` infos are at `infos`, signed for the authority with the seeds written at `sbuf`. Fails with
the callee's error. -/
@[noinline] def invokeAuth (buf : Ptr) (prog : AccountView) (metas infos n data len sbuf : UInt64) (keySeed : Ptr)
    (bump : UInt8) : SolanaM Unit := do
  writeInstruction buf prog.keyPtr metas n data len
  let signer ← authSeeds sbuf keySeed bump
  let rc ← sysInvokeSignedC buf infos n signer 1
  SolanaM.require (rc == 0) rc

/-- SPL Token `SyncNative` of `acct`: a native account's token amount becomes its lamports above rent. -/
@[noinline] def syncNative (tokenProg acct : AccountView) : SolanaM Unit := do
  let buf ← stackAlloc 120
  let metas := buf + 40
  let infos := buf + 56
  let data := buf + 112
  storeU8 data 0 17
  put metas infos 0 acct 1 0
  writeInstruction buf tokenProg.keyPtr metas 1 data 1
  let rc ← sysInvokeSignedC buf infos 1 0 0
  SolanaM.require (rc == 0) rc

/-- `Burn` of `amount` from `acct` (of `mint`), signed for the authority, `acct`'s owner. -/
@[noinline] def burnSigned (tokenProg acct mint auth : AccountView) (amount : UInt64) (keySeed : Ptr) (bump : UInt8) :
    SolanaM Unit := do
  -- 40 instruction + 48 metas + 168 infos + 16 data + 72 seeds = 344
  let buf ← stackAlloc 344
  let metas := buf + 40
  let infos := buf + 88
  let data := buf + 256
  storeU8 data 0 8
  storeU64 data 1 amount
  put metas infos 0 acct 1 0
  put metas infos 1 mint 1 0
  put metas infos 2 auth 0 1
  invokeAuth buf tokenProg metas infos 3 data 9 (buf + 272) keySeed bump

/-- `CloseAccount` of `acct` (the authority's), its lamports to `dest`. -/
@[noinline] def closeSigned (tokenProg acct dest auth : AccountView) (keySeed : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 344
  let metas := buf + 40
  let infos := buf + 88
  let data := buf + 256
  storeU8 data 0 9
  put metas infos 0 acct 1 0
  put metas infos 1 dest 1 0
  put metas infos 2 auth 0 1
  invokeAuth buf tokenProg metas infos 3 data 1 (buf + 272) keySeed bump

/-- `SetAuthority` of `mint`'s mint authority (type 0) to the key at `newKey`, signed for the authority, its
current holder. -/
@[noinline] def setMintAuthoritySigned (tokenProg mint auth : AccountView) (newKey keySeed : Ptr) (bump : UInt8) :
    SolanaM Unit := do
  let buf ← stackAlloc 344
  let metas := buf + 40
  let infos := buf + 88
  let data := buf + 200
  storeU8 data 0 6
  storeU8 data 1 0
  storeU8 data 2 1
  copyKey (data + 3) newKey
  put metas infos 0 mint 1 0
  put metas infos 1 auth 0 1
  invokeAuth buf tokenProg metas infos 2 data 35 (buf + 272) keySeed bump

/-- The associated token account program's `CreateIdempotent` of `ata`, the account of `owner` for `mint`, paid
by the authority (signed for it). -/
@[noinline] def ataCreateSigned (ataProg auth ata owner mint sysProg tokenProg : AccountView) (keySeed : Ptr)
    (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 600
  let metas := buf + 40
  let infos := buf + 136
  let data := buf + 472
  storeU8 data 0 1
  put metas infos 0 auth 1 1
  put metas infos 1 ata 1 0
  put metas infos 2 owner 0 0
  put metas infos 3 mint 0 0
  put metas infos 4 sysProg 0 0
  put metas infos 5 tokenProg 0 0
  invokeAuth buf ataProg metas infos 6 data 1 (buf + 480) keySeed bump

/-- Is the SHA-256 of the `len` bytes at `p` the 32 bytes at `want`? (`sol_sha256`, one slice.) -/
@[noinline] def hashIs (p len want : Ptr) : SolanaM Bool := do
  let buf ← stackAlloc 48
  storeU64 buf 0 p
  storeU64 buf 8 len
  let rc ← sysSha256 buf 1 (buf + 16)
  SolanaM.require (rc == 0) rc
  pubkeyEq (buf + 16) want

/-- Writes at `out` the address Solana derives from the program id at `prog`, the `seedLen` seed bytes at `seeds`
and the bump byte at `bump`: SHA-256 of the seeds, the bump, the program id and "ProgramDerivedAddress". (The
runtime also refuses an address on the ed25519 curve; that test is not made here: either way nobody holds a key
for the address, and only `prog` can sign for it when it is off the curve.) -/
@[noinline] def derive (seeds seedLen bump prog out : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 88
  storeU64 buf 64 0x446d6172676f7250   -- "ProgramDerivedAddress"
  storeU64 buf 72 0x6441646576697265
  storeU64 buf 80 0x7373657264
  storeU64 buf 0 seeds
  storeU64 buf 8 seedLen
  storeU64 buf 16 bump
  storeU64 buf 24 1
  storeU64 buf 32 prog
  storeU64 buf 40 32
  storeU64 buf 48 (buf + 64)
  storeU64 buf 56 21
  let rc ← sysSha256 buf 4 out
  SolanaM.require (rc == 0) rc

/-- System `Transfer` of `amount` lamports from the authority to `dest`, signed for the authority. The launch is
named as a third writable account the System program does not read: the runtime brings the caller's own lamport
moves into a call only for the accounts the call names, and refuses the call if they do not balance. -/
@[noinline] def transferSigned (sysProg auth dest launch : AccountView) (amount : UInt64) (bump : UInt8) :
    SolanaM Unit := do
  let buf ← stackAlloc 344
  let metas := buf + 40
  let infos := buf + 88
  let data := buf + 256
  storeU32 data 0 2
  storeU64 data 4 amount
  put metas infos 0 auth 1 1
  put metas infos 1 dest 1 0
  put metas infos 2 launch 1 0
  invokeAuth buf sysProg metas infos 3 data 12 (buf + 272) launch.keyPtr bump

end LeanLaunch
