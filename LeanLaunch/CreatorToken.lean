import LeanLaunch.CreatorPool

/-!
Token-2022 transfers for the candidate adapter. A vault's spendable tokens, never withheld tax,
back the allocation. Transfers out debit gross amounts. Recipient credit plus the increase in
its withheld tax must equal the debit. Hooks may refuse payment. Extension authorities can act
outside this program, including against vaults. No fixed-supply or exclusive-custody claim applies.
-/

open LeanSVM Kit LeanSVM.CPI LeanSVM.Math
namespace LeanLaunch.Creator

abbrev maxExtras : UInt64 := 8

/-- The account at index `i` of the instruction (`a0` is index 0), walking the entries. -/
def accountAt (cur : Ptr) (i : UInt64) : SolanaM AccountView := do
  if h : i = 0 then
    return cur
  else
    let next ← AccountView.nextCursor cur
    accountAt next (i - 1)
termination_by i.toNat
decreasing_by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hpos : 0 < i.toNat := by
    have hne : i.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp (by rw [hz]; rfl))
    omega
  change (i - 1).toNat < i.toNat
  rw [UInt64.toNat_sub_of_le, h1]
  · omega
  · exact UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)

/-- The entry `n` entries after `cur`. -/
def skipN (cur : Ptr) (n : UInt64) : SolanaM Ptr := accountAt cur n

/-- The account an entry stands for: itself, or the earlier account a duplicate entry names. -/
@[noinline] def resolveAt (cur a0 : Ptr) : SolanaM AccountView := do
  let d ← rawLoadU8 cur
  if d == ABI.nonDupMarker then return cur
  let acc ← accountAt a0 d.toUInt64
  SolanaM.require ((← rawLoadU8 acc) == ABI.nonDupMarker) Err.invalidAccountData
  return acc
/-- The metas and infos of `n` accounts from entry `cur` on, at slots `i`, `i + 1`, … (each as writable as it is in
the instruction, none a signer). -/
def putExtras (metas infos i cur a0 n : UInt64) : SolanaM Unit := do
  if h : n = 0 then
    return ()
  else
    let acc ← resolveAt cur a0
    let wr ← rawLoadU8 (acc + ABI.accIsWritableOffset)
    put metas infos i acc wr 0
    let next ← AccountView.nextCursor cur
    putExtras metas infos (i + 1) next a0 (n - 1)
termination_by n.toNat
decreasing_by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hpos : 0 < n.toNat := by
    have hne : n.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp (by rw [hz]; rfl))
    omega
  change (n - 1).toNat < n.toNat
  rw [UInt64.toNat_sub_of_le, h1]
  · omega
  · exact UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)
@[noinline] def transferX (prog src mint dst auth : AccountView) (amount : UInt64) (dec : UInt8)
    (extras a0 n seedKey : UInt64) (bump : UInt8) : SolanaM Unit := do
  SolanaM.require (n <= maxExtras) (Err.custom 10)
  -- 40 instruction, 12 metas (192), 12 infos (672), 16 data, 72 seeds
  let buf ← stackAlloc 992
  let metas := buf + 40
  let infos := buf + 232
  let data := buf + 904
  storeU8 data 0 12
  storeU64 data 1 amount
  storeU8 data 9 dec
  put metas infos 0 src 1 0
  put metas infos 1 mint 0 0
  put metas infos 2 dst 1 0
  put metas infos 3 auth 0 1
  putExtras metas infos 4 extras a0 n
  writeInstruction buf (AccountView.keyPtr prog) metas (4 + n) data 10
  let rc ← if seedKey == 0 then sysInvokeSignedC buf infos (4 + n) 0 0
    else do
      let signer ← authSeeds (buf + 920) seedKey bump
      sysInvokeSignedC buf infos (4 + n) signer 1
  SolanaM.require (rc == 0) rc

-- The token program initialized this account. Type 2 in account TLV is TransferFeeAmount.
def withheld (d len off fuel : UInt64) : SolanaM UInt64 := do
  if h : fuel = 0 then
    SolanaM.fail E.badVault
  else
    if off + 4 > len then return 0
    let t ← loadU16 d off
    if t == 0 then return 0
    let count := (← loadU16 d (off + 2)).toUInt64
    SolanaM.require (off + 4 + count <= len) E.badVault
    if t == 2 then
      SolanaM.require (count == 8) E.badVault
      return ← loadU64 d (off + 4)
    withheld d len (off + 4 + count) (fuel - 1)
termination_by fuel.toNat
decreasing_by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hpos : 0 < fuel.toNat := by
    have hne : fuel.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp (by rw [hz]; rfl))
    omega
  change (fuel - 1).toNat < fuel.toNat
  rw [UInt64.toNat_sub_of_le, h1]
  · omega
  · exact UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)

@[noinline] def gross (a : AccountView) : SolanaM UInt64 := do
  checkedAdd64 (← AccountView.readDataU64 a 64) (← withheld a.dataPtr (← AccountView.dataLen a) 166 32)

@[noinline] def mintPolicy (tokProg mint auth : AccountView) (held custom : UInt8) : SolanaM Unit := do
  SolanaM.require (held <= 2 && custom <= 1) E.badMint
  if custom == 0 && held < 2 then
    checkMint tokProg mint auth held
  else
    SolanaM.require (custom == 1 && (← tokenKind tokProg.keyPtr) != 0) E.badMint
    requireOwner mint tokProg.keyPtr E.badMint
    SolanaM.require ((← AccountView.dataLen mint) >= 82 && (← AccountView.readDataU8 mint 45) == 1) E.badMint
    SolanaM.require ((← AccountView.readDataU32 mint 0) == (if held == 0 then 0 else 1)) E.badMint
    if held == 1 then requireKey auth (mint.dataPtr + 4) E.badMint
    if held == 2 then SolanaM.require (!(← pubkeyEq auth.keyPtr (mint.dataPtr + 4))) E.badMint

-- Ask the known token program for the account size with the vault PDA as an extra signer.
-- This checks the signing seeds even for hooks that reject a zero or reverse transfer.
@[noinline] def provePda (prog mint auth launch : AccountView) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 264
  let metas := buf + 40
  let infos := buf + 72
  let data := buf + 184
  storeU8 data 0 21
  put metas infos 0 mint 0 0
  put metas infos 1 auth 0 1
  invokeAuth buf prog metas infos 2 data 1 (buf + 192) launch.keyPtr bump

@[noinline] def payToken (prog src mint dst auth launch : AccountView) (amt extra n : UInt64) : SolanaM Unit := do
  let d := launch.dataPtr
  let expected ← checkedAdd64 (← gross dst) amt
  transferX prog src mint dst auth amt (← loadU8 d lDec) extra launch n launch.keyPtr (← loadU8 d lBump)
  SolanaM.require ((← gross dst) == expected) E.moved

end LeanLaunch.Creator
