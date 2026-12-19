import LeanLaunch.CreatorCap

/-!
A Pump Fair Launch purchases an exact number of base units from a newly
created SOL curve. Every calculation is in integers. Quotes never consume
the allocation Pump reserves for migration. These routines are for venue 6.
-/
open LeanSVM Kit LeanSVM.Math
namespace LeanLaunch.Pump

abbrev venue : UInt8 := 6
-- The six announced u64s are part of the public record. Do not repurpose
-- allocation-table bytes for a Pump sale, the name/symbol/URI occupy them.
abbrev params : UInt64 := 608

/-- Pump debits curve input plus two independently rounded fees. -/
@[noinline] def cost (base p c : UInt64) : SolanaM UInt64 := do
  let pf ← mulDiv64Ceil base p 10000
  let cf ← mulDiv64Ceil base c 10000
  checkedAdd64 (← checkedAdd64 base pf) cf

@[noinline] def quoteCost (d amount : UInt64) : SolanaM UInt64 := do
  let vt ← loadU64 d params
  let vs ← loadU64 d (params + 8)
  let real ← loadU64 d (params + 16)
  SolanaM.require (amount > 0 && amount <= real && real < vt && vs > 0) E.badPool
  let curve ← checkedAdd64 (← mulDiv64 vs amount (vt - amount)) 1
  cost curve (← loadU64 d (params + 32)) (← loadU64 d (params + 40))

/-- The greatest gross raise with gross - floor(gross/20) <= budget. -/
@[noinline] def grossLimit (budget : UInt64) : SolanaM UInt64 :=
  checkedAdd64 budget (budget / 19)

/-- Resolve a budget without taking the synthetic migration path. A rounded
fee sum may put the first guess over budget by up to two lamports. -/
@[noinline] def purchase (d gross : UInt64) : SolanaM UInt64 := do
  let real ← loadU64 d (params + 16)
  let net := gross - feeOf gross
  let full ← quoteCost d real
  if net >= full then
    storeU64 d lPresale real
    return full
  let p ← loadU64 d (params + 32)
  let c ← loadU64 d (params + 40)
  SolanaM.require (p <= 10000 && c <= 10000) E.badPool
  let raw ← mulDiv64 net 10000 (10000 + p + c)
  SolanaM.require (raw > 2) E.tooSmall
  let one := if (← cost raw p c) <= net then raw else raw - 1
  let q := if (← cost one p c) <= net then one else one - 1
  let denom ← checkedAdd64 q (← loadU64 d (params + 8))
  let up ← mulDiv64Ceil q (← loadU64 d params) denom
  SolanaM.require (up > 1) E.tooSmall
  let amount := up - 1
  let spend ← quoteCost d amount
  SolanaM.require (spend <= net && net - spend <= 2) E.badPool
  storeU64 d lPresale amount
  return spend

end LeanLaunch.Pump
