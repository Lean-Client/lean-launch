import LeanLaunch.AmmV2

/-!
Candidate native Fair Launch adapter. The original four entrypoints remain byte-for-byte replayable.
The 42 pool-specific bytes and 32 previously empty config bytes are committed in Announce.
The clock is read at settlement. The finalizer cannot choose a different rate or activation delay.
-/

open LeanSVM Kit LeanSVM.CPI LeanSVM.Math
namespace LeanLaunch.Creator

/-- `x` raised to the `p`-th power where `x` is a fraction of 10^18 (`x ≤ 10^18`), by squaring; rounded down at
each step. -/
def powFrac (x p acc : UInt64) (fuel : UInt64) : SolanaM UInt64 := do
  if h : fuel = 0 then
    return acc
  else
    if p == 0 then return acc
    let acc' ← if p &&& 1 == 1 then mulDiv64 acc x 1000000000000000000 else pure acc
    let x' ← mulDiv64 x x 1000000000000000000
    powFrac x' (p >>> 1) acc' (fuel - 1)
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
@[noinline] def nowPoint (byTime : Bool) : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let rc ← sysGetClock buf
  SolanaM.require (rc == 0) rc
  if byTime then loadU64 buf 32 else loadU64 buf 0

-- Wire fields begin at ix + 198. The low bits hold collection mode, schedule,
-- time unit and whether an unlocked position may change the price.
@[noinline] def validatePool (ix : Ptr) : SolanaM Unit := do
  SolanaM.require ((← loadU8 ix 196) <= 1 && (← loadU8 ix 197) <= 1 &&
    !(← keyIs (ix + 240) (0, 0, 0, 0))) E.badPool
  let flags ← loadU8 ix 198
  let mode := flags &&& 3
  let sched := (flags.toUInt64 >>> 2).toUInt8 &&& 3
  let dyn ← loadU8 ix 199
  let periods := (← loadU16 ix 200).toUInt64
  let cliff := (← loadU32 ix 202).toUInt64
  let compound ← loadU16 ix 206
  let freq ← loadU64 ix 210
  let red ← loadU64 ix 218
  SolanaM.require (flags < 64 && mode <= 2 && sched <= 2 && dyn <= 1 &&
    compound <= 10000 && (mode == 2 || compound == 0) && (← loadU16 ix 208) == 0) E.badPool
  SolanaM.require (cliff >= 500000 && cliff <= 890000000) E.badPool
  if sched == 0 then
    SolanaM.require (periods == 0 && freq == 0 && red == 0) E.badPool
  else
    SolanaM.require (periods > 0 && freq > 0 && red > 0) E.badPool
    SolanaM.require (freq <= 0xffffffffffffffff / periods) E.badPool
    if sched == 1 then
      SolanaM.require (red <= (cliff - 500000) / periods) E.badPool
    else
      SolanaM.require (red < 10000) E.badPool
      let f ← powFrac ((10000 - red) * 100000000000000) periods 1000000000000000000 64
      SolanaM.require ((← mulDiv64 cliff f 1000000000000000000) >= 500000) E.badPool
  if dyn == 1 then
    SolanaM.require ((← loadU16 ix 226) < (← loadU16 ix 228) && (← loadU16 ix 230) < 10000 &&
      (← loadU32 ix 232) < 16777216 && (← loadU32 ix 236) < 16777216) E.badPool
  else
    SolanaM.require ((← loadU64 ix 226) == 0 && (← loadU32 ix 234) == 0 && (← loadU16 ix 238) == 0) E.badPool
  SolanaM.require ((← loadU64 ix 288) <= (if flags &&& 16 == 16 then 2678400 else 6696000) &&
    (← loadU64 ix 296) == 0) E.badPool

-- Config may be overwritten with the position for USDC. Persist these terms in
-- unused allocation padding, disjoint from the cap words at 356 and 372.
@[noinline] def recordPool (d ix : Ptr) : SolanaM Unit := do
  copyPoolTerms d ix
  let hard ← loadU64 ix 26
  let bps ← loadU64 ix 34
  let maxQuote ← if (← keyIs (ix + 100) (0, 0, 0, 0)) then pure (hard - feeOf hard) else mulDiv64 hard bps 10000
  let _ ← checkedAdd64 (← loadU64 d lPool) (← loadU64 ix 272)
  let _ ← checkedAdd64 maxQuote (← loadU64 ix 280)
  storeU32 d 388 (← loadU32 ix 272)
  storeU32 d 404 (← loadU32 ix 276)
  storeU32 d 420 (← loadU32 ix 280)
  storeU32 d 436 (← loadU32 ix 284)
  storeU32 d 468 (← loadU32 ix 288)
  zeroWords d lConfig 4

@[inline] def virtual (d off : Ptr) : SolanaM UInt64 := do
  return Capped.capFromWords (← loadU32 d off) (← loadU32 d (off + 16))

@[noinline] def activation (d : Ptr) : SolanaM UInt64 := do
  checkedAdd64 (← nowPoint ((← loadU8 d lCollect) &&& 16 == 16)) (← loadU32 d 468).toUInt64

@[noinline] def configure (d data : Ptr) : SolanaM Unit := do
  let f ← loadU8 d lCollect
  storeU8 data 2 ((f.toUInt64 >>> 5).toUInt8 ||| ((f.toUInt64 >>> 3).toUInt8 &&& (2 : UInt8)))
  storeU8 data 3 (f &&& 3)
  storeU8 data 4 ((f.toUInt64 >>> 2).toUInt8 &&& 3)
  storeU8 data 5 (← loadU8 d lDyn)
  storeU64 data 8 (← loadU32 d lCliff).toUInt64
  storeU64 data 16 (← loadU16 d lPeriods).toUInt64
  storeU64 data 24 (← loadU64 d lFreq)
  storeU64 data 32 (← loadU64 d lRed)
  storeU64 data 40 (← activation d)
  storeU64 data 48 (← virtual d 388)
  storeU64 data 56 (← virtual d 420)
  storeU16 data 80 (← loadU16 d 610)
  storeU16 data 82 (← loadU16 d lFilter)
  storeU32 data 84 (← loadU32 d lDecay)
  storeU64 data 88 (← loadU64 d lMaxVol)

@[noinline] def verifyTerms (d p : Ptr) : SolanaM Unit := do
  let f ← loadU8 d lCollect
  SolanaM.require ((← loadU8 p 11) == (f &&& 3) && (← loadU8 p 12) == (f.toUInt64 >>> 5).toUInt8 &&
    (← loadU8 p 13) == ((f.toUInt64 >>> 4).toUInt8 &&& 1) && (← loadU8 p 14) == ((f.toUInt64 >>> 2).toUInt8 &&& 3) &&
    (← loadU8 p 15) == (← loadU8 d lDyn)) E.badPool
  SolanaM.require ((← loadU64 p 288) == (← loadU32 d lCliff).toUInt64 &&
    (← loadU64 p 296) == (← loadU16 d lPeriods).toUInt64 && (← loadU64 p 304) == (← loadU64 d lFreq) &&
    (← loadU64 p 312) == (← loadU64 d lRed) && (← loadU64 p 320) == (← activation d)) E.badPool
  SolanaM.require ((← loadU16 p 328) == (← loadU16 d 610) && (← loadU16 p 330) == (← loadU16 d lFilter) &&
    (← loadU32 p 332) == (← loadU32 d lDecay) && (← loadU64 p 336) == (← loadU64 d lMaxVol) &&
    (← loadU64 p 192) == (← virtual d 388) && (← loadU64 p 200) == (← virtual d 420)) E.badPool

end LeanLaunch.Creator
