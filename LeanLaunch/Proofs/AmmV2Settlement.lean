import LeanLaunch.AmmV2
import LeanLaunch.Proofs.Ix.V5Liquidity

/-!
Source checks specific to the two-sided SOL presale venue. The v5 pool
layout and its immutable-field predicate do not describe this position.
-/

open LeanSVM Kit LeanSVM.CPI LeanLaunch FairPresale
open LeanLaunch.AmmV2

namespace LeanLaunch.Proofs.Venue4

/-- Successful post-CPI verification checks real token balances, not only
the pool's internal books. The initial position is fully locked or fully
unlocked, with no vesting units. This theorem concerns the state at this
check. It does not model future transfers or AMM upgrades. -/
theorem verifyPool_ok {s t : SvmState} {a : FinAccs} {v : Pool} {o : Offer}
    {liq : UInt64} {locked : Bool} {u : Unit}
    (h : verifyPool a v o liq locked s = .ok u t) :
    t = s ∧ ownerOf s v.state = keyOf s a.venueProg ∧
    ownerOf s v.position = keyOf s a.venueProg ∧
    keyOf s a.mint = keyAt s v.state 16 ∧ keyOf s a.quoteMint = keyAt s v.state 48 ∧
    keyOf s v.vaultA = keyAt s v.state 80 ∧ keyOf s v.vaultB = keyAt s v.state 112 ∧
    keyOf s v.auth = keyAt s v.state 144 ∧ keyOf s a.auth = keyAt s v.state 392 ∧
    keyOf s v.state = keyAt s v.position 8 ∧ keyOf s v.nft = keyAt s v.position 40 ∧
    word s v.state 176 = o.tokens.toNat ∧ word s v.state 184 = o.quote.toNat ∧
    word s v.state 192 = 0 ∧ word s v.state 200 = 0 ∧
    word s v.state 288 = 10000000 ∧ word s v.state 384 = 1 ∧
    tokenOwner s v.vaultA = keyOf s v.auth ∧ Custodial s v.vaultA ∧
    tokenOwner s v.vaultB = keyOf s v.auth ∧ Custodial s v.vaultB ∧
    word s v.vaultA 64 = o.tokens.toNat ∧ word s v.vaultB 64 = o.quote.toNat ∧
    1000 ≤ liq.toNat ∧ word s v.state 208 = liq.toNat ∧
    word s v.state 216 = word s v.position 80 ∧
    word s v.position 72 = (if locked then 0 else liq.toNat) ∧
    word s v.position 80 = (if locked then liq.toNat else 0) ∧
    word s v.position 88 = 0 := by
  unfold verifyPool at h
  obtain ⟨_, s1, e, h⟩ := bind_ok h
  obtain ⟨eq, ownP⟩ := requireOwner_ownerOf e; subst s1
  obtain ⟨_, s1, e, h⟩ := bind_ok h
  obtain ⟨eq, ownQ⟩ := requireOwner_ownerOf e; subst s1
  iterate 2
    obtain ⟨_, _, read, h⟩ := bind_ok h
    cases read
  obtain ⟨_, s1, e, h⟩ := bind_ok h
  obtain ⟨_magic, eq⟩ := require_ok e; subst s1
  obtain ⟨_, s1, e, h⟩ := bind_ok h
  obtain ⟨eq, mint⟩ := requireKey_keyOf e; subst s1
  obtain ⟨_, s1, e, h⟩ := bind_ok h
  obtain ⟨eq, quote⟩ := requireKey_keyOf e; subst s1
  obtain ⟨_, s1, e, h⟩ := bind_ok h
  obtain ⟨eq, vaultA⟩ := requireKey_keyOf e; subst s1
  obtain ⟨_, s1, e, h⟩ := bind_ok h
  obtain ⟨eq, vaultB⟩ := requireKey_keyOf e; subst s1
  obtain ⟨_, s1, e, h⟩ := bind_ok h
  obtain ⟨eq, auth⟩ := requireKey_keyOf e; subst s1
  obtain ⟨_, s1, e, h⟩ := bind_ok h
  obtain ⟨eq, creator⟩ := requireKey_keyOf e; subst s1
  obtain ⟨_, s1, e, h⟩ := bind_ok h
  obtain ⟨eq, pool⟩ := requireKey_keyOf e; subst s1
  obtain ⟨_, s1, e, h⟩ := bind_ok h
  obtain ⟨eq, nft⟩ := requireKey_keyOf e; subst s1
  iterate 3
    obtain ⟨_, _, read, h⟩ := bind_ok h
    cases read
  obtain ⟨_, s1, e, h⟩ := bind_ok h
  obtain ⟨feeCheck, eq⟩ := require_ok e; subst s1
  iterate 4
    obtain ⟨_, _, read, h⟩ := bind_ok h
    cases read
  obtain ⟨_, s1, e, h⟩ := bind_ok h
  obtain ⟨reserves, eq⟩ := require_ok e; subst s1
  obtain ⟨_, s1, e, h⟩ := bind_ok h
  obtain ⟨eq, cA⟩ := checkCustody_ok e; subst s1
  obtain ⟨_, s1, e, h⟩ := bind_ok h
  obtain ⟨eq, cB⟩ := checkCustody_ok e; subst s1
  iterate 2
    obtain ⟨_, _, read, h⟩ := bind_ok h
    cases read
  obtain ⟨_, s1, e, h⟩ := bind_ok h
  obtain ⟨balances, eq⟩ := require_ok e; subst s1
  iterate 6
    obtain ⟨_, _, read, h⟩ := bind_ok h
    cases read
  obtain ⟨locks, eq⟩ := require_ok h; subst t
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at feeCheck reserves balances locks
  obtain ⟨⟨⟨ra, rb⟩, za⟩, zb⟩ := reserves
  obtain ⟨⟨⟨⟨⟨⟨minL, total⟩, perm⟩, count⟩, unlocked⟩, paid⟩, vest⟩ := locks
  rw [readData64, readData64] at balances
  refine ⟨rfl, ownP, ownQ, mint, quote, vaultA, vaultB, auth, creator, pool, nft,
    congrArg UInt64.toNat ra, congrArg UInt64.toNat rb, congrArg UInt64.toNat za,
    congrArg UInt64.toNat zb, congrArg UInt64.toNat feeCheck.2, congrArg UInt64.toNat count,
    cA.1, cA.2, cB.1, cB.2, congrArg UInt64.toNat balances.1, congrArg UInt64.toNat balances.2,
    UInt64.le_iff_toNat_le.mp minL, congrArg UInt64.toNat total,
    congrArg UInt64.toNat (perm.trans paid.symm), ?_, ?_, congrArg UInt64.toNat vest⟩
  · change (s.readU64 (v.position.dataPtr + 72)).toNat = _
    rw [unlocked]
    cases locked <;> simp
  · change (s.readU64 (v.position.dataPtr + 80)).toNat = _
    rw [paid]
    cases locked <;> simp

/-- A successful call to the actual venue-4 finalizer ends with a
checked pool, a one-unit NFT at the recorded recipient and an emptied
temporary NFT account. The offer and lock decision here are witnesses
from execution. Connecting these to Announce is a separate obligation. -/
theorem finalize_ok {s t : SvmState} {u : Unit}
    {launch finalizer auth vault mint tokProg quoteSrc quoteMint spl sysProg treasury buyback
      venueProg pool ammAuth vaultA vaultB position nft receipt lpDest lpOut pd clock
      pprog pdata pdest ptok pquote : AccountView} {progId ix : Ptr} {dev : Bool}
    (h : AmmV2.finalize launch finalizer auth vault mint tokProg quoteSrc quoteMint spl sysProg
       treasury buyback venueProg pool ammAuth vaultA vaultB position nft receipt lpDest lpOut
       pd clock pprog pdata pdest ptok pquote progId ix dev s = .ok u t) :
    let a : FinAccs := ⟨launch,finalizer,auth,vault,mint,tokProg,quoteSrc,quoteMint,spl,sysProg,treasury,buyback,venueProg⟩
    let v : Pool := ⟨pool,ammAuth,vaultA,vaultB,position,nft,receipt⟩
    ∃ o liq locked, verifyPool a v o liq locked t = .ok () t ∧
      Fin.Destination t a ⟨lpDest,lpOut⟩ nft ∧ Custodial t lpOut ∧
      word32 t nft 0 = 0 ∧ word t nft 36 = 1 ∧ word32 t nft 46 = 0 ∧
      lamports t receipt = 0 ∧ word t lpOut 64 = 1 := by
  unfold AmmV2.finalize at h
  -- Split both network key checks. The two branches rejoin before Finalize begins.
  iterate 2 obtain ⟨_, _, _, h⟩ := bind_ok h
  simp only at h
  split at h
  all_goals
    -- The locked path invokes Lock before paying out the NFT.
    iterate 21 obtain ⟨_, _, _, h⟩ := bind_ok h
    split at h
    case' isTrue => obtain ⟨_, _, _, h⟩ := bind_ok h
  all_goals
    -- Pass the transfer, temporary account closure, both key writes and accounting checks.
    iterate 10 obtain ⟨_, _, _, h⟩ := bind_ok h
    obtain ⟨_, t1, checked, h⟩ := bind_ok h
    have eq := (verifyPool_ok checked).1
    subst t1
    iterate 5
      obtain ⟨_, _, load, h⟩ := bind_ok h
      cases load
    obtain ⟨_, t2, g, h⟩ := bind_ok h
    obtain ⟨ok, eq⟩ := require_ok g
    subst t2
    obtain ⟨_, t3, g, h⟩ := bind_ok h
    obtain ⟨eq, dest⟩ := Fin.checkOut_ok g
    subst t3
    obtain ⟨eq, _, custody⟩ := checkCustody_ok h
    subst t
    simp only [Bool.and_eq_true, beq_iff_eq, ABI.accDataOffset, ← UInt64.add_assoc] at ok
    obtain ⟨⟨⟨⟨revoked, supply⟩, freeze⟩, closed⟩, delivered⟩ := ok
    exact ⟨_, _, _, checked, dest, custody, congrArg UInt32.toNat revoked,
      congrArg UInt64.toNat supply, congrArg UInt32.toNat freeze, congrArg UInt64.toNat closed,
      congrArg UInt64.toNat delivered⟩

end LeanLaunch.Proofs.Venue4
