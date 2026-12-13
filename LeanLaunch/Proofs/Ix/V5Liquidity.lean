import LeanLaunch.Proofs.Ix.FinalizeRec
open LeanSVM Kit LeanSVM.CPI LeanLaunch FairPresale
namespace LeanLaunch.Proofs.Fin
variable {s t : SvmState} {a : FinAccs} {l : LpAccs}

def Destination (s : SvmState) (a : FinAccs) (l : LpAccs) (mint : AccountView) : Prop :=
  keyOf s l.dest = keyAt s a.launch lLpDest ∧
  ownerOf s l.out = keyOf s a.spl ∧ tokenOwner s l.out = keyAt s a.launch lLpDest ∧
  tokenMint s l.out = keyOf s mint

theorem checkOut_ok {mint : AccountView} {v : Unit}
    (h : checkOut a l mint s = .ok v t) : t = s ∧ Destination s a l mint := by
  unfold checkOut at h
  obtain ⟨_, u, g, h⟩ := bind_ok h
  obtain ⟨e, dest⟩ := requireKey_keyOf g; subst u
  obtain ⟨_, u, g, h⟩ := bind_ok h
  obtain ⟨e, owner⟩ := requireOwner_ownerOf g; subst u
  obtain ⟨_, u, g, h⟩ := bind_ok h
  obtain ⟨e, held⟩ := checkOwnedBy_ok g; subst u
  obtain ⟨e, m⟩ := requireKey_keyOf h
  exact ⟨e,dest,owner,held,by simpa [tokenMint,keyAt,AccountView.dataPtr] using m.symm⟩

/-- The CPMM lock postcheck measures the vault increase against the amount
    entrusted to the lock, even if other LPs already hold shares. -/
theorem cpmmLocked_ok {v : CpmmAccs} {k : LockAccs} {n vault0 : UInt64}
    (h : cpmmLocked a v k l n vault0 s = .ok () t) :
    t = s ∧ ownerOf s v.pool = keyOf s a.venueProg ∧ keyAt s v.pool 136 = keyOf s v.lpMint ∧
    ownerOf s k.locked = keyOf s k.prog ∧ s.readU64 (k.locked.dataPtr + 8) = n ∧
    keyAt s k.locked 64 = keyOf s v.pool ∧ keyAt s k.locked 96 = keyOf s k.nftMint ∧
    keyAt s k.locked 160 = keyOf s v.lpMint ∧ ownerOf s k.vault = keyOf s a.spl ∧
    tokenMint s k.vault = keyOf s v.lpMint ∧ tokenOwner s k.vault = keyOf s k.auth ∧
    tokenAmount s k.vault = vault0.toNat + n.toNat ∧ tokenOwner s v.lpAcct = keyOf s a.auth ∧
    tokenAmount s v.lpAcct = 0 ∧ Destination s a l k.nftMint ∧ tokenAmount s l.out = 1 := by
  unfold cpmmLocked at h
  obtain ⟨_, u, g, h⟩ := bind_ok h
  obtain ⟨e, venue⟩ := requireOwner_ownerOf g; subst u
  obtain ⟨_, u, g, h⟩ := bind_ok h
  obtain ⟨e, mint⟩ := requireKey_keyOf g; subst u
  obtain ⟨_, u, g, h⟩ := bind_ok h
  obtain ⟨e, lockOwner⟩ := requireOwner_ownerOf g; subst u
  obtain ⟨_, u, g, h⟩ := bind_ok h
  rw [dataLen_apply] at g; cases g
  obtain ⟨_, u, g, h⟩ := bind_ok h
  obtain ⟨len, e⟩ := require_ok g; subst u
  obtain ⟨_, u, g, h⟩ := bind_ok h
  rw [load64_apply] at g; cases g
  obtain ⟨_, u, g, h⟩ := bind_ok h
  rw [load64_apply] at g; cases g
  obtain ⟨_, u, g, h⟩ := bind_ok h
  obtain ⟨record, e⟩ := require_ok g; subst u
  obtain ⟨_, u, g, h⟩ := bind_ok h
  obtain ⟨e, pool⟩ := requireKey_keyOf g; subst u
  obtain ⟨_, u, g, h⟩ := bind_ok h
  obtain ⟨e, nft⟩ := requireKey_keyOf g; subst u
  obtain ⟨_, u, g, h⟩ := bind_ok h
  obtain ⟨e, lp⟩ := requireKey_keyOf g; subst u
  obtain ⟨_, u, g, h⟩ := bind_ok h
  obtain ⟨e, vaultOwner⟩ := requireOwner_ownerOf g; subst u
  obtain ⟨_, u, g, h⟩ := bind_ok h
  rw [dataLen_apply] at g; cases g
  obtain ⟨_, u, g, h⟩ := bind_ok h
  obtain ⟨vlen, e⟩ := require_ok g; subst u
  obtain ⟨_, u, g, h⟩ := bind_ok h
  obtain ⟨e, vm⟩ := requireKey_keyOf g; subst u
  obtain ⟨_, u, g, h⟩ := bind_ok h
  obtain ⟨e, va⟩ := requireKey_keyOf g; subst u
  obtain ⟨_, u, g, h⟩ := bind_ok h
  rw [readDataU64_apply] at g; cases g
  obtain ⟨_, u, g, h⟩ := bind_ok h
  obtain ⟨rise, e⟩ := require_ok g; subst u
  obtain ⟨_, u, g, h⟩ := bind_ok h
  obtain ⟨e, auth⟩ := requireKey_keyOf g; subst u
  obtain ⟨_, u, g, h⟩ := bind_ok h
  rw [readDataU64_apply] at g; cases g
  obtain ⟨_, u, g, h⟩ := bind_ok h
  obtain ⟨empty, e⟩ := require_ok g; subst u
  obtain ⟨_, u, g, h⟩ := bind_ok h
  obtain ⟨e, destination⟩ := checkOut_ok g; subst u
  obtain ⟨_, u, g, h⟩ := bind_ok h
  rw [readDataU64_apply] at g; cases g
  obtain ⟨one, e⟩ := require_ok h
  simp only [Bool.and_eq_true, beq_iff_eq] at record empty one
  exact ⟨e,venue,mint.symm,lockOwner,record.2,pool.symm,nft.symm,lp.symm,vaultOwner,
    by simpa [tokenMint,keyAt,AccountView.dataPtr] using vm.symm,va.symm,
    m_rose rise,auth.symm,by simp [tokenAmount,FairPresale.word,empty],destination,
    by simp [tokenAmount,FairPresale.word,one]⟩


theorem lpEnd_ok {pool lp mint : AccountView} {off n out0 : UInt64} {whole : Bool}
    (h : lpEnd a l pool off lp mint n out0 whole s = .ok () t) :
    t = s ∧ ownerOf s pool = keyOf s a.venueProg ∧ keyAt s pool off = keyOf s mint ∧
    tokenOwner s lp = keyOf s a.auth ∧ tokenMint s lp = keyOf s mint ∧
    tokenAmount s lp = 0 ∧ 82 ≤ dataLen s mint ∧
    (if s.readU8 (a.launch.dataPtr + lLpLock) = 2 then supplyOf s mint = 0
    else Destination s a l mint ∧ 0 < n ∧ tokenAmount s l.out = out0.toNat + n.toNat ∧
      (whole = true → tokenAmount s l.out = supplyOf s mint)) := by
  unfold lpEnd lpLock at h
  obtain ⟨_, u, g, h⟩ := bind_ok h
  obtain ⟨e, venue⟩ := requireOwner_ownerOf g; subst u
  obtain ⟨_, u, g, h⟩ := bind_ok h
  obtain ⟨e, poolMint⟩ := requireKey_keyOf g; subst u
  obtain ⟨_, u, g, h⟩ := bind_ok h
  obtain ⟨e, auth⟩ := requireKey_keyOf g; subst u
  obtain ⟨_, u, g, h⟩ := bind_ok h
  obtain ⟨e, lpMint⟩ := requireKey_keyOf g; subst u
  obtain ⟨_, u, g, h⟩ := bind_ok h
  rw [readDataU64_apply] at g; cases g
  obtain ⟨_, u, g, h⟩ := bind_ok h
  obtain ⟨empty, e⟩ := require_ok g; subst u
  obtain ⟨_, u, g, h⟩ := bind_ok h
  rw [dataLen_apply] at g; cases g
  obtain ⟨_, u, g, h⟩ := bind_ok h
  obtain ⟨len, e⟩ := require_ok g; subst u
  obtain ⟨_, u, g, h⟩ := bind_ok h
  rw [readDataU64_apply] at g; cases g
  obtain ⟨_, u, g, h⟩ := bind_ok h
  rw [load8_apply] at g; cases g
  simp only [beq_iff_eq] at empty h
  refine ⟨?_, venue, poolMint.symm, auth.symm, by simpa [tokenMint,keyAt,AccountView.dataPtr] using lpMint.symm,
    by simp [tokenAmount,FairPresale.word,empty],
    UInt64.le_iff_toNat_le.mp (of_decide_eq_true len), ?_⟩
  · split at h
    · exact (require_ok h).2
    · obtain ⟨_, u, g, h⟩ := bind_ok h
      obtain ⟨e, _⟩ := checkOut_ok g; subst u
      obtain ⟨_, u, g, h⟩ := bind_ok h
      rw [readDataU64_apply] at g; cases g
      exact (require_ok h).2
  · split
    next hmode =>
      rw [ite_eq_left hmode] at h
      have z := beq_iff_eq.mp (require_ok h).1
      simp [supplyOf,FairPresale.word,z]
    next hmode =>
      rw [ite_eq_right hmode] at h
      obtain ⟨_, u, g, h⟩ := bind_ok h
      obtain ⟨e, dest⟩ := checkOut_ok g; subst u
      obtain ⟨_, u, g, h⟩ := bind_ok h
      rw [readDataU64_apply] at g; cases g
      have c := (require_ok h).1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at c
      refine ⟨dest,c.1.1,m_rose c.1.2,?_⟩
      intro w
      have eq := c.2
      simp [w] at eq
      simp [tokenAmount,supplyOf,FairPresale.word,eq]


/-- The two words store a single 128-bit liquidity amount. -/
def nonzeroAt (s : SvmState) (p off : UInt64) : Bool :=
  s.readU64 (p + off) != 0 || s.readU64 (p + (off + 8)) != 0

def PositionFacts (s : SvmState) (a : FinAccs) (v : DammAccs) (l : LpAccs) : Prop :=
  ownerOf s v.pool = keyOf s a.venueProg ∧ ownerOf s v.position = keyOf s a.venueProg ∧
  keyAt s v.position 8 = keyOf s v.pool ∧ keyAt s v.position 40 = keyOf s v.nftMint ∧
  nonzeroAt s v.position.dataPtr 168 = false ∧
  (if s.readU8 (a.launch.dataPtr + lLpLock) = 0 then
    nonzeroAt s v.position.dataPtr 152 = false ∧ nonzeroAt s v.position.dataPtr 184 = true
  else nonzeroAt s v.position.dataPtr 152 = true ∧ nonzeroAt s v.position.dataPtr 184 = false) ∧
  tokenOwner s v.nftAcct = keyOf s a.auth ∧ tokenAmount s v.nftAcct = 0 ∧
  ownerOf s l.out = keyOf s v.t22 ∧ tokenMint s l.out = keyOf s v.nftMint ∧
  tokenOwner s l.out = keyAt s a.launch lLpDest ∧ tokenAmount s l.out = 1

theorem checkPosition_ok {v : DammAccs}
    (h : checkPosition a v l s = .ok () t) : t = s ∧ PositionFacts s a v l := by
  unfold checkPosition lpLock at h
  obtain ⟨_, u, g, h⟩ := bind_ok h
  obtain ⟨e, pool⟩ := requireOwner_ownerOf g; subst u
  obtain ⟨_, u, g, h⟩ := bind_ok h
  obtain ⟨e, position⟩ := requireOwner_ownerOf g; subst u
  obtain ⟨_, u, g, h⟩ := bind_ok h
  rw [dataLen_apply] at g; cases g
  obtain ⟨_, u, g, h⟩ := bind_ok h
  obtain ⟨len, e⟩ := require_ok g; subst u
  obtain ⟨_, u, g, h⟩ := bind_ok h
  obtain ⟨e, key⟩ := requireKey_keyOf g; subst u
  obtain ⟨_, u, g, h⟩ := bind_ok h
  obtain ⟨e, mint⟩ := requireKey_keyOf g; subst u
  obtain ⟨_, u, g, h⟩ := bind_ok h
  rw [load64_apply] at g; cases g
  obtain ⟨_, u, g, h⟩ := bind_ok h
  rw [load64_apply] at g; cases g
  obtain ⟨_, u, g, h⟩ := bind_ok h
  rw [load64_apply] at g; cases g
  obtain ⟨_, u, g, h⟩ := bind_ok h
  rw [load64_apply] at g; cases g
  obtain ⟨_, u, g, h⟩ := bind_ok h
  rw [load64_apply] at g; cases g
  obtain ⟨_, u, g, h⟩ := bind_ok h
  rw [load64_apply] at g; cases g
  obtain ⟨_, u, g, h⟩ := bind_ok h
  obtain ⟨vest, e⟩ := require_ok g; subst u
  obtain ⟨_, u, g, h⟩ := bind_ok h
  rw [load8_apply] at g; cases g
  simp only [beq_iff_eq] at h
  split at h <;> obtain ⟨_, u, g, h⟩ := bind_ok h <;> obtain ⟨mode,e⟩ := require_ok g <;> subst u
  all_goals
    obtain ⟨_, u, g, h⟩ := bind_ok h
    obtain ⟨e, owner⟩ := requireOwner_ownerOf g; subst u
    obtain ⟨_, u, g, h⟩ := bind_ok h
    rw [dataLen_apply] at g; cases g
    obtain ⟨_, u, g, h⟩ := bind_ok h
    obtain ⟨size, e⟩ := require_ok g; subst u
    obtain ⟨_, u, g, h⟩ := bind_ok h
    obtain ⟨e, auth⟩ := requireKey_keyOf g; subst u
    obtain ⟨_, u, g, h⟩ := bind_ok h
    rw [readDataU64_apply] at g; cases g
    obtain ⟨_, u, g, h⟩ := bind_ok h
    obtain ⟨zero, e⟩ := require_ok g; subst u
    obtain ⟨_, u, g, h⟩ := bind_ok h
    obtain ⟨e, prog⟩ := requireOwner_ownerOf g; subst u
    obtain ⟨_, u, g, h⟩ := bind_ok h
    rw [dataLen_apply] at g; cases g
    obtain ⟨_, u, g, h⟩ := bind_ok h
    obtain ⟨outlen, e⟩ := require_ok g; subst u
    obtain ⟨_, u, g, h⟩ := bind_ok h
    obtain ⟨e, nft⟩ := requireKey_keyOf g; subst u
    obtain ⟨_, u, g, h⟩ := bind_ok h
    obtain ⟨e, dest⟩ := checkOwnedBy_ok g; subst u
    obtain ⟨_, u, g, h⟩ := bind_ok h
    rw [readDataU64_apply] at g; cases g
    obtain ⟨one,e⟩ := require_ok h
    simp only [Bool.and_eq_true, beq_iff_eq] at vest one zero
    refine ⟨e,pool,position,key.symm,mint.symm,?_,?_,auth.symm,?_,prog,?_,dest,?_⟩
    · simp [nonzeroAt,vest.1,vest.2]
    · simp [nonzeroAt, *] at mode ⊢ <;> exact mode
    · simp [tokenAmount,FairPresale.word,zero]
    · simpa [tokenMint,keyAt,AccountView.dataPtr] using nft.symm
    · simp [tokenAmount,FairPresale.word,one]

end LeanLaunch.Proofs.Fin
