import LeanLaunch.Quote
import LeanLaunch.Proofs.Instant
import LeanLaunch.Proofs.Ix.Claims
import Kit.Math

/-!
# Raw SPL quote and fee bindings

These are postconditions of the source checks in LeanLaunch.Quote. They
describe the supplied account bytes at the point of checking, independently
of the quote's name or displayed price. They do not prove dispatcher
coverage, the PDA derivation, account history, behavior of SPL Token or
other programs, bytecode equivalence or future transfers. In particular,
issuers can retain mint and freeze authority.
-/

open LeanSVM Kit LeanSVM.CPI LeanSVM.Math FairPresale
namespace LeanLaunch.Proofs.Quote

variable {s t : SvmState} {a b m vault launch : AccountView} {u : Unit} {id d : Ptr}

/-- A mint guard accepts an initialized legacy SPL Mint. -/
theorem mint_ok (h0 : LeanLaunch.Quote.mint m s = .ok u t) :
    t = s ∧ ownerOf s m = tokenProgramId ∧ dataLen s m = 82 ∧ byte s m 45 = 1 ∧
    Kit.key s m.keyPtr ≠ Keys.nativeMint := by
  unfold LeanLaunch.Quote.mint at h0
  obtain ⟨k, _, step1, h1⟩ := bind_ok h0
  obtain ⟨rfl, -, spl⟩ := tokenKind_ok step1
  obtain ⟨size, _, step2, h2⟩ := bind_ok h1
  obtain ⟨rfl, len⟩ := dataLen_ok step2
  obtain ⟨_, _, step3, h3⟩ := bind_ok h2
  obtain ⟨layout, rfl⟩ := require_ok step3
  simp only [Bool.and_eq_true, beq_iff_eq] at layout
  obtain ⟨init, _, step4, h4⟩ := bind_ok h3
  obtain ⟨rfl, st⟩ := readDataU8_byte step4
  obtain ⟨_, _, step5, h5⟩ := bind_ok h4
  obtain ⟨rfl, -⟩ := readDataU32_word32 step5
  obtain ⟨_, _, step6, h6⟩ := bind_ok h5
  obtain ⟨rfl, -⟩ := readDataU32_word32 step6
  obtain ⟨_, _, step7, h7⟩ := bind_ok h6
  obtain ⟨rfl, eq⟩ := keyIs_ok step7
  obtain ⟨good, same⟩ := require_ok h7
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at good
  exact ⟨same, spl layout.1, by rw [← len, layout.2]; rfl, st.symm.trans good.1.1.1,
    fun w => Bool.false_ne_true (good.2.symm.trans (eq.mpr w))⟩

/-- Both the token account and its mint are owned by the same program.
The account's stored mint matches all 32 bytes of the supplied key. -/
theorem token_ok (h0 : LeanLaunch.Quote.token a m s = .ok u t) :
    t = s ∧ ownerOf s a = ownerOf s m ∧ dataLen s a = 165 ∧
    bytesAt s.mem a.dataPtr 32 = keyOf s m ∧ byte s a 108 = 1 ∧ word32 s a 109 = 0 := by
  unfold LeanLaunch.Quote.token at h0
  obtain ⟨_, _, step1, h1⟩ := bind_ok h0
  obtain ⟨rfl, owner⟩ := requireOwner_ownerOf step1
  obtain ⟨size, _, step2, h2⟩ := bind_ok h1
  obtain ⟨rfl, len⟩ := dataLen_ok step2
  obtain ⟨_, _, step3, h3⟩ := bind_ok h2
  obtain ⟨layout, rfl⟩ := require_ok step3
  obtain ⟨_, _, step4, h4⟩ := bind_ok h3
  obtain ⟨rfl, mint⟩ := requireKey_keyOf step4
  obtain ⟨_, _, step5, h5⟩ := bind_ok h4
  obtain ⟨rfl, st⟩ := readDataU8_byte step5
  obtain ⟨_, _, step6, h6⟩ := bind_ok h5
  obtain ⟨rfl, native⟩ := readDataU32_word32 step6
  obtain ⟨good, same⟩ := require_ok h6
  simp only [Bool.and_eq_true, beq_iff_eq] at good layout
  exact ⟨same, owner, by rw [← len, layout]; rfl, mint.symm, st.symm.trans good.1, by rw [← native, good.2]; rfl⟩

/-- No delegate and no separate close authority. -/
theorem exclusive_ok (h0 : LeanLaunch.Quote.exclusive a s = .ok u t) : t = s ∧ Custodial s a := by
  unfold LeanLaunch.Quote.exclusive at h0
  obtain ⟨_, _, step1, h1⟩ := bind_ok h0
  obtain ⟨rfl, x⟩ := readDataU32_word32 step1
  obtain ⟨_, _, step2, h2⟩ := bind_ok h1
  obtain ⟨rfl, y⟩ := readDataU32_word32 step2
  obtain ⟨good, same⟩ := require_ok h2
  simp only [Bool.and_eq_true, beq_iff_eq] at good
  exact ⟨same, by rw [← x, good.1]; rfl, by rw [← y, good.2]; rfl⟩

/-- The two recipients' owner fields are the pinned keys, the mints are the
same, and neither recipient has a delegate or separate close authority. -/
theorem recipients_ok (h0 : LeanLaunch.Quote.recipients a b m s = .ok u t) :
    tokenOwner s a = keyBytes Keys.treasuryMain ∧ tokenOwner s b = keyBytes Keys.buybackMain ∧
    bytesAt s.mem a.dataPtr 32 = keyOf s m ∧ bytesAt s.mem b.dataPtr 32 = keyOf s m ∧
    Custodial s a ∧ Custodial s b := by
  unfold LeanLaunch.Quote.recipients at h0
  obtain ⟨_, _, step1, h1⟩ := bind_ok h0
  obtain ⟨rfl, -, -, ma, -⟩ := token_ok step1
  obtain ⟨_, _, step2, h2⟩ := bind_ok h1
  obtain ⟨rfl, -, -, mb, -⟩ := token_ok step2
  obtain ⟨_, _, step3, h3⟩ := bind_ok h2
  obtain ⟨rfl, ca⟩ := exclusive_ok step3
  obtain ⟨_, _, step4, h4⟩ := bind_ok h3
  obtain ⟨rfl, cb⟩ := exclusive_ok step4
  obtain ⟨_, _, step5, h5⟩ := bind_ok h4
  obtain ⟨rfl, ka⟩ := keyIs_ok step5
  obtain ⟨_, _, step6, h6⟩ := bind_ok h5
  obtain ⟨rfl, kb⟩ := keyIs_ok step6
  obtain ⟨_, _, step7, -⟩ := bind_ok h6
  have owners := (require_ok step7).1
  simp only [Bool.and_eq_true] at owners
  exact ⟨key_eq_bytes (ka.mp owners.1), key_eq_bytes (kb.mp owners.2), ma, mb, ca, cb⟩

private theorem check_read (h0 : checkLaunch launch id s = .ok u t) : t = s := by
  unfold checkLaunch at h0
  obtain ⟨_, _, step1, h1⟩ := bind_ok h0
  obtain ⟨-, rfl⟩ := requireWritable_ok step1
  obtain ⟨_, _, step2, h2⟩ := bind_ok h1
  obtain ⟨-, rfl⟩ := requireOwner_ok step2
  obtain ⟨_, _, step3, h3⟩ := bind_ok h2
  obtain ⟨rfl, -⟩ := dataLen_ok step3
  obtain ⟨_, _, step4, h4⟩ := bind_ok h3
  obtain ⟨-, rfl⟩ := require_ok step4
  obtain ⟨_, _, step5, h5⟩ := bind_ok h4
  obtain ⟨rfl, -⟩ := readDataU64_word step5
  exact (require_ok h5).2

/-- A successful binding links the recorded vault address to the full mint
address and the stored decimals. The mint differs from the offered token. -/
theorem bound_ok (h0 : LeanLaunch.Quote.bound launch vault m id s = .ok u t) :
    keyOf s vault = keyAt s launch lQVault ∧ ownerOf s vault = tokenProgramId ∧
    bytesAt s.mem vault.dataPtr 32 = keyOf s m ∧ Custodial s vault ∧
    keyOf s m ≠ keyAt s launch lMint ∧ byte s m 44 = byte s launch lQDec := by
  unfold LeanLaunch.Quote.bound at h0
  obtain ⟨_, _, step1, h1⟩ := bind_ok h0
  have same := check_read step1
  rw [same] at h1
  obtain ⟨_, _, step2, h2⟩ := bind_ok h1
  unfold requireQuote at step2
  obtain ⟨_, _, r, step2⟩ := bind_ok step2
  obtain ⟨rfl, -⟩ := load8_data r
  obtain ⟨-, rfl⟩ := require_ok step2
  obtain ⟨_, _, step3, h3⟩ := bind_ok h2
  obtain ⟨rfl, vk⟩ := requireKey_keyOf step3
  obtain ⟨_, _, step4, h4⟩ := bind_ok h3
  obtain ⟨rfl, program, -⟩ := mint_ok step4
  obtain ⟨_, _, step5, h5⟩ := bind_ok h4
  obtain ⟨rfl, owner, -, mk, -⟩ := token_ok step5
  obtain ⟨_, _, step6, h6⟩ := bind_ok h5
  obtain ⟨rfl, cust⟩ := exclusive_ok step6
  obtain ⟨_, _, step7, h7⟩ := bind_ok h6
  rw [pubkeyEq_eq] at step7
  cases step7
  obtain ⟨_, _, step8, h8⟩ := bind_ok h7
  obtain ⟨rfl, dec⟩ := readDataU8_byte step8
  obtain ⟨_, _, step9, h9⟩ := bind_ok h8
  obtain ⟨rfl, qdec⟩ := load8_data step9
  obtain ⟨_, _, step10, -⟩ := bind_ok h9
  have good := (require_ok step10).1
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at good
  exact ⟨vk, owner.trans program, mk, cust, fun eq => good.1 (key_eq_iff.mpr eq),
    dec.symm.trans (good.2.trans qdec)⟩

/-- Between successful checks, if the vault keeps its mint and the launch
keeps the recorded decimal count, the next supplied quote mint and its
decimals must match the earlier ones. This states both history assumptions
explicitly. Each call can use a different account layout in memory. -/
theorem no_substitution {s' t' : SvmState} {u' : Unit} {launch' vault' m' : AccountView} {id' : Ptr}
    (old : LeanLaunch.Quote.bound launch vault m id s = .ok u t)
    (new : LeanLaunch.Quote.bound launch' vault' m' id' s' = .ok u' t')
    (mintUnchanged : bytesAt s.mem vault.dataPtr 32 = bytesAt s'.mem vault'.dataPtr 32)
    (scaleUnchanged : byte s launch lQDec = byte s' launch' lQDec) :
    keyOf s m = keyOf s' m' ∧ byte s m 44 = byte s' m' 44 := by
  obtain ⟨-, -, a, -, -, x⟩ := bound_ok old
  obtain ⟨-, -, b, -, -, y⟩ := bound_ok new
  exact ⟨a.symm.trans (mintUnchanged.trans b), x.trans (scaleUnchanged.trans y.symm)⟩

/-- With the eight bytes of stack required by mulDiv64, the conservative
floor on the soft cap uses the unbounded product, even for large raises. -/
theorem liquidity_ok {venue : UInt8} {usdc : Bool}
    (stack : 8 ≤ s.stackSp.toNat)
    (h0 : LeanLaunch.Quote.liquidity d venue usdc s = .ok u t) :
    (if venue = 5 then 900000 else 100) ≤
      (s.readU64 (d+lSoft)).toNat * (s.readU64 (d+lPoolBps)).toNat / 10000 := by
  unfold LeanLaunch.Quote.liquidity at h0
  simp only [loadU64] at h0
  have h1 := load64_ok h0
  have h2 := load64_ok h1
  obtain ⟨q, _, step3, h3⟩ := bind_ok h2
  obtain ⟨-, eq, -⟩ := mulDiv64_ok 8 stack (by decide) step3
  obtain ⟨_, _, step4, -⟩ := bind_ok h3
  have floor := UInt64.le_iff_toNat_le.mp (of_decide_eq_true (require_ok step4).1)
  rw [eq] at floor
  simp only [beq_iff_eq] at floor
  split at floor <;> rename_i hv <;> simp only [hv, ↓reduceIte] <;> exact floor

/-- Given the standard input layout, a successful branch decision uses the
finalized launch and its contributor's actual receipt. It selects a sold-only
claim exactly when that receipt's rounded quote excess equals zero. -/
theorem claimRoute_ok {pid : Key} {accounts : List AccountView} {ix size : UInt64}
    {receipt owner dest sold tp : AccountView} {amount : UInt64} {zero : Bool}
    (layout : Laid s pid accounts ix size id)
    (h : LeanLaunch.Quote.claimRoute launch receipt owner dest vault sold tp id s = .ok (amount,zero) t) :
    Finalized adapter s launch ∧ ReceiptOf adapter pid s launch receipt ∧
    keyAt s receipt rOwner = keyOf s owner ∧ tokenOwner s dest = keyOf s owner ∧
    tokenMint s dest = keyAt s launch lMint ∧ keyOf s vault = keyAt s launch lVault ∧
    amount.toNat = tokensFor (word s receipt rAmount) (word s launch lPresale) (raisedOf adapter s launch) ∧
    (zero = true ↔ backFor (word s receipt rAmount) (raisedOf adapter s launch) (usedRec adapter s launch) = 0) := by
  unfold LeanLaunch.Quote.claimRoute at h
  obtain ⟨⟨tok, back⟩, _, checked, ret⟩ := bind_ok h
  have cc := Claims.claimChecks_ok layout checked
  obtain ⟨eq, -⟩ := pure_ok ret
  cases eq
  refine ⟨cc.fin, cc.receipt, cc.owner, cc.dest, cc.destMint, cc.vault, cc.tok, ?_⟩
  rw [← cc.back, beq_iff_eq]
  exact ⟨fun h => by rw [h]; rfl, fun h => UInt64.toNat_inj.mp h⟩

end LeanLaunch.Proofs.Quote
