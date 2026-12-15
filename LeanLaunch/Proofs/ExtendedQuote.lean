import LeanLaunch.ExtendedQuote
import LeanLaunch.Proofs.Quote2022
import LeanLaunch.Proofs.Ix.AnnounceA

/-!
# Token-2022 quote guard and accounting proofs

Successful source checks only. These lemmas do not model CPI execution,
hook behavior, issuer decisions, metadata, liveness, runtime account
serialization, or compiled bytecode. The amounts below are raw units.
-/

open LeanSVM Kit LeanSVM.CPI LeanSVM.Math FairPresale LeanLaunch.ExtendedQuote
namespace LeanLaunch.Proofs.ExtendedQuote

variable {s t : SvmState} {a b m vault launch : AccountView} {u : Unit} {id : Ptr}
variable {before after total0 total1 amount floor net : UInt64}

/-- A checked destination credit is exactly the spendable balance change.
The gross change includes withheld fees. Neither subtraction wraps. -/
theorem received_ok (h : received before after total0 total1 amount floor s = .ok net t) :
    t = s ∧ total1.toNat = total0.toNat + amount.toNat ∧
    after.toNat = before.toNat + net.toNat ∧ floor.toNat ≤ net.toNat ∧ net.toNat ≤ amount.toNat := by
  unfold received at h
  obtain ⟨_, _, h1, hA⟩ := bind_ok h
  obtain ⟨a, rfl⟩ := require_ok h1
  obtain ⟨_, _, h2, hB⟩ := bind_ok hA
  obtain ⟨b, rfl⟩ := require_ok h2
  obtain ⟨rfl, rfl⟩ := pure_ok hB
  simp only [rose, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at a b
  have gross := congrArg UInt64.toNat a.1.2
  rw [UInt64.toNat_sub_of_le _ _ a.1.1] at gross
  refine ⟨rfl, ?_, ?_, UInt64.le_iff_toNat_le.mp b.1, UInt64.le_iff_toNat_le.mp b.2⟩
  · have nondecreasing := UInt64.le_iff_toNat_le.mp a.1.1
    omega
  · rw [UInt64.toNat_sub_of_le _ _ a.2]
    have nondecreasing := UInt64.le_iff_toNat_le.mp a.2
    omega

/-- A positive minimum never allows a fully withheld payment. -/
theorem positive_credit (h : received before after total0 total1 amount floor s = .ok net t)
    (pos : 0 < floor.toNat) : 0 < net.toNat ∧ before.toNat < after.toNat := by
  obtain ⟨-, -, eq, le, -⟩ := received_ok h
  omega

/-- If the totals are spendable plus withheld amounts, the full payment
partitions into spendable credit plus additional withheld fees. -/
theorem fee_conservation (h : received before after total0 total1 amount floor s = .ok net t)
    {w0 w1 : Nat} (old : total0.toNat = before.toNat + w0)
    (new : total1.toNat = after.toNat + w1) :
    w0 ≤ w1 ∧ amount.toNat = net.toNat + (w1 - w0) := by
  obtain ⟨-, gross, eq, -, le⟩ := received_ok h
  omega

/-- The code's extension type and length predicate is a closed list. -/
theorem mintTag_ok {tag : UInt16} {size : UInt64} (h : mintTag tag size = true) :
    (tag = 1 ∧ size = 108) ∨ (tag = 14 ∧ size = 64) ∨ (tag = 18 ∧ size = 64) ∨
      (tag = 19 ∧ 80 ≤ size) := by
  simpa only [mintTag, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, or_assoc] using h

theorem accountTag_ok {tag : UInt16} {size : UInt64} (h : accountTag tag size = true) :
    (tag = 2 ∧ size = 8) ∨ (tag = 7 ∧ size = 0) ∨ (tag = 15 ∧ size = 1) := by
  simpa only [accountTag, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc] using h

/-- Neither mint close authority nor permanent delegate passes the predicate. -/
theorem no_mint_close_or_delegate {tag : UInt16} {size : UInt64} (h : mintTag tag size = true) :
    tag ≠ 3 ∧ tag ≠ 12 := by
  rcases mintTag_ok h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide

/-- Each validated group count is the actual byte read and at most eight. -/
theorem leg_ok {ix i count : UInt64} (h : leg ix i s = .ok count t) :
    t = s ∧ count = (s.readU8 (ix + i)).toUInt64 ∧ count.toNat ≤ 8 := by
  unfold leg at h
  obtain ⟨_, _, read, h⟩ := bind_ok h
  cases read
  obtain ⟨_, _, guard, h⟩ := bind_ok h
  obtain ⟨bounded, rfl⟩ := require_ok guard
  obtain ⟨rfl, rfl⟩ := pure_ok h
  exact ⟨rfl, rfl, UInt64.le_iff_toNat_le.mp (of_decide_eq_true bounded)⟩


private theorem complete_ro (d len off : UInt64) : ReadOnly (LeanLaunch.Quote2022.complete d len off) := by
  unfold LeanLaunch.Quote2022.complete
  ann_ro

private theorem extensions_ro (a : AccountView) (isMint : UInt8) (len off seen fuel : UInt64) :
    ReadOnly (extensions a isMint len off seen fuel) := by
  rw [extensions]
  dsimp only
  refine Ann.ro_bind (complete_ro _ _ _) fun _ => ?_
  split
  · exact Ann.ro_pure _
  split
  · exact fun _ _ _ h => by cases h
  ann_ro
  all_goals ann_ro
  all_goals exact extensions_ro _ _ _ _ _ _
termination_by fuel.toNat
decreasing_by
  all_goals
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hpos : 0 < fuel.toNat := by
      have hne : fuel.toNat ≠ 0 := fun hz => by
        have hz' : fuel = 0 := UInt64.toNat_inj.mp (by rw [hz]; rfl)
        contradiction
      omega
    change (fuel - 1).toNat < fuel.toNat
    rw [UInt64.toNat_sub_of_le, h1]
    · omega
    · exact UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)


private theorem mint_ro (m : AccountView) : ReadOnly (LeanLaunch.ExtendedQuote.mint m) := by
  unfold LeanLaunch.ExtendedQuote.mint
  refine Ann.ro_bind (fun _ _ _ h => (dataLen_ok h).1) fun _ => ?_
  refine Ann.ro_bind (Ann.tokenKind_ro _) fun _ => ?_
  ann_ro2
  all_goals first | exact extensions_ro _ _ _ _ _ _ | ann_ro2

private theorem kind_two {p : Ptr} (h : tokenKind p s = .ok 2 t) :
    bytesAt s.mem p 32 = token2022ProgramId := by
  unfold tokenKind loadU64 at h
  have h := load64_ok h; have h := load64_ok h
  have h := load64_ok h; have h := load64_ok h
  split at h
  · cases h
  split at h
  · rename_i _ ok
    simp only [Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨⟨w0,w1⟩,w2⟩,w3⟩ := ok
    rw [← keyBytes_token2022]
    apply key_eq_bytes
    unfold Kit.key
    rw [UInt64.add_zero] at w0
    rw [w0,w1,w2,w3]
  · cases h

/-- A successful quote mint check requires an initialized Token-2022 mint. -/
theorem mint_ok (h : LeanLaunch.ExtendedQuote.mint m s = .ok u t) :
    t = s ∧ ownerOf s m = token2022ProgramId ∧ byte s m 45 = 1 := by
  refine ⟨mint_ro m _ _ _ h, ?_⟩
  unfold LeanLaunch.ExtendedQuote.mint at h
  obtain ⟨_, _, read, h1⟩ := bind_ok h
  obtain ⟨rfl, _⟩ := dataLen_ok read
  obtain ⟨k, _, kind, h2⟩ := bind_ok h1
  obtain ⟨rfl, _⟩ := tokenKind_ok kind
  obtain ⟨_, _, chk, h3⟩ := bind_ok h2
  obtain ⟨kindCheck, rfl⟩ := require_ok chk
  simp only [Bool.and_eq_true, beq_iff_eq] at kindCheck
  have eq := kindCheck.1
  subst k
  refine ⟨kind_two kind, ?_⟩
  obtain ⟨_, _, init, h4⟩ := bind_ok h3
  obtain ⟨rfl, st⟩ := readDataU8_byte init
  obtain ⟨_, _, _, h5⟩ := bind_ok h4
  obtain ⟨_, _, _, h6⟩ := bind_ok h5
  obtain ⟨_, _, _, h7⟩ := bind_ok h6
  obtain ⟨_, _, _, h8⟩ := bind_ok h7
  obtain ⟨_, _, check, _⟩ := bind_ok h8
  have fields := (require_ok check).1
  simp only [Bool.and_eq_true, beq_iff_eq] at fields
  exact st.symm.trans fields.1.1.1.1

/-- Mint binding, initialization and native balance exclusion hold for
ordinary and extension-bearing token accounts. -/
theorem token_ok (h : LeanLaunch.ExtendedQuote.token a m s = .ok u t) :
    t = s ∧ ownerOf s a = ownerOf s m ∧ bytesAt s.mem a.dataPtr 32 = keyOf s m ∧
    byte s a 108 = 1 ∧ word32 s a 109 = 0 := by
  unfold LeanLaunch.ExtendedQuote.token at h
  obtain ⟨_, _, same, h1⟩ := bind_ok h
  obtain ⟨rfl, owner⟩ := requireOwner_ownerOf same
  obtain ⟨_, _, read, h2⟩ := bind_ok h1
  obtain ⟨rfl, _⟩ := dataLen_ok read
  split at h2
  · obtain ⟨_, _, c1, f1⟩ := bind_ok h2
    obtain ⟨-, rfl⟩ := require_ok c1
    obtain ⟨_, _, c2, f2⟩ := bind_ok f1
    obtain ⟨rfl, -⟩ := readDataU8_byte c2
    obtain ⟨_, _, c3, f3⟩ := bind_ok f2
    obtain ⟨-, rfl⟩ := require_ok c3
    obtain ⟨_, _, c4, f4⟩ := bind_ok f3
    rw [extensions_ro _ _ _ _ _ _ _ _ _ c4] at f4
    obtain ⟨_, _, step4, h4⟩ := bind_ok f4
    obtain ⟨rfl, mint⟩ := requireKey_keyOf step4
    obtain ⟨_, _, step5, h5⟩ := bind_ok h4
    obtain ⟨rfl, st⟩ := readDataU8_byte step5
    obtain ⟨_, _, step6, h6⟩ := bind_ok h5
    obtain ⟨rfl, native⟩ := readDataU32_word32 step6
    obtain ⟨good, same⟩ := require_ok h6
    simp only [Bool.and_eq_true, beq_iff_eq] at good
    exact ⟨same, owner, mint.symm, st.symm.trans good.1, by rw [← native, good.2]; rfl⟩
  · obtain ⟨_, _, step4, h4⟩ := bind_ok h2
    obtain ⟨rfl, mint⟩ := requireKey_keyOf step4
    obtain ⟨_, _, step5, h5⟩ := bind_ok h4
    obtain ⟨rfl, st⟩ := readDataU8_byte step5
    obtain ⟨_, _, step6, h6⟩ := bind_ok h5
    obtain ⟨rfl, native⟩ := readDataU32_word32 step6
    obtain ⟨good, same⟩ := require_ok h6
    simp only [Bool.and_eq_true, beq_iff_eq] at good
    exact ⟨same, owner, mint.symm, st.symm.trans good.1, by rw [← native, good.2]; rfl⟩

/-- With either account layout, Token-2022 fees select both fixed owners.
The account mint and delegate exclusions hold independently of the amount. -/
theorem recipients_ok (h0 : LeanLaunch.ExtendedQuote.recipients a b m s = .ok u t) :
    tokenOwner s a = keyBytes Keys.treasuryMain ∧ tokenOwner s b = keyBytes Keys.buybackMain ∧
    bytesAt s.mem a.dataPtr 32 = keyOf s m ∧ bytesAt s.mem b.dataPtr 32 = keyOf s m ∧
    Custodial s a ∧ Custodial s b := by
  unfold LeanLaunch.ExtendedQuote.recipients at h0
  obtain ⟨_, _, step1, h1⟩ := bind_ok h0
  obtain ⟨rfl, -, ma, -⟩ := token_ok step1
  obtain ⟨_, _, step2, h2⟩ := bind_ok h1
  obtain ⟨rfl, -, mb, -⟩ := token_ok step2
  obtain ⟨_, _, step3, h3⟩ := bind_ok h2
  obtain ⟨rfl, ca⟩ := Quote.exclusive_ok step3
  obtain ⟨_, _, step4, h4⟩ := bind_ok h3
  obtain ⟨rfl, cb⟩ := Quote.exclusive_ok step4
  obtain ⟨_, _, step5, h5⟩ := bind_ok h4
  obtain ⟨rfl, ka⟩ := keyIs_ok step5
  obtain ⟨_, _, step6, h6⟩ := bind_ok h5
  obtain ⟨rfl, kb⟩ := keyIs_ok step6
  have owners := (require_ok h6).1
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
theorem bound_ok (h0 : LeanLaunch.ExtendedQuote.bound launch vault m id s = .ok u t) :
    keyOf s vault = keyAt s launch lQVault ∧ ownerOf s vault = token2022ProgramId ∧
    bytesAt s.mem vault.dataPtr 32 = keyOf s m ∧ Custodial s vault ∧
    keyOf s m ≠ keyAt s launch lMint ∧ byte s m 44 = byte s launch lQDec := by
  unfold LeanLaunch.ExtendedQuote.bound at h0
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
  obtain ⟨rfl, owner, mk, -⟩ := token_ok step5
  obtain ⟨_, _, step6, h6⟩ := bind_ok h5
  obtain ⟨rfl, cust⟩ := Quote.exclusive_ok step6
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
    (old : LeanLaunch.ExtendedQuote.bound launch vault m id s = .ok u t)
    (new : LeanLaunch.ExtendedQuote.bound launch' vault' m' id' s' = .ok u' t')
    (mintUnchanged : bytesAt s.mem vault.dataPtr 32 = bytesAt s'.mem vault'.dataPtr 32)
    (scaleUnchanged : byte s launch lQDec = byte s' launch' lQDec) :
    keyOf s m = keyOf s' m' ∧ byte s m 44 = byte s' m' 44 := by
  obtain ⟨-, -, a, -, -, x⟩ := bound_ok old
  obtain ⟨-, -, b, -, -, y⟩ := bound_ok new
  exact ⟨a.symm.trans (mintUnchanged.trans b), x.trans (scaleUnchanged.trans y.symm)⟩


/-- Opting in requires both a set instruction bit and a signer, and the
sold destination must actually have gained spendable tokens. -/
theorem excessFloor_zero_iff (flags : UInt8) (signed : Bool) (old new : UInt64) :
    excessFloor flags signed old new = 0 ↔
      (flags &&& 0x80) ≠ 0 ∧ signed = true ∧ old < new := by
  simp [excessFloor, and_assoc]

/-- The measured excess check cannot accept a zero spendable gain by
default, even when the owner is the transaction's fee payer. -/
theorem zero_net_requires_opt_in {flags : UInt8} {signed : Bool} {old new : UInt64}
    (h : received before after total0 total1 amount (excessFloor flags signed old new) s = .ok 0 t) :
    (flags &&& 0x80) ≠ 0 ∧ signed = true ∧ old < new := by
  have le := (received_ok h).2.2.2.1
  apply (excessFloor_zero_iff flags signed old new).mp
  exact UInt64.toNat_inj.mp (Nat.le_zero.mp le)

end LeanLaunch.Proofs.ExtendedQuote
