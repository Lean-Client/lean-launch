import LeanLaunch.Proofs.Quote

/-!
# Metadata-only Token-2022 quote checks

Source-level postconditions of the extension parser, account validation
and fee controls. The parser's accepted entries have bounded lengths and
only the metadata pointer or token metadata tags. No execution, issuer
behavior, PDA derivation, extension semantics or metadata content is proved.
-/

open LeanSVM Kit LeanSVM.CPI LeanSVM.Math FairPresale
namespace LeanLaunch.Proofs.Quote2022

variable {s t : SvmState} {a b m vault launch : AccountView} {u : Unit} {id d : Ptr}
variable {len off next : UInt64} {tag : UInt16}

/-- A successful entry read returns the actual TLV tag, validates the
length against the remaining account bytes, and allows only types 18 and 19. -/
theorem entry_ok (h0 : LeanLaunch.Quote2022.entry m len off s = .ok (next,tag) t) :
    t = s ∧ tag = s.readU16 (m.dataPtr + off) ∧
    (tag = 18 ∧ (s.readU16 (m.dataPtr + (off + 2))).toUInt64 = 64 ∨
     tag = 19 ∧ (s.readU16 (m.dataPtr + (off + 2))).toUInt64 ≥ 80) ∧
    next = off + 4 + (s.readU16 (m.dataPtr + (off + 2))).toUInt64 ∧
    off.toNat + 4 ≤ next.toNat ∧ next.toNat ≤ len.toNat := by
  unfold LeanLaunch.Quote2022.entry at h0
  obtain ⟨_, _, step1, h1⟩ := bind_ok h0
  obtain ⟨header, rfl⟩ := require_ok step1
  obtain ⟨_, _, step2, h2⟩ := bind_ok h1
  cases step2
  obtain ⟨_, _, step3, h3⟩ := bind_ok h2
  cases step3
  obtain ⟨_, _, step4, h4⟩ := bind_ok h3
  obtain ⟨body, rfl⟩ := require_ok step4
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at header body
  have bound := body.1
  have tags := body.2
  have fit := UInt64.le_iff_toNat_le.mp bound
  have hdr := UInt64.le_iff_toNat_le.mp header.2
  rw [UInt64.toNat_sub_of_le _ _ header.2, UInt64.toNat_sub_of_le _ _ header.1] at fit
  rw [UInt64.toNat_sub_of_le _ _ header.1] at hdr
  have safe : ∀ v : UInt64, v.toNat ≤ len.toNat - off.toNat - 4 →
      off.toNat + 4 ≤ (off + 4 + v).toNat ∧ (off + 4 + v).toNat ≤ len.toNat := by
    intro v hv
    have bound := len.toNat_lt
    change 4 ≤ _ at hdr
    have fitA : off.toNat + 4 < UInt64.size := by unfold UInt64.size; omega
    have fitB : off.toNat + 4 + v.toNat < UInt64.size := by unfold UInt64.size; omega
    have four : (4 : UInt64).toNat = 4 := rfl
    simp only [UInt64.toNat_add, four, Nat.mod_eq_of_lt fitA, Nat.mod_eq_of_lt fitB]
    omega
  have limits := safe _ fit
  split at h4
  · obtain ⟨_, _, step5, h5⟩ := bind_ok h4
    obtain ⟨-, rfl⟩ := requireKey_ok step5
    obtain ⟨eq, st⟩ := pure_ok h5
    cases eq
    exact ⟨st, rfl, tags, rfl, limits⟩
  · obtain ⟨eq, st⟩ := pure_ok h4
    cases eq
    exact ⟨st, rfl, tags, rfl, limits⟩

/-- The only accepted account extension is ImmutableOwner (7, length 0). -/
theorem token_ok (h0 : LeanLaunch.Quote2022.token a m s = .ok u t) :
    t = s ∧ ownerOf s a = ownerOf s m ∧
    (dataLen s a = 165 ∨ (dataLen s a = 170 ∧ byte s a 165 = 2 ∧ word32 s a 166 = 7)) ∧
    bytesAt s.mem a.dataPtr 32 = keyOf s m ∧ byte s a 108 = 1 ∧ word32 s a 109 = 0 := by
  unfold LeanLaunch.Quote2022.token at h0
  obtain ⟨_, s1, step1, h1⟩ := bind_ok h0
  obtain ⟨same1, owner⟩ := requireOwner_ownerOf step1
  subst s1
  obtain ⟨size, s2, step2, h2⟩ := bind_ok h1
  obtain ⟨same2, length⟩ := dataLen_ok step2
  subst s2
  have layout : dataLen s a = 165 ∨ (dataLen s a = 170 ∧ byte s a 165 = 2 ∧ word32 s a 166 = 7) := by
    split at h2
    · obtain ⟨_, _, c1, f1⟩ := bind_ok h2
      obtain ⟨sz, rfl⟩ := require_ok c1
      obtain ⟨_, _, c2, f2⟩ := bind_ok f1
      obtain ⟨rfl, marker⟩ := readDataU8_byte c2
      obtain ⟨_, _, c3, f3⟩ := bind_ok f2
      obtain ⟨rfl, extension⟩ := readDataU32_word32 c3
      obtain ⟨_, _, c4, -⟩ := bind_ok f3
      have valid := (require_ok c4).1
      simp only [Bool.and_eq_true, beq_iff_eq] at valid sz
      exact Or.inr ⟨by rw [← length, sz]; rfl, marker.symm.trans valid.1, by rw [← extension, valid.2]; rfl⟩
    · rename_i plain
      simp at plain
      exact Or.inl (by rw [← length, plain]; rfl)
  split at h2
  · obtain ⟨_, _, c1, f1⟩ := bind_ok h2
    obtain ⟨-, rfl⟩ := require_ok c1
    obtain ⟨_, _, c2, f2⟩ := bind_ok f1
    obtain ⟨rfl, -⟩ := readDataU8_byte c2
    obtain ⟨_, _, c3, f3⟩ := bind_ok f2
    obtain ⟨rfl, -⟩ := readDataU32_word32 c3
    obtain ⟨_, _, c4, f4⟩ := bind_ok f3
    obtain ⟨-, rfl⟩ := require_ok c4
    obtain ⟨_, _, step4, h4⟩ := bind_ok f4
    obtain ⟨rfl, mint⟩ := requireKey_keyOf step4
    obtain ⟨_, _, step5, h5⟩ := bind_ok h4
    obtain ⟨rfl, st⟩ := readDataU8_byte step5
    obtain ⟨_, _, step6, h6⟩ := bind_ok h5
    obtain ⟨rfl, native⟩ := readDataU32_word32 step6
    obtain ⟨good, same⟩ := require_ok h6
    simp only [Bool.and_eq_true, beq_iff_eq] at good
    exact ⟨same, owner, layout, mint.symm, st.symm.trans good.1, by rw [← native, good.2]; rfl⟩

  · obtain ⟨_, _, step4, h4⟩ := bind_ok h2
    obtain ⟨rfl, mint⟩ := requireKey_keyOf step4
    obtain ⟨_, _, step5, h5⟩ := bind_ok h4
    obtain ⟨rfl, st⟩ := readDataU8_byte step5
    obtain ⟨_, _, step6, h6⟩ := bind_ok h5
    obtain ⟨rfl, native⟩ := readDataU32_word32 step6
    obtain ⟨good, same⟩ := require_ok h6
    simp only [Bool.and_eq_true, beq_iff_eq] at good
    exact ⟨same, owner, layout, mint.symm, st.symm.trans good.1, by rw [← native, good.2]; rfl⟩

/-- A validated transfer program has exactly Token-2022's program id and owns
the mint. This check is separate from the classic position NFT program. -/
theorem program_ok (h0 : LeanLaunch.Quote2022.program m a s = .ok u t) :
    t = s ∧ ownerOf s m = token2022ProgramId ∧ keyOf s a = token2022ProgramId := by
  unfold LeanLaunch.Quote2022.program at h0
  obtain ⟨_, s1, step1, h1⟩ := bind_ok h0
  obtain ⟨same1, owner⟩ := requireOwner_ownerOf step1
  subst s1
  obtain ⟨k, tk, step2, h2⟩ := bind_ok h1
  obtain ⟨kind, rfl⟩ := require_ok h2
  have eq := beq_iff_eq.mp kind
  subst k
  unfold tokenKind loadU64 at step2
  have step2 := load64_ok step2; have step2 := load64_ok step2
  have step2 := load64_ok step2; have step2 := load64_ok step2
  split at step2
  · cases step2
  · split at step2
    · rename_i _ ok
      simp only [Bool.and_eq_true, beq_iff_eq] at ok
      obtain ⟨⟨⟨w0,w1⟩,w2⟩,w3⟩ := ok
      have address : bytesAt s.mem a.keyPtr 32 = token2022ProgramId := by
        rw [← keyBytes_token2022]
        apply key_eq_bytes
        unfold Kit.key
        rw [UInt64.add_zero] at w0
        rw [w0,w1,w2,w3]
      exact ⟨(pure_ok step2).2, owner.trans address, address⟩
    · cases step2

/-- With either account layout, Token-2022 fees select both fixed owners.
The account mint and delegate exclusions hold independently of the amount. -/
theorem recipients_ok (h0 : LeanLaunch.Quote2022.recipients a b m s = .ok u t) :
    tokenOwner s a = keyBytes Keys.treasuryMain ∧ tokenOwner s b = keyBytes Keys.buybackMain ∧
    bytesAt s.mem a.dataPtr 32 = keyOf s m ∧ bytesAt s.mem b.dataPtr 32 = keyOf s m ∧
    Custodial s a ∧ Custodial s b := by
  unfold LeanLaunch.Quote2022.recipients at h0
  obtain ⟨_, _, step1, h1⟩ := bind_ok h0
  obtain ⟨rfl, -, -, ma, -⟩ := token_ok step1
  obtain ⟨_, _, step2, h2⟩ := bind_ok h1
  obtain ⟨rfl, -, -, mb, -⟩ := token_ok step2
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

end LeanLaunch.Proofs.Quote2022
