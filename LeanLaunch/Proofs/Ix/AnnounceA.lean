import LeanLaunch.Proofs.Ix.AnnounceSlots

/-!
# Announce, step by step

Its checks on the machine before (`checkMint_ok`, `checkHeld_same`), the record it writes (`allocate_ok`,
`announceTerms_ok`, the stores), and what it measures after its two calls (`checkMint_ok`, `checkSealed_ok`).
-/

open LeanSVM Kit LeanSVM.CPI LeanSVM.Math LeanLaunch FairPresale

namespace LeanLaunch.Proofs.Ann

/-! ## Reading only -/

theorem ro_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β} (hm : ReadOnly m) (hf : ∀ a, ReadOnly (f a)) :
    ReadOnly (m >>= f) := fun s b s' h => by
  obtain ⟨a, s1, h1, h2⟩ := bind_ok h; rw [hm _ _ _ h1] at h2; exact hf a _ _ _ h2

theorem ro_ite {α : Type} {c : Prop} [Decidable c] {m n : SolanaM α} (hm : ReadOnly m) (hn : ReadOnly n) :
    ReadOnly (if c then m else n) := by split <;> assumption

theorem ro_pure {α : Type} (a : α) : ReadOnly (pure a : SolanaM α) := fun _ _ _ h => (pure_ok h).2
theorem ro_load8 (p : Ptr) : ReadOnly (rawLoadU8 p) := readOnly_rawLoadU8 p
theorem ro_load16 (p : Ptr) : ReadOnly (rawLoadU16 p) := fun _ _ _ h => by cases h; rfl
theorem ro_load32 (p : Ptr) : ReadOnly (rawLoadU32 p) := fun _ _ _ h => by cases h; rfl
theorem ro_load64 (p : Ptr) : ReadOnly (rawLoadU64 p) := readOnly_rawLoadU64 p
theorem ro_pubkeyEq (p q : Ptr) : ReadOnly (pubkeyEq p q) := fun _ _ _ h => by rw [pubkeyEq_eq] at h; cases h; rfl

/-- `ReadOnly` of a block of loads, checks and branches. -/
macro "ann_ro" : tactic => `(tactic| repeat (first
  | with_reducible exact ro_pure _ | with_reducible exact readOnly_require _ _
  | with_reducible exact ro_load8 _ | with_reducible exact ro_load16 _ | with_reducible exact ro_load32 _
  | with_reducible exact ro_load64 _ | with_reducible exact ro_pubkeyEq _ _
  | with_reducible exact requireKey_readOnly _ _ _ | with_reducible exact requireOwner_readOnly _ _ _
  | with_reducible exact requireSigner_readOnly _ _ | with_reducible exact requireWritable_readOnly _ _
  | with_reducible refine ro_bind ?_ fun _ => ?_ | with_reducible refine ro_ite ?_ ?_
  | (unfold AccountView.dataLen) | (unfold AccountView.readDataU8) | (unfold AccountView.readDataU32)
  | (unfold AccountView.readDataU64) | (unfold AccountView.isSigner) | (unfold AccountView.lamports)
  | (unfold loadU8) | (unfold loadU16) | (unfold loadU32) | (unfold loadU64)))

theorem checkHeld_same {a au : AccountView} {p m : Ptr} : ReadOnly (checkHeld a au p m) := by
  unfold checkHeld; dsimp only; ann_ro

theorem tokenKind_ro (p : Ptr) : ReadOnly (tokenKind p) := fun _ _ _ h => tokenKind_same h

theorem keyIs_ro (p : Ptr) (w : Keys.W) : ReadOnly (keyIs p w) := fun _ _ _ h => (keyIs_ok h).1

/-- `ReadOnly` of a block of loads, checks, key tests and branches. -/
macro "ann_ro2" : tactic => `(tactic| repeat (first
  | with_reducible exact ro_pure _ | with_reducible exact readOnly_require _ _
  | with_reducible exact ro_load8 _ | with_reducible exact ro_load16 _ | with_reducible exact ro_load32 _
  | with_reducible exact ro_load64 _ | with_reducible exact ro_pubkeyEq _ _ | with_reducible exact keyIs_ro _ _
  | with_reducible exact requireKey_readOnly _ _ _ | with_reducible exact requireOwner_readOnly _ _ _
  | with_reducible refine ro_bind ?_ fun _ => ?_ | with_reducible refine ro_ite ?_ ?_
  | (unfold AccountView.dataLen) | (unfold AccountView.readDataU8) | (unfold AccountView.readDataU32)
  | (unfold AccountView.readDataU64) | (unfold loadU8) | (unfold loadU16) | (unfold loadU32) | (unfold loadU64)))

/-- Announce's checks of the pool and LP terms (`poolTerms`, `dammTerms`) and of the CPMM fee tier
(`configShape`) read and change nothing. -/
theorem poolTerms_lp {ix : Ptr} {venue : UInt8} {s t : SvmState} {u : Unit}
    (h : poolTerms ix venue s = .ok u t) (cpmm : venue = 2) : s.mem (ix + 197) ≠ 2 := by
  subst venue
  unfold poolTerms at h
  have h := load8_ok h
  have h := load8_ok h
  obtain ⟨_, z, g, h⟩ := bind_ok h
  obtain ⟨_, e⟩ := require_ok g; subst z
  obtain ⟨_, _, g, _⟩ := bind_ok h
  have limit : s.readU8 (ix + 197) ≤ 1 := of_decide_eq_true (require_ok g).1
  intro e
  change s.readU8 (ix + 197) = 2 at e
  rw [e] at limit; exact absurd limit (by decide)

theorem poolTerms_ro (ix : Ptr) (venue : UInt8) : ReadOnly (poolTerms ix venue) := by
  unfold poolTerms dammTerms; dsimp only; ann_ro2

theorem configShape_ro (cfg : AccountView) (key : Ptr) : ReadOnly (configShape cfg key) := by
  unfold configShape; ann_ro2

/-- A statement `if c then m` on a read-only `m`, followed by the rest `k`. -/
theorem jp_ro {α : Type} {c : Prop} [Decidable c] {m : SolanaM Unit} {k : Unit → SolanaM α} (hm : ReadOnly m)
    {s s' : SvmState} {b : α} (h : (if c then m >>= k else k ()) s = .ok b s') : k () s = .ok b s' := by
  split at h
  · obtain ⟨u, s1, h1, h2⟩ := bind_ok h; rw [hm _ _ _ h1] at h2; exact h2
  · exact h

theorem load32_ok {β : Type} {p : Ptr} {f : UInt32 → SolanaM β} {s s' : SvmState} {b : β}
    (h : (rawLoadU32 p >>= f) s = .ok b s') : f (s.readU32 p) s = .ok b s' := h

/-! ## The token program's id and the mint -/


theorem load16_ok {β : Type} {p : Ptr} {f : UInt16 → SolanaM β} {s s' : SvmState} {b : β}
    (h : (rawLoadU16 p >>= f) s = .ok b s') : f (s.readU16 p) s = .ok b s' := h

theorem u16At_view (s : SvmState) (d o : UInt64) : u16At (fun i => s.mem (d + i)) o = s.readU16 (d + o) := by
  unfold u16At SvmState.readU16; simp only [UInt64.add_assoc]

theorem mintExts_ok {d : Ptr} {len : UInt64} {s s' : SvmState} {u : Unit} :
    ∀ (n : Nat) (off fuel : UInt64), fuel.toNat = n → mintExts d len off fuel s = .ok u s' →
      s' = s ∧ extsAllowed (fun i => s.mem (d + i)) len n off = true := by
  intro n
  induction n with
  | zero =>
    intro off fuel hf h
    have e : fuel = 0 := UInt64.toNat_inj.mp hf
    rw [mintExts] at h
    simp only [e, dite_true] at h
    cases h
  | succ n ih =>
    intro off fuel hf h
    have hne : fuel ≠ 0 := fun e => by rw [e] at hf; cases hf
    rw [mintExts] at h
    simp only [hne, dite_false] at h
    unfold extsAllowed
    split at h
    · rename_i hlt
      cases h
      exact ⟨rfl, by simp only [hlt, ite_true]⟩
    · rename_i hlt
      unfold loadU16 at h
      have h := load16_ok h
      simp only [hlt, ite_false, u16At_view]
      split at h
      · rename_i ht
        cases h
        exact ⟨rfl, by simp only [beq_iff_eq] at ht; simp only [ht, ite_true]⟩
      · rename_i ht
        obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨hr, hs⟩ := require_ok h1; rw [hs] at h
        have h := load16_ok h
        have hf' : (fuel - 1).toNat = n := by
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by show (1 : UInt64).toNat ≤ _; simp; omega))]
          simp; omega
        obtain ⟨e, hrec⟩ := ih _ _ hf' h
        refine ⟨e, ?_⟩
        have ht' : ¬ s.readU16 (d + off) = 0 := by simpa using ht
        simp only [ht', ite_false]
        rw [hr, hrec]; rfl

/-- What `checkMint` checks of the mint, in the standard's words; it changes nothing. -/
theorem checkMint_ok {tp m au : AccountView} {held : UInt8} {s s' : SvmState} {u : Unit}
    (h : checkMint tp m au held s = .ok u s') :
    s' = s ∧ MintBase s m ∧ ownerOf s m = keyOf s tp ∧
    (held = 0 → word32 s m 0 = 0) ∧ (held ≠ 0 → word32 s m 0 = 1 ∧ keyOf s au = keyAt s m 4) := by
  unfold checkMint at h
  obtain ⟨k, s1, h1, h⟩ := bind_ok h; obtain ⟨e, hk, -⟩ := tokenKind_ok h1; rw [e] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨c0, e⟩ := require_ok h1; rw [e] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨e, ho⟩ := requireOwner_ownerOf h1; rw [e] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨rfl, rfl⟩ := ok_inj h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨c1, e⟩ := require_ok h1; rw [e] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; rw [readDataU8_apply] at h1; obtain ⟨rfl, rfl⟩ := ok_inj h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨c2, e⟩ := require_ok h1; rw [e] at h
  dsimp only at h
  have tail : ∀ t : SvmState, (do
      let x ← m.readDataU32 46
      SolanaM.require (x == 0) E.badMint
      let l ← m.dataLen
      mintExts m.dataPtr l 166 8 : SolanaM Unit) s = .ok u t →
      t = s ∧ word32 s m 46 = 0 ∧ extsAllowed (fun i => s.mem (m + 88 + i)) (s.readU64 (m + 80)) 8 166 = true := by
    intro t h
    obtain ⟨_, s1, h1, h⟩ := bind_ok h; rw [readDataU32_apply] at h1; obtain ⟨rfl, rfl⟩ := ok_inj h1
    obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨c3, e⟩ := require_ok h1; rw [e] at h
    obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨rfl, rfl⟩ := ok_inj h1
    obtain ⟨e, hx⟩ := mintExts_ok 8 166 8 rfl h
    have c3' : s.readU32 (m + 88 + 46) = 0 := by simpa using c3
    exact ⟨e, by unfold word32; rw [c3']; rfl, hx⟩
  obtain ⟨ha1, ha2, e, h46, hx⟩ : (held = 0 → word32 s m 0 = 0) ∧
      (held ≠ 0 → word32 s m 0 = 1 ∧ keyOf s au = keyAt s m 4) ∧ s' = s ∧ word32 s m 46 = 0 ∧
      extsAllowed (fun i => s.mem (m + 88 + i)) (s.readU64 (m + 80)) 8 166 = true := by
    split at h
    · rename_i hz
      have hz : held = 0 := by simpa using hz
      obtain ⟨_, s2, h2, h3⟩ := bind_ok h; rw [readDataU32_apply] at h2; obtain ⟨rfl, rfl⟩ := ok_inj h2
      obtain ⟨_, s3, h4, h5⟩ := bind_ok h3; obtain ⟨c, e⟩ := require_ok h4; rw [e] at h5
      have c' : s.readU32 (m + 88 + 0) = 0 := by simpa using c
      obtain ⟨t1, t2, t3⟩ := tail _ h5
      exact ⟨fun _ => by unfold word32; rw [c']; rfl, fun hn => absurd hz hn, t1, t2, t3⟩
    · rename_i hz
      have hz : held ≠ 0 := by simpa using hz
      obtain ⟨_, s2, h2, h3⟩ := bind_ok h; rw [readDataU32_apply] at h2; obtain ⟨rfl, rfl⟩ := ok_inj h2
      obtain ⟨_, s3, h4, h5⟩ := bind_ok h3; obtain ⟨c, e⟩ := require_ok h4; rw [e] at h5
      obtain ⟨_, s4, h6, h7⟩ := bind_ok h5; obtain ⟨e, hk'⟩ := requireKeyAt_ok h6; rw [e] at h7
      have c' : s.readU32 (m + 88 + 0) = 1 := by simpa using c
      obtain ⟨t1, t2, t3⟩ := tail _ h7
      exact ⟨fun h => absurd h hz, fun _ => ⟨by unfold word32; rw [c']; rfl, hk'⟩, t1, t2, t3⟩
  have hk0 : k ≠ 0 := by simpa using c0
  have c1' : (82 : UInt64) ≤ s.readU64 (m + ABI.accDataLenOffset) := by simpa using c1
  have c2' : s.mem (m + 88 + 45) = 1 := by simpa using c2
  refine ⟨e, ⟨?_, UInt64.le_iff_toNat_le.mp c1', c2', h46, hx⟩, ho, ha1, ha2⟩
  rw [ho]; exact hk hk0

/-! ## Words written and read back -/

theorem rw64_other {t : SvmState} {a b v : UInt64} (h : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat)
    (ha : a.toNat + 8 ≤ 2 ^ 64) (hb : b.toNat + 8 ≤ 2 ^ 64) : (t.writeU64 a v).readU64 b = t.readU64 b :=
  readU64_congr fun k hk => mem_writeU64_outside' t a (b + k) v fun j hj e => by
    have := UInt64.lt_iff_toNat_lt.mp hk; simp at this
    have e' := congrArg UInt64.toNat e
    rw [toNat_add_small (by omega), toNat_add_small (by omega)] at e'; omega

theorem rw8_other {t : SvmState} {a b : UInt64} {v : UInt8} (h : a.toNat < b.toNat ∨ b.toNat + 8 ≤ a.toNat)
    (hb : b.toNat + 8 ≤ 2 ^ 64) : (t.writeU8 a v).readU64 b = t.readU64 b :=
  readU64_congr fun k hk => mem_writeU8_ne t a (b + k) v fun e => by
    have := UInt64.lt_iff_toNat_lt.mp hk; simp at this
    have e' := congrArg UInt64.toNat e
    rw [toNat_add_small (by omega)] at e'; omega

theorem m64_other {t : SvmState} {a x v : UInt64} (h : x.toNat < a.toNat ∨ a.toNat + 8 ≤ x.toNat)
    (ha : a.toNat + 8 ≤ 2 ^ 64) : (t.writeU64 a v).mem x = t.mem x :=
  mem_writeU64_outside' t a x v fun j hj e => by
    have e' := congrArg UInt64.toNat e
    rw [toNat_add_small (by omega)] at e'; omega

/-- A total of the record raised by `n`. -/
theorem add_field_ok {L : AccountView} {fo n : UInt64} {t t' : SvmState} {w : Unit}
    (fL : 0x400000000 ≤ L.toNat ∧ L.toNat + 2 ^ 24 < 2 ^ 64) (hfo : fo.toNat + 8 ≤ 744)
    (h : (rawLoadU64 (L + 88 + fo) >>= fun x => checkedAdd64 x n >>= fun v => rawStoreU64 (L + 88 + fo) v) t =
      .ok w t') :
    (t'.readU64 (L + 88 + fo)).toNat = (t.readU64 (L + 88 + fo)).toNat + n.toNat ∧
    (∀ o : UInt64, o.toNat + 8 ≤ 744 → (o.toNat + 8 ≤ fo.toNat ∨ fo.toNat + 8 ≤ o.toNat) →
      t'.readU64 (L + 88 + o) = t.readU64 (L + 88 + o)) ∧
    Only (InR (L.toNat + 88 + fo.toNat) 8) t t' ∧
    t'.cpiHandler = t.cpiHandler ∧ t'.unixTimestamp = t.unixTimestamp ∧ t'.stackSp = t.stackSp := by
  have h := load64_ok h
  obtain ⟨v, t1, h1, h⟩ := bind_ok h; obtain ⟨hv, -, e⟩ := checkedAdd64_ok h1; rw [e] at h
  unfold rawStoreU64 at h; obtain ⟨-, rfl⟩ := ok_inj h
  have fo' : ∀ o : UInt64, o.toNat + 8 ≤ 744 → (L + 88 + o).toNat = L.toNat + 88 + o.toNat := fun o ho => by
    rw [toNat_add_small, toNat_add_small] <;> simp <;> omega
  refine ⟨by rw [readU64_writeU64_same]; exact hv, fun o ho hd => ?_, ?_, rfl, rfl, rfl⟩
  · exact rw64_other (by rw [fo' _ hfo, fo' _ ho]; omega) (by rw [fo' _ hfo]; omega) (by rw [fo' _ ho]; omega)
  · exact Only.w64r (by rw [fo' _ hfo]; omega) fun x hx => by rw [fo' _ hfo] at hx; exact hx

/-- One entry of the allocation table: its kind and amount copied into the record, the amount added to its
kind's total. -/
theorem allocate_ok {L : AccountView} {ix i : UInt64} {u u' : SvmState} {w : Unit}
    (fL : 0x400000000 ≤ L.toNat ∧ L.toNat + 2 ^ 24 < 2 ^ 64) (hi : i.toNat < 6)
    (h : allocate (AccountView.dataPtr L) ix i u = .ok w u') :
    let K := u.mem (ix + (46 + 9 * i))
    let N := (u.readU64 (ix + (47 + 9 * i))).toNat
    u'.mem (L + 88 + (352 + 16 * i)) = K ∧ word u' L (352 + 16 * i + 8) = N ∧ K ≤ 4 ∧ (K = 0 → N = 0) ∧
    word u' L lPresale = word u L lPresale + (if K = 1 then N else 0) ∧
    word u' L lPool = word u L lPool + (if K = 2 then N else 0) ∧
    word u' L lTeamAmt = word u L lTeamAmt + (if K = 3 then N else 0) ∧
    word u' L lProtoTok = word u L lProtoTok + (if K = 4 then N else 0) ∧
    Only (fun x => InR (L.toNat + 88 + 352 + 16 * i.toNat) 16 x ∨ InR (L.toNat + 88 + 224) 24 x ∨
      InR (L.toNat + 88 + 456) 8 x) u u' ∧
    u'.cpiHandler = u.cpiHandler ∧ u'.unixTimestamp = u.unixTimestamp ∧ u'.stackSp = u.stackSp := by
  intro K N
  unfold allocate at h
  simp only [loadU8, loadU64, storeU8, storeU64, AccountView.dataPtr, ABI.accDataOffset, lTable] at h
  have h := load8_ok h
  have h := load64_ok h
  obtain ⟨_, u1, h1, h⟩ := bind_ok h; unfold rawStoreU8 at h1; obtain ⟨-, e1⟩ := ok_inj h1; subst e1
  obtain ⟨_, u2, h2, h⟩ := bind_ok h; unfold rawStoreU64 at h2; obtain ⟨-, e2⟩ := ok_inj h2; subst e2
  have i16 : (16 * i).toNat = 16 * i.toNat := by rw [UInt64.toNat_mul]; simp; omega
  have pk : (L + 88 + (352 + 16 * i)).toNat = L.toNat + 88 + 352 + 16 * i.toNat := by
    rw [toNat_add_small, toNat_add_small, toNat_add_small, i16] <;> simp [i16] <;> omega
  have pn : (L + 88 + (352 + 16 * i + 8)).toNat = L.toNat + 88 + 352 + 16 * i.toNat + 8 := by
    rw [toNat_add_small, toNat_add_small, toNat_add_small, toNat_add_small, i16] <;> simp [i16] <;> omega
  have fN : ∀ o : UInt64, o.toNat < 744 → (L + 88 + o).toNat = L.toNat + 88 + o.toNat := fun o ho => by
    rw [toNat_add_small, toNat_add_small] <;> simp <;> omega
  -- the two stores of the entry
  generalize hu2 : (u.writeU8 (L + 88 + (352 + 16 * i)) (u.readU8 (ix + (46 + 9 * i)))).writeU64 (L + 88 + (352 + 16 * i + 8))
    (u.readU64 (ix + (47 + 9 * i))) = u2 at h
  have k2 : u2.mem (L + 88 + (352 + 16 * i)) = K := by
    rw [← hu2, m64_other (by rw [pk, pn]; omega) (by rw [pn]; omega)]; exact mem_writeU8_self _ _ _
  have n2 : u2.readU64 (L + 88 + (352 + 16 * i + 8)) = u.readU64 (ix + (47 + 9 * i)) := by
    rw [← hu2]; exact readU64_writeU64_same _ _ _
  have f2 : ∀ o : UInt64, (o.toNat = 224 ∨ o.toNat = 232 ∨ o.toNat = 240 ∨ o.toNat = 456) →
      u2.readU64 (L + 88 + o) = u.readU64 (L + 88 + o) := fun o ho => by
    have e := fN o (by omega)
    rw [← hu2, rw64_other (by rw [pn, e]; omega) (by rw [pn]; omega) (by rw [e]; omega),
      rw8_other (by rw [pk, e]; omega) (by rw [e]; omega)]
  have o2 : Only (fun x => InR (L.toNat + 88 + 352 + 16 * i.toNat) 16 x ∨ InR (L.toNat + 88 + 224) 24 x ∨
      InR (L.toNat + 88 + 456) 8 x) u u2 := by
    rw [← hu2]; exact (Only.w8 (Or.inl ⟨by have := pk; omega, by have := pk; omega⟩)).trans
      (Only.w64r (by rw [pn]; omega) fun x hx => Or.inl (by unfold InR at hx ⊢; rw [pn] at hx; omega))
  have wd : ∀ (t : SvmState) (o : UInt64), word t L o = (t.readU64 (L + 88 + o)).toNat := fun _ _ => rfl
  split at h
  · rename_i hk
    obtain ⟨c, e⟩ := require_ok h; rw [e]
    have hK : K = 0 := by simp only [beq_iff_eq] at hk; exact hk
    have hN : N = 0 := by have : u.readU64 (ix + (47 + 9 * i)) = 0 := by simpa using c
                          show (u.readU64 _).toNat = 0; rw [this]; rfl
    simp only [hK, show (0 : UInt8) ≠ 1 by decide, show (0 : UInt8) ≠ 2 by decide, show (0 : UInt8) ≠ 3 by decide,
      show (0 : UInt8) ≠ 4 by decide, ite_false, Nat.add_zero]
    refine ⟨k2.trans hK, by rw [wd, n2], by decide, fun _ => hN, ?_, ?_, ?_, ?_, o2,
      by rw [← hu2]; rfl, by rw [← hu2]; rfl, by rw [← hu2]; rfl⟩ <;>
      rw [wd, wd, f2 _ (by decide)]
  · rename_i hk
    have hK0 : K ≠ 0 := by simp only [beq_iff_eq] at hk; exact hk
    obtain ⟨_, u3, h3, h⟩ := bind_ok h; obtain ⟨c, e⟩ := require_ok h3; rw [e] at h
    have hK4 : K ≤ 4 := by simp only [decide_eq_true_eq] at c; exact c
    have fin : ∀ fo : UInt64, (fo.toNat = 224 ∨ fo.toNat = 232 ∨ fo.toNat = 240 ∨ fo.toNat = 456) →
        (rawLoadU64 (L + 88 + fo) >>= fun x => checkedAdd64 x (u.readU64 (ix + (47 + 9 * i))) >>= fun v =>
          rawStoreU64 (L + 88 + fo) v) u2 = .ok w u' →
        u'.mem (L + 88 + (352 + 16 * i)) = K ∧ word u' L (352 + 16 * i + 8) = N ∧
        (∀ o : UInt64, (o.toNat = 224 ∨ o.toNat = 232 ∨ o.toNat = 240 ∨ o.toNat = 456) →
          word u' L o = word u L o + (if o = fo then N else 0)) ∧
        Only (fun x => InR (L.toNat + 88 + 352 + 16 * i.toNat) 16 x ∨ InR (L.toNat + 88 + 224) 24 x ∨
          InR (L.toNat + 88 + 456) 8 x) u u' ∧
        u'.cpiHandler = u.cpiHandler ∧ u'.unixTimestamp = u.unixTimestamp ∧ u'.stackSp = u.stackSp := by
      intro fo hfo h
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := add_field_ok fL (by omega) h
      have e := fN fo (by omega)
      refine ⟨?_, ?_, fun o ho => ?_, o2.trans (a3.mono fun x hx => by unfold InR at hx ⊢; omega), ?_, ?_, ?_⟩
      · rw [show u'.mem (L + 88 + (352 + 16 * i)) = u2.mem (L + 88 + (352 + 16 * i)) from
          a3 _ (by unfold InR; rw [pk]; omega)]; exact k2
      · show (u'.readU64 _).toNat = (u.readU64 (ix + (47 + 9 * i))).toNat
        rw [← n2]
        congr 1
        exact readU64_congr fun k hk => a3 _ (by
          have := UInt64.lt_iff_toNat_lt.mp hk; simp at this
          unfold InR; rw [toNat_add_small (by rw [pn]; omega), pn]; omega)
      · rw [wd, wd]
        by_cases eo : o = fo
        · subst eo; rw [if_pos rfl, a1, f2 _ ho]
        · rw [if_neg eo, Nat.add_zero, a2 o (by omega) (by
            have : o.toNat ≠ fo.toNat := fun h' => eo (UInt64.toNat_inj.mp h'); omega), f2 _ ho]
      · rw [a4, ← hu2]; rfl
      · rw [a5, ← hu2]; rfl
      · rw [a6, ← hu2]; rfl
    have hK' : K = 1 ∨ K = 2 ∨ K = 3 ∨ K = 4 := by
      have := UInt8.le_iff_toNat_le.mp hK4
      have h0 : K.toNat ≠ 0 := fun h' => hK0 (UInt8.toNat_inj.mp h')
      simp at this
      rcases (show K.toNat = 1 ∨ K.toNat = 2 ∨ K.toNat = 3 ∨ K.toNat = 4 by omega) with e | e | e | e
      · exact Or.inl (UInt8.toNat_inj.mp e)
      · exact Or.inr (Or.inl (UInt8.toNat_inj.mp e))
      · exact Or.inr (Or.inr (Or.inl (UInt8.toNat_inj.mp e)))
      · exact Or.inr (Or.inr (Or.inr (UInt8.toNat_inj.mp e)))
    have hKr : u.readU8 (ix + (46 + 9 * i)) = K := rfl
    rcases hK' with e | e | e | e <;> rw [hKr, e] at h <;> simp only [beq_self_eq_true, ite_true, ite_false,
      show ((2 : UInt8) == 1) = false by decide, show ((3 : UInt8) == 1) = false by decide,
      show ((4 : UInt8) == 1) = false by decide, show ((3 : UInt8) == 2) = false by decide,
      show ((4 : UInt8) == 2) = false by decide, show ((4 : UInt8) == 3) = false by decide, Bool.false_eq_true] at h
    · obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := fin 224 (by decide) h
      refine ⟨b1, b2, hK4, fun h' => absurd h' hK0, ?_, ?_, ?_, ?_, b4, b5, b6, b7⟩ <;> rw [b3 _ (by decide)] <;>
        simp (config := { decide := true }) [e, lPresale, lPool, lTeamAmt, lProtoTok]
    · obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := fin 232 (by decide) h
      refine ⟨b1, b2, hK4, fun h' => absurd h' hK0, ?_, ?_, ?_, ?_, b4, b5, b6, b7⟩ <;> rw [b3 _ (by decide)] <;>
        simp (config := { decide := true }) [e, lPresale, lPool, lTeamAmt, lProtoTok]
    · obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := fin 240 (by decide) h
      refine ⟨b1, b2, hK4, fun h' => absurd h' hK0, ?_, ?_, ?_, ?_, b4, b5, b6, b7⟩ <;> rw [b3 _ (by decide)] <;>
        simp (config := { decide := true }) [e, lPresale, lPool, lTeamAmt, lProtoTok]
    · obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := fin 456 (by decide) h
      refine ⟨b1, b2, hK4, fun h' => absurd h' hK0, ?_, ?_, ?_, ?_, b4, b5, b6, b7⟩ <;> rw [b3 _ (by decide)] <;>
        simp (config := { decide := true }) [e, lPresale, lPool, lTeamAmt, lProtoTok]

/-- Announce's terms, read back from the record and the data. -/
theorem announceTerms_ok {L : AccountView} {ix now notice window supply dl : UInt64} {t t' : SvmState}
    (hsp : 8 ≤ t.stackSp.toNat) (hix : t.stackSp.toNat + 8 ≤ ix.toNat ∧ ix.toNat + 256 < 2 ^ 64)
    (h : announceTerms (AccountView.dataPtr L) ix now notice window supply t = .ok dl t') :
    now.toNat + notice.toNat ≤ (t.readU64 (ix + 2)).toNat ∧ t.readU64 (ix + 2) < t.readU64 (ix + 10) ∧
    dl.toNat = (t.readU64 (ix + 10)).toNat + window.toNat ∧
    word t L lPresale + word t L lPool + word t L lTeamAmt + word t L lProtoTok = supply.toNat ∧
    word t L lTeamAmt ≤ supply.toNat / 10 ∧ (t.readU64 (ix + 34)).toNat ≤ 9500 ∧
    word t L lPool = word t L lPresale * (t.readU64 (ix + 34)).toNat / 10000 ∧
    (Kit.key t (ix + 100) = (0, 0, 0, 0) → word t L lProtoTok = 0 ∧ (t.readU64 (ix + 34)).toNat = 9500 ∧
      t.mem (ix + 42) = 0 ∧ t.mem (ix + 43) = 0) ∧
    (Kit.key t (ix + 100) ≠ (0, 0, 0, 0) → t.mem (ix + 44) ≤ 32 ∧ t.mem (ix + 43) = 0) ∧
    (∀ x : UInt64, t.stackSp ≤ x → t'.mem x = t.mem x) ∧ t'.cpiHandler = t.cpiHandler ∧
    t'.unixTimestamp = t.unixTimestamp ∧ t.stackSp.toNat ≤ t'.stackSp.toNat + 8 ∧ t'.stackSp ≤ t.stackSp := by
  unfold announceTerms at h
  simp only [loadU64, loadU8] at h
  have h := load64_ok h; have h := load64_ok h; have h := load64_ok h; have h := load64_ok h; have h := load64_ok h
  obtain ⟨op, t1, h1, h⟩ := bind_ok h; obtain ⟨hop, hop', e⟩ := checkedAdd64_ok h1; rw [e] at h
  obtain ⟨_, t1, h1, h⟩ := bind_ok h; obtain ⟨c1, e⟩ := require_ok h1; rw [e] at h
  obtain ⟨dl', t1, h1, h⟩ := bind_ok h; obtain ⟨hdl, -, e⟩ := checkedAdd64_ok h1; rw [e] at h
  obtain ⟨_, t1, h1, h⟩ := bind_ok h; obtain ⟨-, e⟩ := require_ok h1; rw [e] at h
  have h := load64_ok h; have h := load64_ok h; have h := load64_ok h; have h := load64_ok h
  obtain ⟨_, t1, h1, h⟩ := bind_ok h; obtain ⟨-, e⟩ := require_ok h1; rw [e] at h
  obtain ⟨a1, t1, h1, h⟩ := bind_ok h; obtain ⟨ha1, -, e⟩ := checkedAdd64_ok h1; rw [e] at h
  obtain ⟨a2, t1, h1, h⟩ := bind_ok h; obtain ⟨ha2, -, e⟩ := checkedAdd64_ok h1; rw [e] at h
  obtain ⟨a3, t1, h1, h⟩ := bind_ok h; obtain ⟨ha3, -, e⟩ := checkedAdd64_ok h1; rw [e] at h
  obtain ⟨_, t1, h1, h⟩ := bind_ok h; obtain ⟨c2, e⟩ := require_ok h1; rw [e] at h
  obtain ⟨q, t2, h2, h⟩ := bind_ok h
  have hf := mulDiv64_fields h2
  obtain ⟨-, hq, -, hm⟩ := mulDiv64_ok (n := t.stackSp.toNat) (Nat.le_refl _) hsp h2
  obtain ⟨-, -, hst, -⟩ := MD.mulDiv64_ok_spec _ _ _ _ _ _ hsp (MD.slow_eq ▸ h2)
  obtain ⟨_, t3, h3, h⟩ := bind_ok h; obtain ⟨c3, e⟩ := require_ok h3; rw [e] at h
  obtain ⟨b, t3, h3, h⟩ := bind_ok h; obtain ⟨e, hb⟩ := keyIs_ok h3; rw [e] at h
  -- the protocol's branch: loads and a check
  have hmem : ∀ x : UInt64, t.stackSp ≤ x → t2.mem x = t.mem x := fun x hx => hm x (Or.inr hx)
  have rd : ∀ p : UInt64, t.stackSp.toNat + 8 ≤ p.toNat → p.toNat + 8 ≤ 2 ^ 64 → t2.readU64 p = t.readU64 p :=
    fun p hp hp' => readU64_congr fun k hk => hmem _ (UInt64.le_iff_toNat_le.mpr (by
      have := UInt64.lt_iff_toNat_lt.mp hk; simp at this; rw [toNat_add_small (by omega)]; omega))
  have r : ∀ o : UInt64, o.toNat < 200 → t2.readU64 (ix + o) = t.readU64 (ix + o) := fun o ho =>
    rd _ (by rw [toNat_add_small (by omega)]; omega) (by rw [toNat_add_small (by omega)]; omega)
  have mb : ∀ o : UInt64, o.toNat < 200 → t2.mem (ix + o) = t.mem (ix + o) := fun o ho =>
    hmem _ (UInt64.le_iff_toNat_le.mpr (by rw [toNat_add_small (by omega)]; omega))
  have kk : Kit.key t2 (ix + 100) = Kit.key t (ix + 100) := by
    unfold Kit.key
    simp only [UInt64.add_assoc, UInt64.reduceAdd]
    rw [r 100 (by decide), r 108 (by decide), r 116 (by decide), r 124 (by decide)]
  rw [kk] at hb
  have wd : ∀ o : UInt64, word t L o = (t.readU64 (L.dataPtr + o)).toNat := fun _ => rfl
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at c1 c2 c3
  obtain ⟨⟨⟨c1a, c1b⟩, -⟩, -⟩ := c1; obtain ⟨c2a, c2b⟩ := c2; obtain ⟨⟨-, c3b⟩, c3c⟩ := c3
  have hBr : ∀ (x : UInt8) (u : UInt64), True := fun _ _ => trivial
  obtain ⟨hz, hnz, e4, e5⟩ : (Kit.key t (ix + 100) = (0, 0, 0, 0) → word t L lProtoTok = 0 ∧
      (t.readU64 (ix + 34)).toNat = 9500 ∧ t.mem (ix + 42) = 0 ∧ t.mem (ix + 43) = 0) ∧
      (Kit.key t (ix + 100) ≠ (0, 0, 0, 0) → t.mem (ix + 44) ≤ 32 ∧ t.mem (ix + 43) = 0) ∧ dl' = dl ∧ t' = t2 := by
    split at h
    · rename_i hc
      have hb' : b = true := by simpa using hc
      have h := load8_ok h; have h := load8_ok h
      obtain ⟨_, t5, h5, h⟩ := bind_ok h; obtain ⟨c4, e⟩ := require_ok h5; rw [e] at h
      obtain ⟨e1, e2⟩ := pure_ok h
      simp only [Bool.and_eq_true, beq_iff_eq] at c4
      obtain ⟨⟨⟨c4a, c4b⟩, c4c⟩, c4d⟩ := c4
      refine ⟨fun _ => ⟨by rw [wd, c4a]; rfl, by rw [c4b]; rfl, (mb 42 (by decide)).symm.trans c4c,
        (mb 43 (by decide)).symm.trans c4d⟩, fun hn => absurd (hb.mp hb') hn, e1, e2⟩
    · rename_i hc
      have hb' : b = false := by simpa using hc
      have h := load8_ok h; have h := load8_ok h; have h := load8_ok h
      obtain ⟨_, t5, h5, h⟩ := bind_ok h; obtain ⟨c4, e⟩ := require_ok h5; rw [e] at h
      obtain ⟨e1, e2⟩ := pure_ok h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at c4
      refine ⟨fun hk => absurd (hb.mpr hk) (by rw [hb']; decide), fun _ => ?_, e1, e2⟩
      rw [← mb 44 (by decide), ← mb 43 (by decide)]; exact ⟨c4.2, eq_of_beq c4.1.2⟩
  subst e4 e5
  have hc1a := UInt64.le_iff_toNat_le.mp c1a
  have hc1b := c1b
  have hc2b := UInt64.le_iff_toNat_le.mp c2b
  have hc3b := UInt64.le_iff_toNat_le.mp c3b
  refine ⟨by omega, c1b, hdl, ?_, ?_, by simpa using hc3b, ?_, hz, hnz, hmem, hf.1, hf.2, ?_, ?_⟩
  · rw [wd, wd, wd, wd, ← c2a]; omega
  · rw [wd]; rw [UInt64.toNat_div] at hc2b; simpa using hc2b
  · rw [wd, wd, c3c, hq]; rfl
  · rcases hst with e | e <;> rw [e]
    · omega
    · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
  · rcases hst with e | e <;> rw [e]
    · exact UInt64.le_refl _
    · exact UInt64.le_iff_toNat_le.mpr (by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; omega)

theorem checkSealed_ok {v au m : AccountView} {want : UInt64} {s s' : SvmState} {u : Unit}
    (h : checkSealed v au m want s = .ok u s') :
    s' = s ∧ tokenMint s v = keyOf s m ∧ keyOf s au = tokenOwner s v ∧ word32 s v 72 = 0 ∧ word32 s v 129 = 0 ∧
      tokenAmount s v = want.toNat := by
  unfold checkSealed at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; rw [pubkeyEq_eq] at h1; obtain ⟨rfl, rfl⟩ := ok_inj h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨c1, e⟩ := require_ok h1; rw [e] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨e, hk⟩ := requireKeyAt_ok h1; rw [e] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; rw [readDataU32_apply] at h1; obtain ⟨rfl, rfl⟩ := ok_inj h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; rw [readDataU32_apply] at h1; obtain ⟨rfl, rfl⟩ := ok_inj h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; rw [readDataU64_apply] at h1; obtain ⟨rfl, rfl⟩ := ok_inj h1
  obtain ⟨c2, e⟩ := require_ok h
  simp only [Bool.and_eq_true, beq_iff_eq] at c2
  obtain ⟨⟨c2a, c2b⟩, c2c⟩ := c2
  have c1' : Kit.key s (v + 88) = Kit.key s (m + 8) := by
    have := c1; simp only [decide_eq_true_eq] at this; exact this
  refine ⟨e, by unfold tokenMint keyAt; rw [UInt64.add_zero]; exact key_eq_iff.mp c1', hk, by unfold word32; rw [c2a]; rfl, by unfold word32; rw [c2b]; rfl,
    by unfold tokenAmount FairPresale.word; rw [c2c]⟩

/-- A statement `if c then m` followed by the rest `k` of a block. -/
theorem jp_bind {α : Type} {c : Prop} [Decidable c] {m : SolanaM Unit} {k : PUnit → SolanaM α} {s s' : SvmState}
    {b : α} (h : (if c then (m >>= fun _ => k ()) else k ()) s = .ok b s') :
    ((if c then m else pure ()) >>= k) s = .ok b s' := by
  split at h
  · rw [if_pos (by assumption)]; exact h
  · rw [if_neg (by assumption)]; exact h

theorem tnu (n : Nat) (h : n < 2 ^ 64) : n.toUInt64.toNat = n := by
  simp only [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]

/-- `zeroWords`: `n` words zeroed from `b + o`, nothing else changed. -/
theorem zeroWords_ok : ∀ (n : Nat) (b o nw : UInt64) (s s' : SvmState) (u : Unit), nw.toNat = n →
    (b + o).toNat + 8 * n < 2 ^ 64 → zeroWords b o nw s = .ok u s' →
    Only (InR (b + o).toNat (8 * n)) s s' ∧ (∀ j : Nat, j < n → s'.readU64 (b + o + (8 * j).toUInt64) = 0) ∧
    s'.cpiHandler = s.cpiHandler ∧ s'.unixTimestamp = s.unixTimestamp ∧ s'.stackSp = s.stackSp := by
  intro n
  induction n with
  | zero =>
    intro b o nw s s' u hn _ h
    have hz : nw = 0 := UInt64.toNat_inj.mp (by rw [hn]; rfl)
    subst hz
    rw [zeroWords.eq_def] at h
    simp only [beq_self_eq_true, ↓reduceDIte] at h
    obtain ⟨-, rfl⟩ := pure_ok h
    exact ⟨Only.refl _ _, fun j hj => absurd hj (by omega), rfl, rfl, rfl⟩
  | succ k ih =>
    intro b o nw s s' u hn hv h
    have hne : (nw == 0) = false := by
      rw [beq_eq_false_iff_ne]; intro heq; rw [heq] at hn; exact Nat.noConfusion hn
    rw [zeroWords.eq_def] at h
    simp only [hne, Bool.false_eq_true, ↓reduceDIte, storeU64] at h
    obtain ⟨_, s1, h1, h⟩ := bind_ok h; unfold rawStoreU64 at h1; obtain ⟨-, rfl⟩ := ok_inj h1
    have hsub : (nw - 1).toNat = k := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by show (1 : UInt64).toNat ≤ _; simp; omega))]
      simp; omega
    have e8 : (b + (o + 8)).toNat = (b + o).toNat + 8 := by
      have : (8 : UInt64).toNat = 8 := rfl
      rw [← UInt64.add_assoc, toNat_add_small (by omega), this]
    obtain ⟨o1, z1, c1, t1, p1⟩ := ih b (o + 8) (nw - 1) _ s' () hsub (by rw [e8]; omega) h
    refine ⟨(Only.w64r (by omega) fun x hx => by unfold InR at hx ⊢; omega).trans
      (o1.mono fun x hx => by unfold InR at hx ⊢; rw [e8] at hx; omega), fun j hj => ?_, c1, t1, p1⟩
    rcases j with _ | j
    · rw [show b + o + (8 * 0 : Nat).toUInt64 = b + o by simp]
      rw [o1.read64r (by omega) (fun x hx => by unfold InR at hx ⊢; rw [e8]; omega)]
      exact readU64_writeU64_same _ _ _
    · have := z1 j (by omega)
      have q1 : ((8 * (j + 1) : Nat).toUInt64).toNat = 8 * (j + 1) := tnu _ (by omega)
      have q2 : ((8 * j : Nat).toUInt64).toNat = 8 * j := tnu _ (by omega)
      rw [show b + o + (8 * (j + 1) : Nat).toUInt64 = b + (o + 8) + (8 * j : Nat).toUInt64 by
        apply UInt64.toNat_inj.mp
        rw [toNat_add_small (a := b + o) (b := (8 * (j + 1) : Nat).toUInt64) (by rw [q1]; omega),
          toNat_add_small (a := b + (o + 8)) (b := (8 * j : Nat).toUInt64) (by rw [q2, e8]; omega), e8, q1, q2]
        omega]
      exact this

/-! ## Stores into the launch's data -/

section
variable {L : AccountView} (fL : 0x400000000 ≤ L.toNat ∧ L.toNat + 2 ^ 24 < 2 ^ 64)
include fL

theorem addrL {o : UInt64} {k : Nat} (hk : o.toNat = k) (hk' : k ≤ 744) : (L + 88 + o).toNat = L.toNat + 88 + k :=
  tnat fL.2 hk (by omega)

theorem oL64 {t : SvmState} {o v : UInt64} {k : Nat} (hk : o.toNat = k) (hk' : k + 8 ≤ 744) :
    Only (InR (L.toNat + 88 + k) 8) t (t.writeU64 (L + 88 + o) v) :=
  Only.w64r (by rw [addrL fL hk (by omega)]; omega) fun x hx => by rw [addrL fL hk (by omega)] at hx; exact hx

theorem oL8 {t : SvmState} {o : UInt64} {v : UInt8} {k : Nat} (hk : o.toNat = k) (hk' : k < 744) :
    Only (InR (L.toNat + 88 + k) 1) t (t.writeU8 (L + 88 + o) v) :=
  Only.w8 (by unfold InR; rw [addrL fL hk (by omega)]; omega)

theorem oLkey {t t' : SvmState} {o src : UInt64} {u : Unit} {k : Nat} (hk : o.toNat = k) (hk' : k + 32 ≤ 744)
    (hc : copyKey (L + 88 + o) src t = .ok u t') :
    Only (InR (L.toNat + 88 + k) 32) t t' ∧ Kit.key t' (L + 88 + o) = Kit.key t src ∧
      t'.cpiHandler = t.cpiHandler ∧ t'.unixTimestamp = t.unixTimestamp ∧ t'.stackSp = t.stackSp := by
  have := Only.copyKey (P := InR (L.toNat + 88 + k) 32) (by rw [addrL fL hk (by omega)]; omega)
    (fun x hx => by rw [addrL fL hk (by omega)] at hx; exact hx) hc
  exact this

end

/-- The record's header, keys and times (Announce's second block of stores). -/
theorem w3b_facts {L M V : AccountView} {w9 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 t : SvmState}
    {quote : UInt8} {QV K T : AccountView} {v1 v2 v3 v4 v5 v6 : UInt8} {ix now dl b : UInt64} {u7 u8 u10 u11 : Unit}
    (fL : 0x400000000 ≤ L.toNat ∧ L.toNat + 2 ^ 24 < 2 ^ 64)
    (f0 : w9.writeU64 (L + 88 + 0) launchMagic = x0) (f1 : x0.writeU8 (L + 88 + lBump) v1 = x1)
    (f2 : x1.writeU8 (L + 88 + lQuote) v2 = x2) (f3 : x2.writeU8 (L + 88 + lVenue) v3 = x3)
    (f4 : x3.writeU8 (L + 88 + lState) v4 = x4) (f5 : x4.writeU8 (L + 88 + lDec) v5 = x5)
    (f6 : x5.writeU8 (L + 88 + lQDec) v6 = x6)
    (c17 : copyKey (L + 88 + lMint) (M + 8) x6 = .ok u7 x7) (c18 : copyKey (L + 88 + lVault) (V + 8) x7 = .ok u8 x8)
    (hQ : (quote == 0) = true ∧ zeroWords (L + 88) lQVault 4 x8 = .ok () x9 ∨
      (quote == 0) = false ∧ copyKey (L + 88 + lQVault) (QV + 8) x8 = .ok () x9)
    (c20 : copyKey (L + 88 + lLauncher) (K + 8) x9 = .ok u10 x10)
    (c21 : copyKey (L + 88 + lTeam) (T + 8) x10 = .ok u11 x11)
    (f12 : x11.writeU64 (L + 88 + lAnnounced) now = x12)
    (f13 : x12.writeU64 (L + 88 + lStart) (x12.readU64 (ix + 2)) = x13)
    (f14 : x13.writeU64 (L + 88 + lEnd) (x13.readU64 (ix + 10)) = x14)
    (f15 : x14.writeU64 (L + 88 + lDeadline) dl = x15)
    (f16 : x15.writeU64 (L + 88 + lSoft) (x15.readU64 (ix + 18)) = x16)
    (f17 : x16.writeU64 (L + 88 + lHard) (x16.readU64 (ix + 26)) = x17)
    (f18 : x17.writeU64 (L + 88 + lVest) vestLen = x18)
    (ft : x18.writeU64 (L + 88 + lBase) b = t) :
    t.readU64 (L + 88) = launchMagic ∧ Kit.key t (L + 88 + lMint) = Kit.key x6 (M + 8) ∧
    Kit.key t (L + 88 + lVault) = Kit.key x7 (V + 8) ∧ t.readU64 (L + 88 + lAnnounced) = now ∧
    t.readU64 (L + 88 + lStart) = x12.readU64 (ix + 2) ∧ t.readU64 (L + 88 + lEnd) = x13.readU64 (ix + 10) ∧
    t.readU64 (L + 88 + lDeadline) = dl ∧ t.readU64 (L + 88 + lVest) = vestLen ∧
    Only (fun x => InR (L.toNat + 88) 224 x ∨ InR (L.toNat + 88 + 248) 8 x ∨ InR (L.toNat + 88 + 312) 8 x) w9 t ∧
    t.cpiHandler = w9.cpiHandler ∧ t.unixTimestamp = w9.unixTimestamp ∧ t.stackSp = w9.stackSp ∧
    (∀ x : UInt64, (x.toNat < L.toNat + 88 ∨ L.toNat + 832 ≤ x.toNat) → x6.mem x = w9.mem x ∧ x7.mem x = w9.mem x ∧
      x12.mem x = w9.mem x ∧ x13.mem x = w9.mem x ∧ x8.mem x = w9.mem x) ∧
    t.mem (L + 88 + lQuote) = v2 ∧ ((quote == 0) = false → Kit.key t (L + 88 + lQVault) = Kit.key x8 (QV + 8)) := by
  have o0 : Only (InR (L.toNat + 88 + 0) 8) w9 x0 := f0 ▸ oL64 fL rfl (by decide)
  have o1 : Only (InR (L.toNat + 88 + 8) 1) x0 x1 := f1 ▸ oL8 fL rfl (by decide)
  have o2 : Only (InR (L.toNat + 88 + 9) 1) x1 x2 := f2 ▸ oL8 fL rfl (by decide)
  have o3 : Only (InR (L.toNat + 88 + 10) 1) x2 x3 := f3 ▸ oL8 fL rfl (by decide)
  have o4 : Only (InR (L.toNat + 88 + 11) 1) x3 x4 := f4 ▸ oL8 fL rfl (by decide)
  have o5 : Only (InR (L.toNat + 88 + 12) 1) x4 x5 := f5 ▸ oL8 fL rfl (by decide)
  have o6 : Only (InR (L.toNat + 88 + 13) 1) x5 x6 := f6 ▸ oL8 fL rfl (by decide)
  obtain ⟨o7, k7, c7, t7, p7⟩ := oLkey fL (k := 16) rfl (by decide) c17
  obtain ⟨o8, k8, c8, t8, p8⟩ := oLkey fL (k := 48) rfl (by decide) c18
  obtain ⟨o9, c9, t9, p9, k9⟩ : Only (InR (L.toNat + 88 + 80) 32) x8 x9 ∧ x9.cpiHandler = x8.cpiHandler ∧
      x9.unixTimestamp = x8.unixTimestamp ∧ x9.stackSp = x8.stackSp ∧
      ((quote == 0) = false → Kit.key x9 (L + 88 + lQVault) = Kit.key x8 (QV + 8)) := by
    rcases hQ with ⟨hq, hz⟩ | ⟨-, hc⟩
    · obtain ⟨z0, -, zc, zt, zs⟩ := zeroWords_ok 4 (L + 88) lQVault 4 x8 x9 () rfl
        (by rw [addrL fL (k := 80) rfl (by decide)]; omega) hz
      exact ⟨by rw [addrL fL (k := 80) rfl (by decide)] at z0; exact z0, zc, zt, zs,
        fun h' => by rw [hq] at h'; exact absurd h' (by decide)⟩
    · obtain ⟨o, k, c, t', p⟩ := oLkey fL (k := 80) rfl (by decide) hc
      exact ⟨o, c, t', p, fun _ => k⟩
  obtain ⟨o10, -, c10, t10, p10⟩ := oLkey fL (k := 112) rfl (by decide) c20
  obtain ⟨o11, -, c11, t11, p11⟩ := oLkey fL (k := 144) rfl (by decide) c21
  have o12 : Only (InR (L.toNat + 88 + 176) 8) x11 x12 := f12 ▸ oL64 fL rfl (by decide)
  have o13 : Only (InR (L.toNat + 88 + 184) 8) x12 x13 := f13 ▸ oL64 fL rfl (by decide)
  have o14 : Only (InR (L.toNat + 88 + 192) 8) x13 x14 := f14 ▸ oL64 fL rfl (by decide)
  have o15 : Only (InR (L.toNat + 88 + 200) 8) x14 x15 := f15 ▸ oL64 fL rfl (by decide)
  have o16 : Only (InR (L.toNat + 88 + 208) 8) x15 x16 := f16 ▸ oL64 fL rfl (by decide)
  have o17 : Only (InR (L.toNat + 88 + 216) 8) x16 x17 := f17 ▸ oL64 fL rfl (by decide)
  have o18 : Only (InR (L.toNat + 88 + 248) 8) x17 x18 := f18 ▸ oL64 fL rfl (by decide)
  have ot : Only (InR (L.toNat + 88 + 312) 8) x18 t := ft ▸ oL64 fL rfl (by decide)
  -- from each store on, what the later ones may touch
  let S := fun (o : Nat) (x : UInt64) => InR (L.toNat + 88 + o) (224 - o) x ∨ InR (L.toNat + 88 + 248) 8 x ∨
    InR (L.toNat + 88 + 312) 8 x
  have T17 : Only (S 224) x17 t := (o18.mono fun x hx => Or.inr (Or.inl hx)).trans (ot.mono fun x hx => Or.inr (Or.inr hx))
  have mS : ∀ {a b : SvmState} {o n o' : Nat}, o' ≤ o → o + n ≤ 224 → Only (InR (L.toNat + 88 + o) n) a b →
      ∀ {c : SvmState}, Only (S (o + n)) b c → Only (S o') a c := fun ho hn hab c hbc =>
    (hab.mono fun x hx => Or.inl (by unfold InR at hx ⊢; omega)).trans
      (hbc.mono fun x hx => by rcases hx with hx | hx | hx <;> unfold InR at hx ⊢ <;> omega)
  have T16 : Only (S 216) x16 t := mS (Nat.le_refl _) (by decide) o17 T17
  have T15 : Only (S 208) x15 t := mS (Nat.le_refl _) (by decide) o16 T16
  have T14 : Only (S 200) x14 t := mS (Nat.le_refl _) (by decide) o15 T15
  have T13 : Only (S 192) x13 t := mS (Nat.le_refl _) (by decide) o14 T14
  have T12 : Only (S 184) x12 t := mS (Nat.le_refl _) (by decide) o13 T13
  have T11 : Only (S 176) x11 t := mS (Nat.le_refl _) (by decide) o12 T12
  have T10 : Only (S 144) x10 t := mS (Nat.le_refl _) (by decide) o11 T11
  have T9 : Only (S 112) x9 t := mS (Nat.le_refl _) (by decide) o10 T10
  have T8 : Only (S 80) x8 t := mS (Nat.le_refl _) (by decide) o9 T9
  have T7 : Only (S 48) x7 t := mS (Nat.le_refl _) (by decide) o8 T8
  have T6 : Only (S 16) x6 t := mS (Nat.le_refl _) (by decide) o7 T7
  have T5 : Only (S 13) x5 t := mS (Nat.le_refl _) (by decide) o6 (T6.mono fun x hx => by
    simp only [S, InR] at hx ⊢; omega)
  have T4 : Only (S 12) x4 t := mS (Nat.le_refl _) (by decide) o5 T5
  have T3 : Only (S 11) x3 t := mS (Nat.le_refl _) (by decide) o4 T4
  have T2 : Only (S 10) x2 t := mS (Nat.le_refl _) (by decide) o3 T3
  have T1 : Only (S 9) x1 t := mS (Nat.le_refl _) (by decide) o2 T2
  have T0 : Only (S 8) x0 t := mS (Nat.le_refl _) (by decide) o1 T1
  have Tw : Only (S 0) w9 t := mS (Nat.le_refl _) (by decide) o0 T0
  have nS : ∀ {o : Nat} {p : UInt64} {n : Nat}, p.toNat = L.toNat + 88 + o → o + n ≤ 224 → ∀ x, InR p.toNat n x →
      ¬ S (o + n) x := fun hp hn x hx hs => by
    rw [hp] at hx; rcases hs with h' | h' | h' <;> unfold InR at hx h' <;> omega
  have key_of : ∀ {a b : SvmState} {P : UInt64 → Prop} {p : UInt64}, Only P a b → p.toNat + 32 < 2 ^ 64 →
      (∀ x, InR p.toNat 32 x → ¬ P x) → Kit.key b p = Kit.key a p := fun h hp hn =>
    key_eq_iff₂.mpr (h.bytes32 (by omega) hn)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := T0.read64r (p := L + 88 + 0) (by rw [addrL fL (k := 0) rfl (by decide)]; omega)
      (nS (o := 0) (addrL fL rfl (by decide)) (by decide))
    rw [UInt64.add_zero] at this; rw [this, ← f0]; simpa using readU64_writeU64_same w9 (L + 88 + 0) launchMagic
  · rw [key_of T7 (by rw [addrL fL (k := 16) rfl (by decide)]; omega)
      (nS (o := 16) (addrL fL rfl (by decide)) (by decide)), k7]
  · rw [key_of T8 (by rw [addrL fL (k := 48) rfl (by decide)]; omega)
      (nS (o := 48) (addrL fL rfl (by decide)) (by decide)), k8]
  · rw [T12.read64r (by rw [addrL fL (k := 176) rfl (by decide)]; omega)
      (nS (o := 176) (addrL fL rfl (by decide)) (by decide)), ← f12, readU64_writeU64_same]
  · rw [T13.read64r (by rw [addrL fL (k := 184) rfl (by decide)]; omega)
      (nS (o := 184) (addrL fL rfl (by decide)) (by decide)), ← f13, readU64_writeU64_same]
  · rw [T14.read64r (by rw [addrL fL (k := 192) rfl (by decide)]; omega)
      (nS (o := 192) (addrL fL rfl (by decide)) (by decide)), ← f14, readU64_writeU64_same]
  · rw [T15.read64r (by rw [addrL fL (k := 200) rfl (by decide)]; omega)
      (nS (o := 200) (addrL fL rfl (by decide)) (by decide)), ← f15, readU64_writeU64_same]
  · rw [ot.read64r (by rw [addrL fL (k := 248) rfl (by decide)]; omega)
      (fun x hx h' => by rw [addrL fL (k := 248) rfl (by decide)] at hx; unfold InR at hx h'; omega),
      ← f18, readU64_writeU64_same]
  · exact Tw.mono fun x hx => by
      rcases hx with hx | hx | hx
      · exact Or.inl (by unfold InR at hx ⊢; omega)
      · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr hx)
  · rw [← ft, ← f18, ← f17, ← f16, ← f15, ← f14, ← f13, ← f12]
    simp only [cpiHandler_writeU64]; rw [c11, c10, c9, c8, c7, ← f6, ← f5, ← f4, ← f3, ← f2, ← f1, ← f0]; rfl
  · rw [← ft, ← f18, ← f17, ← f16, ← f15, ← f14, ← f13, ← f12]
    show x11.unixTimestamp = _; rw [t11, t10, t9, t8, t7, ← f6, ← f5, ← f4, ← f3, ← f2, ← f1, ← f0]; rfl
  · rw [← ft, ← f18, ← f17, ← f16, ← f15, ← f14, ← f13, ← f12]
    simp only [stackSp_writeU64]; rw [p11, p10, p9, p8, p7, ← f6, ← f5, ← f4, ← f3, ← f2, ← f1, ← f0]; rfl
  · intro x hx
    let R := fun (y : UInt64) => InR (L.toNat + 88) 744 y
    have m : ∀ {a b : SvmState} {o n : Nat}, o + n ≤ 744 → Only (InR (L.toNat + 88 + o) n) a b →
        Only R a b := fun h2 h => h.mono fun y hy => by simp only [R, InR] at hy ⊢; omega
    have nR : ¬ R x := fun h' => by simp only [R, InR] at h'; omega
    have q6 := (((((m (by decide) o0).trans (m (by decide) o1)).trans (m (by decide) o2)).trans
      (m (by decide) o3)).trans ((m (by decide) o4).trans (m (by decide) o5))).trans (m (by decide) o6)
    have q7 := q6.trans (m (by decide) o7)
    have q12 := (((((q7.trans (m (by decide) o8)).trans (m (by decide) o9)).trans (m (by decide) o10)).trans
      (m (by decide) o11)).trans (m (by decide) o12))
    have q13 := q12.trans (m (by decide) o13)
    exact ⟨q6 x nR, q7 x nR, q12 x nR, q13 x nR, (q7.trans (m (by decide) o8)) x nR⟩
  · have a9 := addrL fL (k := 9) rfl (by decide) (o := lQuote)
    rw [T2 _ (fun hs => by simp only [S, InR] at hs; omega), ← f2]; exact mem_writeU8_self _ _ _
  · intro h'
    rw [key_of T9 (by rw [addrL fL (k := 80) rfl (by decide)]; omega)
      (nS (o := 80) (addrL fL rfl (by decide)) (by decide)), k9 h']

theorem Only.w32r {P : UInt64 → Prop} {t : SvmState} {p : UInt64} {v : UInt32} (hp : p.toNat + 4 < 2 ^ 64)
    (h : ∀ x, InR p.toNat 4 x → P x) : Only P t (t.writeU32 p v) := fun x hx =>
  mem_writeU32_outside t p x v (UInt64.le_iff_toNat_le.mpr
    (by rw [show (0xFFFFFFFFFFFFFFFB : UInt64).toNat = 18446744073709551611 from rfl]; omega)) (by
    have e4 : (4 : UInt64).toNat = 4 := rfl
    by_cases h1 : x.toNat < p.toNat
    · exact Or.inl (UInt64.lt_iff_toNat_lt.mpr h1)
    · refine Or.inr (UInt64.le_iff_toNat_le.mpr ?_)
      rw [toNat_add_small (by rw [e4]; omega), e4]
      by_cases h2 : x.toNat < p.toNat + 4
      · exact absurd (h x ⟨by omega, h2⟩) hx
      · omega)

/-- `copyPoolTerms`: Announce's pool and LP terms (its data 196–304) into the record at 600–708, and nothing else
written. -/
theorem copyPoolTerms_ok {L : AccountView} {ix : UInt64} {t t' : SvmState} {u : Unit}
    (fL : 0x400000000 ≤ L.toNat ∧ L.toNat + 2 ^ 24 < 2 ^ 64)
    (h : copyPoolTerms (AccountView.dataPtr L) ix t = .ok u t') :
    Only (InR (L.toNat + 88 + 600) 108) t t' ∧ t'.cpiHandler = t.cpiHandler ∧ t'.unixTimestamp = t.unixTimestamp ∧
      t'.stackSp = t.stackSp := by
  unfold copyPoolTerms at h
  simp only [loadU64, loadU32, storeU64, storeU32] at h
  have a : ∀ k : UInt64, k.toNat < 744 → (AccountView.dataPtr L + k).toNat = L.toNat + 88 + k.toNat := fun k hk => by
    simp only [AccountView.dataPtr, ABI.accDataOffset]; rw [toNat_add_small, toNat_add_small] <;> simp <;> omega
  have w : ∀ {t : SvmState} {k v : UInt64}, 600 ≤ k.toNat → k.toNat + 8 ≤ 708 →
      Only (InR (L.toNat + 88 + 600) 108) t (t.writeU64 (AccountView.dataPtr L + k) v) := fun h1 h2 =>
    Only.w64r (by rw [a _ (by omega)]; omega) fun x hx => by rw [a _ (by omega)] at hx; unfold InR at hx ⊢; omega
  repeat (have h := load64_ok h; obtain ⟨_, t1, g, h⟩ := bind_ok h; unfold rawStoreU64 at g; obtain ⟨-, e⟩ := ok_inj g
          subst e)
  have h := load32_ok h; unfold rawStoreU32 at h; obtain ⟨-, e⟩ := ok_inj h; subst e
  refine ⟨?_, rfl, rfl, rfl⟩
  refine Only.trans ?_ (Only.w32r (by rw [a 704 (by decide)]; simp only [UInt64.reduceToNat]; omega) fun x hx => by
    rw [a 704 (by decide)] at hx; unfold InR at hx ⊢; simp only [UInt64.reduceToNat] at hx; omega)
  repeat (first | exact Only.refl _ _ | refine Only.trans ?_ (w (by decide) (by decide)))

theorem readU32_congr {s s' : SvmState} {p : Ptr} (h : ∀ k : UInt64, k < 4 → s'.mem (p + k) = s.mem (p + k)) :
    s'.readU32 p = s.readU32 p := by
  unfold SvmState.readU32
  have e0 := h 0 (by decide); rw [UInt64.add_zero] at e0
  rw [e0, h 1 (by decide), h 2 (by decide), h 3 (by decide)]

theorem readU32_writeU32_same (s : SvmState) (a : UInt64) (v : UInt32) : (s.writeU32 a v).readU32 a = v := by
  apply UInt32.toNat_inj.mp
  rw [readU32_toNat]
  obtain ⟨b0, b1, b2, b3⟩ := mem_writeU32_bytes s a v
  rw [b0, b1, b2, b3]
  have := v.toNat_lt
  simp only [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow, UInt32.reduceToNat,
    Nat.reduceMod, Nat.reducePow]
  omega

theorem readU32_writeU64_disjoint (s : SvmState) (a b v : UInt64) (h : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 4 ≤ a.toNat)
    (ha : a.toNat + 8 ≤ 2 ^ 64) (hb : b.toNat + 4 ≤ 2 ^ 64) : (s.writeU64 a v).readU32 b = s.readU32 b :=
  readU32_congr fun k hk => mem_writeU64_outside' s a (b + k) v fun j hj e => by
    have := UInt64.lt_iff_toNat_lt.mp hk; simp at this
    have e' := congrArg UInt64.toNat e
    rw [toNat_add_small (by omega), toNat_add_small (by omega)] at e'; omega

theorem Only.read32r {P : UInt64 → Prop} {t t' : SvmState} {p : UInt64} (h : Only P t t') (hp : p.toNat + 4 ≤ 2 ^ 64)
    (hn : ∀ x, InR p.toNat 4 x → ¬ P x) : t'.readU32 p = t.readU32 p :=
  readU32_congr fun k hk => h _ (hn _ (by
    have := UInt64.lt_iff_toNat_lt.mp hk; simp at this
    unfold InR; rw [toNat_add_small (by omega)]; omega))

/-- The offsets of `copyPoolTerms`' thirteen words. -/
abbrev termWords : List UInt64 := [0, 8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96]

set_option maxHeartbeats 4000000 in
/-- `copyPoolTerms` copies Announce's data 196–304 into the record at 600–708 as they are: thirteen words and a
32-bit word, read from the data before. -/
theorem copyPoolTerms_vals {L : AccountView} {ix : UInt64} {t t' : SvmState} {u : Unit}
    (fL : 0x400000000 ≤ L.toNat ∧ L.toNat + 2 ^ 24 < 2 ^ 64) (hix : L.toNat + 832 ≤ ix.toNat ∧ ix.toNat + 2 ^ 20 < 2 ^ 64)
    (h : copyPoolTerms (AccountView.dataPtr L) ix t = .ok u t') :
    (∀ o ∈ termWords, t'.readU64 (L + 88 + (600 + o)) = t.readU64 (ix + (196 + o))) ∧
    t'.readU32 (L + 88 + 704) = t.readU32 (ix + 300) := by
  unfold copyPoolTerms at h
  simp only [loadU64, loadU32, storeU64, storeU32, AccountView.dataPtr, ABI.accDataOffset] at h
  -- the values read, named, so that the states stay small
  repeat (obtain ⟨v, t0, g, h⟩ := bind_ok h; unfold rawLoadU64 at g; obtain ⟨hv, e0⟩ := ok_inj g; subst e0
          obtain ⟨_, t1, g, h⟩ := bind_ok h; unfold rawStoreU64 at g; obtain ⟨-, e⟩ := ok_inj g; subst e)
  obtain ⟨v, t0, g, h⟩ := bind_ok h; unfold rawLoadU32 at g; obtain ⟨hv, e0⟩ := ok_inj g; subst e0
  unfold rawStoreU32 at h; obtain ⟨-, e⟩ := ok_inj h; subst e
  have fP : 0x400000000 ≤ (L + 88).toNat ∧ (L + 88).toNat + 2 ^ 24 < 2 ^ 64 + 88 ∧ (L + 88).toNat + 744 ≤ ix.toNat := by
    rw [toNat_add_small (by simp; omega)]; simp; omega
  generalize L + 88 = P at *
  simp (disch := wr_omega) only [readU64_writeU64_disjoint, readU32_writeU64_disjoint] at *
  refine ⟨fun o ho => ?_, ?_⟩
  · simp only [termWords, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [UInt64.reduceAdd] <;>
      simp (disch := wr_omega) only [readU64_writeU32_outside, readU64_writeU64_same, readU64_writeU64_disjoint, *]
  · simp (disch := wr_omega) only [readU32_writeU32_same, *]

/-- The pool's share, the modes, the protocol (Announce's first block of stores, and the derived destination). -/
theorem w3a_facts {L : AccountView} {u7 w1 w2 w3 w4 w5 w6 w7 w8a w8 w9 : SvmState} {ix : UInt64} {held : UInt8}
    {b : Bool} {u6 u7' u8 u9 : Unit}
    (fL : 0x400000000 ≤ L.toNat ∧ L.toNat + 2 ^ 24 < 2 ^ 64) (hix : 0x400000000 ≤ ix.toNat ∧ ix.toNat + 2 ^ 20 < 2 ^ 64)
    (hsp : 0x100000000 + 88 ≤ u7.stackSp.toNat ∧ u7.stackSp.toNat ≤ 0x200001000)
    (e1 : u7.writeU64 (L + 88 + lPoolBps) (u7.readU64 (ix + 34)) = w1)
    (e2 : w1.writeU8 (L + 88 + lMintMode) held = w2)
    (e3 : w2.writeU8 (L + 88 + lLpMode) (w2.readU8 (ix + 43)) = w3)
    (e4 : w3.writeU8 (L + 88 + lSeedLen) (w3.readU8 (ix + 44)) = w4)
    (e5 : w4.writeU8 (L + 88 + lDestBump) (w4.readU8 (ix + 45)) = w5)
    (c6 : copyKey (L + 88 + lProto) (ix + 100) w5 = .ok u6 w6)
    (c7 : copyKey (L + 88 + lElfHash) (ix + 132) w6 = .ok u7' w7)
    (c8 : copyKey (L + 88 + lSeeds) (ix + 164) w7 = .ok u8 w8a)
    (cP : copyPoolTerms (AccountView.dataPtr L) ix w8a = .ok u9 w8)
    (hD : (b = true ∧ w9 = w8) ∨ (b = false ∧
      derive (ix + 164) (w8.readU8 (ix + 44)).toUInt64 (ix + 45) (ix + 100) (L + 88 + lDest) w8 = .ok () w9)) :
    w9.readU64 (L + 88 + lPoolBps) = u7.readU64 (ix + 34) ∧ w9.mem (L + 88 + lMintMode) = held ∧
    w9.mem (L + 88 + lLpMode) = w2.readU8 (ix + 43) ∧ w9.mem (L + 88 + lSeedLen) = w3.readU8 (ix + 44) ∧
    w9.mem (L + 88 + lDestBump) = w4.readU8 (ix + 45) ∧
    bytesAt w9.mem (L + 88 + lProto) 32 = bytesAt w5.mem (ix + 100) 32 ∧
    bytesAt w9.mem (L + 88 + lSeeds) 32 = bytesAt w7.mem (ix + 164) 32 ∧
    (b = false → bytesAt w9.mem (L + 88 + lDest) 32 =
      derived (w8.readBytes (ix + 164) (w8.readU8 (ix + 44)).toUInt64.toNat) (w8.mem (ix + 45))
        (bytesAt w8.mem (ix + 100) 32)) ∧
    Only (fun x => InR (L.toNat + 88 + 448) 8 x ∨ InR (L.toNat + 88 + 464) 244 x ∨ x.toNat < 0x400000000) u7 w9 ∧
    (∀ x : UInt64, 0x400000000 ≤ x.toNat → (¬ InR (L.toNat + 88 + 448) 8 x ∧ ¬ InR (L.toNat + 88 + 464) 244 x) →
      w8.mem x = u7.mem x) ∧
    w9.cpiHandler = u7.cpiHandler ∧ w9.unixTimestamp = u7.unixTimestamp ∧
    u7.stackSp.toNat ≤ w9.stackSp.toNat + 88 ∧ w9.stackSp.toNat ≤ u7.stackSp.toNat ∧
    (∀ x : UInt64, (x.toNat < L.toNat + 88 ∨ L.toNat + 832 ≤ x.toNat) → w2.mem x = u7.mem x ∧ w3.mem x = u7.mem x ∧
      w4.mem x = u7.mem x ∧ w5.mem x = u7.mem x ∧ w7.mem x = u7.mem x ∧ w8.mem x = u7.mem x) ∧
    Only (fun x => InR (L.toNat + 88 + 536) 32 x ∨ x.toNat < 0x400000000) w8 w9 := by
  have o1 : Only (InR (L.toNat + 88 + 448) 8) u7 w1 := e1 ▸ oL64 fL rfl (by decide)
  have o2 : Only (InR (L.toNat + 88 + 464) 1) w1 w2 := e2 ▸ oL8 fL rfl (by decide)
  have o3 : Only (InR (L.toNat + 88 + 465) 1) w2 w3 := e3 ▸ oL8 fL rfl (by decide)
  have o4 : Only (InR (L.toNat + 88 + 466) 1) w3 w4 := e4 ▸ oL8 fL rfl (by decide)
  have o5 : Only (InR (L.toNat + 88 + 467) 1) w4 w5 := e5 ▸ oL8 fL rfl (by decide)
  obtain ⟨o6, k6, c6', t6, p6⟩ := oLkey fL (k := 472) rfl (by decide) c6
  obtain ⟨o7, -, c7', t7, p7⟩ := oLkey fL (k := 504) rfl (by decide) c7
  obtain ⟨o8, k8, c8', t8, p8⟩ := oLkey fL (k := 568) rfl (by decide) c8
  obtain ⟨oP, cP', tP, pP⟩ := copyPoolTerms_ok fL cP
  have sp8 : w8.stackSp = u7.stackSp := by
    rw [pP, p8, p7, p6, ← e5, ← e4, ← e3, ← e2, ← e1]; rfl
  -- the derive: its 32 bytes and its stack buffer
  obtain ⟨o9, dv, c9, t9, p9, p9'⟩ : Only (fun x => InR (L.toNat + 88 + 536) 32 x ∨ x.toNat < 0x400000000) w8 w9 ∧
      (b = false → bytesAt w9.mem (L + 88 + lDest) 32 =
        derived (w8.readBytes (ix + 164) (w8.readU8 (ix + 44)).toUInt64.toNat) (w8.mem (ix + 45))
          (bytesAt w8.mem (ix + 100) 32)) ∧
      w9.cpiHandler = w8.cpiHandler ∧ w9.unixTimestamp = w8.unixTimestamp ∧
      w8.stackSp.toNat ≤ w9.stackSp.toNat + 88 ∧ w9.stackSp.toNat ≤ w8.stackSp.toNat := by
    rcases hD with ⟨hb, rfl⟩ | ⟨hb, hd⟩
    · exact ⟨Only.refl _ _, (fun h => by rw [hb] at h; cases h), rfl, rfl, by omega, by omega⟩
    · have a536 := addrL fL (o := lDest) (k := 536) rfl (by decide)
      have u8 : ((w8.readU8 (ix + 44)).toUInt64).toNat < 256 := by
        have := (w8.readU8 (ix + 44)).toNat_lt; simp only [UInt8.toNat_toUInt64]; omega
      have i164 : (ix + 164).toNat = ix.toNat + 164 := toNat_add_small (by simp; omega)
      have i45 : (ix + 45).toNat = ix.toNat + 45 := toNat_add_small (by simp; omega)
      have i100 : (ix + 100).toNat = ix.toNat + 100 := toNat_add_small (by simp; omega)
      have hS : StackOk 88 w8 := by unfold StackOk; rw [sp8]; exact ⟨by omega, by omega⟩
      have hse : w8.stackSp.toNat ≤ (ix + 164).toNat ∧
          (ix + 164).toNat + ((w8.readU8 (ix + 44)).toUInt64).toNat ≤ 2 ^ 64 := by
        rw [i164, sp8]; exact ⟨by omega, by omega⟩
      have hbu : w8.stackSp.toNat ≤ (ix + 45).toNat := by rw [i45, sp8]; omega
      have hpr : w8.stackSp.toNat ≤ (ix + 100).toNat ∧ (ix + 100).toNat + 32 ≤ 2 ^ 64 := by
        rw [i100, sp8]; exact ⟨by omega, by omega⟩
      have hou : (L + 88 + lDest).toNat + 32 ≤ 2 ^ 64 := by rw [a536]; omega
      obtain ⟨dv, fr, c, tt, sp⟩ := derive_ok hS hse hbu hpr hou hd
      refine ⟨fun x hx => fr x ?_ ?_, fun _ => dv, c, tt, by omega, by omega⟩
      · rw [a536]
        rcases Nat.lt_or_ge x.toNat (L.toNat + 88 + 536) with h1 | h1
        · exact Or.inl h1
        · right
          rcases Nat.lt_or_ge x.toNat (L.toNat + 88 + 536 + 32) with h2 | h2
          · exact absurd (Or.inl ⟨by omega, by omega⟩) hx
          · omega
      · right; rw [sp8]
        rcases Nat.lt_or_ge x.toNat 0x400000000 with h1 | h1
        · exact absurd (Or.inr h1) hx
        · omega
  let Q := fun (o : Nat) (x : UInt64) => InR (L.toNat + 88 + o) (708 - o) x ∨ x.toNat < 0x400000000
  have mQ : ∀ {a b c : SvmState} {o n o' : Nat}, o' ≤ o → o + n ≤ 708 → Only (InR (L.toNat + 88 + o) n) a b →
      Only (Q (o + n)) b c → Only (Q o') a c := fun ho hn hab hbc =>
    (hab.mono fun x hx => by simp only [Q, InR] at hx ⊢; omega).trans (hbc.mono fun x hx => by
      simp only [Q, InR] at hx ⊢; omega)
  have P8 : Only (Q 536) w8 w9 := o9.mono fun x hx => by simp only [Q, InR] at hx ⊢; omega
  have P7 : Only (Q 536) w7 w9 := (o8.mono fun x hx => by simp only [Q, InR] at hx ⊢; omega).trans
    ((oP.mono fun x hx => by simp only [Q, InR] at hx ⊢; omega).trans
    (P8.mono fun x hx => by simp only [Q, InR] at hx ⊢; omega))
  have P6 : Only (Q 504) w6 w9 := mQ (Nat.le_refl _) (by decide) o7 P7
  have P5 : Only (Q 472) w5 w9 := mQ (Nat.le_refl _) (by decide) o6 P6
  have P4 : Only (Q 467) w4 w9 := mQ (Nat.le_refl _) (by decide) o5 (P5.mono fun x hx => by
    simp only [Q, InR] at hx ⊢; omega)
  have P3 : Only (Q 466) w3 w9 := mQ (Nat.le_refl _) (by decide) o4 P4
  have P2 : Only (Q 465) w2 w9 := mQ (Nat.le_refl _) (by decide) o3 P3
  have P1 : Only (Q 464) w1 w9 := mQ (Nat.le_refl _) (by decide) o2 P2
  have a8 : ∀ {o : UInt64} {k : Nat}, o.toNat = k → k ≤ 744 → (L + 88 + o).toNat = L.toNat + 88 + k :=
    fun hk hk' => addrL fL hk (by omega)
  have nQ : ∀ {o : UInt64} {k n b : Nat}, o.toNat = k → k + n ≤ b → b ≤ 744 → ∀ x, InR (L + 88 + o).toNat n x →
      ¬ Q b x := fun hk hn hb x hx hq => by
      rw [a8 hk (by omega)] at hx; simp only [Q, InR] at hx hq; omega
  have m8 : ∀ {a b : SvmState} {P : UInt64 → Prop} {p : UInt64}, Only P a b → ¬ P p → b.mem p = a.mem p :=
    fun h hp => h _ hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, dv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, o9⟩
  · rw [P1.read64r (p := L + 88 + lPoolBps) (by rw [a8 (k := 448) rfl (by decide)]; omega)
      (nQ (k := 448) (n := 8) (b := 464) rfl (by decide) (by decide)), ← e1, readU64_writeU64_same]
  · rw [m8 P2 (p := L + 88 + lMintMode) (nQ (k := 464) (n := 1) (b := 465) rfl (by decide) (by decide) _
      ⟨Nat.le_refl _, by omega⟩), ← e2]; exact mem_writeU8_self _ _ _
  · rw [m8 P3 (p := L + 88 + lLpMode) (nQ (k := 465) (n := 1) (b := 466) rfl (by decide) (by decide) _
      ⟨Nat.le_refl _, by omega⟩), ← e3]; exact mem_writeU8_self _ _ _
  · rw [m8 P4 (p := L + 88 + lSeedLen) (nQ (k := 466) (n := 1) (b := 467) rfl (by decide) (by decide) _
      ⟨Nat.le_refl _, by omega⟩), ← e4]; exact mem_writeU8_self _ _ _
  · rw [m8 P5 (p := L + 88 + lDestBump) (nQ (k := 467) (n := 1) (b := 472) rfl (by decide) (by decide) _
      ⟨Nat.le_refl _, by omega⟩), ← e5]; exact mem_writeU8_self _ _ _
  · rw [P6.bytes32 (p := L + 88 + lProto) (by rw [a8 (k := 472) rfl (by decide)]; omega)
      (nQ (k := 472) (n := 32) (b := 504) rfl (by decide) (by decide)), key_eq_iff₂.mp k6]
  · rw [o9.bytes32 (p := L + 88 + lSeeds) (by rw [a8 (k := 568) rfl (by decide)]; omega)
      (fun x hx hq => by
        rw [a8 (k := 568) rfl (by decide)] at hx
        simp only [InR] at hx hq; omega),
      oP.bytes32 (p := L + 88 + lSeeds) (by rw [a8 (k := 568) rfl (by decide)]; omega)
      (fun x hx hq => by
        rw [a8 (k := 568) rfl (by decide)] at hx
        simp only [InR] at hx hq; omega), key_eq_iff₂.mp k8]
  · exact (o1.mono fun x hx => Or.inl hx).trans (P1.mono fun x hx => by simp only [Q, InR] at hx ⊢; omega)
  · intro x hx hn
    have c : Only (fun x => InR (L.toNat + 88 + 448) 8 x ∨ InR (L.toNat + 88 + 464) 244 x) u7 w8 :=
      ((((((((o1.mono fun x hx => Or.inl hx).trans (o2.mono fun x hx => Or.inr (by unfold InR at hx ⊢; omega))).trans
        (o3.mono fun x hx => Or.inr (by unfold InR at hx ⊢; omega))).trans
        (o4.mono fun x hx => Or.inr (by unfold InR at hx ⊢; omega))).trans
        (o5.mono fun x hx => Or.inr (by unfold InR at hx ⊢; omega))).trans
        (o6.mono fun x hx => Or.inr (by unfold InR at hx ⊢; omega))).trans
        (o7.mono fun x hx => Or.inr (by unfold InR at hx ⊢; omega))).trans
        (o8.mono fun x hx => Or.inr (by unfold InR at hx ⊢; omega))).trans
        (oP.mono fun x hx => Or.inr (by unfold InR at hx ⊢; omega))
    exact c x (fun h => by rcases h with h | h; exact hn.1 h; exact hn.2 h)
  · rw [c9, cP', c8', c7', c6', ← e5, ← e4, ← e3, ← e2, ← e1]; rfl
  · rw [t9, tP, t8, t7, t6, ← e5, ← e4, ← e3, ← e2, ← e1]; rfl
  · rw [← sp8]; exact p9
  · rw [← sp8]; exact p9'
  · intro x hx
    let R := fun (y : UInt64) => InR (L.toNat + 88 + 448) 296 y
    have m : ∀ {a b : SvmState} {o n : Nat}, 448 ≤ o → o + n ≤ 744 → Only (InR (L.toNat + 88 + o) n) a b →
        Only R a b := fun h1 h2 h => h.mono fun y hy => by simp only [R, InR] at hy ⊢; omega
    have nR : ¬ R x := fun h' => by simp only [R, InR] at h'; omega
    have q2 := (m (by decide) (by decide) o1).trans (m (by decide) (by decide) o2)
    have q3 := q2.trans (m (by decide) (by decide) o3)
    have q4 := q3.trans (m (by decide) (by decide) o4)
    have q5 := q4.trans (m (by decide) (by decide) o5)
    have q7 := (q5.trans (m (by decide) (by decide) o6)).trans (m (by decide) (by decide) o7)
    have q8 := (q7.trans (m (by decide) (by decide) o8)).trans (m (by decide) (by decide) oP)
    exact ⟨q2 x nR, q3 x nR, q4 x nR, q5 x nR, q7 x nR, q8 x nR⟩

/-- The six entries of the allocation table, and the four totals they add up to. -/
theorem w1_facts {L : AccountView} {ix : UInt64} {u0 u1 u2 u3 u4 u5 u6 : SvmState} {w0 w1 w2 w3 w4 w5 : Unit}
    (fL : 0x400000000 ≤ L.toNat ∧ L.toNat + 2 ^ 24 < 2 ^ 64)
    (z224 : word u0 L lPresale = 0) (z232 : word u0 L lPool = 0) (z240 : word u0 L lTeamAmt = 0)
    (z456 : word u0 L lProtoTok = 0)
    (h0 : allocate (AccountView.dataPtr L) ix 0 u0 = .ok w0 u1) (h1 : allocate (AccountView.dataPtr L) ix 1 u1 = .ok w1 u2)
    (h2 : allocate (AccountView.dataPtr L) ix 2 u2 = .ok w2 u3) (h3 : allocate (AccountView.dataPtr L) ix 3 u3 = .ok w3 u4)
    (h4 : allocate (AccountView.dataPtr L) ix 4 u4 = .ok w4 u5) (h5 : allocate (AccountView.dataPtr L) ix 5 u5 = .ok w5 u6) :
    let K := fun (o : UInt64) => u6.mem (L + 88 + o)
    let N := fun (o : UInt64) => word u6 L (o + 8)
    let tot := fun (k : UInt8) => (if K 352 = k then N 352 else 0) + ((if K 368 = k then N 368 else 0) +
      ((if K 384 = k then N 384 else 0) + ((if K 400 = k then N 400 else 0) + ((if K 416 = k then N 416 else 0) +
      ((if K 432 = k then N 432 else 0) + 0)))))
    (K 352 ≤ 4 ∧ K 368 ≤ 4 ∧ K 384 ≤ 4 ∧ K 400 ≤ 4 ∧ K 416 ≤ 4 ∧ K 432 ≤ 4) ∧
    word u6 L lPresale = tot 1 ∧ word u6 L lPool = tot 2 ∧ word u6 L lTeamAmt = tot 3 ∧ word u6 L lProtoTok = tot 4 ∧
    Only (fun x => InR (L.toNat + 88 + 224) 24 x ∨ InR (L.toNat + 88 + 352) 96 x ∨ InR (L.toNat + 88 + 456) 8 x) u0 u6 ∧
    u6.cpiHandler = u0.cpiHandler ∧ u6.unixTimestamp = u0.unixTimestamp ∧ u6.stackSp = u0.stackSp := by
  intro K N tot
  have a0 := allocate_ok fL (by decide) h0; have a1 := allocate_ok fL (by decide) h1
  have a2 := allocate_ok fL (by decide) h2; have a3 := allocate_ok fL (by decide) h3
  have a4 := allocate_ok fL (by decide) h4; have a5 := allocate_ok fL (by decide) h5
  simp only [UInt64.reduceMul, UInt64.reduceAdd, UInt64.reduceToNat, Nat.reduceMul, Nat.reduceAdd] at a0 a1 a2 a3 a4 a5
  obtain ⟨k0, n0, l0, -, p0, q0, r0, t0, o0, c0, d0, s0⟩ := a0
  obtain ⟨k1, n1, l1, -, p1, q1, r1, t1, o1, c1, d1, s1⟩ := a1
  obtain ⟨k2, n2, l2, -, p2, q2, r2, t2, o2, c2, d2, s2⟩ := a2
  obtain ⟨k3, n3, l3, -, p3, q3, r3, t3, o3, c3, d3, s3⟩ := a3
  obtain ⟨k4, n4, l4, -, p4, q4, r4, t4, o4, c4, d4, s4⟩ := a4
  obtain ⟨k5, n5, l5, -, p5, q5, r5, t5, o5, c5, d5, s5⟩ := a5
  let E := fun (b : Nat) (x : UInt64) => InR (L.toNat + 88 + b) (448 - b) x ∨ InR (L.toNat + 88 + 224) 24 x ∨
    InR (L.toNat + 88 + 456) 8 x
  have C5 : Only (E 432) u5 u6 := o5.mono fun x hx => by simp only [E, InR] at hx ⊢; omega
  have C4 : Only (E 416) u4 u6 := (o4.mono fun x hx => by simp only [E, InR] at hx ⊢; omega).trans
    (C5.mono fun x hx => by simp only [E, InR] at hx ⊢; omega)
  have C3 : Only (E 400) u3 u6 := (o3.mono fun x hx => by simp only [E, InR] at hx ⊢; omega).trans
    (C4.mono fun x hx => by simp only [E, InR] at hx ⊢; omega)
  have C2 : Only (E 384) u2 u6 := (o2.mono fun x hx => by simp only [E, InR] at hx ⊢; omega).trans
    (C3.mono fun x hx => by simp only [E, InR] at hx ⊢; omega)
  have C1 : Only (E 368) u1 u6 := (o1.mono fun x hx => by simp only [E, InR] at hx ⊢; omega).trans
    (C2.mono fun x hx => by simp only [E, InR] at hx ⊢; omega)
  have C0 : Only (E 352) u0 u6 := (o0.mono fun x hx => by simp only [E, InR] at hx ⊢; omega).trans
    (C1.mono fun x hx => by simp only [E, InR] at hx ⊢; omega)
  have aL : ∀ o : UInt64, o.toNat ≤ 744 → (L + 88 + o).toNat = L.toNat + 88 + o.toNat := fun o ho =>
    addrL fL rfl ho
  have mK : ∀ {a : SvmState} {b : Nat} {o : UInt64}, Only (E b) a u6 → o.toNat < b → 352 ≤ o.toNat → b ≤ 448 →
      u6.mem (L + 88 + o) = a.mem (L + 88 + o) := fun h hb hb' hb'' => h _ (by
        simp only [E, InR]; rw [aL _ (by omega)]; omega)
  have mN : ∀ {a : SvmState} {b : Nat} {o : UInt64}, Only (E b) a u6 → o.toNat + 8 ≤ b → 352 ≤ o.toNat → b ≤ 448 →
      word u6 L o = word a L o := fun h hb hb' hb'' => by
    unfold FairPresale.word
    rw [h.read64r (by rw [aL _ (by omega)]; omega) (fun x hx => by
      simp only [E, InR] at hx ⊢; rw [aL _ (by omega)] at hx; omega)]
  have eK : K 352 = u0.mem (ix + 46) ∧ K 368 = u1.mem (ix + 55) ∧ K 384 = u2.mem (ix + 64) ∧
      K 400 = u3.mem (ix + 73) ∧ K 416 = u4.mem (ix + 82) ∧ K 432 = u5.mem (ix + 91) :=
    ⟨(mK C1 (by decide) (by decide) (by decide)).trans k0, (mK C2 (by decide) (by decide) (by decide)).trans k1,
     (mK C3 (by decide) (by decide) (by decide)).trans k2, (mK C4 (by decide) (by decide) (by decide)).trans k3,
     (mK C5 (by decide) (by decide) (by decide)).trans k4,
     (mK (Only.refl _ u6) (b := 448) (by decide) (by decide) (by decide)).trans k5⟩
  have eN : N 352 = (u0.readU64 (ix + 47)).toNat ∧ N 368 = (u1.readU64 (ix + 56)).toNat ∧
      N 384 = (u2.readU64 (ix + 65)).toNat ∧ N 400 = (u3.readU64 (ix + 74)).toNat ∧
      N 416 = (u4.readU64 (ix + 83)).toNat ∧ N 432 = (u5.readU64 (ix + 92)).toNat :=
    ⟨(mN (o := 360) C1 (by decide) (by decide) (by decide)).trans n0,
     (mN (o := 376) C2 (by decide) (by decide) (by decide)).trans n1,
     (mN (o := 392) C3 (by decide) (by decide) (by decide)).trans n2,
     (mN (o := 408) C4 (by decide) (by decide) (by decide)).trans n3,
     (mN (o := 424) C5 (by decide) (by decide) (by decide)).trans n4,
     (mN (o := 440) (Only.refl _ u6) (b := 448) (by decide) (by decide) (by decide)).trans n5⟩
  obtain ⟨eK0, eK1, eK2, eK3, eK4, eK5⟩ := eK
  obtain ⟨eN0, eN1, eN2, eN3, eN4, eN5⟩ := eN
  refine ⟨⟨eK0 ▸ l0, eK1 ▸ l1, eK2 ▸ l2, eK3 ▸ l3, eK4 ▸ l4, eK5 ▸ l5⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [tot]; rw [eK0, eK1, eK2, eK3, eK4, eK5, eN0, eN1, eN2, eN3, eN4, eN5, p5, p4, p3, p2, p1, p0, z224]
    omega
  · simp only [tot]; rw [eK0, eK1, eK2, eK3, eK4, eK5, eN0, eN1, eN2, eN3, eN4, eN5, q5, q4, q3, q2, q1, q0, z232]
    omega
  · simp only [tot]; rw [eK0, eK1, eK2, eK3, eK4, eK5, eN0, eN1, eN2, eN3, eN4, eN5, r5, r4, r3, r2, r1, r0, z240]
    omega
  · simp only [tot]; rw [eK0, eK1, eK2, eK3, eK4, eK5, eN0, eN1, eN2, eN3, eN4, eN5, t5, t4, t3, t2, t1, t0, z456]
    omega
  · exact (((((o0.mono fun x hx => by simp only [InR] at hx ⊢; omega).trans
      (o1.mono fun x hx => by simp only [InR] at hx ⊢; omega)).trans
      (o2.mono fun x hx => by simp only [InR] at hx ⊢; omega)).trans
      (o3.mono fun x hx => by simp only [InR] at hx ⊢; omega)).trans
      (o4.mono fun x hx => by simp only [InR] at hx ⊢; omega)).trans
      (o5.mono fun x hx => by simp only [InR] at hx ⊢; omega)
  · rw [c5, c4, c3, c2, c1, c0]
  · rw [d5, d4, d3, d2, d1, d0]
  · rw [s5, s4, s3, s2, s1, s0]

theorem bytes_zero_iff (u : SvmState) (p : UInt64) :
    bytesAt u.mem p 32 = ⟨(List.replicate 32 (0 : UInt8)).toArray⟩ ↔ Kit.key u p = (0, 0, 0, 0) := by
  let z : SvmState := { u with mem := fun _ => 0 }
  have hz : Kit.key z p = (0, 0, 0, 0) := by
    unfold Kit.key
    rw [readU64_zero (t := z) fun _ _ => rfl, readU64_zero (t := z) fun _ _ => rfl,
      readU64_zero (t := z) fun _ _ => rfl, readU64_zero (t := z) fun _ _ => rfl]
  have hb : bytesAt z.mem p 32 = ⟨(List.replicate 32 (0 : UInt8)).toArray⟩ := rfl
  rw [← hz, ← hb]; exact key_eq_iff₂.symm

theorem have_split {β γ : Type} {v : β} {f : β → SolanaM γ} {s s' : SvmState} {b : γ}
    (h : (have x := v; f x) s = .ok b s') : ∃ k : β, k = v ∧ f k s = .ok b s' := ⟨v, rfl, h⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
theorem announce_eff {pid : Key} {s s' : SvmState} {as : List AccountView} {ix len pidp : UInt64}
    {L K KT V M A P T QV QM PP PD CF : AccountView} {quote venue : UInt8} {notice window : UInt64}
    (hl : Laid s pid as ix len pidp) (hk : OwnedKept s.cpiHandler pid as) (hL : L ∈ as) (hM : M ∈ as)
    (hV : V ∈ as) (hA : A ∈ as) (hQV : QV ∈ as) (hPP : PP ∈ as) (hPD : PD ∈ as)
    (h : announce L K KT V M A P T QV QM PP PD CF quote notice window venue pidp ix s = .ok () s') :
    s.readU64 (L + 88) = 0 ∧ IsLaunch adapter pid s' L ∧ byte s' L lQuote = quote ∧ word s' L lRaised = 0 ∧
    ((∀ o ∈ termWords, s'.readU64 (L + 88 + (600 + o)) = s.readU64 (ix + (196 + o))) ∧
      s'.readU32 (L + 88 + 704) = s.readU32 (ix + 300)) ∧
    (quote ≠ 0 → keyOf s QV = keyAt s' L lQVault ∧ tokenOwner s' QV = keyOf s' A ∧ Custodial s' QV) ∧
    (word s' L lAnnounced = s.unixTimestamp.toNat ∧ word s' L lAnnounced + notice.toNat ≤ word s' L lStart ∧
      word s' L lStart < word s' L lEnd ∧ word s' L lDeadline = word s' L lEnd + window.toNat) ∧
    (keyOf s M = keyAt s' L lMint ∧ keyOf s V = keyAt s' L lVault ∧ MintBase s' M ∧
      MintAuthority s' M (if byte s' L lMintMode = 0 then none else some (keyOf s A)) ∧
      tokenMint s' V = keyOf s M ∧ tokenOwner s' V = keyOf s A ∧ ¬ Signed s A ∧
      word32 s' V 72 = 0 ∧ word32 s' V 129 = 0 ∧ tokenAmount s' V = supplyOf s' M ∧
      (∀ i : Nat, i < 6 → byte s' L (lTable + (16 * i).toUInt64) ≤ 4) ∧
      word s' L lPresale = tableTotal adapter s' L 1 ∧ word s' L lPool = tableTotal adapter s' L 2 ∧
      word s' L lTeamAmt = tableTotal adapter s' L 3 ∧ word s' L lProtoTok = tableTotal adapter s' L 4 ∧
      supplyOf s' M = word s' L lPresale + word s' L lPool + word s' L lTeamAmt + word s' L lProtoTok ∧
      word s' L lPool = poolTokensFor (word s' L lPresale) (word s' L lPoolBps) ∧ word s' L lPoolBps ≤ 9500 ∧
      word s' L lTeamAmt ≤ supplyOf s' M / 10 ∧ word s' L lVest = vestLen.toNat ∧
      (¬ Declared adapter s' L → word s' L lPoolBps = 9500 ∧ word s' L lProtoTok = 0 ∧ byte s' L lMintMode = 0 ∧
        byte s' L lLpMode = 0) ∧
      (Declared adapter s' L → keyAt s' L lDest =
        derived ((List.range (byte s' L lSeedLen).toNat).map fun i => byte s' L (lSeeds + i.toUInt64))
          (byte s' L lDestBump) (keyAt s' L lProto))) ∧
    (byte s' L lLpMode = 0 ∧ (venue = 2 → byte s' L lLpLock ≠ 2) ∧ byte s' L lLpDone = 0) ∧
    ∀ a ∈ as, KeptX pid s s' a (fun i => a = L ∧ i < 744) := by
  unfold announce at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨-, e⟩ := requireSigner_ok h1; rw [e] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨-, e⟩ := requireWritable_ok h1; rw [e] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨e, hLo⟩ := requireOwner_pid h1 hl.program; rw [e] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨rfl, rfl⟩ := ok_inj h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨cLn, e⟩ := require_ok h1; rw [e] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; rw [readDataU64_apply] at h1; obtain ⟨rfl, rfl⟩ := ok_inj h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨cL0, e⟩ := require_ok h1; rw [e] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨-, e⟩ := requireSigner_ok h1; rw [e] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨e, -, -⟩ := checkOwnedBy_ok h1; rw [e] at h
  obtain ⟨sg, s1, h1, h⟩ := bind_ok h; obtain ⟨rfl, rfl⟩ := ok_inj h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨cA, e⟩ := require_ok h1; rw [e] at h
  have h := load8_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  have lockOk := poolTerms_lp h1
  rw [poolTerms_ro _ _ _ _ _ h1] at h
  have h := jp_ro (configShape_ro _ _) h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨e, -⟩ := checkMint_ok h1; rw [e] at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; rw [checkHeld_same _ _ _ h1] at h
  extract_lets d jf jp at h
  have hj : jp () s = .ok () s' := by
    split at h
    · obtain ⟨_, s1, h1, h⟩ := bind_ok h; rw [(tokenKind_ok h1).1] at h
      obtain ⟨_, s1, h1, h⟩ := bind_ok h; rw [(require_ok h1).2] at h
      obtain ⟨r, s1, h1, h⟩ := bind_ok h; rw [checkHeld_same _ _ _ h1] at h; exact h
    · exact h
  clear h
  have sp0 := stack0 hl.stack
  have fL := hl.annFit hL
  -- the pinned protocol, found frozen: only the stack is written
  obtain ⟨b0, s0, h0, hj⟩ := bind_ok hj; obtain ⟨e, -⟩ := keyIs_ok h0; rw [e] at hj
  obtain ⟨s0, hjf, H0, hc0, ht0, hs0, hs0'⟩ : ∃ s0, jf () s0 = .ok () s' ∧ High s s0 ∧ s0.cpiHandler = s.cpiHandler ∧
      s0.unixTimestamp = s.unixTimestamp ∧ 0x200001000 ≤ s0.stackSp.toNat + 48 ∧ s0.stackSp.toNat ≤ 0x200001000 := by
    split at hj
    · obtain ⟨_, s1, h1, hj⟩ := bind_ok hj; obtain ⟨e, -⟩ := requireKey_keyOf h1; rw [e] at hj
      obtain ⟨_, s1, h1, hj⟩ := bind_ok hj
      have rL := hl.region L hL; have := hl.data
      obtain ⟨-, fr, c, t', sp⟩ := checkFrozen_ok ⟨by omega, by omega⟩ (hl.annFit hPP) (hl.annFits hPP).2.1
        (hl.annFit hPD) (hl.annFits hPD).2.1 ⟨by rw [toNat_add_small (by simp; omega)]; simp; omega,
          by rw [toNat_add_small (by simp; omega)]; simp; omega⟩ h1
      exact ⟨s1, hj, fun x hx => fr x (Or.inr (by omega)), c, t', by omega, by omega⟩
    · exact ⟨s, hj, fun _ _ => rfl, rfl, rfl, by omega, by omega⟩
  obtain ⟨now, s2, h2, h⟩ := bind_ok hjf
  obtain ⟨hnow, hm2, hc2, ht2, hsp2, hsp2'⟩ := clockNow_ok ⟨by omega, by omega⟩ h2
  rw [ht0] at hnow; rw [hc0] at hc2
  have hsp2a := UInt64.le_iff_toNat_le.mp hsp2
  have H2 : High s s2 := fun x hx => (hm2 x (by omega)).trans (H0 x hx)
  obtain ⟨supply, s3, h3, h⟩ := bind_ok h; rw [readDataU64_apply] at h3; obtain ⟨rfl, rfl⟩ := ok_inj h3
  obtain ⟨dec, s3, h3, h⟩ := bind_ok h; rw [readDataU8_apply] at h3; obtain ⟨rfl, rfl⟩ := ok_inj h3
  extract_lets jq at h
  obtain ⟨qdec, hjq⟩ : ∃ qdec, jq qdec s2 = .ok () s' := by
    split at h
    · obtain ⟨q, t, h1, h⟩ := bind_ok h; obtain ⟨rfl, rfl⟩ := pure_ok h1; exact ⟨_, h⟩
    · obtain ⟨q, t, h1, h⟩ := bind_ok h; rw [readDataU8_apply] at h1; obtain ⟨rfl, rfl⟩ := ok_inj h1; exact ⟨_, h⟩
  clear h
  have h := hjq
  obtain ⟨bump, s3, h3, h⟩ := bind_ok h; obtain ⟨rfl, rfl⟩ := ok_inj h3
  have hd : d = L + 88 := rfl
  have dL : (L + 88).toNat = L.toNat + 88 := toNat_add_small (by simp; omega)
  obtain ⟨_, u0, h4, h⟩ := bind_ok h
  obtain ⟨z0, z1, zc, zt, zs⟩ := zeroWords_ok 93 d 0 93 s2 u0 () rfl (by rw [hd, UInt64.add_zero, dL]; omega) h4
  obtain ⟨_, u1, hA0, h⟩ := bind_ok h
  obtain ⟨_, u2, hA1, h⟩ := bind_ok h
  obtain ⟨_, u3, hA2, h⟩ := bind_ok h
  obtain ⟨_, u4, hA3, h⟩ := bind_ok h
  obtain ⟨_, u5, hA4, h⟩ := bind_ok h
  obtain ⟨_, u6, hA5, h⟩ := bind_ok h
  obtain ⟨dl, u7, h6, h⟩ := bind_ok h
  -- the parameters, the modes, the protocol
  have h := load64_ok h
  obtain ⟨_, w1, g, h⟩ := bind_ok h; obtain ⟨-, e1⟩ := ok_inj g
  obtain ⟨_, w2, g, h⟩ := bind_ok h; obtain ⟨-, e2⟩ := ok_inj g
  have h := load8_ok h
  obtain ⟨_, w3, g, h⟩ := bind_ok h; obtain ⟨-, e3⟩ := ok_inj g
  have h := load8_ok h
  obtain ⟨_, w4, g, h⟩ := bind_ok h; obtain ⟨-, e4⟩ := ok_inj g
  have h := load8_ok h
  obtain ⟨_, w5, g, h⟩ := bind_ok h; obtain ⟨-, e5⟩ := ok_inj g
  obtain ⟨_, w6, c6, h⟩ := bind_ok h
  obtain ⟨_, w7, c7, h⟩ := bind_ok h
  obtain ⟨_, w8a, c8, h⟩ := bind_ok h
  obtain ⟨_, w8, cP, h⟩ := bind_ok h
  obtain ⟨b, w8', g, h⟩ := bind_ok h; obtain ⟨e, hb⟩ := keyIs_ok g; rw [e] at h
  extract_lets jv jd at h
  obtain ⟨w9, hD, hjd⟩ : ∃ w9, ((b = true ∧ w9 = w8) ∨ (b = false ∧
      derive (ix + 164) (w8.readU8 (ix + 44)).toUInt64 (ix + 45) (ix + 100) (d + lDest) w8 = .ok () w9)) ∧
      jd () w9 = .ok () s' := by
    split at h
    · rename_i hc
      have h := load8_ok h
      obtain ⟨⟨⟩, w9, g, h⟩ := bind_ok h
      refine ⟨w9, Or.inr ⟨by simpa using hc, ?_⟩, ?_⟩
      · exact g
      · exact h
    · rename_i hc
      exact ⟨w8, Or.inl ⟨by simpa using hc, rfl⟩, h⟩
  clear h
  have h := hjd
  -- the record's header, keys and times
  obtain ⟨_, x0, g, h⟩ := bind_ok h; obtain ⟨-, f0⟩ := ok_inj g
  obtain ⟨_, x1, g, h⟩ := bind_ok h; obtain ⟨-, f1⟩ := ok_inj g
  obtain ⟨_, x2, g, h⟩ := bind_ok h; obtain ⟨-, f2⟩ := ok_inj g
  obtain ⟨_, x3, g, h⟩ := bind_ok h; obtain ⟨-, f3⟩ := ok_inj g
  obtain ⟨_, x4, g, h⟩ := bind_ok h; obtain ⟨-, f4⟩ := ok_inj g
  obtain ⟨_, x5, g, h⟩ := bind_ok h; obtain ⟨-, f5⟩ := ok_inj g
  obtain ⟨_, x6, g, h⟩ := bind_ok h; obtain ⟨-, f6⟩ := ok_inj g
  obtain ⟨_, x7, c17, h⟩ := bind_ok h
  obtain ⟨_, x8, c18, h⟩ := bind_ok h
  obtain ⟨x9, hQ, hjv⟩ : ∃ x9, ((quote == 0) = true ∧ zeroWords d lQVault 4 x8 = .ok () x9 ∨
      (quote == 0) = false ∧ copyKey (d + lQVault) QV.keyPtr x8 = .ok () x9) ∧ jv () x9 = .ok () s' := by
    split at h
    · rename_i hc
      obtain ⟨⟨⟩, x9, g, h⟩ := bind_ok h
      exact ⟨x9, Or.inl ⟨hc, g⟩, h⟩
    · rename_i hc
      obtain ⟨⟨⟩, x9, g, h⟩ := bind_ok h
      exact ⟨x9, Or.inr ⟨by simpa using hc, g⟩, h⟩
  clear h
  have h := hjv
  obtain ⟨_, x10, c20, h⟩ := bind_ok h
  obtain ⟨_, x11, c21, h⟩ := bind_ok h
  obtain ⟨_, x12, g, h⟩ := bind_ok h; obtain ⟨-, f12⟩ := ok_inj g
  have h := load64_ok h
  obtain ⟨_, x13, g, h⟩ := bind_ok h; obtain ⟨-, f13⟩ := ok_inj g
  have h := load64_ok h
  obtain ⟨_, x14, g, h⟩ := bind_ok h; obtain ⟨-, f14⟩ := ok_inj g
  obtain ⟨_, x15, g, h⟩ := bind_ok h; obtain ⟨-, f15⟩ := ok_inj g
  have h := load64_ok h
  obtain ⟨_, x16, g, h⟩ := bind_ok h; obtain ⟨-, f16⟩ := ok_inj g
  have h := load64_ok h
  obtain ⟨_, x17, g, h⟩ := bind_ok h; obtain ⟨-, f17⟩ := ok_inj g
  obtain ⟨_, x18, g, h⟩ := bind_ok h; obtain ⟨-, f18⟩ := ok_inj g
  obtain ⟨base, x19, g, h⟩ := bind_ok h; obtain ⟨-, f19⟩ := ok_inj g
  obtain ⟨_, t, g, h⟩ := bind_ok h; obtain ⟨-, ft⟩ := ok_inj g
  -- the calls
  obtain ⟨_, y1, k1, h⟩ := bind_ok h
  obtain ⟨_, y2, k2, h⟩ := bind_ok h
  -- the measurements
  obtain ⟨_, y3, g, h⟩ := bind_ok h; obtain ⟨e, hMint⟩ := checkMint_ok g; rw [e] at h
  obtain ⟨_, y3, g, h⟩ := bind_ok h; rw [readDataU64_apply] at g; obtain ⟨rfl, rfl⟩ := ok_inj g
  obtain ⟨_, y3, g, h⟩ := bind_ok h; obtain ⟨cS, e⟩ := require_ok g; rw [e] at h
  obtain ⟨_, y4, g, h⟩ := bind_ok h; obtain ⟨e1, hS⟩ := checkSealed_ok g
  obtain ⟨e, hQC⟩ : s' = y4 ∧ (quote ≠ 0 → tokenOwner y4 QV = keyOf y4 A ∧ Custodial y4 QV) := by
    split at h
    · obtain ⟨e, a, b⟩ := checkCustody_ok h; exact ⟨e, fun _ => ⟨a, b⟩⟩
    · rename_i hc
      exact ⟨(pure_ok h).2, fun hq => absurd (by simpa using hc) hq⟩
  subst e; subst e1
  -- bounds
  have hdl : dataLen s L = 744 := by
    have : s.readU64 (L + ABI.accDataLenOffset) = launchSize := by simpa using cLn
    unfold dataLen; rw [show L + 80 = L + ABI.accDataLenOffset from rfl, this]; rfl
  have fM := hl.annFit hM; have fV := hl.annFit hV; have fA := hl.annFit hA
  have rL := hl.region L hL
  have hix : 0x400000000 ≤ ix.toNat ∧ ix.toNat + 2 ^ 20 < 2 ^ 64 := by
    have := hl.data; have := pidp.toNat_lt; unfold dataLen at rL hdl; omega
  have ixL : L.toNat + 88 + 744 + 10240 ≤ ix.toNat := by rw [← hdl]; exact rL.2.2
  -- what the stores may change: the launch's data and the stack
  let PA := Allowed s as (fun a i => a = L ∧ i < 744)
  have toPA : ∀ {a b : SvmState} {Q : UInt64 → Prop},
      (∀ x, Q x → (L.toNat + 88 ≤ x.toNat ∧ x.toNat < L.toNat + 832) ∨ x.toNat < 0x400000000) →
      Only Q a b → Only PA a b := fun hQ hab => hab.mono fun x hx => by
    rcases hQ x hx with h' | h'
    · exact Or.inr ⟨L, hL, x.toNat - L.toNat - 88, by omega, by rw [hdl]; omega, rfl, by omega⟩
    · exact Or.inl h'
  have ixPA : ∀ o : UInt64, o.toNat < 2 ^ 19 → ¬ PA (ix + o) := fun o ho hp => by
    have e : (ix + o).toNat = ix.toNat + o.toNat := toNat_add_small (by omega)
    rcases hp with hp | ⟨a, ha, i, h1, h2, ⟨rfl, h3⟩⟩
    · omega
    · omega
  -- the segments of stores
  have O1 : Only PA s s2 := Above.annOnly H2
  have O2 : Only PA s2 u0 := toPA (fun x hx => Or.inl (by
    rw [hd, UInt64.add_zero, dL] at hx; unfold InR at hx; omega)) z0
  have zw : ∀ (j : Nat) (o : UInt64), j < 93 → o.toNat = 8 * j → word u0 L o = 0 := fun j o hj ho => by
    have := z1 j hj
    rw [hd, UInt64.add_zero, show ((8 * j : Nat).toUInt64) = o from UInt64.toNat_inj.mp (by
      rw [ho, tnu _ (by omega)])] at this
    unfold FairPresale.word; rw [this]; rfl
  obtain ⟨⟨kk0, kk1, kk2, kk3, kk4, kk5⟩, tP, tPo, tT, tPr, O3', fc3, ft3, fs3⟩ :=
    w1_facts fL (zw 28 _ (by decide) rfl) (zw 29 _ (by decide) rfl) (zw 30 _ (by decide) rfl)
      (zw 57 _ (by decide) rfl) hA0 hA1 hA2 hA3 hA4 hA5
  have O3 : Only PA u0 u6 := toPA (fun x hx => Or.inl (by unfold InR at hx; omega)) O3'
  have sp6 : u6.stackSp = s2.stackSp := fs3.trans zs
  obtain ⟨aT1, aT2, aT3, aT4, aT5, aT6, aT7, aTz, aTnz, aTm, aTc, aTt, aTs1, aTs2⟩ :=
    announceTerms_ok (by rw [sp6]; omega) ⟨by rw [sp6]; omega, by omega⟩ h6
  have aTs2' := UInt64.le_iff_toNat_le.mp aTs2
  have O4 : Only PA u6 u7 := fun x hx => aTm x (UInt64.le_iff_toNat_le.mpr (by
    have : ¬ x.toNat < 0x400000000 := fun h' => hx (Or.inl h')
    rw [sp6]; omega))
  obtain ⟨vB, vMM, vLM, vSL, vDB, vPr, vSe, vDe, O5', fr8, c9', t9', p9a, p9b, xw, o9'⟩ :=
    w3a_facts fL hix ⟨by rw [sp6] at aTs1; omega, by rw [sp6] at aTs2'; omega⟩ e1 e2 e3 e4 e5 c6 c7 c8 cP hD
  have O5 : Only PA u7 w9 := toPA (fun x hx => by unfold InR at hx; omega) O5'
  obtain ⟨tMag, tMint, tVault, tAnn, tStart, tEnd, tDl, tVest, O6', fc6, ft6, fs6, xx, tQ, tQV⟩ :=
    w3b_facts fL f0 f1 f2 f3 f4 f5 f6 c17 c18 hQ c20 c21 f12 f13 f14 f15 f16 f17 f18 (f19 ▸ ft)
  have O6 : Only PA w9 t := toPA (fun x hx => Or.inl (by unfold InR at hx; omega)) O6'
  have OT : Only PA s t := O1.trans (O2.trans (O3.trans (O4.trans (O5.trans O6))))
  -- the calls keep the program's accounts
  have ct : t.cpiHandler = s.cpiHandler := by rw [fc6, c9', aTc, fc3, zc, hc2]
  have spt : 0x100000000 + 448 + 376 ≤ t.stackSp.toNat ∧ t.stackSp.toNat ≤ 0x200001000 := by
    have e6 := congrArg UInt64.toNat sp6; have e7 := congrArg UInt64.toNat fs6
    constructor <;> omega
  obtain ⟨ko1, kc1, -, kl1, kb1⟩ := keeps_tokenTransferChecked pid as _ _ _ _ _ _ _ _ _ _ (Laid.placed hl)
    (by rw [ct]; exact hk) ⟨by omega, spt.2⟩ k1
  have kl1' := UInt64.le_iff_toNat_le.mp kl1
  obtain ⟨ko2, -, -, -, -⟩ := keeps_tokenTransferCheckedSigned pid as _ _ _ _ _ _ _ _ _ _ _ _ _ (Laid.placed hl)
    (by rw [kc1, ct]; exact hk) ⟨by omega, by omega⟩ k2
  have ko := ko1.trans ko2
  have KX := keptX_of hl OT ko
  -- reading back: the machine before, outside the launch's data
  have nPA : ∀ x : UInt64, 0x400000000 ≤ x.toNat → (x.toNat < L.toNat + 88 ∨ L.toNat + 832 ≤ x.toNat) → ¬ PA x :=
    fun x h1 h2 hp => by
      rcases hp with hp | ⟨a, ha, i, e1, e2, ⟨rfl, e3⟩⟩
      · omega
      · omega
  have S7 : Only PA s u7 := O1.trans (O2.trans (O3.trans O4))
  have S6 : Only PA s u6 := O1.trans (O2.trans O3)
  have ixo : ∀ o : UInt64, o.toNat < 2 ^ 19 → (ix + o).toNat = ix.toNat + o.toNat := fun o ho => toNat_add_small (by omega)
  have mS : ∀ {u : SvmState}, Only PA s u → ∀ o : UInt64, o.toNat < 2 ^ 18 → u.mem (ix + o) = s.mem (ix + o) :=
    fun hu o ho => hu _ (ixPA o (by omega))
  have rS : ∀ {u : SvmState}, Only PA s u → ∀ o : UInt64, o.toNat < 2 ^ 17 → u.readU64 (ix + o) = s.readU64 (ix + o) :=
    fun hu o ho => readU64_congr fun k hk => by
      have := UInt64.lt_iff_toNat_lt.mp hk; simp at this
      rw [UInt64.add_assoc]; exact mS hu _ (by rw [toNat_add_small (by omega)]; omega)
  -- the launch's data after the calls: as before them
  have oLt : ownerOf t L = pid := (OT.ownerOf hl hL).trans hLo
  have nLt : t.readU64 (L + 80) = 744 := by
    rw [OT.read64h hl hL (o := 80) (by decide)]; unfold dataLen at hdl
    exact UInt64.toNat_inj.mp (by rw [hdl]; rfl)
  have kv64 : ∀ o : UInt64, o.toNat + 8 ≤ 744 → s'.readU64 (L + 88 + o) = t.readU64 (L + 88 + o) := fun o ho =>
    ko.annRead64 hL oLt (by rw [nLt]; exact ho) (by rw [nLt]; decide)
  have kvb : ∀ o : UInt64, o.toNat + 32 ≤ 744 → bytesAt s'.mem (L + 88 + o) 32 = bytesAt t.mem (L + 88 + o) 32 :=
    fun o ho => ko.annBytes32 hL oLt (by rw [nLt]; exact ho) (by rw [nLt]; decide)
  have kvm : ∀ o : UInt64, o.toNat < 744 → s'.mem (L + 88 + o) = t.mem (L + 88 + o) := fun o ho =>
    ((ko L hL).1 oLt).2.2.1 o (by rw [nLt]; exact UInt64.lt_iff_toNat_lt.mpr ho) (by omega)
  have aL : ∀ o : UInt64, o.toNat ≤ 744 → (L + 88 + o).toNat = L.toNat + 88 + o.toNat := fun o ho => addrL fL rfl ho
  -- the record's words: from the stores, to the state before the calls
  have O4' : Only (fun x => x.toNat < 0x400000000) u6 u7 := fun x hx => aTm x (UInt64.le_iff_toNat_le.mpr (by
    rw [sp6]; omega))
  let QT := fun x : UInt64 => InR (L.toNat + 88 + 448) 8 x ∨ InR (L.toNat + 88 + 464) 244 x ∨
    x.toNat < 0x400000000 ∨ InR (L.toNat + 88) 224 x ∨ InR (L.toNat + 88 + 248) 8 x ∨ InR (L.toNat + 88 + 312) 8 x
  have W1T : Only QT u6 t := ((O4'.mono fun x hx => by simp only [QT]; omega).trans
    (O5'.mono fun x hx => by simp only [QT, InR] at hx ⊢; omega)).trans
    (O6'.mono fun x hx => by simp only [QT, InR] at hx ⊢; omega)
  have u6t : ∀ o : UInt64, (224 ≤ o.toNat ∧ o.toNat + 8 ≤ 248 ∨ 352 ≤ o.toNat ∧ o.toNat + 8 ≤ 448 ∨
      456 ≤ o.toNat ∧ o.toNat + 8 ≤ 464) → word t L o = word u6 L o := fun o ho => by
    unfold FairPresale.word
    rw [W1T.read64r (by rw [aL o (by omega)]; omega) (fun x hx hq => by
      rw [aL o (by omega)] at hx; simp only [QT, InR] at hx hq; omega)]
  have u6m : ∀ o : UInt64, 352 ≤ o.toNat → o.toNat < 448 → t.mem (L + 88 + o) = u6.mem (L + 88 + o) := fun o h1 h2 =>
    W1T _ (fun hq => by have := aL o (by omega); simp only [QT, InR] at hq; omega)
  have w9t : ∀ o : UInt64, 448 ≤ o.toNat → o.toNat + 8 ≤ 744 → t.readU64 (L + 88 + o) = w9.readU64 (L + 88 + o) :=
    fun o h1 h2 => O6'.read64r (by rw [aL o (by omega)]; omega) (fun x hx hq => by
      rw [aL o (by omega)] at hx; simp only [InR] at hx hq; omega)
  have w9m : ∀ o : UInt64, 448 ≤ o.toNat → o.toNat < 744 → t.mem (L + 88 + o) = w9.mem (L + 88 + o) := fun o h1 h2 =>
    O6' _ (fun hq => by have := aL o (by omega); simp only [InR] at hq; omega)
  have w9b : ∀ o : UInt64, 448 ≤ o.toNat → o.toNat + 32 ≤ 744 →
      bytesAt t.mem (L + 88 + o) 32 = bytesAt w9.mem (L + 88 + o) 32 :=
    fun o h1 h2 => O6'.bytes32 (by rw [aL o (by omega)]; omega) (fun x hx hq => by
      rw [aL o (by omega)] at hx; simp only [InR] at hx hq; omega)
  -- the words of s' the slots read
  have wS : ∀ o : UInt64, o.toNat + 8 ≤ 744 → word s' L o = (t.readU64 (L + 88 + o)).toNat := fun o ho => by
    unfold FairPresale.word; rw [kv64 o ho]
  have bS : ∀ o : UInt64, o.toNat < 744 → byte s' L o = t.mem (L + 88 + o) := fun o ho => kvm o ho
  -- the data after the record's stores, as the machine before
  have w9s : ∀ x : UInt64, 0x400000000 ≤ x.toNat → (x.toNat < L.toNat + 88 ∨ L.toNat + 832 ≤ x.toNat) →
      w9.mem x = s.mem x := fun x h1 h2 =>
    (O5' x (fun hq => by simp only [InR] at hq; omega)).trans (S7 x (nPA x h1 h2))
  have ixm : ∀ {u : SvmState}, (∀ x : UInt64, L.toNat + 832 ≤ x.toNat → u.mem x = w9.mem x) →
      ∀ o : UInt64, o.toNat < 2 ^ 18 → u.mem (ix + o) = s.mem (ix + o) := fun hu o ho => by
    have e := ixo o (by omega)
    rw [hu _ (by omega), w9s _ (by omega) (by omega)]
  have ixr : ∀ {u : SvmState}, (∀ x : UInt64, L.toNat + 832 ≤ x.toNat → u.mem x = w9.mem x) →
      ∀ o : UInt64, o.toNat < 2 ^ 17 → u.readU64 (ix + o) = s.readU64 (ix + o) := fun hu o ho =>
    readU64_congr fun k hk => by
      have := UInt64.lt_iff_toNat_lt.mp hk; simp at this
      rw [UInt64.add_assoc]; exact ixm hu _ (by rw [toNat_add_small (by omega)]; omega)
  have x12w : ∀ x : UInt64, L.toNat + 832 ≤ x.toNat → x12.mem x = w9.mem x := fun x hx => (xx x (Or.inr hx)).2.2.1
  have x13w : ∀ x : UInt64, L.toNat + 832 ≤ x.toNat → x13.mem x = w9.mem x := fun x hx => (xx x (Or.inr hx)).2.2.2.1
  have r6 : ∀ o : UInt64, o.toNat < 2 ^ 17 → u6.readU64 (ix + o) = s.readU64 (ix + o) := fun o ho => rS S6 o ho
  have hAnn : word s' L lAnnounced = s.unixTimestamp.toNat := by rw [wS _ (by decide), tAnn, hnow]
  have hSt : word s' L lStart = (s.readU64 (ix + 2)).toNat := by rw [wS _ (by decide), tStart, ixr x12w _ (by decide)]
  have hEn : word s' L lEnd = (s.readU64 (ix + 10)).toNat := by rw [wS _ (by decide), tEnd, ixr x13w _ (by decide)]
  have hDl : word s' L lDeadline = dl.toNat := by rw [wS _ (by decide), tDl]
  have F1L : word s' L lAnnounced = s.unixTimestamp.toNat ∧ word s' L lAnnounced + notice.toNat ≤ word s' L lStart ∧
      word s' L lStart < word s' L lEnd ∧ word s' L lDeadline = word s' L lEnd + window.toNat := by
    rw [hAnn, hSt, hEn, hDl, aT3, r6 _ (by decide), ← r6 2 (by decide), ← hnow]
    refine ⟨rfl, aT1, ?_, rfl⟩
    rw [← r6 10 (by decide)]; exact UInt64.lt_iff_toNat_lt.mp aT2
  -- the keys of the run's accounts lie outside the launch's data
  have hdr : ∀ a ∈ as, ∀ i : Nat, i < 40 → 0x400000000 ≤ (a + i.toUInt64).toNat ∧
      ((a + i.toUInt64).toNat < L.toNat + 88 ∨ L.toNat + 832 ≤ (a + i.toUInt64).toNat) := fun a ha i hi => by
    have fa := hl.annFit ha
    have e : (a + i.toUInt64).toNat = a.toNat + i := by rw [toNat_add_small] <;> rw [tnu _ (by omega)] <;> omega
    rw [e]
    by_cases hal : a = L
    · subst hal; omega
    · rcases hl.apart a ha L hL hal with h' | h' <;> unfold dataLen at h' hdl <;> omega
  have keyS : ∀ {u : SvmState} {a : AccountView}, a ∈ as →
      (∀ x : UInt64, (x.toNat < L.toNat + 88 ∨ L.toNat + 832 ≤ x.toNat) → u.mem x = w9.mem x) →
      bytesAt u.mem (a + 8) 32 = bytesAt s.mem (a + 8) 32 := fun ha hu => bytesAt_congr fun i hi => by
    have e8 : (8 : UInt64).toNat = 8 := rfl
    rw [UInt64.add_assoc, show (8 : UInt64) + i.toUInt64 = (8 + i : Nat).toUInt64 by
      apply UInt64.toNat_inj.mp
      rw [tnu (8 + i) (by omega), toNat_add_small (by rw [tnu i (by omega)]; omega), tnu i (by omega), e8]]
    obtain ⟨h1, h2⟩ := hdr _ ha (8 + i) (by omega)
    rw [hu _ h2, w9s _ h1 h2]
  have hMk : keyOf s M = keyAt s' L lMint := by
    unfold keyAt; rw [kvb _ (by decide), key_eq_iff₂.mp tMint]
    exact (keyS hM fun x hx => (xx x hx).1).symm
  have hVk : keyOf s V = keyAt s' L lVault := by
    unfold keyAt; rw [kvb _ (by decide), key_eq_iff₂.mp tVault]
    exact (keyS hV fun x hx => (xx x hx).2.1).symm
  have hHeld : byte s' L lMintMode = s.mem (ix + 42) := by
    rw [bS _ (by decide), w9m _ (by decide) (by decide), vMM]; rfl
  have hKA : keyOf s' A = keyOf s A := (KX A hA).keyOf
  have hKM : keyOf s' M = keyOf s M := (KX M hM).keyOf
  obtain ⟨hMB, -, hm0, hm1⟩ := hMint
  have hMA : MintAuthority s' M (if byte s' L lMintMode = 0 then none else some (keyOf s A)) := by
    rw [hHeld]
    by_cases h0 : s.mem (ix + 42) = 0
    · rw [if_pos h0]; exact hm0 h0
    · rw [if_neg h0]; obtain ⟨a1, a2⟩ := hm1 h0; exact ⟨a1, by rw [← a2, hKA]⟩
  obtain ⟨sMint, sOwn, s72, s129, sAmt⟩ := hS
  have hsup : supplyOf s' M = (s2.readU64 (M + 88 + 36)).toNat := by
    have c : s'.readU64 (M + 88 + 36) = s2.readU64 (M + 88 + 36) := by simpa using cS
    show (s'.readU64 (M + 88 + 36)).toNat = _; rw [c]
  have tb : ∀ o : UInt64, 352 ≤ o.toNat → o.toNat < 448 → byte s' L o = u6.mem (L + 88 + o) := fun o h1 h2 =>
    (bS o (by omega)).trans (u6m o h1 h2)
  have tw : ∀ o : UInt64, (224 ≤ o.toNat ∧ o.toNat + 8 ≤ 248 ∨ 352 ≤ o.toNat ∧ o.toNat + 8 ≤ 448 ∨
      456 ≤ o.toNat ∧ o.toNat + 8 ≤ 464) → word s' L o = word u6 L o := fun o ho => by
    rw [wS o (by omega)]; exact u6t o ho
  have tt : ∀ k : UInt8, tableTotal adapter s' L k =
      (if byte s' L 352 = k then word s' L 360 else 0) + ((if byte s' L 368 = k then word s' L 376 else 0) +
      ((if byte s' L 384 = k then word s' L 392 else 0) + ((if byte s' L 400 = k then word s' L 408 else 0) +
      ((if byte s' L 416 = k then word s' L 424 else 0) + ((if byte s' L 432 = k then word s' L 440 else 0) + 0))))) :=
    fun k => rfl
  have tt' : ∀ k : UInt8, tableTotal adapter s' L k =
      (if u6.mem (L + 88 + 352) = k then word u6 L (352 + 8) else 0) +
      ((if u6.mem (L + 88 + 368) = k then word u6 L (368 + 8) else 0) +
      ((if u6.mem (L + 88 + 384) = k then word u6 L (384 + 8) else 0) +
      ((if u6.mem (L + 88 + 400) = k then word u6 L (400 + 8) else 0) +
      ((if u6.mem (L + 88 + 416) = k then word u6 L (416 + 8) else 0) +
      ((if u6.mem (L + 88 + 432) = k then word u6 L (432 + 8) else 0) + 0))))) := fun k => by
    rw [tt, tb 352 (by decide) (by decide), tb 368 (by decide) (by decide), tb 384 (by decide) (by decide),
      tb 400 (by decide) (by decide), tb 416 (by decide) (by decide), tb 432 (by decide) (by decide),
      tw 360 (by decide), tw 376 (by decide), tw 392 (by decide), tw 408 (by decide), tw 424 (by decide),
      tw 440 (by decide)]
    rfl
  have hbps : word s' L lPoolBps = (s.readU64 (ix + 34)).toNat := by
    rw [wS _ (by decide), w9t _ (by decide) (by decide), vB, rS S7 _ (by decide)]
  have hkinds : ∀ i : Nat, i < 6 → byte s' L (lTable + (16 * i).toUInt64) ≤ 4 := fun i hi => by
    match i, hi with
    | 0, _ => exact (tb 352 (by decide) (by decide)) ▸ kk0
    | 1, _ => exact (tb 368 (by decide) (by decide)) ▸ kk1
    | 2, _ => exact (tb 384 (by decide) (by decide)) ▸ kk2
    | 3, _ => exact (tb 400 (by decide) (by decide)) ▸ kk3
    | 4, _ => exact (tb 416 (by decide) (by decide)) ▸ kk4
    | 5, _ => exact (tb 432 (by decide) (by decide)) ▸ kk5
  -- the protocol's id, seeds and bump, as the data gave them
  have oi : ∀ (c : UInt64) (i : Nat), c.toNat + i < 2 ^ 17 → (c + i.toUInt64).toNat = c.toNat + i := fun c i h => by
    rw [toNat_add_small (by rw [tnu i (by omega)]; omega), tnu i (by omega)]
  have u7s : ∀ o : UInt64, o.toNat < 2 ^ 18 → u7.mem (ix + o) = s.mem (ix + o) := fun o ho => mS S7 o ho
  have ixL' : ∀ o : UInt64, o.toNat < 2 ^ 18 → L.toNat + 832 ≤ (ix + o).toNat := fun o ho => by
    rw [ixo o (by omega)]; omega
  have kP : keyAt s' L lProto = bytesAt s.mem (ix + 100) 32 := by
    unfold keyAt; rw [kvb _ (by decide), w9b _ (by decide) (by decide), vPr]
    exact bytesAt_congr fun i hi => by
      have e := oi 100 i (by simp; omega)
      rw [UInt64.add_assoc]
      exact ((xw _ (Or.inr (ixL' _ (by rw [e]; simp; omega)))).2.2.2.1).trans (u7s _ (by rw [e]; simp; omega))
  have kS0 : ∀ u : SvmState, (∀ o : UInt64, o.toNat < 2 ^ 17 → u.readU64 (ix + o) = s.readU64 (ix + o)) →
      Kit.key u (ix + 100) = Kit.key s (ix + 100) := fun u hu => by
    unfold Kit.key; simp only [UInt64.add_assoc, UInt64.reduceAdd]
    rw [hu 100 (by decide), hu 108 (by decide), hu 116 (by decide), hu 124 (by decide)]
  have r8 : ∀ o : UInt64, o.toNat < 2 ^ 17 → w8.readU64 (ix + o) = s.readU64 (ix + o) := fun o ho =>
    readU64_congr fun k hk => by
      have := UInt64.lt_iff_toNat_lt.mp hk; simp at this
      rw [UInt64.add_assoc]
      have e : (o + k).toNat = o.toNat + k.toNat := toNat_add_small (by omega)
      exact ((xw _ (Or.inr (ixL' _ (by rw [e]; omega)))).2.2.2.2.2).trans (u7s _ (by rw [e]; omega))
  have m8 : ∀ o : UInt64, o.toNat < 2 ^ 18 → w8.mem (ix + o) = s.mem (ix + o) := fun o ho =>
    ((xw _ (Or.inr (ixL' o ho))).2.2.2.2.2).trans (u7s o ho)
  have m6 : ∀ o : UInt64, o.toNat < 2 ^ 18 → u6.mem (ix + o) = s.mem (ix + o) := fun o ho => mS S6 o ho
  have hND : ¬ Declared adapter s' L → word s' L lPoolBps = 9500 ∧ word s' L lProtoTok = 0 ∧
      byte s' L lMintMode = 0 ∧ byte s' L lLpMode = 0 := by
    intro hnd
    have hz : keyAt s' L lProto = ⟨(List.replicate 32 (0 : UInt8)).toArray⟩ := Classical.not_not.mp hnd
    rw [kP] at hz
    obtain ⟨z1, z2, z3, z4⟩ := aTz ((kS0 u6 r6).trans ((bytes_zero_iff s _).mp hz))
    refine ⟨by rw [hbps, ← r6 34 (by decide), z2], by rw [tw lProtoTok (by decide), z1], ?_, ?_⟩
    · rw [hHeld, ← m6 42 (by decide), z3]
    · rw [bS _ (by decide), w9m _ (by decide) (by decide), vLM]
      show w2.mem (ix + 43) = 0
      rw [(xw _ (Or.inr (ixL' 43 (by decide)))).1, u7s 43 (by decide), ← m6 43 (by decide), z4]
  have hDe : Declared adapter s' L → keyAt s' L lDest =
      derived ((List.range (byte s' L lSeedLen).toNat).map fun i => byte s' L (lSeeds + i.toUInt64))
        (byte s' L lDestBump) (keyAt s' L lProto) := by
    intro hd
    have hnz : Kit.key s (ix + 100) ≠ (0, 0, 0, 0) := fun h' => hd (by
      show keyAt s' L lProto = _; rw [kP]; exact (bytes_zero_iff s _).mpr h')
    have hb' : b = false := by
      cases b
      · rfl
      · exact absurd (hb.mp rfl) (by rw [kS0 w8 r8]; exact hnz)
    have dv := vDe hb'
    have n44 : byte s' L lSeedLen = s.mem (ix + 44) := by
      rw [bS _ (by decide), w9m _ (by decide) (by decide), vSL]
      show w3.mem (ix + 44) = _
      rw [(xw _ (Or.inr (ixL' 44 (by decide)))).2.1, u7s 44 (by decide)]
    have n32 : (s.mem (ix + 44)).toNat ≤ 32 := by
      have := (aTnz (fun h' => hnz ((kS0 u6 r6).symm.trans h'))).1; rw [m6 44 (by decide)] at this
      exact UInt8.le_iff_toNat_le.mp this
    have bump : byte s' L lDestBump = w8.mem (ix + 45) := by
      rw [bS _ (by decide), w9m _ (by decide) (by decide), vDB, m8 45 (by decide)]
      show w4.mem (ix + 45) = _
      rw [(xw _ (Or.inr (ixL' 45 (by decide)))).2.2.1, u7s 45 (by decide)]
    have proto : keyAt s' L lProto = bytesAt w8.mem (ix + 100) 32 := by
      rw [kP]; exact bytesAt_congr fun i hi => by
        have e := oi 100 i (by simp; omega)
        rw [UInt64.add_assoc, m8 _ (by rw [e]; simp; omega)]
    have seeds : w8.readBytes (ix + 164) (w8.readU8 (ix + 44)).toUInt64.toNat =
        (List.range (byte s' L lSeedLen).toNat).map fun i => byte s' L (lSeeds + i.toUInt64) := by
      rw [readBytes_eq, n44, show (w8.readU8 (ix + 44)).toUInt64.toNat = (s.mem (ix + 44)).toNat by
        rw [UInt8.toNat_toUInt64]; exact congrArg UInt8.toNat (m8 44 (by decide))]
      refine List.map_congr_left fun i hi => ?_
      have hi' := List.mem_range.mp hi
      have e := oi 164 i (by simp; omega)
      have e2 : (lSeeds + i.toUInt64).toNat = 568 + i := oi 568 i (by simp; omega)
      rw [show byte s' L (lSeeds + i.toUInt64) = s'.mem (L + 88 + (lSeeds + i.toUInt64)) from rfl,
        kvm _ (by rw [e2]; omega), w9m _ (by rw [e2]; omega) (by rw [e2]; omega), ← UInt64.add_assoc,
        (bytesAt_eq_iff.mp vSe) i (by omega), UInt64.add_assoc, m8 _ (by rw [e]; simp; omega),
        (xw _ (Or.inr (ixL' _ (by rw [e]; simp; omega)))).2.2.2.2.1, u7s _ (by rw [e]; simp; omega)]
    show bytesAt s'.mem (L + 88 + lDest) 32 = _
    rw [kvb _ (by decide), w9b _ (by decide) (by decide), dv, seeds, bump, proto]
  have hL0 : s.readU64 (L + 88) = 0 := by simpa using cL0
  have hLs' : IsLaunch adapter pid s' L := by
    refine ⟨(KX L hL).owner hLo, ?_, ?_⟩
    · rw [(KX L hL).len hLo]; unfold dataLen at hdl; exact UInt64.toNat_inj.mp (by rw [hdl]; rfl)
    · have := kv64 0 (by decide); simp only [UInt64.add_zero] at this; rw [this]; exact tMag
  have hQb : byte s' L lQuote = quote := by rw [bS _ (by decide)]; exact tQ
  have hQk : quote ≠ 0 → keyOf s QV = keyAt s' L lQVault := fun hq => by
    unfold keyAt; rw [kvb _ (by decide), key_eq_iff₂.mp (tQV (by simpa using hq))]
    exact (keyS hQV fun x hx => (xx x hx).2.2.2.2).symm
  have hR0 : word s' L lRaised = 0 := by
    have e256 := addrL fL (o := lRaised) (k := 256) rfl (by decide)
    rw [wS _ (by decide), W1T.read64r (by rw [e256]; omega) (fun x hx hq => by
      rw [e256] at hx; simp only [QT, InR] at hx hq; omega),
      O3'.read64r (by rw [e256]; omega) (fun x hx hq => by
      rw [e256] at hx; simp only [InR] at hx hq; omega)]
    exact zw 32 _ (by decide) rfl
  -- the pool and LP terms, copied from the data
  obtain ⟨oPc, -, -, -⟩ := copyPoolTerms_ok fL cP
  obtain ⟨vw, v32⟩ := copyPoolTerms_vals fL ⟨by omega, by omega⟩ cP
  have hTerms : (∀ o ∈ termWords, s'.readU64 (L + 88 + (600 + o)) = s.readU64 (ix + (196 + o))) ∧
      s'.readU32 (L + 88 + 704) = s.readU32 (ix + 300) := by
    have ixD : ∀ q : UInt64, q.toNat ≤ 400 → ∀ x, InR (ix + q).toNat 8 x → ¬ InR (L.toNat + 88 + 600) 108 x :=
      fun q hq x hx hy => by rw [ixo q (by omega)] at hx; simp only [InR] at hx hy; omega
    refine ⟨fun o ho => ?_, ?_⟩
    · have ho' : o.toNat ≤ 96 := by
        simp only [termWords, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have e1 : (600 + o).toNat = 600 + o.toNat := toNat_add_small (by simp; omega)
      have e2 : (196 + o).toNat = 196 + o.toNat := toNat_add_small (by simp; omega)
      rw [kv64 _ (by omega), w9t _ (by omega) (by omega),
        o9'.read64r (by rw [aL _ (by omega)]; omega) (fun x hx hq => by
          rw [aL _ (by omega)] at hx; simp only [InR] at hx hq; omega),
        vw o ho, ← oPc.read64r (by rw [ixo _ (by omega)]; omega) (ixD _ (by omega)), r8 _ (by omega)]
    · have a704 : (L + 88 + 704).toNat = L.toNat + 88 + 704 := aL 704 (by decide)
      have i300 : (ix + 300).toNat = ix.toNat + 300 := ixo 300 (by decide)
      rw [readU32_congr (s := t) fun k hk => by
          have := UInt64.lt_iff_toNat_lt.mp hk
          rw [UInt64.add_assoc]; exact kvm _ (by rw [toNat_add_small (by simp at this ⊢; omega)]; simp at this ⊢; omega),
        O6'.read32r (by omega) (fun x hx hq => by rw [a704] at hx; simp only [InR] at hx hq; omega),
        o9'.read32r (by omega) (fun x hx hq => by rw [a704] at hx; simp only [InR] at hx hq; omega),
        v32, ← oPc.read32r (p := ix + 300) (by rw [i300]; have := hix.2; omega) (fun x hx hq => by rw [i300] at hx; simp only [InR] at hx hq; omega)]
      exact readU32_congr fun k hk => by
        have := UInt64.lt_iff_toNat_lt.mp hk
        rw [UInt64.add_assoc]; exact m8 _ (by rw [toNat_add_small (by simp at this ⊢; omega)]; simp at this ⊢; omega)
  -- Both protocol branches reject the legacy byte. The new pool terms occupy [600,708),
  -- so the completion flag retains the zero written by zeroWords.
  have legacy : byte s' L lLpMode = 0 := by
    have checked : u6.mem (ix + 43) = 0 := by
      by_cases d : Kit.key u6 (ix + 100) = (0, 0, 0, 0)
      · exact (aTz d).2.2.2
      · exact (aTnz d).2
    rw [bS _ (by decide), w9m _ (by decide) (by decide), vLM]
    show w2.mem (ix + 43) = 0
    rw [(xw _ (Or.inr (ixL' 43 (by decide)))).1, u7s 43 (by decide), ← m6 43 (by decide), checked]
  have mode : venue = 2 → byte s' L lLpLock ≠ 2 := by
    intro hv
    have eq := mem_of_readU64_eq (hTerms.1 0 (by simp [termWords])) 1 (by decide)
    rw [UInt64.add_assoc (L + 88), UInt64.add_assoc ix] at eq
    have same : byte s' L lLpLock = s.mem (ix + 197) := eq
    exact fun bad => lockOk hv (same.symm.trans bad)
  have pending : byte s' L lLpDone = 0 := by
    have p : (L + 88 + lLpDone).toNat = L.toNat + 88 + 708 := aL lLpDone (by decide)
    have z : u0.readU64 (L + 88 + 704) = 0 := UInt64.toNat_inj.mp (zw 88 704 (by decide) rfl)
    have z' := (mem_of_word z).2.2.2.2.1
    rw [UInt64.add_assoc] at z'
    rw [bS _ (by decide), w9m _ (by decide) (by decide),
      O5' _ (by simp only [InR, p]; omega), aTm _ (UInt64.le_iff_toNat_le.mpr (by rw [p, sp6]; omega)),
      O3' _ (by simp only [InR, p]; omega)]
    exact z'
  refine ⟨hL0, hLs', hQb, hR0, hTerms, fun hq => ⟨hQk hq, (hQC hq).1, (hQC hq).2⟩, F1L, ⟨hMk, hVk, hMB, hMA, by rw [sMint, hKM], by rw [← sOwn, hKA], ?_, s72, s129,
    by rw [sAmt, hsup], hkinds, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [wS _ (by decide), tVest], hND, hDe⟩, ⟨legacy, mode, pending⟩, KX⟩
  · have : (!(s.readU8 (A + 1) != 0)) = true := cA
    have h1 : s.readU8 (A + 1) = 0 := by simpa using this
    exact fun h2 => h2 h1
  · rw [tw lPresale (by decide), tt']; exact tP
  · rw [tw lPool (by decide), tt']; exact tPo
  · rw [tw lTeamAmt (by decide), tt']; exact tT
  · rw [tw lProtoTok (by decide), tt']; exact tPr
  · rw [hsup, tw lPresale (by decide), tw lPool (by decide), tw lTeamAmt (by decide), tw lProtoTok (by decide)]
    exact aT4.symm
  · rw [tw lPool (by decide), tw lPresale (by decide), hbps, aT7, r6 34 (by decide)]; rfl
  · rw [hbps, ← r6 34 (by decide)]; exact aT6
  · rw [tw lTeamAmt (by decide), hsup]; exact aT5

end LeanLaunch.Proofs.Ann
