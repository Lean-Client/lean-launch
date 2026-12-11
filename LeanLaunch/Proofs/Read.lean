import LeanLaunch.Proofs.Frame

/-!
# Reading the program's checks in the standard's words

The program compares keys as four words (`Kit.key`) and reads fields with `AccountView.readDataU64` and friends; the
standard reads bytes (`bytesAt`) and words at `a + 88 + o`. These lemmas relate the two.
-/

open LeanSVM Kit LeanSVM.CPI LeanLaunch FairPresale

namespace LeanLaunch.Proofs

theorem readData64 (s : SvmState) (a o : UInt64) : s.readU64 (a + (ABI.accDataOffset + o)) = s.readU64 (a + 88 + o) := by
  rw [UInt64.add_assoc]

theorem word_def (s : SvmState) (a o : UInt64) : word s a o = (s.readU64 (a + 88 + o)).toNat := rfl

/-! ## Words and bytes -/

theorem bytesAt_eq_iff {m m' : Mem} {a a' : UInt64} {n : Nat} :
    bytesAt m a n = bytesAt m' a' n ↔ ∀ i < n, m (a + i.toUInt64) = m' (a' + i.toUInt64) := by
  unfold bytesAt
  constructor
  · intro h i hi
    have h1 : ((List.range n).map fun i => m (a + i.toUInt64)) = ((List.range n).map fun i => m' (a' + i.toUInt64)) := by
      simpa using congrArg (fun b : ByteArray => b.data.toList) h
    exact List.map_inj_left.mp h1 i (List.mem_range.mpr hi)
  · intro h
    congr 2
    exact List.map_inj_left.mpr fun i hi => h i (List.mem_range.mp hi)

/-- The 32 bytes at `a`, listed. -/
theorem bytesAt_32 (m : Mem) (a : UInt64) : bytesAt m a 32 = ⟨#[m a, m (a + 1), m (a + 2), m (a + 3), m (a + 4),
    m (a + 5), m (a + 6), m (a + 7), m (a + 8), m (a + 9), m (a + 10), m (a + 11), m (a + 12), m (a + 13), m (a + 14),
    m (a + 15), m (a + 16), m (a + 17), m (a + 18), m (a + 19), m (a + 20), m (a + 21), m (a + 22), m (a + 23),
    m (a + 24), m (a + 25), m (a + 26), m (a + 27), m (a + 28), m (a + 29), m (a + 30), m (a + 31)]⟩ := by
  simp [bytesAt, List.range_succ]

/-- Two equal words have equal bytes. -/
theorem mem_of_readU64_eq {s t : SvmState} {p q : UInt64} (h : s.readU64 p = t.readU64 q) (j : Nat) (hj : j < 8) :
    s.mem (p + j.toUInt64) = t.mem (q + j.toUInt64) := by
  have hN := congrArg UInt64.toNat h
  rw [readU64_toNat, readU32_toNat, readU32_toNat, readU64_toNat, readU32_toNat, readU32_toNat] at hN
  simp only [UInt64.add_assoc, UInt64.reduceAdd] at hN
  have a0 := (s.mem p).toNat_lt; have a1 := (s.mem (p + 1)).toNat_lt; have a2 := (s.mem (p + 2)).toNat_lt
  have a3 := (s.mem (p + 3)).toNat_lt; have a4 := (s.mem (p + 4)).toNat_lt; have a5 := (s.mem (p + 5)).toNat_lt
  have a6 := (s.mem (p + 6)).toNat_lt; have a7 := (s.mem (p + 7)).toNat_lt
  have b0 := (t.mem q).toNat_lt; have b1 := (t.mem (q + 1)).toNat_lt; have b2 := (t.mem (q + 2)).toNat_lt
  have b3 := (t.mem (q + 3)).toNat_lt; have b4 := (t.mem (q + 4)).toNat_lt; have b5 := (t.mem (q + 5)).toNat_lt
  have b6 := (t.mem (q + 6)).toNat_lt; have b7 := (t.mem (q + 7)).toNat_lt
  match j, hj with
  | 0, _ => show s.mem (p + 0) = t.mem (q + 0); rw [UInt64.add_zero, UInt64.add_zero]; exact UInt8.toNat_inj.mp (by omega)
  | 1, _ => exact UInt8.toNat_inj.mp (by show (s.mem (p + 1)).toNat = (t.mem (q + 1)).toNat; omega)
  | 2, _ => exact UInt8.toNat_inj.mp (by show (s.mem (p + 2)).toNat = (t.mem (q + 2)).toNat; omega)
  | 3, _ => exact UInt8.toNat_inj.mp (by show (s.mem (p + 3)).toNat = (t.mem (q + 3)).toNat; omega)
  | 4, _ => exact UInt8.toNat_inj.mp (by show (s.mem (p + 4)).toNat = (t.mem (q + 4)).toNat; omega)
  | 5, _ => exact UInt8.toNat_inj.mp (by show (s.mem (p + 5)).toNat = (t.mem (q + 5)).toNat; omega)
  | 6, _ => exact UInt8.toNat_inj.mp (by show (s.mem (p + 6)).toNat = (t.mem (q + 6)).toNat; omega)
  | 7, _ => exact UInt8.toNat_inj.mp (by show (s.mem (p + 7)).toNat = (t.mem (q + 7)).toNat; omega)

/-- Two words with equal bytes are equal. -/
theorem readU64_eq_of_mem {s t : SvmState} {p q : UInt64}
    (h : ∀ j < 8, s.mem (p + j.toUInt64) = t.mem (q + j.toUInt64)) : s.readU64 p = t.readU64 q := by
  unfold SvmState.readU64 SvmState.readU32
  have e0 := h 0 (by decide); have e1 := h 1 (by decide); have e2 := h 2 (by decide); have e3 := h 3 (by decide)
  have e4 := h 4 (by decide); have e5 := h 5 (by decide); have e6 := h 6 (by decide); have e7 := h 7 (by decide)
  have z : (0 : Nat).toUInt64 = 0 := rfl
  rw [z, UInt64.add_zero, UInt64.add_zero] at e0
  have c1 : (1 : Nat).toUInt64 = 1 := rfl; have c2 : (2 : Nat).toUInt64 = 2 := rfl
  have c3 : (3 : Nat).toUInt64 = 3 := rfl; have c4 : (4 : Nat).toUInt64 = 4 := rfl
  have c5 : (5 : Nat).toUInt64 = 5 := rfl; have c6 : (6 : Nat).toUInt64 = 6 := rfl
  have c7 : (7 : Nat).toUInt64 = 7 := rfl
  rw [c1] at e1; rw [c2] at e2; rw [c3] at e3; rw [c4] at e4; rw [c5] at e5; rw [c6] at e6; rw [c7] at e7
  simp only [UInt64.add_assoc, UInt64.reduceAdd, e0, e1, e2, e3, e4, e5, e6, e7]

/-- Two keys, in two states. -/
theorem key_eq_iff₂ {s t : SvmState} {p q : UInt64} : Kit.key s p = Kit.key t q ↔ bytesAt s.mem p 32 = bytesAt t.mem q 32 := by
  rw [bytesAt_eq_iff]
  have split : ∀ (x : UInt64) (w r : Nat), x + (8 * w + r).toUInt64 = x + (8 * w).toUInt64 + r.toUInt64 := fun x w r => by
    show x + UInt64.ofNat (8 * w + r) = x + UInt64.ofNat (8 * w) + UInt64.ofNat r
    rw [UInt64.ofNat_add, UInt64.add_assoc]
  constructor
  · intro h i hi
    unfold Kit.key at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h0, h1, h2, h3⟩ := h
    have hi' : i = 8 * (i / 8) + i % 8 := by omega
    rw [hi', split, split]
    have hr : i % 8 < 8 := by omega
    have c0 : (8 * 0 : Nat).toUInt64 = 0 := rfl
    have c1 : (8 * 1 : Nat).toUInt64 = 8 := rfl
    have c2 : (8 * 2 : Nat).toUInt64 = 16 := rfl
    have c3 : (8 * 3 : Nat).toUInt64 = 24 := rfl
    rcases (show i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 from by omega) with e | e | e | e
    · rw [e, c0, UInt64.add_zero, UInt64.add_zero]; exact mem_of_readU64_eq h0 _ hr
    · rw [e, c1]; exact mem_of_readU64_eq h1 _ hr
    · rw [e, c2]; exact mem_of_readU64_eq h2 _ hr
    · rw [e, c3]; exact mem_of_readU64_eq h3 _ hr
  · intro h
    have w : ∀ k < 4, s.readU64 (p + (8 * k).toUInt64) = t.readU64 (q + (8 * k).toUInt64) := fun k hk =>
      readU64_eq_of_mem fun j hj => by rw [← split, ← split]; exact h _ (by omega)
    have w0 := w 0 (by decide); have w1 := w 1 (by decide); have w2 := w 2 (by decide); have w3 := w 3 (by decide)
    have c0 : (8 * 0 : Nat).toUInt64 = 0 := rfl
    have c1 : (8 * 1 : Nat).toUInt64 = 8 := rfl
    have c2 : (8 * 2 : Nat).toUInt64 = 16 := rfl
    have c3 : (8 * 3 : Nat).toUInt64 = 24 := rfl
    rw [c0, UInt64.add_zero, UInt64.add_zero] at w0
    rw [c1] at w1; rw [c2] at w2; rw [c3] at w3
    unfold Kit.key
    simp only [Prod.mk.injEq]
    exact ⟨w0, w1, w2, w3⟩

/-- Two keys compared as four words are the same 32 bytes. -/
theorem key_eq_iff {s : SvmState} {p q : UInt64} : Kit.key s p = Kit.key s q ↔ bytesAt s.mem p 32 = bytesAt s.mem q 32 :=
  key_eq_iff₂

/-- A key compared with a build's constant is that constant's bytes. -/
theorem key_eq_bytes {s : SvmState} {p : UInt64} {w : Keys.W} (h : Kit.key s p = w) : bytesAt s.mem p 32 = keyBytes w := by
  obtain ⟨w0, w1, w2, w3⟩ := w
  unfold Kit.key at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := mem_of_word h0
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := mem_of_word h1
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := mem_of_word h2
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ := mem_of_word h3
  simp only [UInt64.add_assoc, UInt64.reduceAdd] at b1 b2 b3 b4 b5 b6 b7 c1 c2 c3 c4 c5 c6 c7 d1 d2 d3 d4 d5 d6 d7
  rw [bytesAt_32]
  simp only [a0, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7, c0, c1, c2, c3, c4, c5, c6, c7,
    d0, d1, d2, d3, d4, d5, d6, d7, keyBytes]

/-- `keyIs` answers whether the key at `p` is `w`, and reads only. -/
theorem keyIs_ok {p : Ptr} {w : Keys.W} {s s' : SvmState} {b : Bool} (h : keyIs p w s = .ok b s') :
    s' = s ∧ (b = true ↔ Kit.key s p = w) := by
  unfold keyIs keyIs4 at h
  simp only [bind_apply, loadU64, rawLoadU64_apply, pure_apply, UInt64.add_zero] at h
  injection h with e1 e2
  subst e1 e2
  obtain ⟨w0, w1, w2, w3⟩ := w
  simp [Kit.key, and_assoc]

/-- `requireKeyIs`: the account's address is the constant's bytes, and nothing changes. -/
theorem requireKeyIs_ok {acc : AccountView} {w : Keys.W} {err : UInt64} {s s' : SvmState} {u : Unit}
    (h : requireKeyIs acc w err s = .ok u s') : s' = s ∧ keyOf s acc = keyBytes w := by
  unfold requireKeyIs at h
  obtain ⟨b, s1, h1, h2⟩ := bind_ok h
  obtain ⟨hb, rfl⟩ := require_ok h2
  obtain ⟨rfl, e⟩ := keyIs_ok h1
  exact ⟨rfl, key_eq_bytes (e.mp hb)⟩

/-! ## The account checks, in the standard's words -/

theorem requireKey_keyOf {acc : AccountView} {k : Ptr} {err : UInt64} {s s' : SvmState} {u : Unit}
    (h : requireKey acc k err s = .ok u s') : s' = s ∧ keyOf s acc = bytesAt s.mem k 32 :=
  let ⟨e, h'⟩ := requireKey_ok h; ⟨h', key_eq_iff.mp e⟩

theorem requireOwner_ownerOf {acc : AccountView} {k : Ptr} {err : UInt64} {s s' : SvmState} {u : Unit}
    (h : requireOwner acc k err s = .ok u s') : s' = s ∧ ownerOf s acc = bytesAt s.mem k 32 :=
  let ⟨e, h'⟩ := requireOwner_ok h; ⟨h', key_eq_iff.mp e⟩

/-- `requireOwner acc pidp`, where the program's id lies at `pidp` (`Laid.program`): the program owns `acc`. -/
theorem requireOwner_pid {acc : AccountView} {pidp : Ptr} {pid : Key} {err : UInt64} {s s' : SvmState} {u : Unit}
    (h : requireOwner acc pidp err s = .ok u s') (hp : bytesAt s.mem pidp 32 = pid) : s' = s ∧ ownerOf s acc = pid :=
  let ⟨e, h'⟩ := requireOwner_ownerOf h; ⟨e, h'.trans hp⟩

theorem requireDistinct_keyOf {a b : AccountView} {err : UInt64} {s s' : SvmState} {u : Unit}
    (h : requireDistinct a b err s = .ok u s') : s' = s ∧ keyOf s a ≠ keyOf s b :=
  let ⟨e, h'⟩ := requireDistinct_ok h; ⟨h', fun k => e (key_eq_iff.mpr k)⟩

/-! ## Reading an account's fields -/

@[simp] theorem readDataU8_apply (acc o : UInt64) (s : SvmState) :
    AccountView.readDataU8 acc o s = .ok (s.mem (acc + 88 + o)) s := by
  simp only [AccountView.readDataU8, ABI.accDataOffset, UInt64.add_assoc]; rfl
@[simp] theorem readDataU32_apply (acc o : UInt64) (s : SvmState) :
    AccountView.readDataU32 acc o s = .ok (s.readU32 (acc + 88 + o)) s := by
  simp only [AccountView.readDataU32, ABI.accDataOffset, UInt64.add_assoc]; rfl
@[simp] theorem readDataU64_apply (acc o : UInt64) (s : SvmState) :
    AccountView.readDataU64 acc o s = .ok (s.readU64 (acc + 88 + o)) s := by
  simp only [AccountView.readDataU64, ABI.accDataOffset, UInt64.add_assoc]; rfl
@[simp] theorem lamports_apply (acc : UInt64) (s : SvmState) :
    AccountView.lamports acc s = .ok (s.readU64 (acc + 72)) s := rfl
@[simp] theorem dataLen_apply (acc : UInt64) (s : SvmState) :
    AccountView.dataLen acc s = .ok (s.readU64 (acc + 80)) s := rfl

theorem heldOr0_apply (acc : UInt64) (s : SvmState) :
    heldOr0 acc s = .ok (if 72 ≤ s.readU64 (acc + 80) then s.readU64 (acc + 88 + 64) else 0) s := by
  unfold heldOr0; simp only [bind_apply, dataLen_apply, ge_iff_le]; split <;> simp_all [pure_apply]

/-- The fields as the standard reads them. -/
theorem readDataU64_word {acc o : UInt64} {s s' : SvmState} {v : UInt64} (h : AccountView.readDataU64 acc o s = .ok v s') :
    s' = s ∧ v.toNat = word s acc o := by
  rw [readDataU64_apply] at h; cases h; exact ⟨rfl, rfl⟩
theorem readDataU8_byte {acc o : UInt64} {s s' : SvmState} {v : UInt8} (h : AccountView.readDataU8 acc o s = .ok v s') :
    s' = s ∧ v = byte s acc o := by
  rw [readDataU8_apply] at h; cases h; exact ⟨rfl, rfl⟩
theorem readDataU32_word32 {acc o : UInt64} {s s' : SvmState} {v : UInt32}
    (h : AccountView.readDataU32 acc o s = .ok v s') : s' = s ∧ v.toNat = word32 s acc o := by
  rw [readDataU32_apply] at h; cases h; exact ⟨rfl, rfl⟩
theorem lamports_ok {acc : UInt64} {s s' : SvmState} {v : UInt64} (h : AccountView.lamports acc s = .ok v s') :
    s' = s ∧ v.toNat = lamports s acc := by
  cases h; exact ⟨rfl, rfl⟩
theorem dataLen_ok {acc : UInt64} {s s' : SvmState} {v : UInt64} (h : AccountView.dataLen acc s = .ok v s') :
    s' = s ∧ v.toNat = dataLen s acc := by
  cases h; exact ⟨rfl, rfl⟩

/-- A load from an account's data (`loadU64 acc.dataPtr o`) is its word at `o`. -/
theorem load64_data {acc o : UInt64} {s s' : SvmState} {v : UInt64} (h : loadU64 (AccountView.dataPtr acc) o s = .ok v s') :
    s' = s ∧ v = s.readU64 (acc + 88 + o) := by
  cases h; exact ⟨rfl, rfl⟩
theorem load8_data {acc o : UInt64} {s s' : SvmState} {v : UInt8} (h : loadU8 (AccountView.dataPtr acc) o s = .ok v s') :
    s' = s ∧ v = s.mem (acc + 88 + o) := by
  cases h; exact ⟨rfl, rfl⟩

/-! ## Hashes and the frozen protocol -/

/-- `hashIs p len want` answers whether the SHA-256 of the `len` bytes at `p` is the key at `want` (both above the
stack), and changes nothing but its 48-byte stack buffer. -/
theorem hashIs_ok {p len want : Ptr} {s s' : SvmState} {b : Bool} (hs : StackOk 48 s)
    (hp : s.stackSp.toNat ≤ p.toNat ∧ p.toNat + len.toNat ≤ 2 ^ 64)
    (hw : s.stackSp.toNat ≤ want.toNat ∧ want.toNat + 32 ≤ 2 ^ 64) (h : hashIs p len want s = .ok b s') :
    (b = true ↔ (⟨(Sha256.hash ((List.range len.toNat).map fun i => s.mem (p + i.toUInt64))).toArray⟩ : ByteArray) =
      bytesAt s.mem want 32) ∧
    (∀ x : UInt64, (x.toNat + 48 < s.stackSp.toNat ∨ s.stackSp.toNat ≤ x.toNat) → s'.mem x = s.mem x) ∧
    s'.cpiHandler = s.cpiHandler ∧ s'.unixTimestamp = s.unixTimestamp ∧ s'.stackSp.toNat + 48 = s.stackSp.toNat := by
  have hs1 := hs.1; have hs2 := hs.2
  have e : (s.stackSp - 48).toNat = s.stackSp.toNat - 48 :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))
  simp only [hashIs, bind_apply, stackAlloc, rawStackAlloc, storeU64, rawStoreU64, UInt64.add_zero,
    show ((48 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 48 by decide] at h
  generalize s.stackSp - 48 = buf at h e
  generalize hS : (_ : SvmState).writeU64 (buf + 8) len = S1 at h
  have frame : ∀ x : UInt64, x.toNat < buf.toNat ∨ buf.toNat + 48 ≤ x.toNat → S1.mem x = s.mem x := fun x hx => by
    subst hS; simp (disch := wr_omega) only [mem_writeU64_outside]
  have r0 : S1.readU64 buf = p := by subst hS; rd64
  have r8 : S1.readU64 (buf + 8) = len := by subst hS; rd64
  split at h
  case h_2 => simp at h
  rename_i rc s2 h1
  unfold sysSha256 at h1
  split at h1
  · injection h1 with e1 e2; subst e1 e2; simp at h
  injection h1 with e1 e2; subst e1 e2
  simp only [require_apply, beq_self_eq_true, ↓reduceIte, pubkeyEq_eq] at h
  injection h with e1 e2; subst e1 e2
  have hl := Sha256.hash_length (S1.readSliceVec buf (UInt64.toNat 1))
  have fr2 : ∀ x : UInt64, x.toNat < buf.toNat ∨ buf.toNat + 48 ≤ x.toNat →
      (S1.writeBytes (buf + 16) (Sha256.hash (S1.readSliceVec buf (UInt64.toNat 1)))).mem x = s.mem x := fun x hx => by
    rw [SvmState.writeBytes_mem_outside _ _ _ _ (by rw [hl, UInt64.toNat_add]; simp; omega)
      (by rw [hl, UInt64.toNat_add]; simp; omega)]
    exact frame x hx
  refine ⟨?_, fun x hx => fr2 x (by omega), (writeBytes_fields _ _ _).1.trans (by subst hS; rfl),
    (writeBytes_fields _ _ _).2.1.trans (by subst hS; rfl), by rw [(writeBytes_fields _ _ _).2.2]; subst hS; show buf.toNat + 48 = _; omega⟩
  have rb := SvmState.readBytes_writeBytes_same S1 (buf + 16) _ (by rw [hl, UInt64.toNat_add]; simp; omega)
  rw [hl, readBytes_eq] at rb
  have hw' : bytesAt (S1.writeBytes (buf + 16) (Sha256.hash (S1.readSliceVec buf (UInt64.toNat 1)))).mem want 32 =
      bytesAt s.mem want 32 :=
    bytesAt_congr fun i hi => fr2 _ (by right; rw [UInt64.toNat_add]; simp [Nat.toUInt64]; omega)
  have hsl : S1.readSliceVec buf (UInt64.toNat 1) = (List.range len.toNat).map fun i => s.mem (p + i.toUInt64) := by
    simp only [UInt64.reduceToNat, SvmState.readSliceVec, r0, r8, List.append_nil, readBytes_eq]
    exact List.map_congr_left fun i hi => frame _ (by
      have := List.mem_range.mp hi; right; rw [UInt64.toNat_add]; simp [Nat.toUInt64]; omega)
  simp only [decide_eq_true_eq]
  rw [key_eq_iff, hw']
  simp only [bytesAt] at rb ⊢
  rw [rb, hsl]

theorem keyBytes_loaderUpg : keyBytes Keys.loaderUpg = loaderUpgradeableId := by decide
theorem keyBytes_nativeMint : keyBytes Keys.nativeMint = nativeMintId := by decide

/-- On success, `checkFrozen prog pdata hash` found (in the state it ran on, which it changes only in its 48-byte
stack buffer) the protocol `prog` frozen with the pinned bytes, as the standard's H1 says it. -/
theorem checkFrozen_ok {prog pdata : AccountView} {hash : Ptr} {s s' : SvmState} {u : Unit} (hs : StackOk 48 s)
    (hpr : 0x400000000 ≤ prog.toNat ∧ prog.toNat + 2 ^ 24 < 2 ^ 64) (hlp : dataLen s prog ≤ 10485760)
    (hpd : 0x400000000 ≤ pdata.toNat ∧ pdata.toNat + 2 ^ 24 < 2 ^ 64) (hld : dataLen s pdata ≤ 10485760)
    (hh : s.stackSp.toNat ≤ hash.toNat ∧ hash.toNat + 32 ≤ 2 ^ 64) (h : checkFrozen prog pdata hash s = .ok u s') :
    (ownerOf s prog = loaderUpgradeableId ∧ word32 s prog 0 = 2 ∧ keyAt s prog 4 = keyOf s pdata ∧
        ownerOf s pdata = loaderUpgradeableId ∧ word32 s pdata 0 = 3 ∧ byte s pdata 12 = 0 ∧ 45 ≤ dataLen s pdata ∧
        (⟨(Sha256.hash ((List.range (dataLen s pdata - 45)).map fun i => byte s pdata (45 + i.toUInt64))).toArray⟩ :
          ByteArray) = bytesAt s.mem hash 32) ∧
    (∀ x : UInt64, (x.toNat + 48 < s.stackSp.toNat ∨ s.stackSp.toNat ≤ x.toNat) → s'.mem x = s.mem x) ∧
    s'.cpiHandler = s.cpiHandler ∧ s'.unixTimestamp = s.unixTimestamp ∧ s'.stackSp.toNat + 48 = s.stackSp.toNat := by
  have hs2 := hs.2
  unfold checkFrozen at h
  obtain ⟨b, s1, h1, h2⟩ := bind_ok h
  obtain ⟨e, hb⟩ := keyIs_ok h1; subst s1
  obtain ⟨_, s1, h1', h2⟩ := bind_ok h2
  obtain ⟨hb', e⟩ := require_ok h1'; subst s1
  have own : ∀ {a : AccountView} {w : Keys.W}, Kit.key s (AccountView.ownerPtr a) = w → ownerOf s a = keyBytes w :=
    fun e => key_eq_bytes e
  obtain ⟨a1, s2, h3, h4⟩ := bind_ok h2
  obtain ⟨e, ha1⟩ := dataLen_ok h3; subst s2
  obtain ⟨a2, s3, h5, h6⟩ := bind_ok h4
  obtain ⟨e, ha2⟩ := readDataU32_word32 h5; subst s3
  obtain ⟨_, s4, h7, h8⟩ := bind_ok h6
  obtain ⟨hr1, e⟩ := require_ok h7; subst s4
  obtain ⟨_, s5, h9, h10⟩ := bind_ok h8
  obtain ⟨e, hk⟩ := requireKey_keyOf h9; subst s5
  obtain ⟨b3, s6, h11, h12⟩ := bind_ok h10
  obtain ⟨e, hb3⟩ := keyIs_ok h11; subst s6
  obtain ⟨_, s7, h13, h14⟩ := bind_ok h12
  obtain ⟨hr2, e⟩ := require_ok h13; subst s7
  obtain ⟨n, s8, h15, h16⟩ := bind_ok h14
  obtain ⟨e, hn⟩ := dataLen_ok h15; subst s8
  obtain ⟨x, s9, h17, h18⟩ := bind_ok h16
  obtain ⟨e, hx⟩ := readDataU32_word32 h17; subst s9
  obtain ⟨y, s10, h19, h20⟩ := bind_ok h18
  obtain ⟨e, hy⟩ := readDataU8_byte h19; subst s10
  obtain ⟨_, s11, h21, h22⟩ := bind_ok h20
  obtain ⟨hr3, e⟩ := require_ok h21; subst s11
  obtain ⟨c, s12, h23, h24⟩ := bind_ok h22
  obtain ⟨hc, e⟩ := require_ok h24; subst s'
  simp only [Bool.and_eq_true, beq_iff_eq, ge_iff_le, decide_eq_true_eq] at hr1 hr3
  obtain ⟨⟨⟨h45, -⟩, hw3⟩, hb0⟩ := hr3
  have n45 : 45 ≤ n.toNat := UInt64.le_iff_toNat_le.mp h45
  have d45 : (pdata.dataPtr + 45).toNat = pdata.toNat + 133 := by
    simp only [AccountView.dataPtr, ABI.accDataOffset, UInt64.toNat_add, UInt64.reduceToNat]; omega
  have sub : (n - 45).toNat = n.toNat - 45 := UInt64.toNat_sub_of_le _ _ h45
  obtain ⟨hhash, frame⟩ := hashIs_ok hs ⟨by omega, by rw [sub]; omega⟩ hh h23
  refine ⟨⟨own (hb.mp hb'), by rw [← ha2, hr1.2]; rfl, ?_, own (hb3.mp hr2), by rw [← hx, hw3]; rfl,
    by rw [← hy, hb0], by rw [← hn]; exact n45, ?_⟩, frame⟩
  · rw [hk]; simp only [keyAt, AccountView.dataPtr, ABI.accDataOffset]
  · rw [← hhash.mp hc, sub, hn]
    simp only [AccountView.dataPtr, ABI.accDataOffset, byte, UInt64.add_assoc]

/-! ## The checks every instruction now makes (the red team's findings) -/

theorem keyBytes_tokenProg : keyBytes (TOKEN_PROG_W0, TOKEN_PROG_W1, TOKEN_PROG_W2, TOKEN_PROG_W3) = tokenProgramId := by
  decide
theorem keyBytes_token2022 :
    keyBytes (TOKEN_2022_W0, TOKEN_2022_W1, TOKEN_2022_W2, TOKEN_2022_W3) = token2022ProgramId := by
  decide

/-- `tokenKind` answers 1 only for SPL Token's id, 2 only for Token-2022's. -/
theorem tokenKind_ok {p : Ptr} {k : UInt64} {s s' : SvmState} (h : tokenKind p s = .ok k s') :
    s' = s ∧ (k ≠ 0 → bytesAt s.mem p 32 = tokenProgramId ∨ bytesAt s.mem p 32 = token2022ProgramId) ∧
      (k = 1 → bytesAt s.mem p 32 = tokenProgramId) := by
  unfold tokenKind loadU64 at h
  have h := load64_ok h; have h := load64_ok h; have h := load64_ok h; have h := load64_ok h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hc
    obtain ⟨hk, e'⟩ := pure_ok h; subst hk
    have e : bytesAt s.mem p 32 = tokenProgramId := by
      rw [← keyBytes_tokenProg]; apply key_eq_bytes; unfold Kit.key
      rw [UInt64.add_zero] at h0; rw [h0, h1, h2, h3]
    exact ⟨e', fun _ => Or.inl e, fun _ => e⟩
  · split at h
    · rename_i _ hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hc
      obtain ⟨hk, e'⟩ := pure_ok h; subst hk
      have e : bytesAt s.mem p 32 = token2022ProgramId := by
        rw [← keyBytes_token2022]; apply key_eq_bytes; unfold Kit.key
        rw [UInt64.add_zero] at h0; rw [h0, h1, h2, h3]
      exact ⟨e', fun _ => Or.inr e, fun h => absurd h (by decide)⟩
    · obtain ⟨hk, e'⟩ := pure_ok h; subst hk
      exact ⟨e', fun h => absurd rfl h, fun h => absurd h (by decide)⟩


/-- `checkTokProg tokProg mint`: the token program is SPL Token or Token-2022, and owns the mint. -/
theorem checkTokProg_ok {tp mint : AccountView} {s s' : SvmState} {u : Unit} (h : checkTokProg tp mint s = .ok u s') :
    s' = s ∧ (keyOf s tp = tokenProgramId ∨ keyOf s tp = token2022ProgramId) ∧ ownerOf s mint = keyOf s tp := by
  unfold checkTokProg at h
  obtain ⟨k, s1, h1, h⟩ := bind_ok h; obtain ⟨e, hk, -⟩ := tokenKind_ok h1; subst s1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨c, e⟩ := require_ok h1; subst s1
  obtain ⟨e, ho⟩ := requireOwner_ownerOf h; subst s'
  exact ⟨rfl, hk (by simpa using c), ho⟩

/-- `checkSpl spl`: SPL Token. -/
theorem checkSpl_ok {spl : AccountView} {s s' : SvmState} {u : Unit} (h : checkSpl spl s = .ok u s') :
    s' = s ∧ keyOf s spl = tokenProgramId := by
  unfold checkSpl at h
  obtain ⟨k, s1, h1, h⟩ := bind_ok h; obtain ⟨e, -, hk⟩ := tokenKind_ok h1; subst s1
  obtain ⟨c, e⟩ := require_ok h
  exact ⟨e, hk (by simpa using c)⟩

/-- `checkCustody acc auth`: `acc` is held by `auth`, with no delegate and no close authority. -/
theorem checkCustody_ok {acc au : AccountView} {s s' : SvmState} {u : Unit} (h : checkCustody acc au s = .ok u s') :
    s' = s ∧ tokenOwner s acc = keyOf s au ∧ Custodial s acc := by
  unfold checkCustody at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h; obtain ⟨e, hk⟩ := requireKey_keyOf h1; subst s1
  obtain ⟨x, s1, h1, h⟩ := bind_ok h; obtain ⟨e, hx⟩ := readDataU32_word32 h1; subst s1
  obtain ⟨y, s1, h1, h⟩ := bind_ok h; obtain ⟨e, hy⟩ := readDataU32_word32 h1; subst s1
  obtain ⟨c, e⟩ := require_ok h
  simp only [Bool.and_eq_true, beq_iff_eq] at c
  refine ⟨e, ?_, by rw [← hx, c.1]; rfl, by rw [← hy, c.2]; rfl⟩
  rw [hk]; simp only [tokenOwner, keyAt, AccountView.dataPtr, ABI.accDataOffset]

/-- `notVault acc d`: `acc` is not the vault the launch at `d` records, nor (a USDC launch) its quote vault. -/
theorem notVault_ok {acc L : AccountView} {s s' : SvmState} {u : Unit} (h : notVault acc L.dataPtr s = .ok u s') :
    s' = s ∧ keyOf s acc ≠ keyAt s L lVault ∧ (byte s L lQuote ≠ 0 → keyOf s acc ≠ keyAt s L lQVault) := by
  unfold notVault at h
  obtain ⟨b1, s1, h1, h⟩ := bind_ok h; rw [pubkeyEq_eq] at h1; cases h1
  obtain ⟨q, s1, h1, h⟩ := bind_ok h; unfold loadU8 at h1; cases h1
  obtain ⟨b2, s1, h1, h⟩ := bind_ok h; rw [pubkeyEq_eq] at h1; cases h1
  obtain ⟨c, e⟩ := require_ok h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not] at c
  have kk : ∀ o : UInt64, keyOf s acc = keyAt s L o → Kit.key s acc.keyPtr = Kit.key s (L.dataPtr + o) := fun o hk => by
    apply key_eq_iff.mpr
    simpa [keyOf, keyAt, AccountView.keyPtr, AccountView.dataPtr, ABI.accDataOffset, UInt64.add_assoc] using hk
  refine ⟨e, fun hk => c.1 (kk _ hk), fun hq hk => ?_⟩
  rcases c.2 with c2 | c2
  · exact hq (by simpa [byte, SvmState.readU8, AccountView.dataPtr, ABI.accDataOffset, UInt64.add_assoc] using c2)
  · exact c2 (kk _ hk)

theorem checkTokProg_ro (tp mint : AccountView) : ReadOnly (checkTokProg tp mint) := fun _ _ _ h => (checkTokProg_ok h).1
theorem checkSpl_ro (spl : AccountView) : ReadOnly (checkSpl spl) := fun _ _ _ h => (checkSpl_ok h).1
theorem checkCustody_ro (acc au : AccountView) : ReadOnly (checkCustody acc au) := fun _ _ _ h => (checkCustody_ok h).1
theorem notVault_ro (acc L : AccountView) : ReadOnly (notVault acc L.dataPtr) := fun _ _ _ h => (notVault_ok h).1

macro_rules | `(tactic| keeps_leaf) => `(tactic| first
  | exact keeps_readOnly (checkTokProg_ro _ _) | exact keeps_readOnly (checkSpl_ro _)
  | exact keeps_readOnly (checkCustody_ro _ _) | exact keeps_readOnly (notVault_ro _ _))

end LeanLaunch.Proofs
