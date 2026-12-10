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

/-- The 8 bytes of a word, low first. -/
theorem mem_of_word {s : SvmState} {p v : UInt64} (h : s.readU64 p = v) :
    s.mem p = v.toUInt8 ∧ s.mem (p + 1) = (v >>> 8).toUInt8 ∧ s.mem (p + 2) = (v >>> 16).toUInt8 ∧
    s.mem (p + 3) = (v >>> 24).toUInt8 ∧ s.mem (p + 4) = (v >>> 32).toUInt8 ∧ s.mem (p + 5) = (v >>> 40).toUInt8 ∧
    s.mem (p + 6) = (v >>> 48).toUInt8 ∧ s.mem (p + 7) = (v >>> 56).toUInt8 := by
  have hN := congrArg UInt64.toNat h
  rw [readU64_toNat, readU32_toNat, readU32_toNat] at hN
  simp only [UInt64.add_assoc, UInt64.reduceAdd] at hN
  have a0 := (s.mem p).toNat_lt; have a1 := (s.mem (p + 1)).toNat_lt; have a2 := (s.mem (p + 2)).toNat_lt
  have a3 := (s.mem (p + 3)).toNat_lt; have a4 := (s.mem (p + 4)).toNat_lt; have a5 := (s.mem (p + 5)).toNat_lt
  have a6 := (s.mem (p + 6)).toNat_lt; have a7 := (s.mem (p + 7)).toNat_lt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;>
    simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, UInt64.reduceToNat,
      Nat.reduceMod, Nat.reducePow] <;> omega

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

end LeanLaunch.Proofs
