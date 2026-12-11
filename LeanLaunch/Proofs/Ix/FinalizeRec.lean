import LeanLaunch.Proofs.Ix.FinalizeBegin

/-! The record a Finalize writes (`Wr`), read back; and the whole run's frame in the standard's words. -/

open LeanSVM Kit LeanSVM.CPI LeanLaunch FairPresale

namespace LeanLaunch.Proofs.Fin

/-- The bytes of the launch's record a Finalize writes: the state, `used` and the time, the pool's key. -/
def WrAt (L x : UInt64) : Prop :=
  x.toNat = L.toNat + 99 ∨ (L.toNat + 360 ≤ x.toNat ∧ x.toNat < L.toNat + 376) ∨
    (L.toNat + 408 ≤ x.toNat ∧ x.toNat < L.toNat + 440)

theorem mem_w8 {s : SvmState} {p x : UInt64} (v : UInt8) (hx : x.toNat ≠ p.toNat) : (s.writeU8 p v).mem x = s.mem x :=
  mem_writeU8_ne s p x v fun e => hx (congrArg UInt64.toNat e)

theorem rd_w64 {s : SvmState} {p q v : UInt64} (hq : q.toNat + 8 < 2 ^ 64) (hp : p.toNat + 8 < 2 ^ 64)
    (hd : p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) : (s.writeU64 q v).readU64 p = s.readU64 p :=
  readU64_congr fun k hk => by
    have := UInt64.lt_iff_toNat_lt.mp hk
    exact mem_w64 _ hq (by rw [Kit.add_toNat (by fow)]; fow)

macro "wr_tn" : tactic => `(tactic| (simp only [AccountView.dataPtr, AccountView.keyPtr, ABI.accDataOffset,
  ABI.accKeyOffset, lState, lUsed, lOpened, lPoolKey, UInt64.toNat_add, UInt64.reduceToNat] at *; omega))

section
variable {w : SvmState} {L pool : AccountView} {used now : UInt64}

theorem Wr_out (hL : L.toNat + 2 ^ 24 < 2 ^ 64) {x : UInt64} (hx : ¬ WrAt L x) :
    (Wr w L pool used now).mem x = w.mem x := by
  unfold WrAt at hx
  unfold Wr
  rw [mem_w64 _ (by wr_tn) (by wr_tn), mem_w64 _ (by wr_tn) (by wr_tn), mem_w64 _ (by wr_tn) (by wr_tn),
    mem_w64 _ (by wr_tn) (by wr_tn), mem_w64 _ (by wr_tn) (by wr_tn), mem_w64 _ (by wr_tn) (by wr_tn),
    mem_w8 _ (by wr_tn)]

theorem Wr_state (hL : L.toNat + 2 ^ 24 < 2 ^ 64) : (Wr w L pool used now).mem (L + 88 + 11) = FINALIZED := by
  unfold Wr
  rw [mem_w64 _ (by wr_tn) (by wr_tn), mem_w64 _ (by wr_tn) (by wr_tn), mem_w64 _ (by wr_tn) (by wr_tn),
    mem_w64 _ (by wr_tn) (by wr_tn), mem_w64 _ (by wr_tn) (by wr_tn), mem_w64 _ (by wr_tn) (by wr_tn)]
  exact mem_writeU8_self _ _ _

theorem Wr_used (hL : L.toNat + 2 ^ 24 < 2 ^ 64) : (Wr w L pool used now).readU64 (L + 88 + 272) = used := by
  unfold Wr
  rw [rd_w64 (by wr_tn) (by wr_tn) (by wr_tn), rd_w64 (by wr_tn) (by wr_tn) (by wr_tn),
    rd_w64 (by wr_tn) (by wr_tn) (by wr_tn), rd_w64 (by wr_tn) (by wr_tn) (by wr_tn),
    rd_w64 (by wr_tn) (by wr_tn) (by wr_tn)]
  exact readU64_writeU64_same _ _ _

theorem Wr_pool (hL : L.toNat + 2 ^ 24 < 2 ^ 64) (hp : pool.toNat + 2 ^ 24 < 2 ^ 64)
    (hpool : ∀ k : Nat, k < 32 → ¬ WrAt L (pool + 8 + k.toUInt64)) :
    bytesAt (Wr w L pool used now).mem (L + 88 + 320) 32 = bytesAt w.mem (pool + 8) 32 := by
  let w3 := ((w.writeU8 (L.dataPtr + lState) FINALIZED).writeU64 (L.dataPtr + lUsed) used).writeU64
    (L.dataPtr + lOpened) now
  have hc : copyKey (L.dataPtr + lPoolKey) pool.keyPtr w3 = .ok () (Wr w L pool used now) := by
    unfold Wr; rfl
  obtain ⟨hk, _, _⟩ := copyKey_ok (UInt64.le_iff_toNat_le.mpr (by wr_tn)) hc
  rw [key_eq_iff₂] at hk
  refine hk.trans (bytesAt_congr fun i hi => ?_)
  have := hpool i hi
  unfold WrAt at this
  have e : (pool.keyPtr + i.toUInt64).toNat = pool.toNat + 8 + i := by
    simp only [AccountView.keyPtr, ABI.accKeyOffset, UInt64.toNat_add, UInt64.reduceToNat, Nat.toUInt64,
      UInt64.toNat_ofNat']; omega
  have e' : (pool + 8 + i.toUInt64).toNat = pool.toNat + 8 + i := e
  rw [e'] at this
  show w3.mem _ = _
  simp only [w3]
  rw [mem_w64 _ (by wr_tn) (by rw [e]; wr_tn), mem_w64 _ (by wr_tn) (by rw [e]; wr_tn), mem_w8 _ (by rw [e]; wr_tn)]

end

/-! ## The whole run's frame -/

/-- The frame of a Finalize from `s` to `s'`, in the standard's words: every account but the launch `L` that the
program owned keeps its owner, length and data, and its lamports do not go down; an account the program comes to
own has its first data bytes zero; no key changes; the launch keeps its owner, length and every byte of its record
but those Finalize writes. -/
structure Glob (pid : Key) (as : List AccountView) (L : AccountView) (s s' : SvmState) : Prop where
  other : ∀ a ∈ as, a ≠ L → ownerOf s a = pid → ownerOf s' a = pid ∧ dataLen s' a = dataLen s a ∧
    (∀ i : UInt64, i.toNat < dataLen s a → byte s' a i = byte s a i) ∧ lamports s a ≤ lamports s' a
  fresh : ∀ a ∈ as, a ≠ L → ownerOf s a ≠ pid → ownerOf s' a = pid →
    ∀ i : UInt64, i < s'.readU64 (a + 80) → i.toNat < 10240 → byte s' a i = 0
  keys : ∀ a ∈ as, keyOf s' a = keyOf s a
  lown : ownerOf s' L = pid
  llen : s'.readU64 (L + 80) = 600
  ldata : ∀ i : UInt64, i.toNat < 600 → ¬ WrAt L (L + 88 + i) → byte s' L i = byte s L i

/-- The entry of an account of the run, but its lamports, is the same at `W` as at `s`. -/
theorem entry_W {pid : Key} {as : List AccountView} {L pool : AccountView} {s w W : SvmState} {R : Nat}
    {used now : UInt64} (hc : Ctx as s) (hH : InvH s R w) (hW : Wr w L pool used now = W) (hLm : L ∈ as)
    (hlen : dataLen s L = 600) {a : AccountView} (ha : a ∈ as) {k : UInt64}
    (hk : k.toNat < 88 + 10240 + dataLen s a) (hkL : a = L → k.toNat < 88) : W.mem (a + k) = s.mem (a + k) := by
  subst hW
  have pa := hc.placed a ha
  have pL := hc.placed L hLm
  rw [Wr_out pL.2 ?_, hH.1 _ (by rw [Kit.add_toNat (by have := hc.len a ha; omega)]; omega)]
  unfold WrAt
  rw [Kit.add_toNat (by have := hc.len a ha; omega)]
  by_cases e : a = L
  · subst e; have := hkL rfl; omega
  · have := hc.apart a ha L hLm e; omega

theorem glob_of {pid : Key} {as : List AccountView} {L pool : AccountView} {s w W s' : SvmState} {R : Nat}
    {used now : UInt64} (hc : Ctx as s) (hH : InvH s R w) (hW : Wr w L pool used now = W) (hLm : L ∈ as)
    (hown : ownerOf s L = pid) (hlen : s.readU64 (L + 80) = 600) (hF : Fr pid as L s W s') : Glob pid as L s s' := by
  have hl6 : dataLen s L = 600 := by unfold dataLen; rw [hlen]; rfl
  have E := fun {a} (ha : a ∈ as) {k} hk hkL => entry_W (pid := pid) hc hH hW hLm hl6 ha (k := k) hk hkL
  have own : ∀ a ∈ as, ownerOf W a = ownerOf s a := fun a ha => bytesAt_congr fun i hi => by
    rw [entry_add]; exact E ha (by rw [Kit.add_toNat (by rw [tn (by omega)]; fow), tn (by omega)]; fow)
      (fun _ => by rw [Kit.add_toNat (by rw [tn (by omega)]; fow), tn (by omega)]; fow)
  have key : ∀ a ∈ as, keyOf W a = keyOf s a := fun a ha => bytesAt_congr fun i hi => by
    rw [entry_add]; exact E ha (by rw [Kit.add_toNat (by rw [tn (by omega)]; fow), tn (by omega)]; fow)
      (fun _ => by rw [Kit.add_toNat (by rw [tn (by omega)]; fow), tn (by omega)]; fow)
  have w64 : ∀ a ∈ as, ∀ o : UInt64, o.toNat + 8 ≤ 88 → W.readU64 (a + o) = s.readU64 (a + o) := fun a ha o ho =>
    readU64_congr fun k hk => by
      have := UInt64.lt_iff_toNat_lt.mp hk
      rw [entry_add]; exact E ha (by rw [Kit.add_toNat (by fow)]; fow) (fun _ => by rw [Kit.add_toNat (by fow)]; fow)
  have dat : ∀ a ∈ as, a ≠ L → ∀ i : UInt64, i.toNat < 10240 + dataLen s a → W.mem (a + 88 + i) = s.mem (a + 88 + i) :=
    fun a ha haL i hi => by
      rw [entry_add]; exact E ha (by rw [Kit.add_toNat (by have := hc.len a ha; fow)]; fow) (fun e => absurd e haL)
  refine ⟨fun a ha haL ho => ?_, fun a ha haL hn ho' i hi hb => ?_, fun a ha => ?_, ?_, ?_, fun i hi hw => ?_⟩
  · obtain ⟨o1, l1, d1, m1⟩ := (hF a ha).1 ((own a ha).trans ho)
    refine ⟨o1, ?_, fun i hi => ?_, ?_⟩
    · unfold dataLen; rw [l1, w64 a ha 80 (by decide)]
    · unfold byte; rw [d1 i (by rw [w64 a ha 80 (by decide)]; exact UInt64.lt_iff_toNat_lt.mpr hi) (Or.inr hi),
        dat a ha haL i (by omega)]
    · unfold lamports at m1 ⊢; rw [w64 a ha 72 (by decide)] at m1; exact m1 haL
  · exact (hF a ha).2.1 (by rwa [own a ha]) ho' haL i hi hb
  · rw [← key a ha]; unfold keyOf
    exact bytesAt_congr fun i hi => by
      rw [entry_add]; exact (hF a ha).2.2 _ (UInt64.lt_iff_toNat_lt.mpr (by rw [Kit.add_toNat (by rw [tn (by omega)]; fow), tn (by omega)]; fow))
  · exact ((hF L hLm).1 ((own L hLm).trans hown)).1
  · rw [((hF L hLm).1 ((own L hLm).trans hown)).2.1, w64 L hLm 80 (by decide), hlen]
  · have pL := hc.placed L hLm
    unfold byte
    rw [((hF L hLm).1 ((own L hLm).trans hown)).2.2.1 i (by rw [w64 L hLm 80 (by decide), hlen]; exact UInt64.lt_iff_toNat_lt.mpr hi)
      (Or.inr (by rw [hl6]; exact hi))]
    subst hW
    rw [Wr_out pL.2 hw, hH.1 _ (by rw [Kit.add_toNat (by rw [Kit.add_toNat (by fow)]; fow), Kit.add_toNat (by fow)]; fow)]

end LeanLaunch.Proofs.Fin
