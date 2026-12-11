import LeanLaunch.Proofs.AllSlots

/-!
# A Finalize's frame

A Finalize writes the launch's record, moves lamports out of the launch, and calls other programs. `Fr s0 s1 s2`
is what every step after its checks keeps (`KeepsL`): as `KeptOwned`, but the launch `L`'s lamports may go down
(`moveLamports`), and data bytes are spoken of within the account's length at the start `s0` or the 10 KiB any
account may grow into (`InR`). Before its writes a Finalize only reads and uses its stack (`High`).
-/

open LeanSVM Kit LeanSVM.CPI LeanLaunch FairPresale

namespace LeanLaunch.Proofs.Fin

/-! ## Where the run's accounts lie -/

/-- What the frame needs of the machine at the start: the accounts placed, their lengths, their entries apart. -/
structure Ctx (as : List AccountView) (s0 : SvmState) : Prop where
  placed : Placed as
  len : ∀ a ∈ as, dataLen s0 a ≤ 10485760
  apart : ∀ a ∈ as, ∀ b ∈ as, a ≠ b →
    a.toNat + 88 + dataLen s0 a + 10240 ≤ b.toNat ∨ b.toNat + 88 + dataLen s0 b + 10240 ≤ a.toNat

theorem Laid.ctx {s : SvmState} {pid : Key} {as : List AccountView} {ix len pidp : UInt64}
    (h : Laid s pid as ix len pidp) : Ctx as s :=
  ⟨Laid.placed h, fun a ha => (h.region a ha).2.1, h.apart⟩

/-- `omega` after reducing literals' `toNat`. -/
macro "fow" : tactic => `(tactic| ((try simp only [UInt64.reduceToNat] at *) <;> omega))

theorem tn {i : Nat} (h : i < 2 ^ 64) : i.toUInt64.toNat = i := by simp [Nat.toUInt64]; omega

theorem off {a k : UInt64} (ha : a.toNat + 2 ^ 24 < 2 ^ 64) (hk : k.toNat < 2 ^ 24) :
    (a + k).toNat = a.toNat + k.toNat := Kit.add_toNat (by omega)

/-- The byte `k` of an account's entry. -/
theorem entry_add (a k : UInt64) (i : UInt64) : a + k + i = a + (k + i) := UInt64.add_assoc _ _ _

theorem mem_w64 {s : SvmState} {p x : UInt64} (v : UInt64) (hp : p.toNat + 8 < 2 ^ 64)
    (hx : x.toNat < p.toNat ∨ p.toNat + 8 ≤ x.toNat) : (s.writeU64 p v).mem x = s.mem x :=
  Kit.mem_writeU64_outside' s p x v fun k hk he => by
    have := congrArg UInt64.toNat he; rw [Kit.add_toNat (by omega)] at this; omega

/-! ## The frame -/

section
variable (pid : Key) (as : List AccountView) (L : AccountView)

/-- A data byte the frame speaks of: within the account's length at the start, or the 10 KiB any account may
grow into. -/
def InR (s0 : SvmState) (a : AccountView) (i : UInt64) : Prop := i.toNat < 10240 ∨ i.toNat < dataLen s0 a

def Fr (s0 s1 s2 : SvmState) : Prop :=
  ∀ a ∈ as,
    (ownerOf s1 a = pid → ownerOf s2 a = pid ∧ s2.readU64 (a + 80) = s1.readU64 (a + 80) ∧
      (∀ i : UInt64, i < s1.readU64 (a + 80) → InR s0 a i → s2.mem (a + 88 + i) = s1.mem (a + 88 + i)) ∧
      (a ≠ L → lamports s1 a ≤ lamports s2 a)) ∧
    (ownerOf s1 a ≠ pid → ownerOf s2 a = pid → a ≠ L →
      ∀ i : UInt64, i < s2.readU64 (a + 80) → i.toNat < 10240 → s2.mem (a + 88 + i) = 0) ∧
    (∀ i : UInt64, i < 40 → s2.mem (a + i) = s1.mem (a + i))

/-- A block after a Finalize's checks: keeps `Fr`, the call handler and the clock, and lowers the stack pointer by
at most `B`. -/
def KeepsL (s0 : SvmState) (B : Nat) {α : Type} (m : SolanaM α) : Prop :=
  ∀ s a s', OwnedKept s.cpiHandler pid as → StackOk B s → m s = .ok a s' →
    Fr pid as L s0 s s' ∧ s'.cpiHandler = s.cpiHandler ∧ s'.unixTimestamp = s.unixTimestamp ∧
    s'.stackSp ≤ s.stackSp ∧ s.stackSp.toNat ≤ s'.stackSp.toNat + B
end

variable {pid : Key} {as : List AccountView} {L : AccountView} {s0 : SvmState}

theorem Fr.refl (s : SvmState) : Fr pid as L s0 s s := fun _ _ =>
  ⟨fun h => ⟨h, rfl, fun _ _ _ => rfl, fun _ => Nat.le_refl _⟩, fun h h' => absurd h' h, fun _ _ => rfl⟩

theorem Fr.trans {s1 s2 s3 : SvmState} (h1 : Fr pid as L s0 s1 s2) (h2 : Fr pid as L s0 s2 s3) :
    Fr pid as L s0 s1 s3 := by
  intro a ha
  obtain ⟨o1, n1, e1⟩ := h1 a ha
  obtain ⟨o2, n2, e2⟩ := h2 a ha
  refine ⟨fun ho => ?_, fun hn ho3 hL => ?_, fun i hi => (e2 i hi).trans (e1 i hi)⟩
  · obtain ⟨p1, l1, d1, m1⟩ := o1 ho
    obtain ⟨p2, l2, d2, m2⟩ := o2 p1
    exact ⟨p2, l2.trans l1, fun i hi hb => (d2 i (by rwa [l1]) hb).trans (d1 i hi hb),
      fun h => Nat.le_trans (m1 h) (m2 h)⟩
  · by_cases ho2 : ownerOf s2 a = pid
    · obtain ⟨_, l2, d2, _⟩ := o2 ho2
      intro i hi hb
      rw [l2] at hi
      rw [d2 i hi (Or.inl hb)]; exact n1 hn ho2 hL i hi hb
    · exact n2 ho2 ho3 hL

theorem Fr.of_keptOwned {s1 s2 : SvmState} (hc : Ctx as s0) (h : KeptOwned pid as s1 s2) :
    Fr pid as L s0 s1 s2 := fun a ha => by
  obtain ⟨o, n, e⟩ := h a ha
  have hl := hc.len a ha
  unfold dataLen at hl
  refine ⟨fun ho => ?_, fun h1 h2 _ i hi hb => n h1 h2 i hi (by omega), e⟩
  obtain ⟨p, l, d, m⟩ := o ho
  exact ⟨p, l, fun i hi hb => d i hi (by unfold InR dataLen at hb; omega), fun _ => m⟩

theorem Keeps.toL {B : Nat} {α : Type} {m : SolanaM α} (hc : Ctx as s0) (h : Keeps pid as B m) :
    KeepsL pid as L s0 B m := fun s a s' hk hs hm => by
  obtain ⟨k, c, t, l, b⟩ := h s a s' hc.placed hk hs hm
  exact ⟨Fr.of_keptOwned hc k, c, t, l, b⟩

theorem KeepsL.bind {B C : Nat} {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : KeepsL pid as L s0 B m) (hf : ∀ a, KeepsL pid as L s0 C (f a)) : KeepsL pid as L s0 (B + C) (m >>= f) := by
  intro s b s' hk hs h
  obtain ⟨a, s1, h1, h2⟩ := bind_ok h
  obtain ⟨k1, c1, t1, l1, b1⟩ := hm s a s1 hk ⟨by have := hs.1; omega, hs.2⟩ h1
  have l1' := UInt64.le_iff_toNat_le.mp l1
  obtain ⟨k2, c2, t2, l2, b2⟩ := hf a s1 b s' (c1 ▸ hk) ⟨by have := hs.1; omega, by have := hs.2; omega⟩ h2
  have l2' := UInt64.le_iff_toNat_le.mp l2
  exact ⟨k1.trans k2, c2.trans c1, t2.trans t1, UInt64.le_iff_toNat_le.mpr (by omega), by omega⟩

theorem KeepsL.mono {B C : Nat} {α : Type} {m : SolanaM α} (hBC : B ≤ C) (hm : KeepsL pid as L s0 B m) :
    KeepsL pid as L s0 C m := fun s a s' hk hs h => by
  obtain ⟨k, c, t, l, b⟩ := hm s a s' hk ⟨by have := hs.1; omega, hs.2⟩ h
  exact ⟨k, c, t, l, by omega⟩

theorem keepsL_ite {B : Nat} {α : Type} {c : Prop} [Decidable c] {m n : SolanaM α}
    (hm : KeepsL pid as L s0 B m) (hn : KeepsL pid as L s0 B n) : KeepsL pid as L s0 B (if c then m else n) := by
  split <;> assumption

/-- Nothing of the accounts' entries changed but lamports fields; the lamports of all but the launch did not go
down. -/
theorem Fr.of_mem {s s' : SvmState} (hc : Ctx as s0)
    (hm : ∀ a ∈ as, ∀ k : UInt64, k.toNat < 88 + 10240 + dataLen s0 a → (k.toNat < 72 ∨ 80 ≤ k.toNat) →
      s'.mem (a + k) = s.mem (a + k))
    (hlam : ∀ a ∈ as, a ≠ L → lamports s a ≤ lamports s' a) : Fr pid as L s0 s s' := by
  intro a ha
  have hp := hc.placed a ha
  have hl := hc.len a ha
  have own : ownerOf s' a = ownerOf s a := bytesAt_congr fun i hi => by
    rw [entry_add]; exact hm a ha _ (by rw [Kit.add_toNat (by rw [tn (by omega)]; simp; omega), tn (by omega)]; simp; omega)
      (Or.inl (by rw [Kit.add_toNat (by rw [tn (by omega)]; simp; omega), tn (by omega)]; simp; omega))
  have len : s'.readU64 (a + 80) = s.readU64 (a + 80) := readU64_congr fun k hk => by
    have := UInt64.lt_iff_toNat_lt.mp hk
    rw [entry_add]; exact hm a ha _ (by rw [Kit.add_toNat (by simp at this ⊢; omega)]; simp at this ⊢; omega)
      (Or.inr (by rw [Kit.add_toNat (by simp at this ⊢; omega)]; simp))
  refine ⟨fun ho => ⟨own.trans ho, len, fun i _ hb => ?_, hlam a ha⟩, fun hn ho => absurd (own.symm.trans ho) hn,
    fun i hi => ?_⟩
  · unfold InR at hb
    rw [entry_add]; exact hm a ha _ (by rw [Kit.add_toNat (by fow)]; simp only [UInt64.reduceToNat]; omega)
      (Or.inr (by rw [Kit.add_toNat (by fow)]; simp only [UInt64.reduceToNat]; omega))
  · have := UInt64.lt_iff_toNat_lt.mp hi
    exact hm a ha _ (by simp at this; omega) (Or.inl (by simp at this; omega))

/-- `moveLamports` from the launch to an account of the run. -/
theorem keepsL_move {dst : AccountView} {amt : UInt64} (hc : Ctx as s0) (hL : L ∈ as) (hd : dst ∈ as) :
    KeepsL pid as L s0 0 (moveLamports L dst amt) := by
  intro s u s' _ _ h
  rw [moveLamports_eq] at h
  split at h
  · split at h
    · rename_i h1 h2
      cases h
      simp only [bal, ABI.accLamportsOffset] at *
      have pL := hc.placed L hL
      have pd := hc.placed dst hd
      -- a byte of an entry outside its lamports is neither lamports field written
      have out : ∀ a ∈ as, ∀ k : UInt64, k.toNat < 88 + 10240 + dataLen s0 a → (k.toNat < 72 ∨ 80 ≤ k.toNat) →
          ∀ b ∈ as, (a + k).toNat < (b + 72).toNat ∨ (b + 72).toNat + 8 ≤ (a + k).toNat :=
          fun a ha k hk hk' b hb => by
        have pa := hc.placed a ha
        have pb := hc.placed b hb
        have la := hc.len a ha
        have lb := hc.len b hb
        rw [Kit.add_toNat (by fow), Kit.add_toNat (by fow)]
        simp only [UInt64.reduceToNat]
        by_cases e : a = b
        · subst e; omega
        · have := hc.apart a ha b hb e; omega
      refine ⟨Fr.of_mem hc (fun a ha k hk hk' => ?_) (fun a ha haL => ?_), rfl, rfl, UInt64.le_refl _, by simp only [stackSp_writeU64]; omega⟩
      · rw [mem_w64 _ (by rw [Kit.add_toNat (by fow)]; fow) (out a ha k hk hk' dst hd),
          mem_w64 _ (by rw [Kit.add_toNat (by fow)]; fow) (out a ha k hk hk' L hL)]
      · unfold lamports
        by_cases e : a = dst
        · subst e
          rw [readU64_writeU64_same, Kit.add_toNat h2]; omega
        · have pa := hc.placed a ha
          have q : ∀ b ∈ as, a ≠ b → ∀ k : UInt64, k < 8 →
              (a + 72 + k).toNat < (b + 72).toNat ∨ (b + 72).toNat + 8 ≤ (a + 72 + k).toNat :=
              fun b hb ne k hk => by
            have pb := hc.placed b hb
            have hk8 := UInt64.lt_iff_toNat_lt.mp hk
            have := hc.apart a ha b hb ne
            have la := hc.len a ha
            have lb := hc.len b hb
            have e1 : (a + 72).toNat = a.toNat + 72 := Kit.add_toNat (by fow)
            have e2 : (a + 72 + k).toNat = a.toNat + 72 + k.toNat := by
              rw [Kit.add_toNat (by rw [e1]; fow), e1]
            have e3 : (b + 72).toNat = b.toNat + 72 := Kit.add_toNat (by fow)
            rw [e2, e3]; fow
          apply Nat.le_of_eq; congr 1; symm
          exact readU64_congr fun k hk => by
            rw [mem_w64 _ (by rw [Kit.add_toNat (by fow)]; fow) (q dst hd e k hk),
              mem_w64 _ (by rw [Kit.add_toNat (by fow)]; fow) (q L hL haL k hk)]
    · cases h
  · cases h

/-! ## Before the writes: only the stack changes -/

section high
variable {s t : SvmState}

theorem High.mem' (h : High s t) {x : UInt64} (hx : 0x400000000 ≤ x.toNat) : t.mem x = s.mem x := h x hx

theorem High.u64 (h : High s t) {p : UInt64} (hp : 0x400000000 ≤ p.toNat) (hw : p.toNat + 8 < 2 ^ 64) :
    t.readU64 p = s.readU64 p :=
  readU64_congr fun k hk => h _ (by have := UInt64.lt_iff_toNat_lt.mp hk; simp at this; rw [Kit.add_toNat (by omega)]; omega)

theorem High.u32 (h : High s t) {p : UInt64} (hp : 0x400000000 ≤ p.toNat) (hw : p.toNat + 4 < 2 ^ 64) :
    t.readU32 p = s.readU32 p := by
  unfold SvmState.readU32
  have e : ∀ k : UInt64, k.toNat < 4 → t.mem (p + k) = s.mem (p + k) := fun k hk =>
    h _ (by rw [Kit.add_toNat (by omega)]; omega)
  rw [h p hp, e 1 (by decide), e 2 (by decide), e 3 (by decide)]

theorem High.bytes (h : High s t) {p : UInt64} {n : Nat} (hp : 0x400000000 ≤ p.toNat) (hw : p.toNat + n < 2 ^ 64) :
    bytesAt t.mem p n = bytesAt s.mem p n :=
  bytesAt_congr fun i hi => h _ (by
    rw [Kit.add_toNat (by rw [tn (by omega)]; omega), tn (by omega)]; omega)

theorem High.key (h : High s t) {p : UInt64} (hp : 0x400000000 ≤ p.toNat) (hw : p.toNat + 32 < 2 ^ 64) :
    Kit.key t p = Kit.key s p := by
  unfold Kit.key
  rw [High.u64 h hp (by omega), High.u64 h (p := p + 8) (by rw [Kit.add_toNat (by fow)]; simp; omega)
      (by rw [Kit.add_toNat (by fow)]; simp; omega),
    High.u64 h (p := p + 16) (by rw [Kit.add_toNat (by fow)]; simp; omega)
      (by rw [Kit.add_toNat (by fow)]; simp; omega),
    High.u64 h (p := p + 24) (by rw [Kit.add_toNat (by fow)]; simp; omega)
      (by rw [Kit.add_toNat (by fow)]; simp; omega)]

end high

end LeanLaunch.Proofs.Fin

namespace LeanLaunch.Proofs.Fin

/-! ## Walking a block: the invariant and one step -/

section inv
variable (pid : Key) (as : List AccountView) (L : AccountView)

/-- From `t0` to `t`: the frame, the handler still keeps the owned accounts, the clock, and `R` bytes of stack. -/
def Inv (s0 t0 : SvmState) (R : Nat) (t : SvmState) : Prop :=
  Fr pid as L s0 t0 t ∧ OwnedKept t.cpiHandler pid as ∧ t.unixTimestamp = t0.unixTimestamp ∧ StackOk R t
end inv

variable {pid : Key} {as : List AccountView} {L : AccountView} {s0 : SvmState}

theorem Inv.start {t : SvmState} {R : Nat} (hk : OwnedKept t.cpiHandler pid as) (hs : StackOk R t) :
    Inv pid as L s0 t R t := ⟨Fr.refl t, hk, rfl, hs⟩

theorem Inv.step {t0 t t1 : SvmState} {R B : Nat} {α : Type} {m : SolanaM α} {a : α}
    (hI : Inv pid as L s0 t0 R t) (hm : KeepsL pid as L s0 B m) (h1 : m t = .ok a t1) (hB : B ≤ R) :
    Inv pid as L s0 t0 (R - B) t1 := by
  obtain ⟨f, k, c, s⟩ := hI
  obtain ⟨f', c', c'', l, b⟩ := hm t a t1 k ⟨by have := s.1; omega, s.2⟩ h1
  have l' := UInt64.le_iff_toNat_le.mp l
  exact ⟨f.trans f', c' ▸ k, c''.trans c, by have := s.1; omega, by have := s.2; omega⟩

end LeanLaunch.Proofs.Fin

namespace LeanLaunch.Proofs.Fin

/-- `declared` reads the launch's protocol field and changes nothing. -/
theorem fdeclared_ok {d : Ptr} {s s' : SvmState} {b : Bool} (h : declared d s = .ok b s') :
    s' = s ∧ b = !(decide (Kit.key s (d + lProto) = (0, 0, 0, 0))) := by
  unfold declared at h
  obtain ⟨c, s1, h1, h2⟩ := bind_ok h
  obtain ⟨e1, e2⟩ := keyIs_ok h1
  rw [e1] at h2
  obtain ⟨e3, e4⟩ := pure_ok h2
  refine ⟨e4, ?_⟩
  rw [← e3]
  by_cases hk : Kit.key s (d + lProto) = (0, 0, 0, 0)
  · rw [e2.mpr hk, decide_eq_true hk]
  · have hc : c = false := by cases c; rfl; exact absurd (e2.mp rfl) hk
    rw [hc, decide_eq_false hk]

end LeanLaunch.Proofs.Fin

namespace LeanLaunch.Proofs.Fin

theorem Inv.weaken {pid : Key} {as : List AccountView} {L : AccountView} {s0 t0 t : SvmState} {R R' : Nat}
    (hR : R' ≤ R) (h : Inv pid as L s0 t0 R t) : Inv pid as L s0 t0 R' t :=
  ⟨h.1, h.2.1, h.2.2.1, by have := h.2.2.2.1; omega, h.2.2.2.2⟩

/-! ## Stepping through a block

`do` blocks with `if`s compile to join points; `jp_unit`/`jp_val` turn `if c then m >>= jp else jp ()` into
`(if c then m else pure ()) >>= jp`, after which `simp` inlines each join point once. `fstep` then takes one step of
`h : m t = .ok _ _`: a check (its fact kept), a read (its value substituted), or a block (`kl`), carried in
`hI : Inv …`. -/

theorem ite_st {α : Type} {c : Prop} [Decidable c] (m n : SolanaM α) (s : SvmState) :
    (if c then m else n) s = if c then m s else n s := by split <;> rfl

theorem jp_unit {α : Type} {c : Prop} [Decidable c] (m : SolanaM Unit) (f : Unit → SolanaM α) :
    (if c then m >>= f else f ()) = ((if c then m else pure ()) >>= f) := by
  split <;> rfl
theorem jp_val {α β : Type} {c : Prop} [Decidable c] (m n : SolanaM β) (f : β → SolanaM α) :
    (if c then m >>= f else n >>= f) = ((if c then m else n) >>= f) := by
  split <;> rfl

theorem keeps_paySigned (pid : Key) (as : List AccountView) (tp src mint dst auth : AccountView) (amt : UInt64)
    (dec : UInt8) (key : Ptr) (bump : UInt8) : Keeps pid as 448 (paySigned tp src mint dst auth amt dec key bump) :=
  keeps_tokenTransferCheckedSigned _ _ _ _ _ _ _ _ _ _ _ _

@[simp] theorem load8_apply (p o : UInt64) (s : SvmState) : loadU8 p o s = .ok (s.readU8 (p + o)) s := rfl
@[simp] theorem load16_apply (p o : UInt64) (s : SvmState) : loadU16 p o s = .ok (s.readU16 (p + o)) s := rfl
@[simp] theorem load64_apply (p o : UInt64) (s : SvmState) : loadU64 p o s = .ok (s.readU64 (p + o)) s := rfl

section kl
variable {pid : Key} {as : List AccountView} {L : AccountView} {s0 : SvmState} (hc : Ctx as s0)
include hc
theorem kl_close (tp acct dest auth : AccountView) (key : Ptr) (bump : UInt8) :
    KeepsL pid as L s0 2000 (closeSigned tp acct dest auth key bump) :=
  KeepsL.mono (by decide) (Keeps.toL hc (keeps_closeSigned _ _ _ _ _ _ _ _))
theorem kl_transfer (sys auth dest launch : AccountView) (amt : UInt64) (bump : UInt8) :
    KeepsL pid as L s0 2000 (transferSigned sys auth dest launch amt bump) :=
  KeepsL.mono (by decide) (Keeps.toL hc (keeps_transferSigned _ _ _ _ _ _ _ _))
theorem kl_pay (tp src mint dst auth : AccountView) (amt : UInt64) (dec : UInt8) (key : Ptr) (bump : UInt8) :
    KeepsL pid as L s0 2000 (paySigned tp src mint dst auth amt dec key bump) :=
  KeepsL.mono (by decide) (Keeps.toL hc (keeps_paySigned _ _ _ _ _ _ _ _ _ _ _))
theorem kl_setMint (tp mint auth : AccountView) (newKey key : Ptr) (bump : UInt8) :
    KeepsL pid as L s0 2000 (setMintAuthoritySigned tp mint auth newKey key bump) :=
  KeepsL.mono (by decide) (Keeps.toL hc (keeps_setMintAuthoritySigned _ _ _ _ _ _ _ _))
theorem kl_pure {α : Type} (x : α) : KeepsL pid as L s0 2000 (pure x : SolanaM α) :=
  KeepsL.mono (by decide) (Keeps.toL hc (keeps_pure _))
theorem kl_sync (tp acct : AccountView) : KeepsL pid as L s0 2000 (syncNative tp acct) :=
  KeepsL.mono (by decide) (Keeps.toL hc (keeps_syncNative _ _ _ _))
theorem kl_burn (tp acct mint auth : AccountView) (amt : UInt64) (key : Ptr) (bump : UInt8) :
    KeepsL pid as L s0 2000 (burnSigned tp acct mint auth amt key bump) :=
  KeepsL.mono (by decide) (Keeps.toL hc (keeps_burnSigned _ _ _ _ _ _ _ _ _))
theorem kl_ata (ataProg auth ata owner mint sysProg tp : AccountView) (key : Ptr) (bump : UInt8) :
    KeepsL pid as L s0 2000 (ataCreateSigned ataProg auth ata owner mint sysProg tp key bump) :=
  KeepsL.mono (by decide) (Keeps.toL hc (keeps_ataCreateSigned _ _ _ _ _ _ _ _ _ _ _))
theorem kl_amm (a : FinAccs) (v : AmmAccs) (qFirst : Bool) (o : Offer) :
    KeepsL pid as L s0 2000 (ammDeposit a v qFirst o) :=
  KeepsL.mono (by decide) (Keeps.toL hc (keeps_ammDeposit _ _ _ _ _ _))
theorem kl_cpmm (a : FinAccs) (v : CpmmAccs) (qFirst : Bool) (o : Offer) :
    KeepsL pid as L s0 2000 (cpmmInit a v qFirst o) :=
  KeepsL.mono (by decide) (Keeps.toL hc (keeps_cpmmInit _ _ _ _ _ _))
theorem kl_dammInit (a : FinAccs) (v : DammAccs) (qFirst : Bool) (ix : Ptr) :
    KeepsL pid as L s0 2000 (dammInit a v qFirst ix) :=
  KeepsL.mono (by decide) (Keeps.toL hc (keeps_dammInit _ _ _ _ _ _))
theorem kl_dammLock (a : FinAccs) (v : DammAccs) (ix : Ptr) :
    KeepsL pid as L s0 2000 (dammLock a v ix) :=
  KeepsL.mono (by decide) (Keeps.toL hc (keeps_dammLock _ _ _ _ _))
theorem kl_move {dst : AccountView} {amt : UInt64} (hL : L ∈ as) (hd : dst ∈ as) :
    KeepsL pid as L s0 2000 (moveLamports L dst amt) :=
  KeepsL.mono (by decide) (keepsL_move hc hL hd)
end kl

syntax "fkl" : tactic
set_option hygiene false in
macro_rules | `(tactic| fkl) => `(tactic| with_reducible first
  | exact kl_close hc _ _ _ _ _ _
  | exact kl_transfer hc _ _ _ _ _ _
  | exact kl_pay hc _ _ _ _ _ _ _ _ _
  | exact kl_setMint hc _ _ _ _ _ _
  | exact kl_pure hc _
  | exact kl_sync hc _ _
  | exact kl_burn hc _ _ _ _ _ _ _
  | exact kl_ata hc _ _ _ _ _ _ _ _ _
  | exact kl_amm hc _ _ _ _
  | exact kl_cpmm hc _ _ _ _
  | exact kl_dammInit hc _ _ _ _
  | exact kl_dammLock hc _ _ _
  | exact kl_move hc (by assumption) (by assumption)
  | exact keepsL_ite (by fkl) (by fkl))

set_option hygiene false in
macro "fstep" : tactic => `(tactic| first
  | (guard_hyp h : checkCustody _ _ _ = _; obtain ⟨e, hcu⟩ := checkCustody_ok h; subst e; clear h)
  | (obtain ⟨_, _, h1, hn⟩ := bind_ok h
     clear h
     first
      | (guard_hyp h1 : SolanaM.require _ _ _ = _; obtain ⟨hr, e⟩ := require_ok h1; replace e := e.symm; subst e; clear h1)
      | (guard_hyp h1 : checkedSub64 _ _ _ _ = _; obtain ⟨hr, hr', e⟩ := checkedSub64_ok h1; replace e := e.symm; subst e; clear h1)
      | (guard_hyp h1 : pubkeyEq _ _ _ = _; rw [pubkeyEq_eq, SvmStep.ok.injEq] at h1; obtain ⟨rfl, e⟩ := h1; subst e)
      | (guard_hyp h1 : declared _ _ = _; obtain ⟨e, hd⟩ := fdeclared_ok h1; replace e := e.symm; subst e; subst hd; clear h1)
      | (guard_hyp h1 : requireKey _ _ _ _ = _; obtain ⟨e, hr⟩ := requireKey_keyOf h1; replace e := e.symm;
          subst e; clear h1)
      | (guard_hyp h1 : requireOwner _ _ _ _ = _; obtain ⟨e, hr⟩ := requireOwner_ownerOf h1; replace e := e.symm;
          subst e; clear h1)
      | (guard_hyp h1 : requireKeyIs _ _ _ _ = _; obtain ⟨e, hr⟩ := requireKeyIs_ok h1; replace e := e.symm;
          subst e; clear h1)
      | (guard_hyp h1 : measureWsol _ _ _ = _; have e := (ro_measureWsol _ _ _ _ _ h1).symm; subst e; clear h1)
      | (guard_hyp h1 : tokenKind _ _ = _; have e := (ro_tokenKind _ _ _ _ h1).symm; subst e; clear h1)
      | (guard_hyp h1 : checkCustody _ _ _ = _; obtain ⟨e, hcu⟩ := checkCustody_ok h1; replace e := e.symm; subst e;
          clear h1)
      | (simp only [load8_apply, load16_apply, load64_apply, readDataU64_apply, readDataU32_apply, lamports_apply,
          dataLen_apply, SvmStep.ok.injEq] at h1; obtain ⟨rfl, e⟩ := h1; subst e)
      | (have hI := Inv.step (B := 2000) hI (by fkl) h1 (by omega); clear h1)
     revert hn; intro h)
  | (guard_hyp h : SolanaM.require _ _ _ = _; obtain ⟨hr, e⟩ := require_ok h; subst e; clear h)
  | (rw [ite_st] at h; split at h)
  | (rw [pure_apply, SvmStep.ok.injEq] at h; obtain ⟨hpo, e⟩ := h; subst e))


end LeanLaunch.Proofs.Fin
