import LeanLaunch.Capped
import LeanLaunch.Proofs.Ix.AnnounceA

/-!
# Wallet limits on gross presale deposits

These are source-level properties of the capped entry points' helpers. All sums in the
specifications are natural numbers. A strict sale may clip a request at the global hard
cap before charging it to the wallet. Pro-rata refunds happen later.
-/

open LeanSVM Kit LeanSVM.CPI LeanLaunch FairPresale
open LeanLaunch.Capped LeanLaunch.Proofs.Ann

namespace LeanLaunch.Proofs.Capped

/-! ## Announce and the two reserved words -/

theorem validLimit_iff (minimum hard limit : UInt64) :
    validLimit minimum hard limit = true ↔
      minimum.toNat ≤ limit.toNat ∧ limit.toNat ≤ hard.toNat := by
  simp [validLimit, UInt64.le_iff_toNat_le]

/-- The 312-byte Announce path reads the appended field at offset 304.
The selector and the instruction length are checked separately by the dispatcher. -/
theorem checkLimit_iff (ix : Ptr) (minimum limit : UInt64) (s s' : SvmState) :
    checkLimit ix minimum s = .ok limit s' ↔
      s' = s ∧ limit = s.readU64 (ix + 304) ∧ minimum.toNat ≤ limit.toNat ∧
      limit.toNat ≤ (s.readU64 (ix + 26)).toNat := by
  simp only [checkLimit, loadU64, rawLoadU64, bind_apply, require_apply, pure_apply]
  by_cases h : validLimit minimum (s.readU64 (ix + 26)) (s.readU64 (ix + 304)) = true
  · simp only [h, ite_true]
    have := (validLimit_iff ..).mp h
    constructor
    · intro he
      cases he
      exact ⟨rfl, rfl, this⟩
    · rintro ⟨rfl, rfl, _⟩
      rfl
  · simp only [ite_eq_right h]
    constructor
    · intro he
      cases he
    · rintro ⟨rfl, rfl, hlo, hhi⟩
      exact absurd ((validLimit_iff ..).mpr ⟨hlo, hhi⟩) h

/-- The two UInt32 halves contribute disjoint powers of two, even with bit 63 set. -/
theorem capFromWords_toNat (lo hi : UInt32) :
    (capFromWords lo hi).toNat = lo.toNat + hi.toNat * 2 ^ 32 := by
  have hhi : hi.toNat * 2 ^ 32 < 2 ^ 64 := by have := hi.toNat_lt; omega
  unfold capFromWords
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64,
    show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hhi,
    Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt lo.toNat_lt, Nat.shiftLeft_eq,
    Nat.add_comm]

theorem capFromWords_roundtrip (limit : UInt64) :
    capFromWords limit.toUInt32 (limit >>> 32).toUInt32 = limit := by
  apply UInt64.toNat_inj.mp
  rw [capFromWords_toNat, UInt64.toNat_toUInt32, UInt64.toNat_toUInt32,
    UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have := limit.toNat_lt
  simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.reducePow]
  omega

/-- The amount actually stored at a launch's data pointer. -/
def stored (s : SvmState) (d : Ptr) : UInt64 :=
  capFromWords (s.readU32 (d + capLo)) (s.readU32 (d + capHi))

theorem readCap_eq (s : SvmState) (d : Ptr) : readCap d s = .ok (stored s d) s := rfl

/-- A successful write can change only bytes 356–359 and 372–375 of the launch data.
Reading the very same memory through the program's reader returns the original limit. -/
theorem writeCap_ok {s t : SvmState} {d : Ptr} {limit : UInt64}
    (hd : d.toNat + 744 < 2 ^ 64) (hw : writeCap d limit s = .ok () t) :
    readCap d t = .ok limit t ∧
    Only (fun x => InR (d.toNat + 356) 4 x ∨ InR (d.toNat + 372) 4 x) s t := by
  have lo : (d + capLo).toNat = d.toNat + 356 := toNat_add_small (by simp [capLo]; omega)
  have hi : (d + capHi).toNat = d.toNat + 372 := toNat_add_small (by simp [capHi]; omega)
  let mid := s.writeU32 (d + capLo) limit.toUInt32
  have h₁ : Only (InR (d.toNat + 356) 4) s mid :=
    Only.w32r (by omega) (fun x h => by rw [lo] at h; exact h)
  have ht : mid.writeU32 (d + capHi) (limit >>> 32).toUInt32 = t := (ok_inj hw).2
  rw [← ht]
  have h₂ : Only (InR (d.toNat + 372) 4) mid (mid.writeU32 (d + capHi) (limit >>> 32).toUInt32) :=
    Only.w32r (by omega) (fun x h => by rw [hi] at h; exact h)
  refine ⟨?_, (h₁.mono fun _ h => Or.inl h).trans (h₂.mono fun _ h => Or.inr h)⟩
  rw [readCap_eq, stored, h₂.read32r (p := d + capLo) (by omega)
    (fun x a b => by unfold InR at a b; omega), readU32_writeU32_same]
  unfold mid
  rw [readU32_writeU32_same, capFromWords_roundtrip]

/-! ## Contribution rules -/

/-- The exception below the normal minimum is exactly the last wallet top-up. -/
theorem requestMinimum_iff (minimum remaining request : UInt64) :
    requestMinimum minimum remaining request ≤ request ↔
      minimum ≤ request ∨ request = remaining := by
  unfold requestMinimum
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, UInt64.lt_iff_toNat_lt,
    UInt64.le_iff_toNat_le, ← UInt64.toNat_inj]
  split <;> omega

/-- The subtraction guard implements an unbounded sum check in both directions.
It rejects a zero deposit, an exhausted limit and every wrapping addition. -/
theorem allowed_iff (limit old taken : UInt64) :
    allowed limit old taken = true ↔ 0 < taken.toNat ∧ old.toNat + taken.toNat ≤ limit.toNat := by
  simp only [allowed, Bool.and_eq_true, decide_eq_true_eq]
  by_cases h : old ≤ limit
  · simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ h,
      UInt64.reduceToNat]
    omega
  · simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le] at h ⊢
    omega

theorem accepted_total {limit old taken : UInt64} (h : allowed limit old taken = true) :
    (old + taken).toNat = old.toNat + taken.toNat ∧
    old.toNat < (old + taken).toNat ∧ (old + taken).toNat ≤ limit.toNat := by
  obtain ⟨hp, hb⟩ := (allowed_iff ..).mp h
  have := limit.toNat_lt
  rw [toNat_add_small (by omega)]
  exact ⟨rfl, by omega, hb⟩

/-- Repeated deposits use one receipt. Any successful sequence charges its exact
gross sum, including amounts that might later be returned at settlement. -/
inductive Deposits (limit : UInt64) : List UInt64 → UInt64 → Prop where
  | empty : Deposits limit [] 0
  | add {xs : List UInt64} {old taken : UInt64} :
    Deposits limit xs old → allowed limit old taken = true →
    Deposits limit (taken :: xs) (old + taken)

theorem deposits_total {limit total : UInt64} {xs : List UInt64} (h : Deposits limit xs total) :
    total.toNat = (xs.map UInt64.toNat).sum ∧ total.toNat ≤ limit.toNat := by
  induction h with
  | empty => simp
  | add _ ok ih =>
    obtain ⟨he, _, hb⟩ := accepted_total ok
    exact ⟨by rw [he, ih.1]; simp [Nat.add_comm], hb⟩

/-! ## The address seed -/

/-- Byte `i` of a word, counted from the least significant end. -/
def digit (w : Nat) (i : Fin 8) : Nat := (w >>> (8 * i.val)) % 256

/-- The mask and the bias share no carry between adjacent bytes.
This identifies the program's seed bytes with the client's 32 ASCII bytes. -/
theorem seedWord_digit (w : UInt64) (i : Fin 8) :
    digit (seedWord w).toNat i = 48 + digit w.toNat i % 64 := by
  let mask : Nat := 0x3f3f3f3f3f3f3f3f
  let bias : Nat := 0x3030303030303030
  let m := w.toNat &&& mask
  let k := 8 * i.val
  have hm : m ≤ mask := Nat.and_le_right
  have hw : (seedWord w).toNat = m + bias := by
    rw [seedWord, UInt64.toNat_add, UInt64.toNat_and]
    change (m + bias) % (2 ^ 64) = _
    apply Nat.mod_eq_of_lt
    unfold mask at hm
    unfold bias
    omega
  have constants : ∀ j : Fin 8,
      mask % 2 ^ (8 * j.val) + bias % 2 ^ (8 * j.val) < 2 ^ (8 * j.val) ∧
      (mask >>> (8 * j.val)) &&& 255 = 63 ∧ digit bias j = 48 := by decide
  obtain ⟨lt, bits, offset⟩ := constants i
  have lower : m % 2 ^ k ≤ mask % 2 ^ k := by
    rw [← Nat.and_two_pow_sub_one_eq_mod, ← Nat.and_two_pow_sub_one_eq_mod, show m = w.toNat &&& mask from rfl,
      Nat.and_assoc]
    exact Nat.and_le_right
  have nogap : ¬ 2 ^ k ≤ m % 2 ^ k + bias % 2 ^ k :=
    Nat.not_le_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_right lower _) lt)
  have low : digit m i = digit w.toNat i % 64 := by
    change ((w.toNat &&& mask) >>> k) % 2 ^ 8 = (w.toNat >>> k) % 256 % 64
    rw [Nat.mod_mod_of_dvd _ (show 64 ∣ 256 by decide), Nat.shiftRight_and_distrib,
      ← Nat.and_two_pow_sub_one_eq_mod, Nat.and_assoc]
    change (w.toNat >>> k) &&& ((mask >>> k) &&& 255) = (w.toNat >>> k) % 2 ^ 6
    rw [bits, ← Nat.and_two_pow_sub_one_eq_mod]
  have add : digit (m + bias) i = (digit m i + digit bias i) % 256 := by
    unfold digit
    simp only [Nat.shiftRight_eq_div_pow, Nat.add_mod_mod, Nat.mod_add_mod]
    rw [Nat.add_div (Nat.two_pow_pos k), ite_eq_right nogap, Nat.add_zero]
  rw [hw, add, low, offset]
  omega

theorem seedWord_ascii (w : UInt64) (i : Fin 8) :
    48 ≤ digit (seedWord w).toNat i ∧ digit (seedWord w).toNat i ≤ 111 := by
  rw [seedWord_digit]
  omega

/-! ## The deterministic receipt check -/

/-- A key-sized argument placed in the input region. -/
def InInput (p : Ptr) : Prop := 0x400000000 ≤ p.toNat ∧ p.toNat + 32 < 2 ^ 64

private abbrev buf : Ptr := 0x200000FA0

/-- The little-endian seed chunks from all 32 bytes of the launch address. -/
def seedKey (k : UInt64 × UInt64 × UInt64 × UInt64) : UInt64 × UInt64 × UInt64 × UInt64 :=
  (seedWord k.1, seedWord k.2.1, seedWord k.2.2.1, seedWord k.2.2.2)

/-- A 96-byte hash input with the contributor, launch-derived seed and program in that order.
The surrounding memory is irrelevant to the digest. -/
def Seeded (s : SvmState) (launch wallet program actual : Ptr) : Prop :=
  ∃ t : SvmState,
    Kit.key t buf = Kit.key s wallet ∧
    Kit.key t (buf + 32) = seedKey (Kit.key s launch) ∧
    Kit.key t (buf + 64) = Kit.key s program ∧
    (⟨(Sha256.hash ((List.range 96).map fun i => t.mem (buf + i.toUInt64))).toArray⟩ : ByteArray) =
      bytesAt s.mem actual 32

private theorem highKey {s t : SvmState} {p : Ptr} (h : High s t) (hp : InInput p) :
    Kit.key t p = Kit.key s p :=
  key_eq_iff₂.mpr (h.annBytes hp.1 hp.2)

private theorem highRead {s t : SvmState} {p o : Ptr} (h : High s t) (hp : InInput p)
    (ho : o.toNat ≤ 24) : t.readU64 (p + o) = s.readU64 (p + o) := by
  unfold InInput at hp
  exact h.annRead64 (by rw [toNat_add_small (by omega)]; omega)
    (by rw [toNat_add_small (by omega)]; omega)

private theorem highWrite {s t : SvmState} {p v : UInt64} (h : High s t)
    (hp : p.toNat + 8 ≤ 0x400000000) : High s (t.writeU64 p v) := by
  intro x hx
  rw [Kit.mem_writeU64_outside _ _ _ _ (by addr_omega) (by addr_omega)]
  exact h x hx

set_option maxHeartbeats 1200000 in
/-- A successful address check authenticates the actual SHA-256 input and consumes
only stack storage. This uses the source model of the SHA syscall. -/
theorem receiptAddress_ok {s t : SvmState} {launch wallet program actual : Ptr} {u : Unit}
    (hs : s.stackSp = 0x200001000) (hl : InInput launch) (hp : InInput program) (ha : InInput actual)
    (h : requireReceiptAddress launch wallet program actual s = .ok u t) :
    Seeded s launch wallet program actual ∧ High s t ∧ StackOk 512 t ∧ t.cpiHandler = s.cpiHandler := by
  unfold requireReceiptAddress at h
  obtain ⟨ptr, t₀, h₀, h⟩ := bind_ok h
  have b : ptr = buf ∧ t₀ = {s with stackSp := buf} := by
    simp only [stackAlloc, rawStackAlloc, hs] at h₀
    cases h₀
    exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := b
  obtain ⟨_, t₁, h₁, h⟩ := bind_ok h
  obtain ⟨o₁, k₁, c₁, _, sp₁⟩ := Only.copyKey (P := InR buf.toNat 32) (by decide) (fun _ e => e) h₁
  have hi₁ : High s t₁ := fun x hx => o₁ x (by unfold InR; simp [buf]; omega)
  simp only [loadU64, storeU64] at h
  have h := load64_ok h
  obtain ⟨_, t₂, h₂, h⟩ := bind_ok h
  have e₂ := (ok_inj h₂).2
  have hi₂ : High s t₂ := by rw [← e₂]; exact highWrite hi₁ (by decide)
  have h := load64_ok h
  obtain ⟨_, t₃, h₃, h⟩ := bind_ok h
  have e₃ := (ok_inj h₃).2
  have hi₃ : High s t₃ := by rw [← e₃]; exact highWrite hi₂ (by decide)
  have h := load64_ok h
  obtain ⟨_, t₄, h₄, h⟩ := bind_ok h
  have e₄ := (ok_inj h₄).2
  have hi₄ : High s t₄ := by rw [← e₄]; exact highWrite hi₃ (by decide)
  have h := load64_ok h
  obtain ⟨_, t₅, h₅, h⟩ := bind_ok h
  have e₅ := (ok_inj h₅).2
  have hi₅ : High s t₅ := by rw [← e₅]; exact highWrite hi₄ (by decide)
  obtain ⟨_, t₆, h₆, h⟩ := bind_ok h
  obtain ⟨o₆, k₆, c₆, _, sp₆⟩ := Only.copyKey (P := InR (buf + 64).toNat 32) (by decide) (fun _ e => e) h₆
  have hi₆ : High s t₆ := fun x hx => (o₆ x (by unfold InR; simp [buf]; omega)).trans (hi₅ x hx)
  have sp : t₆.stackSp = buf := by
    rw [sp₆, ← e₅, ← e₄, ← e₃, ← e₂]
    exact sp₁
  obtain ⟨result, t₇, h₇, h⟩ := bind_ok h
  obtain ⟨yes, rfl⟩ := require_ok h
  obtain ⟨hash, frame, c₇, _, tail⟩ := hashIs_ok (by rw [StackOk, sp]; decide)
    (by rw [sp]; decide) (by rw [sp]; unfold InInput at ha; simp [buf]; omega) h₇
  rw [sp] at frame tail
  refine ⟨⟨t₆, ?_, ?_, k₆.trans (highKey hi₅ hp), (hash.mp yes).trans (hi₆.annBytes ha.1 ha.2)⟩,
    fun x hx => (frame x (Or.inr (by simp [buf]; omega))).trans (hi₆ x hx), ?_, ?_⟩
  · have keep := o₆.bytes32 (p := buf) (by decide) (fun x a b => by unfold InR at a b; simp [buf] at a b; omega)
    refine (key_eq_iff₂.mpr keep).trans (Eq.trans ?_ k₁)
    rw [← e₅, ← e₄, ← e₃, ← e₂]
    simp (disch := decide) only [Kit.key, Kit.readU64_writeU64_disjoint]
  · have keep := o₆.bytes32 (p := buf + 32) (by decide)
      (fun x a b => by unfold InR at a b; simp [buf] at a b; omega)
    refine (key_eq_iff₂.mpr keep).trans ?_
    rw [highRead hi₁ hl (o := 0) (by decide)] at e₂
    rw [highRead hi₂ hl (o := 8) (by decide)] at e₃
    rw [highRead hi₃ hl (o := 16) (by decide)] at e₄
    rw [highRead hi₄ hl (o := 24) (by decide)] at e₅
    rw [← e₅, ← e₄, ← e₃, ← e₂]
    simp (disch := decide) only [Kit.key, seedKey, Kit.readU64_writeU64_same, Kit.readU64_writeU64_disjoint,
      UInt64.add_assoc, UInt64.add_zero, UInt64.reduceAdd]
  · unfold StackOk
    simp [buf] at tail
    omega
  · rw [c₇, c₆, ← e₅, ← e₄, ← e₃, ← e₂]
    exact c₁

/-- Equal launch, wallet and program keys imply equal receipt addresses, even
across different source states. No hash injectivity assumption is needed. -/
theorem seeded_unique {s t : SvmState} {l w p r l' w' p' r' : Ptr}
    (a : Seeded s l w p r) (b : Seeded t l' w' p' r')
    (hl : Kit.key s l = Kit.key t l') (hw : Kit.key s w = Kit.key t w')
    (hp : Kit.key s p = Kit.key t p') :
    bytesAt s.mem r 32 = bytesAt t.mem r' 32 := by
  obtain ⟨v, av, bv, cv, hv⟩ := a
  obtain ⟨z, az, bz, cz, hz⟩ := b
  have ka := bytesAt_eq_iff.mp (key_eq_iff₂.mp (av.trans (hw.trans az.symm)))
  have kb := bytesAt_eq_iff.mp (key_eq_iff₂.mp (bv.trans ((congrArg seedKey hl).trans bz.symm)))
  have kc := bytesAt_eq_iff.mp (key_eq_iff₂.mp (cv.trans (hp.trans cz.symm)))
  have offset (i j : Nat) (h : j ≤ i) :
      buf + i.toUInt64 = buf + j.toUInt64 + (i - j).toUInt64 := by
    rw [UInt64.add_assoc]
    change buf + UInt64.ofNat i = buf + (UInt64.ofNat j + UInt64.ofNat (i - j))
    rw [← UInt64.ofNat_add, Nat.add_sub_of_le h]
  have same : (List.range 96).map (fun i => v.mem (buf + i.toUInt64)) =
      (List.range 96).map (fun i => z.mem (buf + i.toUInt64)) := by
    refine List.map_congr_left fun i hi => ?_
    have := List.mem_range.mp hi
    by_cases h : i < 32
    · exact ka i h
    by_cases h' : i < 64
    · rw [offset i 32 (by omega)]
      exact kb (i - 32) (by omega)
    · rw [offset i 64 (by omega)]
      exact kc (i - 64) (by omega)
  rw [← hv, ← hz, same]

/-! ## The gross amount the program accepts -/

/-- Strict fill clips the request to the global space. Pro-rata fill takes the full request. -/
def fillAmount (s : SvmState) (L : AccountView) (request : UInt64) : Nat :=
  if byte s L lFill = 0 then request.toNat
  else min request.toNat (word s L lHard - word s L lRaised)

private abbrev Fits (L : AccountView) : Prop :=
  0x400000000 ≤ L.toNat ∧ L.toNat + 2 ^ 24 < 2 ^ 64

private theorem fillHigh {s t : SvmState} {L : AccountView} (h : High s t) (f : Fits L)
    (request : UInt64) : fillAmount t L request = fillAmount s L request := by
  have ef : byte t L lFill = byte s L lFill := by
    apply h
    rw [tnat (k := 600) f.2 rfl (by decide)]
    have := f.1
    omega
  unfold fillAmount
  rw [ef, h.annWord f.1 f.2 (o := lHard) (by decide), h.annWord f.1 f.2 (o := lRaised) (by decide)]

/-- The seeded-address check leaves a lower stack pointer than v5. Check the actual
shared helper with that stack budget, and recover the exact fill in both modes. -/
private theorem contributeChecks_fill {s t : SvmState} {L : AccountView} {progId : Ptr}
    {q : UInt8} {request minimum taken : UInt64} (f : Fits L) (hs : StackOk 512 s)
    (h : contributeChecks L progId q request minimum s = .ok taken t) :
    High s t ∧ minimum ≤ request ∧ t.cpiHandler = s.cpiHandler ∧ StackOk 448 t ∧
    taken.toNat = fillAmount s L request := by
  unfold contributeChecks at h
  dsimp only at h
  obtain ⟨_, _, h₁, h⟩ := bind_ok h
  obtain ⟨e, _⟩ := Ann.checkLaunch_ok rfl h₁
  rw [e] at h
  obtain ⟨_, _, h₂, h⟩ := bind_ok h
  rw [(requireState_ok h₂).1] at h
  obtain ⟨_, _, h₃, h⟩ := bind_ok h
  rw [(requireQuote_ok h₃).1] at h
  simp only [loadU64, loadU8] at h
  have h := load64_ok h
  obtain ⟨_, _, h₄, h⟩ := bind_ok h
  rw [(require_ok h₄).2] at h
  obtain ⟨_, u, hc, h⟩ := bind_ok h
  unfold StackOk at hs
  obtain ⟨_, frame, handler, _, sp, budget⟩ := clockNow_ok ⟨by omega, hs.2⟩ hc
  have stack : StackOk 448 u := by
    have := UInt64.le_iff_toNat_le.mp sp
    unfold StackOk
    omega
  have hi : High s u := fun x hx => frame x (by omega)
  have h := load64_ok h
  have h := load64_ok h
  obtain ⟨_, _, h₅, h⟩ := bind_ok h
  rw [(require_ok h₅).2] at h
  obtain ⟨_, _, h₆, h⟩ := bind_ok h
  obtain ⟨hm, e⟩ := require_ok h₆
  rw [e] at h
  have h := load8_ok h
  have hm' : minimum ≤ request := by simpa using hm
  rw [← fillHigh hi f request, fillAmount]
  have fill : u.readU8 (L.dataPtr + lFill) = byte u L lFill := rfl
  split at h <;> rename_i hf
  · have hf' : byte u L lFill = 0 := by simpa [fill] using hf
    rw [ite_eq_left hf', ← (pure_ok h).1, (pure_ok h).2]
    exact ⟨hi, hm', handler, stack, rfl⟩
  · have hf' : byte u L lFill ≠ 0 := by simpa [fill] using hf
    have h := load64_ok h
    have h := load64_ok h
    obtain ⟨_, _, h₇, h⟩ := bind_ok h
    have hr : u.readU64 (L.dataPtr + lRaised) < u.readU64 (L.dataPtr + lHard) := by
      simpa using (require_ok h₇).1
    have gap : (u.readU64 (L.dataPtr + lHard) - u.readU64 (L.dataPtr + lRaised)).toNat =
        word u L lHard - word u L lRaised := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hr)))
    rw [ite_eq_right hf', ← (pure_ok h).1, (pure_ok h).2, (require_ok h₇).2]
    refine ⟨hi, hm', handler, stack, ?_⟩
    split <;> rename_i hlt
    · have := UInt64.lt_iff_toNat_lt.mp hlt
      rw [gap] at this
      exact (Nat.min_eq_left (Nat.le_of_lt this)).symm
    · have := Nat.le_of_not_gt (mt UInt64.lt_iff_toNat_lt.mpr hlt)
      rw [gap] at this ⊢
      exact (Nat.min_eq_right this).symm

/-! ## The actual recordCapped writes -/

/-- A fresh receipt starts at zero. An existing one contributes its whole balance. -/
def previous (s : SvmState) (R : AccountView) : UInt64 :=
  if s.readU64 (R + 88) = 0 then 0 else s.readU64 (R + 88 + rAmount)

private theorem previousHigh {s t : SvmState} {R : AccountView} (f : Fits R)
    (h : High s t) : previous t R = previous s R := by
  have a := tnat (o := rAmount) (k := 72) f.2 rfl (by decide)
  have b : (R + 88).toNat = R.toNat + 88 := toNat_add_small (by have := f.2; simp; omega)
  have := f.1
  have := f.2
  rw [previous, previous, h.annRead64 (p := R + 88) (by omega) (by omega),
    h.annRead64 (p := R + 88 + rAmount) (by omega) (by omega)]

private theorem storedFrame {s t : SvmState} {P : Ptr → Prop} {L : AccountView}
    (f : Fits L) (h : Only P s t)
    (keep : ∀ x, InR (L.toNat + 88 + 356) 4 x ∨ InR (L.toNat + 88 + 372) 4 x → ¬ P x) :
    stored t L.dataPtr = stored s L.dataPtr := by
  have lo := tnat (o := capLo) (k := 356) f.2 rfl (by decide)
  have hi := tnat (o := capHi) (k := 372) f.2 rfl (by decide)
  have := f.2
  unfold stored AccountView.dataPtr ABI.accDataOffset
  rw [h.read32r (p := L + 88 + capLo) (by omega) (fun x hx => keep x (Or.inl (lo ▸ hx))),
    h.read32r (p := L + 88 + capHi) (by omega) (fun x hx => keep x (Or.inr (hi ▸ hx)))]

private theorem storedHigh {s t : SvmState} {L : AccountView} (f : Fits L)
    (h : High s t) : stored t L.dataPtr = stored s L.dataPtr := by
  have frame : Only (fun x => x.toNat < 0x400000000) s t := fun x hx => h x (by omega)
  have := f.1
  exact storedFrame f frame (fun x hx => by unfold InR at hx; omega)

private theorem keyInInput {a : AccountView} (f : Fits a) : InInput a.keyPtr := by
  unfold Fits at f
  unfold InInput AccountView.keyPtr ABI.accKeyOffset
  rw [toNat_add_small (by simp; omega)]
  simp
  omega

/-- The record update ends by returning the amount taken. Pull the pure return
outside the writes so the existing source proof of the v5 write sequence applies. -/
private def updates (L R C : AccountView) (old amount n : UInt64) : SolanaM Unit := do
  let total ← checkedAdd64 old amount
  let raised ← checkedAdd64 (← loadU64 L.dataPtr lRaised) amount
  let count ← checkedAdd64 (← loadU64 L.dataPtr lOpen) n
  storeU64 L.dataPtr lRaised raised
  storeU64 L.dataPtr lOpen count
  storeU64 R.dataPtr 0 receiptMagic
  copyKey (R.dataPtr + rLaunch) L.keyPtr
  copyKey (R.dataPtr + rOwner) C.keyPtr
  storeU64 R.dataPtr rAmount total

/-- Source postconditions of a successful record update before the quote transfer.
The input addresses follow the standard's account layout. -/
structure Recorded (s t : SvmState) (L R C : AccountView) (progId : Ptr)
    (request minimum taken : UInt64) : Prop where
  signer : s.readU8 (C + 1) ≠ 0
  address : Seeded s L.keyPtr C.keyPtr progId R.keyPtr
  bounds : minimum.toNat ≤ (stored s L.dataPtr).toNat ∧ (stored s L.dataPtr).toNat ≤ word s L lHard
  minimumOrLast : minimum ≤ request ∨ (previous s R).toNat + request.toNat = (stored s L.dataPtr).toNat
  fill : taken.toNat = fillAmount s L request
  positive : 0 < taken.toNat
  charged : word t R rAmount = (previous s R).toNat + taken.toNat
  within : word t R rAmount ≤ (stored s L.dataPtr).toNat
  raised : word t L lRaised = word s L lRaised + taken.toNat
  unchanged : stored t L.dataPtr = stored s L.dataPtr
  live : t.readU64 (R + 88) = receiptMagic
  binding : keyAt t R rLaunch = keyOf s L

private structure Ready (pid : Key) (as : List AccountView) (s t : SvmState)
    (L R : AccountView) : Prop where
  launch : IsLaunch adapter pid s L
  receipt : ownerOf s R = pid
  size : s.readU64 (R + 80) = receiptSize
  frame : Only (Allowed s as (CX L R)) s t
  handler : t.cpiHandler = s.cpiHandler
  stack : StackOk 448 t

set_option maxHeartbeats 1800000 in
private theorem recordCapped_ready {s t : SvmState} {pid : Key} {as : List AccountView}
    {ix len progId : UInt64} {L R C : AccountView} {q : UInt8} {request minimum taken : UInt64}
    (layout : Laid s pid as ix len progId) (hL : L ∈ as) (hR : R ∈ as)
    (h : recordCapped L R C progId q request minimum s = .ok taken t) :
    Recorded s t L R C progId request minimum taken ∧ Ready pid as s t L R := by
  have fL := layout.annFit hL
  have fR := layout.annFit hR
  have hp : InInput progId := by
    have := layout.data
    have := layout.region L hL
    unfold InInput
    omega
  unfold recordCapped at h
  dsimp only at h
  obtain ⟨_, _, h₁, h⟩ := bind_ok h
  obtain ⟨e, launch⟩ := Ann.checkLaunch_ok layout.program h₁
  rw [e] at h
  obtain ⟨_, _, h₂, h⟩ := bind_ok h
  obtain ⟨e, receipt, size⟩ := checkReceiptAccount_ok layout.program h₂
  rw [e] at h
  have neq : L ≠ R := by
    intro eq
    have len : s.readU64 (L + 80) = 744 := launch.2.1
    rw [eq, size] at len
    exact absurd len (by decide)
  have apart : L.toNat + 88 + 744 + 10240 ≤ R.toNat ∨ R.toNat + 88 + 80 ≤ L.toNat := by
    have ap := layout.apart L hL R hR neq
    have ll : dataLen s L = 744 := by unfold dataLen; rw [launch.2.1]; rfl
    have lr : dataLen s R = 80 := by unfold dataLen; rw [size]; rfl
    rw [ll, lr] at ap
    omega
  obtain ⟨_, _, h₃, h⟩ := bind_ok h
  obtain ⟨signer, e⟩ := requireSigner_ok h₃
  rw [e] at h
  obtain ⟨_, u, h₄, h⟩ := bind_ok h
  obtain ⟨address, high, stack, handler⟩ :=
    receiptAddress_ok layout.stack (keyInInput fL) hp (keyInInput fR) h₄
  obtain ⟨limit, _, h₅, h⟩ := bind_ok h
  rw [readCap_eq] at h₅
  obtain ⟨lim, e⟩ := ok_inj h₅
  rw [← e] at h
  have storedLimit : stored s L.dataPtr = limit := (storedHigh fL high).symm.trans lim
  simp only [loadU64] at h
  have h := load64_ok h
  obtain ⟨_, _, h₆, h⟩ := bind_ok h
  obtain ⟨valid, e⟩ := require_ok h₆
  rw [e] at h
  have bounds : minimum.toNat ≤ limit.toNat ∧ limit.toNat ≤ word u L lHard :=
    (validLimit_iff ..).mp valid
  rw [high.annWord fL.1 fL.2 (o := lHard) (by decide)] at bounds
  obtain ⟨_, _, h₇, h⟩ := bind_ok h
  rw [readDataU64_apply, UInt64.add_zero] at h₇
  obtain ⟨rfl, rfl⟩ := ok_inj h₇
  have finish : ∀ old n : UInt64, old = previous s R →
      (do
        SolanaM.require (old < limit) walletFull
        let amount ← contributeChecks L progId q request (requestMinimum minimum (limit - old) request)
        SolanaM.require (allowed limit old amount) walletFull
        updates L R C old amount n
        pure amount : SolanaM UInt64) u = .ok taken t →
      Recorded s t L R C progId request minimum taken ∧ Ready pid as s t L R := by
    intro old n priorAmount h
    obtain ⟨_, _, h₁₀, h⟩ := bind_ok h
    obtain ⟨below, e⟩ := require_ok h₁₀
    rw [e] at h
    have room : old.toNat < limit.toNat := UInt64.lt_iff_toNat_lt.mp (by simpa using below)
    obtain ⟨amount, v, hc, h⟩ := bind_ok h
    obtain ⟨clock, minimumOK, cpi, roomLeft, fill⟩ := contributeChecks_fill fL stack hc
    rw [fillHigh high fL] at fill
    obtain ⟨_, _, ha, h⟩ := bind_ok h
    obtain ⟨allowedOK, e⟩ := require_ok ha
    rw [e] at h
    obtain ⟨positive, within⟩ := (allowed_iff ..).mp allowedOK
    obtain ⟨_, post, hu, ret⟩ := bind_ok h
    obtain ⟨amountEq, postEq⟩ := pure_ok ret
    subst taken
    subst post
    obtain ⟨charged, live, binding, raised, frame, cpi', _, left⟩ :=
      record_tail_ok (C := C) (old := old) (amount := amount) (n := n) fL fR apart hu
    have high' : High s v := fun x hx => (clock x hx).trans (high x hx)
    rw [high'.annWord fL.1 fL.2 (o := lRaised) (by decide)] at raised
    have unchanged := storedFrame (L := L) fL frame (by
      intro x hx
      simp only [InR] at hx ⊢
      omega)
    rw [storedHigh fL high'] at unchanged
    rw [priorAmount] at charged
    refine ⟨⟨signer, address, by rw [storedLimit]; exact bounds, ?_, fill, positive, charged,
      by rw [charged, ← priorAmount, storedLimit]; exact within, raised, unchanged, live, ?_⟩,
      ⟨launch, receipt, size, ?_, cpi'.trans (cpi.trans handler), by unfold StackOk; rw [left]; exact roomLeft⟩⟩
    · rw [storedLimit, ← priorAmount]
      rcases (requestMinimum_iff ..).mp minimumOK with normal | final
      · exact Or.inl normal
      · right
        rw [final, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
        omega
    · have f := keyInInput fL
      exact binding.trans (high'.annBytes f.1 f.2)
    · refine (Above.annOnly high').trans (frame.mono fun x hx => Or.inr ?_)
      rcases hx with hx | hx <;> unfold InR at hx
      · have dl : dataLen s L = 744 := by unfold dataLen; rw [launch.2.1]; rfl
        exact ⟨L, hL, x.toNat - L.toNat - 88, by omega, by omega, Or.inl ⟨rfl, by omega, by omega⟩⟩
      · have dr : dataLen s R = 80 := by unfold dataLen; rw [size]; rfl
        exact ⟨R, hR, x.toNat - R.toNat - 88, by omega, by omega, Or.inr ⟨rfl, by omega⟩⟩
  by_cases fresh : u.readU64 (R + 88) = 0
  · simp only [fresh, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at h
    obtain ⟨old, _, ho, h⟩ := bind_ok h
    obtain ⟨eq, e⟩ := pure_ok ho
    rw [e] at h
    apply finish old 1
    · rw [← eq, ← previousHigh fR high]
      simp [previous, fresh]
    · simp only [updates, bind_assoc']
      exact h
  · have oldTag : (u.readU64 (R + 88) == 0) = false := by simp [fresh]
    simp only [oldTag, Bool.not_false, ite_true, Bool.false_eq_true, ite_false] at h
    obtain ⟨_, _, hc, h⟩ := bind_ok h
    rw [(Ann.checkReceipt_ok rfl hc).1] at h
    obtain ⟨old, _, ho, h⟩ := bind_ok h
    rw [readDataU64_apply] at ho
    obtain ⟨eq, e⟩ := ok_inj ho
    rw [← e] at h
    apply finish old 0
    · rw [← eq, ← previousHigh fR high]
      simp [previous, fresh]
    · simp only [updates, bind_assoc']
      exact h

/-! ## After the transfer -/

variable {s t v : SvmState} {pid : Key} {as : List AccountView} {ix len progId : UInt64}
  {L R C : AccountView} {q : UInt8} {request minimum taken : UInt64}

/-- A successful execution of the recording helper cannot credit more than the cap.
Both counters increase by the same amount and the wallet limit is preserved. -/
theorem recordCapped_ok (layout : Laid s pid as ix len progId) (hL : L ∈ as) (hR : R ∈ as)
    (h : recordCapped L R C progId q request minimum s = .ok taken t) :
    Recorded s t L R C progId request minimum taken :=
  (recordCapped_ready layout hL hR h).1

/-- The same wallet and launch cannot select distinct receipt accounts in one
well-laid-out input, even if the requested amounts and post-states differ. -/
theorem one_receipt {R' : AccountView} {request' taken' : UInt64}
    (layout : Laid s pid as ix len progId) (hR : R ∈ as) (hR' : R' ∈ as)
    (a : Recorded s t L R C progId request minimum taken)
    (b : Recorded s v L R' C progId request' minimum taken') : R = R' :=
  layout.distinct R hR R' hR' (seeded_unique a.address b.address rfl rfl rfl)

private theorem afterTransfer (layout : Laid s pid as ix len progId) (hL : L ∈ as) (hR : R ∈ as)
    (prior : Recorded s t L R C progId request minimum taken) (ready : Ready pid as s t L R)
    (kept : KeptOwned pid as t v) : Recorded s v L R C progId request minimum taken := by
  obtain ⟨tag, binding, amount, raised, all⟩ :=
    contrib_after layout hL hR ready.launch ready.receipt ready.size ready.frame kept
  refine ⟨prior.signer, prior.address, prior.bounds, prior.minimumOrLast, prior.fill, prior.positive,
    amount.trans prior.charged, by rw [amount]; exact prior.within, raised.trans prior.raised,
    ?_, tag.trans prior.live, binding.trans prior.binding⟩
  have same (o : UInt64) (lo : 356 ≤ o.toNat) (hi : o.toNat ≤ 372) :
      v.readU32 (L.dataPtr + o) = s.readU32 (L.dataPtr + o) := by
    apply readU32_congr
    intro k hk
    have hk' := UInt64.lt_iff_toNat_lt.mp hk
    have hsum : (o + k).toNat = o.toNat + k.toNat := toNat_add_small (by simp at hk'; omega)
    have size : s.readU64 (L + 80) = 744 := ready.launch.2.1
    simp at hk'
    rw [UInt64.add_assoc]
    apply (all L hL).mem ready.launch.1
    · rw [size, hsum]
      simp
      omega
    · rw [hsum]
      unfold CX
      omega
  rw [stored, stored, same capLo (by decide) (by decide), same capHi (by decide) (by decide)]

/-- The CPI and the record update preserve all other program-owned data bytes.
The receipt account stays 80 bytes, so it cannot become a launch record. -/
structure CreditFrame (pid : Key) (as : List AccountView) (L R : AccountView)
    (s t : SvmState) : Prop where
  receipt : ownerOf s R = pid
  size : s.readU64 (R + 80) = receiptSize
  kept : ∀ a ∈ as, KeptX pid s t a (CX L R a)

private theorem transferFrame (layout : Laid s pid as ix len progId) (hL : L ∈ as) (hR : R ∈ as)
    (ready : Ready pid as s t L R) (kept : KeptOwned pid as t v) :
    CreditFrame pid as L R s v :=
  ⟨ready.receipt, ready.size, (contrib_after layout hL hR ready.launch ready.receipt ready.size
    ready.frame kept).2.2.2.2⟩

/-- The completed SOL handler preserves the cap, the exact receipt update and the
raised total. The launch receives exactly that many lamports. The transfer theorem
uses the standard runtime premise for program-owned accounts across a CPI. -/
theorem creditSol_frame {system : AccountView} (layout : Laid s pid as ix len progId)
    (runtime : OwnedKept s.cpiHandler pid as) (hL : L ∈ as) (hR : R ∈ as)
    (h : creditSol L R C system progId request s = .ok () t) :
    CreditFrame pid as L R s t ∧ ∃ amount, Recorded s t L R C progId request minSol amount ∧
      lamports t L = lamports s L + amount.toNat := by
  unfold creditSol at h
  obtain ⟨amount, before, rec, h⟩ := bind_ok h
  obtain ⟨prior, ready⟩ := recordCapped_ready layout hL hR rec
  obtain ⟨_, _, h₁, h⟩ := bind_ok h
  rw [checkSystemProg_same h₁] at h
  obtain ⟨_, _, h₂, h⟩ := bind_ok h
  rw [(notVault_nv h₂).1] at h
  obtain ⟨_, _, h₃, h⟩ := bind_ok h
  rw [(notVault_nv h₃).1] at h
  obtain ⟨_, _, h₄, h⟩ := bind_ok h
  rw [lamports_apply] at h₄
  obtain ⟨rfl, rfl⟩ := ok_inj h₄
  obtain ⟨_, _, call, h⟩ := bind_ok h
  have stack := ready.stack
  unfold StackOk at stack
  obtain ⟨kept, _⟩ := keeps_systemTransfer pid as _ _ _ _ _ _ _ (Laid.placed layout)
    (by rw [ready.handler]; exact runtime) ⟨by omega, stack.2⟩ call
  obtain ⟨x, _, h₅, h⟩ := bind_ok h
  rw [lamports_apply] at h₅
  obtain ⟨val, e⟩ := ok_inj h₅
  rw [← e] at h
  obtain ⟨y, _, h₆, h⟩ := bind_ok h
  obtain ⟨sum, _, e⟩ := checkedAdd64_ok h₆
  rw [e] at h
  obtain ⟨ok, rfl⟩ := require_ok h
  have eq : x = y := by simpa using ok
  have beforeEq := ready.frame.read64h layout hL (o := 72) (by decide)
  refine ⟨transferFrame layout hL hR ready kept, amount, afterTransfer layout hL hR prior ready kept, ?_⟩
  unfold FairPresale.lamports
  rw [val, eq, sum, beforeEq]

theorem creditSol_ok {system : AccountView} (layout : Laid s pid as ix len progId)
    (runtime : OwnedKept s.cpiHandler pid as) (hL : L ∈ as) (hR : R ∈ as)
    (h : creditSol L R C system progId request s = .ok () t) :
    ∃ amount, Recorded s t L R C progId request minSol amount ∧
      lamports t L = lamports s L + amount.toNat :=
  (creditSol_frame layout runtime hL hR h).2

/-- The completed USDC helper has the same receipt and cap properties, and the
quote vault increases by the recorded amount in raw units. Whether the dispatcher
enables USDC on a particular deployment is a separate question. -/
theorem creditUsdc_frame {src vault mint token : AccountView} (layout : Laid s pid as ix len progId)
    (runtime : OwnedKept s.cpiHandler pid as) (hL : L ∈ as) (hR : R ∈ as) (hV : vault ∈ as)
    (h : creditUsdc L R C src vault mint token progId request s = .ok () t) :
    CreditFrame pid as L R s t ∧ ∃ amount, Recorded s t L R C progId request minUsdc amount ∧
      tokenAmount t vault = tokenAmount s vault + amount.toNat := by
  unfold creditUsdc take at h
  dsimp only at h
  obtain ⟨amount, before, rec, h⟩ := bind_ok h
  obtain ⟨prior, ready⟩ := recordCapped_ready layout hL hR rec
  obtain ⟨_, _, h₁, h⟩ := bind_ok h
  rw [(requireKeyAt_ok h₁).1] at h
  obtain ⟨_, _, h₂, h⟩ := bind_ok h
  rw [tokenKind_same h₂] at h
  obtain ⟨_, _, h₃, h⟩ := bind_ok h
  rw [(require_ok h₃).2] at h
  obtain ⟨_, _, h₄, h⟩ := bind_ok h
  rw [(checkOwnedBy_ok h₄).1] at h
  iterate 4
    obtain ⟨_, _, hx, h⟩ := bind_ok h
    rw [(notVault_nv hx).1] at h
  iterate 4
    obtain ⟨_, _, hx, h⟩ := bind_ok h
    rw [readDataU64_apply] at hx
    obtain ⟨rfl, rfl⟩ := ok_inj hx
  simp only [loadU8] at h
  have h := load8_ok h
  obtain ⟨_, _, transfer, tail⟩ := bind_ok h
  obtain ⟨_, _, h₅, transfer⟩ := bind_ok transfer
  rw [readDataU64_apply] at h₅
  obtain ⟨rfl, rfl⟩ := ok_inj h₅
  obtain ⟨_, _, h₆, transfer⟩ := bind_ok transfer
  rw [(checkedSub64_ok h₆).2.2] at transfer
  obtain ⟨_, _, h₇, transfer⟩ := bind_ok transfer
  rw [readDataU64_apply] at h₇
  obtain ⟨rfl, rfl⟩ := ok_inj h₇
  obtain ⟨_, _, h₈, transfer⟩ := bind_ok transfer
  obtain ⟨sum, _, e⟩ := checkedAdd64_ok h₈
  rw [e] at transfer
  obtain ⟨_, _, call, transfer⟩ := bind_ok transfer
  have stack := ready.stack
  unfold StackOk at stack
  obtain ⟨kept, _⟩ := keeps_tokenTransferChecked pid as _ _ _ _ _ _ _ _ _ _ (Laid.placed layout)
    (by rw [ready.handler]; exact runtime) ⟨by omega, stack.2⟩ call
  obtain ⟨_, _, srcCheck, dstCheck⟩ := bind_ok transfer
  rw [(requireBalance_ok srcCheck).1] at dstCheck
  obtain ⟨e, balance⟩ := requireBalance_ok dstCheck
  rw [e] at tail
  obtain ⟨_, _, h₉, tail⟩ := bind_ok tail
  rw [(keyIs_ok h₉).1] at tail
  obtain ⟨_, _, h₁₀, tail⟩ := bind_ok tail
  rw [(require_ok h₁₀).2] at tail
  iterate 2
    obtain ⟨_, _, hx, tail⟩ := bind_ok tail
    rw [(readDataU32_word32 hx).1] at tail
  obtain ⟨_, rfl⟩ := require_ok tail
  have different : vault ≠ R := by
    intro eq
    subst vault
    have owned := (ready.frame.ownerOf layout hR).trans ready.receipt
    have n : before.readU64 (R + 80) = 80 :=
      (ready.frame.read64h layout hR (o := 80) (by decide)).trans ready.size
    have same := kept.annRead64 hR owned (o := 64) (by rw [n]; decide) (by rw [n]; decide)
    rw [balance] at same
    have := congrArg UInt64.toNat same
    have := prior.positive
    omega
  have prev := ready.frame.read64d layout hV (o := 64) (by simp)
    (fun j hj hx => by
      rcases hx with ⟨_, bound, _⟩ | ⟨eq, _⟩
      · simp at bound
        omega
      · exact different eq)
  refine ⟨transferFrame layout hL hR ready kept, amount, afterTransfer layout hL hR prior ready kept, ?_⟩
  unfold tokenAmount FairPresale.word
  rw [balance, sum, prev]

theorem creditUsdc_ok {src vault mint token : AccountView} (layout : Laid s pid as ix len progId)
    (runtime : OwnedKept s.cpiHandler pid as) (hL : L ∈ as) (hR : R ∈ as) (hV : vault ∈ as)
    (h : creditUsdc L R C src vault mint token progId request s = .ok () t) :
    ∃ amount, Recorded s t L R C progId request minUsdc amount ∧
      tokenAmount t vault = tokenAmount s vault + amount.toNat :=
  (creditUsdc_frame layout runtime hL hR hV h).2

end LeanLaunch.Proofs.Capped
