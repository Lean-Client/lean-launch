import LeanLaunch.Proofs.Ix.V5Record
import LeanLaunch.Proofs.Ix.AnnounceIx

/-!
# The slots of a step that finalizes nothing

Contribute, Reclaim and TeamClaim make no launch, finalize none and close no receipt: most slots are then empty
(`allSlots_of`). What is left is said of each launch and receipt from how the step left it (`KeptX`).
-/

open LeanSVM Kit LeanSVM.CPI LeanLaunch FairPresale

namespace LeanLaunch.Proofs.Ann

section
variable {pid : Key} {s s' : SvmState} {as : List AccountView}

/-- Every slot's body of a step that makes no launch, finalizes none and closes no receipt, from the slots it does
speak to. -/
theorem allSlots_of (net : Net)
    (h1 : ∀ l ∈ as, IsLaunch adapter pid s' l → IsLaunch adapter pid s l)
    (h2 : ∀ l ∈ as, IsLaunch adapter pid s l → (Finalized adapter s' l ↔ Finalized adapter s l))
    (h3 : ∀ r ∈ as, IsReceipt adapter pid s r → IsReceipt adapter pid s' r)
    (hF1 : ∀ l ∈ as, IsLaunch adapter pid s l → IsLaunch adapter pid s' l ∧
      ∀ r ∈ adapter.params, ∀ i : UInt64, i < r.2 → byte s' l (r.1 + i) = byte s l (r.1 + i))
    (hF8a : F8a.Body adapter pid s s' as) (hF8b : F8b.Body adapter pid s s' as) (hF10 : F10.Body adapter pid s s' as)
    (hF12 : F12.Body adapter pid s s' as) (hH2 : H2.Body adapter pid s s' as) (hC1 : C1.Body adapter pid s s' as)
    (hD : ∀ l ∈ as, IsLaunch adapter pid s l → byte s' l lLpDone = byte s l lLpDone)
    (hF8h : F8h.Body adapter pid s s' as) :
    NFSlots net pid s s' as :=
  ⟨⟨⟨fun l hl hn hy => absurd (h1 l hl hy) hn, hF1⟩,
   fun _ _ r hr _ _ hro hn => absurd (h3 r hr hro.1) hn,
   fun l hl hL hn hf => absurd ((h2 l hl hL).mp hf) hn,
   fun l hl hn hy => absurd (h1 l hl hy) hn,
   fun l hl hL hn hf => absurd ((h2 l hl hL).mp hf) hn,
   fun _ l hl hL hn hf => absurd ((h2 l hl hL).mp hf) hn,
   fun _ => ⟨fun l hl hL hn hf => absurd ((h2 l hl hL).mp hf) hn,
     fun l hl hL _ h0 h1 => absurd ((hD l hl hL).trans h0) h1, fun l hl hL _ _ => hD l hl hL⟩,
   fun _ l hl hL hn hf => absurd ((h2 l hl hL).mp hf) hn,
   hF8a, hF8b, hF10, hF12,
   fun l hl hL hn hf => absurd ((h2 l hl hL).mp hf) hn,
   fun l hl hL hn hf => absurd ((h2 l hl hL).mp hf) hn,
   hH2, hC1, hF8h⟩, fun l hl hn hy => absurd (h1 l hl hy) hn,
   fun l hl h => ⟨hD l hl h, h2 l hl h⟩⟩

/-- C1 of a step on the existing launch `L` that makes no launch and changes no other launch's record: a vault of
`L` that is not the program's, wherever it is among the accounts, kept its holder and stayed custodial. -/
theorem c1_of {L : AccountView}
    (h1 : ∀ l ∈ as, IsLaunch adapter pid s' l → IsLaunch adapter pid s l)
    (hq : ∀ l ∈ as, IsLaunch adapter pid s l → l ≠ L → ∀ o : UInt64, o.toNat < 744 → byte s' l o = byte s l o)
    (hkv : keyAt s' L lVault = keyAt s L lVault) (hkq : keyAt s' L lQVault = keyAt s L lQVault)
    (hqb : byte s' L lQuote = byte s L lQuote)
    (hv : ∀ v ∈ as, ownerOf s v ≠ pid → VaultKey s L v → Custodial s' v ∧ tokenOwner s' v = tokenOwner s v) :
    C1.Body adapter pid s s' as := by
  intro l hl v hv' hk
  refine ⟨fun hn hy => absurd (h1 l hl hy) hn, fun hy _ ho hch _ => ?_⟩
  by_cases e : l = L
  · subst e
    refine hv v hv' ho ?_
    rcases hk with k | ⟨q, k⟩
    · exact Or.inl (k.trans hkv)
    · exact Or.inr ⟨fun h0 => q (hqb.trans h0), k.trans hkq⟩
  · obtain ⟨i, hi, hne⟩ := hch
    have e6 : adapter.launchLen.toNat = 744 := rfl
    have ei : i.toUInt64.toNat = i := by
      simp only [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]
    exact absurd (hq l hl hy e _ (by rw [ei]; omega)) hne

/-- A launch whose key, state and counters of the receipts (raised, used, paid back) the step left. -/
structure Quiet (s s' : SvmState) (l : AccountView) : Prop where
  key : keyOf s' l = keyOf s l
  fin : Finalized adapter s' l ↔ Finalized adapter s l
  raised : raisedOf adapter s' l = raisedOf adapter s l
  used : usedRec adapter s' l = usedRec adapter s l
  paid : paidBackOf adapter s' l = paidBackOf adapter s l

theorem Quiet.owedOf {l : AccountView} (h : Quiet s s' l) : owedOf adapter s' l = owedOf adapter s l := by
  unfold FairPresale.owedOf
  rw [h.raised, h.paid, h.used]
  by_cases hf : Finalized adapter s l
  · rw [if_pos hf, if_pos (h.fin.mpr hf)]
  · rw [if_neg hf, if_neg (fun e => hf (h.fin.mp e))]

/-- A receipt the step left (its tag, its launch, its amount). -/
def Still (s s' : SvmState) (r : AccountView) : Prop :=
  (IsReceipt adapter pid s' r ↔ IsReceipt adapter pid s r) ∧
  (IsReceipt adapter pid s r → keyAt s' r rLaunch = keyAt s r rLaunch ∧ word s' r rAmount = word s r rAmount)

theorem summand_eq {l r : AccountView} (hl : Quiet s s' l) (hr : Still (pid := pid) s s' r) :
    (if ReceiptOf adapter pid s l r then owedTo adapter s l r else 0) =
      (if ReceiptOf adapter pid s' l r then owedTo adapter s' l r else 0) := by
  by_cases hR : IsReceipt adapter pid s r
  · obtain ⟨k, w⟩ := hr.2 hR
    have e : ReceiptOf adapter pid s' l r ↔ ReceiptOf adapter pid s l r := by
      simp only [ReceiptOf, hr.1, hl.key]
      exact and_congr_right fun _ => by rw [show adapter.rLaunchAt = rLaunch from rfl, k]
    by_cases hro : ReceiptOf adapter pid s l r
    · rw [if_pos hro, if_pos (e.mpr hro)]
      unfold owedTo
      by_cases hf : Finalized adapter s l
      · rw [if_pos hf, if_pos (hl.fin.mpr hf), hl.raised, hl.used]
        show backFor (word s r rAmount) _ _ = backFor (word s' r rAmount) _ _; rw [w]
      · rw [if_neg hf, if_neg (fun e => hf (hl.fin.mp e))]
        show word s r rAmount = word s' r rAmount; rw [w]
    · rw [if_neg hro, if_neg (fun h => hro (e.mp h))]
  · have n1 : ¬ ReceiptOf adapter pid s l r := fun h => hR h.1
    have n2 : ¬ ReceiptOf adapter pid s' l r := fun h => hR (hr.1.mp h.1)
    rw [if_neg n1, if_neg n2]

/-- F8b for a quiet launch whose receipts of the step were all left. -/
theorem f8b_quiet {l : AccountView} (hl : Quiet s s' l) (hr : ∀ r ∈ as, Still (pid := pid) s s' r) :
    ∀ rs : List AccountView, rs.Nodup → (∀ r ∈ rs, r ∈ as) →
      owedOf adapter s' l + (rs.map fun r => if ReceiptOf adapter pid s l r then owedTo adapter s l r else 0).sum =
        owedOf adapter s l + (rs.map fun r => if ReceiptOf adapter pid s' l r then owedTo adapter s' l r else 0).sum := by
  intro rs _ hrs
  rw [hl.owedOf, List.map_congr_left fun r hm => summand_eq hl (hr r (hrs r hm))]

end

theorem KeptX.mono {pid : Key} {s s' : SvmState} {a : AccountView} {X Y : Nat → Prop}
    (h : KeptX pid s s' a X) (hXY : ∀ i, X i → Y i) : KeptX pid s s' a Y :=
  ⟨fun ho => let ⟨p, l, d, m⟩ := h.1 ho; ⟨p, l, fun i hi hy => d i hi (fun hx => hy (hXY _ hx)), m⟩, h.2.1, h.2.2⟩

/-- A launch, whose length the step kept, is no receipt before or after. -/
theorem still_of_launch {pid : Key} {s s' : SvmState} {a : AccountView} (hl : IsLaunch adapter pid s a)
    (hlen : s'.readU64 (a + 80) = s.readU64 (a + 80)) : Still (pid := pid) s s' a := by
  have n : ∀ t : SvmState, t.readU64 (a + 80) = launchSize → ¬ IsReceipt adapter pid t a := fun t e hr => by
    have := hr.2.1; rw [e] at this; exact absurd this (by decide)
  exact ⟨⟨fun h => absurd h (n s' (hlen.trans hl.2.1)), fun h => absurd h (n s hl.2.1)⟩,
    fun h => absurd h (n s hl.2.1)⟩

/-! ## Launches and receipts the step left -/

section
variable {pid : Key} {s s' : SvmState} {a : AccountView} {X : Nat → Prop}

theorem KeptX.wordL (h : KeptX pid s s' a X) (hl : IsLaunch adapter pid s a) {o : UInt64} (ho : o.toNat + 8 ≤ 744)
    (hX : ∀ j < 8, ¬ X (o.toNat + j)) : FairPresale.word s' a o = FairPresale.word s a o :=
  h.word hl.1 (by rw [hl.2.1]; exact ho) hX

theorem KeptX.byteL (h : KeptX pid s s' a X) (hl : IsLaunch adapter pid s a) {o : UInt64} (ho : o.toNat < 744)
    (hX : ¬ X o.toNat) : FairPresale.byte s' a o = FairPresale.byte s a o :=
  h.byte hl.1 (by rw [hl.2.1]; exact ho) hX

/-- A launch's vault keys and quote, when the instruction wrote none of the first 112 bytes but the state. -/
theorem KeptX.recordKeys (h : KeptX pid s s' a X) (hl : IsLaunch adapter pid s a) (hX : ∀ i, X i → i = 11 ∨ 112 ≤ i) :
    FairPresale.keyAt s' a lVault = FairPresale.keyAt s a lVault ∧
      FairPresale.keyAt s' a lQVault = FairPresale.keyAt s a lQVault ∧
      FairPresale.byte s' a lQuote = FairPresale.byte s a lQuote :=
  ⟨h.keyAt hl.1 (by rw [hl.2.1]; decide) (fun j hj hx => by have := hX _ hx; have e : lVault.toNat = 48 := rfl; omega),
   h.keyAt hl.1 (by rw [hl.2.1]; decide) (fun j hj hx => by have := hX _ hx; have e : lQVault.toNat = 80 := rfl; omega),
   h.byteL hl (by decide) (fun hx => by have := hX _ hx; have e : lQuote.toNat = 9 := rfl; omega)⟩

/-- A launch none of whose counters of the receipts were written, and finalized after exactly when before. -/
theorem KeptX.quiet' (h : KeptX pid s s' a X) (hl : IsLaunch adapter pid s a)
    (hfin : Finalized adapter s' a ↔ Finalized adapter s a)
    (hX : ∀ i, X i → ¬ ((256 ≤ i ∧ i < 264) ∨ (272 ≤ i ∧ i < 280) ∨ (288 ≤ i ∧ i < 296))) :
    Quiet s s' a where
  key := h.keyOf
  fin := hfin
  raised := h.wordL hl (o := lRaised) (by decide) (fun j hj hx => hX _ hx (by have e : lRaised.toNat = 256 := rfl; omega))
  used := h.wordL hl (o := lUsed) (by decide) (fun j hj hx => hX _ hx (by have e : lUsed.toNat = 272 := rfl; omega))
  paid := h.wordL hl (o := lPaidBack) (by decide) (fun j hj hx => hX _ hx (by have e : lPaidBack.toNat = 288 := rfl; omega))

/-- A launch none of whose state and counters of the receipts were written. -/
theorem KeptX.quiet (h : KeptX pid s s' a X) (hl : IsLaunch adapter pid s a)
    (hX : ∀ i, X i → ¬ (i = 11 ∨ (256 ≤ i ∧ i < 264) ∨ (272 ≤ i ∧ i < 280) ∨ (288 ≤ i ∧ i < 296))) :
    Quiet s s' a :=
  h.quiet' hl (by
    show FairPresale.byte s' a lState = FINALIZED ↔ FairPresale.byte s a lState = FINALIZED
    rw [h.byteL hl (o := lState) (by decide) (fun hx => hX _ hx (Or.inl rfl))])
    (fun i hx h' => hX i hx (Or.inr h'))

/-- A receipt none of whose bytes were written. -/
theorem KeptX.still (h : KeptX pid s s' a X) (hX : ∀ i, i < 80 → ¬ X i) : Still (pid := pid) s s' a := by
  have h8 : ∀ i < 8, ¬ X i := fun i hi => hX i (by omega)
  refine ⟨⟨h.receipt_back h8, h.receipt_fwd h8⟩, fun hr => ⟨?_, ?_⟩⟩
  · have e : rLaunch.toNat = 8 := rfl
    exact h.keyAt hr.1 (by rw [hr.2.1]; decide) (fun j hj => hX _ (by omega))
  · have e : rAmount.toNat = 72 := rfl
    exact h.word hr.1 (by rw [hr.2.1]; decide) (fun j hj => hX _ (by omega))

end

theorem sum_map_eq_add {rs : List AccountView} {f g : AccountView → Nat} {R : AccountView} (hnd : rs.Nodup)
    (hR : R ∈ rs) (h : ∀ r ∈ rs, r ≠ R → f r = g r) : (rs.map f).sum + g R = (rs.map g).sum + f R := by
  induction rs with
  | nil => exact absurd hR List.not_mem_nil
  | cons a rs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    by_cases e : a = R
    · subst e
      have : (rs.map f).sum = (rs.map g).sum :=
        congrArg List.sum (List.map_congr_left fun r hr => h r (List.mem_cons_of_mem _ hr) (fun e => hnd.1 (e ▸ hr)))
      omega
    · have ha := h a List.mem_cons_self e
      have hR' : R ∈ rs := by
        rcases List.mem_cons.mp hR with e' | e'
        · exact absurd e'.symm e
        · exact e'
      have := ih hnd.2 hR' fun r hr => h r (List.mem_cons_of_mem _ hr)
      omega

/-- The slots of a contribution of `amount` to the launch `L` through the receipt `R`, from what it does: its
record written, its purse up by the amount, every other byte kept. -/
theorem contribute_slots (net : Net) {pid : Key} {s s' : SvmState} {as : List AccountView} {L R : AccountView}
    {amount old : Nat} (hdist : ∀ a ∈ as, ∀ b ∈ as, keyOf s a = keyOf s b → a = b) (hL : L ∈ as) (hR : R ∈ as)
    (hLl : IsLaunch adapter pid s L) (hst : byte s L lState = ANNOUNCED) (hpb : word s L lPaidBack = 0)
    (amp : 0 < amount) (hRo : ownerOf s R = pid) (hRn : s.readU64 (R + 80) = receiptSize)
    (hold : (s.readU64 (R + 88) = 0 ∧ old = 0) ∨
        (s.readU64 (R + 88) = receiptMagic ∧ keyOf s L = keyAt s R rLaunch ∧ old = word s R rAmount))
    (hw : word s' R rAmount = old + amount) (htag : s'.readU64 (R + 88) = receiptMagic)
    (hkey : keyAt s' R rLaunch = keyOf s L) (hra : word s' L lRaised = word s L lRaised + amount)
    (hpurse : (isSol adapter s L → lamports s' L = lamports s L + amount) ∧
      (¬ isSol adapter s L → ∃ q ∈ as, keyOf s q = keyAt s L lQVault ∧ tokenAmount s' q = tokenAmount s q + amount))
    (hK : ∀ a ∈ as, KeptX pid s s' a (CX L R a))
    (hv : ∀ v ∈ as, ownerOf s v ≠ pid → VaultKey s L v → Custodial s' v ∧ tokenOwner s' v = tokenOwner s v)
    (hfill : byte s L lFill ≠ 0 → word s L lRaised + amount ≤ word s L lHard) :
    NFSlots net pid s s' as := by
  have hKR := hK R hR
  have notL : ∀ t : SvmState, t.readU64 (R + 80) = receiptSize → ¬ IsLaunch adapter pid t R := fun t e hl => by
    have := hl.2.1; rw [e] at this; exact absurd this (by decide)
  have hRl : ¬ IsLaunch adapter pid s R := notL s hRn
  have hRl' : ¬ IsLaunch adapter pid s' R := notL s' ((hKR.len hRo).trans hRn)
  have hRr' : IsReceipt adapter pid s' R := ⟨hKR.owner hRo, (hKR.len hRo).trans hRn, htag⟩
  have hLR : L ≠ R := fun e => hRl (e ▸ hLl)
  -- an account other than `R` keeps its first 8 bytes; a launch other than `L` keeps all
  have h8 : ∀ a, a ≠ R → ∀ i < 8, ¬ CX L R a i := fun a e i hi h => by
    rcases h with ⟨-, h1, -⟩ | ⟨e', -⟩
    · omega
    · exact e e'
  have xl : ∀ l, IsLaunch adapter pid s l → ∀ i, CX L R l i → l = L ∧ 256 ≤ i ∧ i < 272 := fun l hl i h => by
    rcases h with h | ⟨e, -⟩
    · exact h
    · exact absurd (e ▸ hl) hRl
  have st : ∀ l ∈ as, IsLaunch adapter pid s l → byte s' l lState = byte s l lState := fun l hl hL =>
    (hK l hl).byteL hL (by decide) (fun h => by have := xl l hL _ h; have e : lState.toNat = 11 := rfl; omega)
  have wd : ∀ l ∈ as, IsLaunch adapter pid s l → ∀ o : UInt64, (o.toNat + 8 ≤ 256 ∨ 272 ≤ o.toNat) →
      o.toNat + 8 ≤ 744 → word s' l o = word s l o := fun l hl hL o ho ho' =>
    (hK l hl).wordL hL ho' (fun j hj h => by have := xl l hL _ h; omega)
  have nf : ∀ l ∈ as, IsLaunch adapter pid s l → (Finalized adapter s' l ↔ Finalized adapter s l) := fun l hl hL => by
    show byte s' l lState = FINALIZED ↔ byte s l lState = FINALIZED
    rw [st l hl hL]
  have q : ∀ l ∈ as, IsLaunch adapter pid s l → l ≠ L → Quiet s s' l := fun l hl hL e =>
    (hK l hl).quiet hL (fun i h => absurd (xl l hL i h).1 e)
  have still : ∀ r ∈ as, r ≠ R → Still (pid := pid) s s' r := fun r hr e => by
    by_cases eL : r = L
    · subst eL; exact still_of_launch hLl ((hK r hr).len hLl.1)
    · exact (hK r hr).still (fun i hi h => by rcases h with ⟨e', -⟩ | ⟨e', -⟩ <;> contradiction)
  -- the launch `L`: not finalized, raised up by the amount
  have nfL : ¬ Finalized adapter s L := fun h => by
    have : byte s L lState = FINALIZED := h; rw [hst] at this; exact absurd this (by decide)
  have nfL' : ¬ Finalized adapter s' L := fun h => nfL ((nf L hL hLl).mp h)
  have owedL : owedOf adapter s' L = owedOf adapter s L + amount := by
    unfold owedOf raisedOf paidBackOf
    rw [if_neg nfL, if_neg nfL']
    show word s' L lRaised - word s' L lPaidBack - 0 = word s L lRaised - word s L lPaidBack - 0 + amount
    rw [hra, wd L hL hLl lPaidBack (by decide) (by decide), hpb]; omega
  have keyL : keyOf s' L = keyOf s L := (hK L hL).keyOf
  -- what the receipt `R` is owed, before and after, of `L`
  have fR : (if ReceiptOf adapter pid s L R then owedTo adapter s L R else 0) = old := by
    rcases hold with ⟨t0, o0⟩ | ⟨t1, k1, o1⟩
    · rw [if_neg (fun h => by have := h.1.2.2; rw [t0] at this; exact absurd this (by decide))]; exact o0.symm
    · rw [if_pos ⟨⟨hRo, hRn, t1⟩, k1.symm⟩]; unfold owedTo; rw [if_neg nfL]; exact o1.symm
  have gR : (if ReceiptOf adapter pid s' L R then owedTo adapter s' L R else 0) = old + amount := by
    rw [if_pos ⟨hRr', by rw [keyL]; exact hkey⟩]; unfold owedTo; rw [if_neg nfL']; exact hw
  -- of another launch, `R` is no receipt
  have oR : ∀ l ∈ as, l ≠ L → ¬ ReceiptOf adapter pid s l R ∧ ¬ ReceiptOf adapter pid s' l R := fun l hl e => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases hold with ⟨t0, -⟩ | ⟨-, k1, -⟩
      · have := h.1.2.2; rw [t0] at this; exact absurd this (by decide)
      · exact e (hdist l hl L hL (h.2.symm.trans k1.symm))
    · exact e (hdist l hl L hL (((hK l hl).keyOf).symm.trans (h.2.symm.trans hkey)))
  have h1 : ∀ l ∈ as, IsLaunch adapter pid s' l → IsLaunch adapter pid s l := by
    intro l hl hy
    by_cases e : l = R
    · subst e; exact absurd hy hRl'
    · exact (hK l hl).launch_back (h8 l e) hy
  obtain ⟨kv, kq, kb⟩ := (hK L hL).recordKeys hLl (fun i h => by have := xl L hLl i h; omega)
  apply allSlots_of net h1
  · exact nf
  · intro r hr hR'
    by_cases e : r = R
    · subst e; exact hRr'
    · exact (hK r hr).receipt_fwd (h8 r e) hR'
  · intro l hl hL
    have e : l ≠ R := fun e => hRl (e ▸ hL)
    exact ⟨(hK l hl).launch_fwd (h8 l e) hL, (hK l hl).params hL (fun i h => Or.inl (by have := xl l hL i h; omega))⟩
  · intro l hl hL _
    by_cases e : l = L
    · subst e
      refine ⟨fun hs => by rw [owedL, hpurse.1 hs]; omega, fun hs _ => ?_⟩
      obtain ⟨q, hq, hk, ht⟩ := hpurse.2 hs
      exact ⟨q, hq, hk, by rw [owedL, ht]; omega⟩
    · have q := q l hl hL e
      exact ⟨fun _ => by rw [q.owedOf]; have := (hK l hl).lamports hL.1; omega, fun _ hne => absurd q.owedOf hne⟩
  · intro l hl hL _ _ rs hnd hrs hall
    by_cases e : l = L
    · subst e
      have hRrs : R ∈ rs := hall R hR (Or.inr ⟨hRr', by rw [keyL]; exact hkey⟩)
      have := sum_map_eq_add (f := fun r => if ReceiptOf adapter pid s l r then owedTo adapter s l r else 0)
        (g := fun r => if ReceiptOf adapter pid s' l r then owedTo adapter s' l r else 0) hnd hRrs
        fun r hr e' => by
          have hra := hrs r hr
          have sr := still r hra e'
          by_cases hR2 : IsReceipt adapter pid s r
          · obtain ⟨k, w⟩ := sr.2 hR2
            have iff : ReceiptOf adapter pid s' l r ↔ ReceiptOf adapter pid s l r := by
              simp only [ReceiptOf, sr.1, keyL]
              exact and_congr_right fun _ => by rw [show adapter.rLaunchAt = rLaunch from rfl, k]
            by_cases hro : ReceiptOf adapter pid s l r
            · simp only [if_pos hro, if_pos (iff.mpr hro)]
              unfold owedTo; rw [if_neg nfL, if_neg nfL']; exact w.symm
            · simp only [if_neg hro, if_neg (fun h => hro (iff.mp h))]
          · simp only [if_neg (fun h : ReceiptOf adapter pid s l r => hR2 h.1),
              if_neg (fun h : ReceiptOf adapter pid s' l r => hR2 (sr.1.mp h.1))]
      rw [fR, gR] at this
      rw [owedL]; omega
    · have ql := q l hl hL e
      rw [ql.owedOf]
      congr 1
      exact congrArg List.sum (List.map_congr_left fun r hm => by
        by_cases eR : r = R
        · subst eR; rw [if_neg (oR l hl e).1, if_neg (oR l hl e).2]
        · exact summand_eq ql (still r (hrs r hm) eR))
  · refine ⟨fun l hl r hr h1 h2 => ?_, fun l hl hL ha hr => ?_⟩
    · by_cases e : r = R
      · subst e
        rcases hold with ⟨t0, -⟩ | ⟨-, -, o1⟩
        · have := h1.1.2.2; rw [t0] at this; exact absurd this (by decide)
        · show word s r rAmount ≤ word s' r rAmount; rw [hw, ← o1]; omega
      · exact Nat.le_of_eq ((still r hr e).2 h1.1).2.symm
    · exact absurd (ha.symm.trans ((st l hl hL).symm.trans hr)) (by decide)
  · intro l hl hL _ hne
    exact absurd (wd l hl hL lTeamClaimed (Or.inr (by decide)) (by decide)).symm hne
  · intro l hl hL _ _ hch
    exfalso
    rcases hch with c | c | c
    · exact c (st l hl hL)
    · exact c (wd l hl hL lClaimed (Or.inr (by decide)) (by decide))
    · exact c (wd l hl hL lTeamClaimed (Or.inr (by decide)) (by decide))
  · exact c1_of h1 (fun l hl hL e o ho => (hK l hl).byteL hL ho (fun h => e (xl l hL _ h).1)) kv kq kb hv
  · intro l hl hL
    exact (hK l hl).byteL hL (by decide) (fun h => by have := xl l hL _ h; have e : lLpDone.toNat = 708 := rfl; omega)
  · intro l hl hy hf hpre
    have hL := h1 l hl hy
    have eF : byte s' l lFill = byte s l lFill :=
      (hK l hl).byteL hL (by decide) (fun h => by have := xl l hL _ h; have e : lFill.toNat = 600 := rfl; omega)
    have eH : word s' l lHard = word s l lHard := wd l hl hL lHard (Or.inl (by decide)) (by decide)
    show word s' l lRaised ≤ word s' l lHard
    rw [eH]
    by_cases e : l = L
    · subst e; rw [hra]; exact hfill (eF ▸ hf)
    · have e1 : word s' l lRaised = word s l lRaised := (q l hl hL e).raised
      have e2 : word s l lRaised ≤ word s l lHard := hpre hL
      omega

end LeanLaunch.Proofs.Ann
