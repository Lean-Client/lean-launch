import LeanLaunch.Proofs.Read

/-!
# The slots' hypotheses can be met

The slots speak of runs on machines the runtime could have set up (`Laid`) and under Agave's rule for calls
(`OwnedKept`). This file shows both can hold:

* `agave pid as h`: any call handler `h`, with the calls whose effect would break Agave's rule refused (code 1,
  memory unchanged). `OwnedKept (agave pid as h) pid as` for every `h` (`ownedKept_agave`); it is `h` on the calls
  that keep the rule (`agave_eq`); and lean-svm's own handler's token `TransferChecked` between two accounts the
  program does not own is let through (`agave_transferChecked`).
* `s0`: a machine as the runtime lays out a RefundSol of an open receipt of a refundable SOL launch (launch,
  receipt, wallet), with `agave` over lean-svm's handler. `laid : Laid s0 pid [l, r, o] ix 1 pidp`; the program
  runs on it to success (`run`: a `Run` of the CPMM mainnet build, paying the wallet the receipt's amount and its
  lamports, the receipt closed), evaluated by Lean's kernel; and every hypothesis of F8r holds of it (`f8r_hyps`,
  `run_of_f8r`). So the per-step slots are not statements about nothing.
-/

open LeanSVM Kit LeanSVM.CPI LeanLaunch FairPresale

namespace LeanLaunch.Proofs

/-! ## Agave's rule, as a handler -/

/-- One call's effect `r` (code, proposed memory) on `mem` keeps Agave's rule (`OwnedKept`'s clause). -/
def CallKeeps (pid : Key) (as : List AccountView) (mem : Mem) (inv : CpiInvocation) (r : UInt64 × Mem) : Prop :=
  r.1 = 0 → ∀ a ∈ as,
    let m := committed mem inv r.2
    (bytesAt mem (a + 40) 32 = pid →
      bytesAt m (a + 40) 32 = pid ∧ memReadU64 m (a + 80) = memReadU64 mem (a + 80) ∧
      (∀ i : UInt64, i < memReadU64 mem (a + 80) → m (a + 88 + i) = mem (a + 88 + i)) ∧
      (memReadU64 mem (a + 72)).toNat ≤ (memReadU64 m (a + 72)).toNat) ∧
    (bytesAt mem (a + 40) 32 ≠ pid → bytesAt m (a + 40) 32 = pid →
      ∀ i : UInt64, i < memReadU64 m (a + 80) → m (a + 88 + i) = 0) ∧
    (∀ i : UInt64, i < 40 → m (a + i) = mem (a + i))

theorem ownedKept_iff (h : Mem → CpiInvocation → UInt64 × Mem) (pid : Key) (as : List AccountView) :
    OwnedKept h pid as ↔ ∀ mem inv, CallKeeps pid as mem inv (h mem inv) := Iff.rfl

open Classical in
/-- The handler `h` under Agave's rule: a call whose effect would break it is refused. -/
noncomputable def agave (pid : Key) (as : List AccountView) (h : Mem → CpiInvocation → UInt64 × Mem) :
    Mem → CpiInvocation → UInt64 × Mem :=
  fun mem inv => if CallKeeps pid as mem inv (h mem inv) then h mem inv else (1, mem)

theorem ownedKept_agave (pid : Key) (as : List AccountView) (h : Mem → CpiInvocation → UInt64 × Mem) :
    OwnedKept (agave pid as h) pid as :=
  (ownedKept_iff _ _ _).mpr fun mem inv => by
    unfold agave
    split
    · assumption
    · intro h1; simp at h1

theorem agave_eq {pid : Key} {as : List AccountView} {h : Mem → CpiInvocation → UInt64 × Mem} {mem : Mem}
    {inv : CpiInvocation} (hk : CallKeeps pid as mem inv (h mem inv)) : agave pid as h mem inv = h mem inv := by
  unfold agave; simp [hk]

/-- A call keeps the rule when what it changes (`W`) misses the entries of the accounts the program owns, and the
first 72 bytes (flags, key, owner) of every entry. -/
theorem callKeeps_of_frame {pid : Key} {as : List AccountView} {mem : Mem} {inv : CpiInvocation} {r : UInt64 × Mem}
    (W : UInt64 → Prop) (hw : ∀ x, ¬ W x → r.2 x = mem x)
    (hown : ∀ a ∈ as, bytesAt mem (a + 40) 32 = pid →
      ∀ i : UInt64, i.toNat < 88 + (memReadU64 mem (a + 80)).toNat → ¬ W (a + i))
    (hhead : ∀ a ∈ as, ∀ i : UInt64, i < 72 → ¬ W (a + i)) : CallKeeps pid as mem inv r := by
  intro _ a ha
  have keep : ∀ x, ¬ W x → committed mem inv r.2 x = mem x := fun x hx => by
    unfold committed; split <;> simp [hw x hx]
  have head : ∀ i : UInt64, i < 72 → committed mem inv r.2 (a + i) = mem (a + i) := fun i hi => keep _ (hhead a ha i hi)
  have own : bytesAt (committed mem inv r.2) (a + 40) 32 = bytesAt mem (a + 40) 32 := bytesAt_congr fun i hi => by
    rw [UInt64.add_assoc]
    exact head _ (by
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]; simp [Nat.toUInt64]; omega)
  refine ⟨fun ho => ?_, fun hn ho => absurd (own ▸ ho) hn, fun i hi => head i (by
    rw [UInt64.lt_iff_toNat_lt] at hi ⊢; simp at hi ⊢; omega)⟩
  have reg : ∀ i : UInt64, i.toNat < 88 + (memReadU64 mem (a + 80)).toNat →
      committed mem inv r.2 (a + i) = mem (a + i) := fun i hi => keep _ (hown a ha ho i hi)
  have word : ∀ o : UInt64, o.toNat + 8 ≤ 88 → memReadU64 (committed mem inv r.2) (a + o) = memReadU64 mem (a + o) :=
    fun o ho => readU64_congr (s := { mem := mem }) (s' := { mem := committed mem inv r.2 }) fun k hk => by
      show committed mem inv r.2 (a + o + k) = mem (a + o + k)
      rw [UInt64.add_assoc]
      exact reg _ (by
        have := UInt64.lt_iff_toNat_lt.mp hk; rw [UInt64.toNat_add]; simp at this; omega)
  refine ⟨own ▸ ho, word 80 (by decide), fun i hi => ?_, Nat.le_of_eq (congrArg UInt64.toNat (word 72 (by decide))).symm⟩
  rw [UInt64.add_assoc]
  exact reg _ (by
    have := UInt64.lt_iff_toNat_lt.mp hi
    rw [UInt64.toNat_add]; simp; omega)

theorem ite_app {c : Prop} [Decidable c] (f g : Mem) (x : UInt64) : (if c then f else g) x = if c then f x else g x := by
  split <;> rfl

theorem memWriteU64_outside {mem : Mem} {a x v : UInt64} (ne : ∀ k : UInt64, k.toNat < 8 → x ≠ a + k) :
    memWriteU64 mem a v x = mem x := by
  have n0 : x ≠ a := by have := ne 0 (by decide); rwa [UInt64.add_zero] at this
  simp [memWriteU64, memWriteU8, n0, ne 1 (by decide), ne 2 (by decide), ne 3 (by decide), ne 4 (by decide),
    ne 5 (by decide), ne 6 (by decide), ne 7 (by decide)]

/-- lean-svm's handler, on a token `TransferChecked` with accounts `src, mint, dst, auth`, changes at most the
token amounts of `src` and `dst` (8 bytes at data offset 64 each). -/
theorem default_transferChecked {mem : Mem} {inv : CpiInvocation} {src mint dst auth : CpiAccountInfo}
    {rest : List CpiAccountInfo} (h0 : memReadU64 mem inv.progKeyPtr = 0x93a165d7e1f6dd06)
    (h1 : memReadU64 mem (inv.progKeyPtr + 8) = 0xac79ebce46e1cbd9)
    (h2 : memReadU64 mem (inv.progKeyPtr + 16) = 0x91375b5fed85b41c)
    (h3 : memReadU64 mem (inv.progKeyPtr + 24) = 0xa900ff7e85f58c3a) (hop : mem inv.dataPtr = 12)
    (hinfos : inv.infos = src :: mint :: dst :: auth :: rest) (x : UInt64)
    (hx : ∀ k : UInt64, k.toNat < 8 → x ≠ src.dataPtr + 64 + k ∧ x ≠ dst.dataPtr + 64 + k) :
    (defaultCpiHandler mem inv).2 x = mem x := by
  unfold defaultCpiHandler
  simp only [h0, h1, h2, h3, hop, hinfos, UInt64.reduceOr, show ((13835058055013203967 : UInt64) == 0) = false from rfl,
    beq_self_eq_true, Bool.true_and, Bool.true_or, Bool.false_eq_true, ↓reduceIte, apply_ite Prod.snd, ite_app]
  repeat' split
  all_goals first
    | rfl
    | rw [memWriteU64_outside fun k hk => (hx k hk).2, memWriteU64_outside fun k hk => (hx k hk).1]

/-- lean-svm's own token `TransferChecked` between two accounts of the run the program does not own (entries laid
out apart, as the runtime lays them out) is let through by `agave`. -/
theorem agave_transferChecked {pid : Key} {as : List AccountView} {mem : Mem} {inv : CpiInvocation}
    {src mint dst auth : CpiAccountInfo} {rest : List CpiAccountInfo} {ws wd : AccountView}
    (h0 : memReadU64 mem inv.progKeyPtr = 0x93a165d7e1f6dd06)
    (h1 : memReadU64 mem (inv.progKeyPtr + 8) = 0xac79ebce46e1cbd9)
    (h2 : memReadU64 mem (inv.progKeyPtr + 16) = 0x91375b5fed85b41c)
    (h3 : memReadU64 mem (inv.progKeyPtr + 24) = 0xa900ff7e85f58c3a) (hop : mem inv.dataPtr = 12)
    (hinfos : inv.infos = src :: mint :: dst :: auth :: rest)
    (hws : ws ∈ as) (hwd : wd ∈ as) (hs : src.dataPtr = ws + 88) (hd : dst.dataPtr = wd + 88)
    (nws : bytesAt mem (ws + 40) 32 ≠ pid) (nwd : bytesAt mem (wd + 40) 32 ≠ pid)
    (hreg : ∀ a ∈ as, a.toNat + 88 + (memReadU64 mem (a + 80)).toNat + 10240 < 2 ^ 64)
    (hap : ∀ a ∈ as, ∀ b ∈ as, a ≠ b →
      a.toNat + 88 + (memReadU64 mem (a + 80)).toNat + 10240 ≤ b.toNat ∨
      b.toNat + 88 + (memReadU64 mem (b + 80)).toNat + 10240 ≤ a.toNat) :
    agave pid as defaultCpiHandler mem inv = defaultCpiHandler mem inv := by
  apply agave_eq
  refine callKeeps_of_frame (fun x => ∃ k : UInt64, k.toNat < 8 ∧ (x = ws + 88 + 64 + k ∨ x = wd + 88 + 64 + k))
    (fun x hx => default_transferChecked h0 h1 h2 h3 hop hinfos x fun k hk =>
      ⟨fun e => hx ⟨k, hk, Or.inl (hs ▸ e)⟩, fun e => hx ⟨k, hk, Or.inr (hd ▸ e)⟩⟩) ?_ ?_
  · -- an owned entry is neither `ws` nor `wd`, and lies apart from both
    intro a ha ho i hi ⟨k, hk, e⟩
    have ra := hreg a ha
    rcases e with e | e
    · have ne : a ≠ ws := fun h => nws (h ▸ ho)
      have rw' := hreg ws hws
      have := hap a ha ws hws ne
      have := congrArg UInt64.toNat e
      simp only [UInt64.toNat_add, UInt64.reduceToNat] at this; omega
    · have ne : a ≠ wd := fun h => nwd (h ▸ ho)
      have rw' := hreg wd hwd
      have := hap a ha wd hwd ne
      have := congrArg UInt64.toNat e
      simp only [UInt64.toNat_add, UInt64.reduceToNat] at this; omega
  · intro a ha i hi ⟨k, hk, e⟩
    have hi' := UInt64.lt_iff_toNat_lt.mp hi
    have ra := hreg a ha
    rcases e with e | e
    · have rw' := hreg ws hws
      have := congrArg UInt64.toNat e
      simp only [UInt64.toNat_add, UInt64.reduceToNat] at this hi'
      by_cases h : a = ws
      · subst h; omega
      · have := hap a ha ws hws h; omega
    · have rw' := hreg wd hwd
      have := congrArg UInt64.toNat e
      simp only [UInt64.toNat_add, UInt64.reduceToNat] at this hi'
      by_cases h : a = wd
      · subst h; omega
      · have := hap a ha wd hwd h; omega

/-! ## A machine the runtime could set up

A RefundSol (data `[7]`) of an open receipt of a SOL launch whose window closed with the soft cap missed: three
entries as the runtime serializes them from `0x400000008` (flags, key, owner, lamports, length, data, 10 KiB of
room, rent epoch): the launch (744 bytes of data, the program's), the receipt (80 bytes, the program's), the
contributor's wallet (no data, the System program's); then the instruction data and the program id. The keys are
arbitrary words; the clock reads 1500. -/

namespace W

abbrev pidW : Keys.W := (0x5a1e5a1e00c0ffee, 0x7b3c9d2e1f0a4b6c, 0x0123456789abcdef, 0x4c61756e63684c50)
abbrev launchW : Keys.W := (0x9e3779b97f4a7c15, 0xbf58476d1ce4e5b9, 0x94d049bb133111eb, 0x2545f4914f6cdd1d)
abbrev receiptW : Keys.W := (0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1)
abbrev walletW : Keys.W := (0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179)

abbrev l : AccountView := 0x400000008
abbrev r : AccountView := 0x400002b50
abbrev o : AccountView := 0x400005400
abbrev ix : UInt64 := 0x400007c68
abbrev pidp : UInt64 := 0x400007c69

/-- The input region's bytes (offset from `0x400000000`, length, bytes), zero elsewhere; generated from the layout
above outside Lean, and checked here. -/
def segments : List (Nat × Nat × List UInt8) := [
  (0, 108, [3, 0, 0, 0, 0, 0, 0, 0, 255, 0, 1, 0, 0, 0, 0, 0, 21, 124, 74, 127, 185, 121, 55, 158, 185, 229, 228, 28, 109, 71, 88, 191, 235, 17, 49, 19, 187, 73, 208, 148, 29, 221, 108, 79, 145, 244, 69, 37, 238, 255, 192, 0, 30, 90, 30, 90, 108, 75, 10, 31, 46, 157, 60, 123, 239, 205, 171, 137, 103, 69, 35, 1, 80, 76, 104, 99, 110, 117, 97, 76, 0, 110, 10, 30, 0, 0, 0, 0, 232, 2, 0, 0, 0, 0, 0, 0, 76, 76, 65, 85, 78, 67, 72, 49, 255, 0, 2, 1]),
  (280, 36, [100, 0, 0, 0, 0, 0, 0, 0, 232, 3, 0, 0, 0, 0, 0, 0, 208, 7, 0, 0, 0, 0, 0, 0, 0, 202, 154, 59, 0, 0, 0, 0, 0, 148, 53, 119]),
  (353, 8, [101, 205, 29, 0, 0, 0, 0, 1]),
  (11080, 172, [255, 255, 255, 255, 255, 255, 255, 255, 255, 0, 1, 0, 0, 0, 0, 0, 8, 201, 188, 243, 103, 230, 9, 106, 59, 167, 202, 132, 133, 174, 103, 187, 43, 248, 148, 254, 114, 243, 110, 60, 241, 54, 29, 95, 58, 245, 79, 165, 238, 255, 192, 0, 30, 90, 30, 90, 108, 75, 10, 31, 46, 157, 60, 123, 239, 205, 171, 137, 103, 69, 35, 1, 80, 76, 104, 99, 110, 117, 97, 76, 0, 23, 22, 0, 0, 0, 0, 0, 80, 0, 0, 0, 0, 0, 0, 0, 76, 76, 82, 67, 80, 84, 48, 49, 21, 124, 74, 127, 185, 121, 55, 158, 185, 229, 228, 28, 109, 71, 88, 191, 235, 17, 49, 19, 187, 73, 208, 148, 29, 221, 108, 79, 145, 244, 69, 37, 209, 130, 230, 173, 127, 82, 14, 81, 31, 108, 62, 43, 140, 104, 5, 155, 107, 189, 65, 251, 171, 217, 131, 31, 121, 33, 126, 19, 25, 205, 224, 91, 0, 101, 205, 29]),
  (21496, 48, [255, 255, 255, 255, 255, 255, 255, 255, 255, 1, 1, 0, 0, 0, 0, 0, 209, 130, 230, 173, 127, 82, 14, 81, 31, 108, 62, 43, 140, 104, 5, 155, 107, 189, 65, 251, 171, 217, 131, 31, 121, 33, 126, 19, 25, 205, 224, 91]),
  (21577, 3, [148, 53, 119]),
  (31832, 49, [255, 255, 255, 255, 255, 255, 255, 255, 1, 0, 0, 0, 0, 0, 0, 0, 7, 238, 255, 192, 0, 30, 90, 30, 90, 108, 75, 10, 31, 46, 157, 60, 123, 239, 205, 171, 137, 103, 69, 35, 1, 80, 76, 104, 99, 110, 117, 97, 76])]

/-- The byte at offset `n` of the input region: in one of the segments, or zero. -/
def look : List (Nat × Nat × List UInt8) → Nat → UInt8
  | [], _ => 0
  | (b, len, bs) :: rest, n => if Nat.ble b n && Nat.blt n (b + len) then bs.getD (n - b) 0 else look rest n

/-- The machine's memory: the segments in the input region, zero everywhere else. -/
def mem0 : Mem := fun a => if Nat.ble 0x400000000 a.toNat then look segments (a.toNat - 0x400000000) else 0

abbrev pid : Key := keyBytes pidW

/-- The machine: that memory, the stack where the loader puts it, the clock at 1500, and lean-svm's call handler
under Agave's rule. -/
noncomputable def s0 : SvmState :=
  { mem := mem0, unixTimestamp := 1500, cpiHandler := agave pid [l, r, o] defaultCpiHandler }

end W

set_option maxRecDepth 100000

open W

theorem forall3 {P : AccountView → Prop} (h1 : P l) (h2 : P r) (h3 : P o) : ∀ a ∈ [l, r, o], P a := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro a (rfl | rfl | rfl) <;> assumption

theorem pairs3 {Q : AccountView → AccountView → Prop} (h1 : Q l r) (h2 : Q l o) (h3 : Q r l) (h4 : Q r o)
    (h5 : Q o l) (h6 : Q o r) : ∀ a ∈ [l, r, o], ∀ b ∈ [l, r, o], a ≠ b → Q a b :=
  forall3 (forall3 (fun h => absurd rfl h) (fun _ => h1) (fun _ => h2))
    (forall3 (fun _ => h3) (fun h => absurd rfl h) (fun _ => h4)) (forall3 (fun _ => h5) (fun _ => h6) (fun h => absurd rfl h))

/-- Where an entry ends: its data, then the runtime's 10 KiB. -/
noncomputable abbrev endOf (a : AccountView) : Nat := a.toNat + 88 + dataLen s0 a + 10240

theorem region1 (a : AccountView) (h : 0x400000000 ≤ a.toNat ∧ dataLen s0 a ≤ 10485760 ∧ endOf a ≤ ix.toNat) :
    0x400000000 ≤ a.toNat ∧ dataLen s0 a ≤ 10485760 ∧ a.toNat + 88 + dataLen s0 a + 10240 ≤ ix.toNat := h

/-- `s0` is a machine the runtime could have set up for the three accounts. -/
theorem laid : Laid s0 pid [l, r, o] ix 1 pidp where
  stack := rfl
  region := forall3 (region1 _ (by decide +kernel)) (region1 _ (by decide +kernel)) (region1 _ (by decide +kernel))
  apart := pairs3 (Q := fun a b => endOf a ≤ b.toNat ∨ endOf b ≤ a.toNat) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  distinct a ha b hb e := by
    refine Classical.byContradiction fun hne => ?_
    have : s0.mem (a + 8) = s0.mem (b + 8) := by simpa using (bytesAt_eq_iff.mp e) 0 (by decide)
    exact pairs3 (Q := fun a b => s0.mem (a + 8) ≠ s0.mem (b + 8)) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) a ha b hb hne this
  data := by decide +kernel
  program := by decide +kernel
  count := by decide

/-! ## A run

On `s0` the program (the CPMM mainnet build; any build runs RefundSol alike) succeeds, and pays the wallet the
receipt's amount and its lamports, the receipt closed: evaluated by Lean's kernel. So `Run` holds of it: the
per-step slots speak of something. And every hypothesis of F8r holds of `s0` (`f8r_hyps`), so F8r applies to it. -/

/-- A RefundSol succeeded, the wallet holds 2.5014 SOL, and the receipt's tag and amount are zero. -/
def outcome : SvmStep Unit → Bool
  | .ok _ s' => s'.readU64 (o + 72) == 2501447680 && s'.readU64 (r + 88) == 0 && s'.readU64 (r + 72) == 0
  | .err _ _ => false

theorem outcome_ok : outcome (dispatch cpmmMain [l, r, o] ix 1 pidp s0) = true := by decide +kernel

/-- A run of the program exists: the contributor gets the receipt's amount and its lamports, and the receipt is
no longer one. -/
theorem run : ∃ s', Run (dispatch cpmmMain) pid s0 s' [l, r, o] ∧
    lamports s' o = lamports s0 o + word s0 r rAmount + lamports s0 r ∧ ¬ IsReceipt adapter pid s' r := by
  have h := outcome_ok
  cases e : dispatch cpmmMain [l, r, o] ix 1 pidp s0 with
  | err c s' => rw [e] at h; simp [outcome] at h
  | ok u s' =>
    rw [e] at h
    simp only [outcome, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, _⟩ := h
    refine ⟨s', ⟨ix, 1, pidp, laid, ownedKept_agave _ _ _, by cases u; exact e⟩, ?_, fun hr => ?_⟩
    · simp only [lamports, word, h1]; decide +kernel
    · have := hr.2.2; rw [h2] at this; exact absurd this (by decide)

/-- Every hypothesis of F8r holds of `s0` (beyond `Laid`). -/
theorem f8r_hyps : s0.mem ix = 7 ∧ l ≠ r ∧ r ≠ o ∧ l ≠ o ∧ IsLaunch adapter pid s0 l ∧ isSol adapter s0 l ∧
    ReceiptOf adapter pid s0 l r ∧ keyOf s0 o = keyAt s0 r adapter.rOwnerAt ∧ s0.mem (l + 2) ≠ 0 ∧
    s0.mem (r + 2) ≠ 0 ∧ ¬ Finalized adapter s0 l ∧
    ((word s0 l adapter.endAt ≤ s0.unixTimestamp.toNat ∧ raisedOf adapter s0 l < word s0 l adapter.softAt) ∨
      word s0 l adapter.deadlineAt ≤ s0.unixTimestamp.toNat) ∧
    word s0 r adapter.rAmountAt ≤ lamports s0 l ∧
    lamports s0 o + word s0 r adapter.rAmountAt + lamports s0 r < 2 ^ 64 ∧
    paidBackOf adapter s0 l + word s0 r adapter.rAmountAt ≤ raisedOf adapter s0 l ∧ 1 ≤ word s0 l adapter.openAt := by
  refine ⟨by decide +kernel, by decide, by decide, by decide, ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
    by decide +kernel, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- So F8r, applied to `s0`, gives a run. -/
theorem run_of_f8r (hf : F8r adapter (dispatch cpmmMain) 7) : ∃ s', dispatch cpmmMain [l, r, o] ix 1 pidp s0 = .ok () s' ∧
    lamports s' o = lamports s0 o + word s0 r adapter.rAmountAt + lamports s0 r ∧ ¬ IsReceipt adapter pid s' r := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := f8r_hyps
  exact hf pid s0 l r o ix 1 pidp laid rfl h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16

end LeanLaunch.Proofs