import LeanLaunch.Proofs.CappedSettlement

/-!
# Capped Announce and credit steps

These are the four instructions that differ from v5. The proofs follow the actual
new handlers and the write of the two cap words after Announce. They establish
what is needed for the LP and cap invariants across instructions.
-/

open LeanSVM Kit LeanSVM.CPI LeanLaunch FairPresale
open LeanLaunch.Capped LeanLaunch.Proofs.Fin.V5 LeanLaunch.Proofs.Ann

namespace LeanLaunch.Proofs.Capped

variable {net : Net} {pid : Key} {s t u : SvmState} {as : List AccountView}
  {ix len progId : UInt64} {L R A : AccountView}

/-- Contributions may change the raised and open counters. -/
structure Funding (net : Net) (pid : Key) (as : List AccountView) (s t : SvmState) : Prop where
  old : ∀ L ∈ as, IsLaunch adapter pid s L → IsLaunch adapter pid t L ∧
    ∀ i : UInt64, i.toNat < 744 → (i.toNat < 256 ∨ 272 ≤ i.toNat) → byte t L i = byte s L i
  fresh : ∀ L ∈ as, ¬ IsLaunch adapter pid s L → IsLaunch adapter pid t L → Valid net (snapshot t L)

theorem CreditFrame.funding (h : CreditFrame pid as L R s t) (hr : R ∈ as) :
    Funding net pid as s t := by
  have oldR : ¬ IsLaunch adapter pid s R := fun l => absurd (l.2.1.symm.trans h.size) (by decide)
  have newR : ¬ IsLaunch adapter pid t R := fun l =>
    absurd (l.2.1.symm.trans (((h.kept R hr).len h.receipt).trans h.size)) (by decide)
  constructor
  · intro a hm old
    have ne : a ≠ R := fun e => oldR (e ▸ old)
    have frame := h.kept a hm
    exact ⟨frame.launch_fwd (by simp only [CX, ne, false_and, or_false]; intros; omega) old,
      fun _ hi fixed => frame.byteL old hi (by simp only [CX, ne, false_and, or_false]; omega)⟩
  · intro a hm pre post
    have ne : a ≠ R := fun e => newR (e ▸ post)
    exact absurd ((h.kept a hm).launch_back (by simp only [CX, ne, false_and, or_false]; intros; omega) post) pre

/-- The extra write follows the CPIs, so the separation proof uses only the
original layout. No post-CPI memory layout is assumed. -/
private theorem write_frame {limit : UInt64} (hl : Laid s pid as ix len progId) (ha : A ∈ as)
    (call : writeCap A.dataPtr limit u = .ok () t) :
    stored t A.dataPtr = limit ∧
    ∀ L ∈ as, (IsLaunch adapter pid t L ↔ IsLaunch adapter pid u L) ∧
      ∀ i : UInt64, i.toNat < 744 → (L ≠ A ∨ i.toNat < 356 ∨ 376 ≤ i.toNat) →
        byte t L i = byte u L i := by
  have region := hl.annFits ha
  have p : A.dataPtr.toNat = A.toNat + 88 := by
    unfold AccountView.dataPtr ABI.accDataOffset
    rw [toNat_add_small] <;> simp <;> omega
  obtain ⟨read, only⟩ := writeCap_ok (by rw [p]; omega) call
  rw [readCap_eq] at read
  refine ⟨(ok_inj read).1, ?_⟩
  intro L hm
  have fit := hl.annFits hm
  have outside (x : Ptr) (hx : InR L.toNat 832 x)
      (ok : L ≠ A ∨ x.toNat < L.toNat + 88 + 356 ∨ L.toNat + 88 + 376 ≤ x.toNat) :
      ¬ (InR (A.dataPtr.toNat + 356) 4 x ∨ InR (A.dataPtr.toNat + 372) 4 x) := by
    unfold InR at *
    by_cases e : L = A
    · subst L; simp only [ne_eq, not_true_eq_false, false_or] at ok; omega
    · have := hl.apart L hm A ha e
      omega
  constructor
  · have owner := only.bytes32 (p := L + 40) (by rw [toNat_add_small] <;> simp <;> omega)
      (fun x hx => by
        unfold InR at hx
        rw [toNat_add_small (by simp; omega)] at hx
        simp at hx
        exact outside x (by unfold InR; omega) (by omega))
    have head (i : UInt64) (hi : i.toNat ≤ 88) :=
      only.read64r (p := L + i) (by rw [toNat_add_small] <;> omega) (fun x hx => by
        unfold InR at hx
        rw [toNat_add_small (by omega)] at hx
        exact outside x (by unfold InR; omega) (by omega))
    unfold IsLaunch ownerOf
    rw [owner, head 80 (by decide), head 88 (by decide)]
  · intro i hi he
    have k : (L + 88 + i).toNat = L.toNat + 88 + i.toNat := by
      rw [toNat_add_small, toNat_add_small] <;> simp <;> omega
    apply only
    apply outside _ (by unfold InR; omega)
    rcases he with e | e
    · exact Or.inl e
    · exact Or.inr (by omega)

/-- The resulting launch is new and contains the actual limit requested in
the extended instruction. The hard-cap bound is on the instruction field. -/
structure Announced (net : Net) (pid : Key) (as : List AccountView) (s t : SvmState)
    (ix len minimum : UInt64) : Prop where
  funding : Funding net pid as s t
  length : len = 312
  member : acc as 0 ∈ as
  newRecord : ¬ IsLaunch adapter pid s (acc as 0)
  launch : IsLaunch adapter pid t (acc as 0)
  cap : stored t (acc as 0).dataPtr = s.readU64 (ix + 304)
  minimumOk : minimum.toNat ≤ (s.readU64 (ix + 304)).toNat
  hardOk : (s.readU64 (ix + 304)).toNat ≤ (s.readU64 (ix + 26)).toNat

private theorem finish_announce (hl : Laid s pid as ix len progId) (hk : OwnedKept s.cpiHandler pid as)
    (hn : 8 ≤ as.length) (hlen : len = 312) (qv qm cf : AccountView) (hq : qv ∈ as)
    (q : UInt8) (minimum : UInt64) (hw : (accountsOf net.venue q).toNat + 2 < 2 ^ 64)
    (run : (do
      let (pp, pd) ← announceParsed as as.length.toUInt64 (accountsOf net.venue q) ix
      let limit ← checkLimit ix minimum
      announce (acc as 0) (acc as 1) (acc as 2) (acc as 3) (acc as 4) (acc as 5) (acc as 6) (acc as 7)
        qv qm pp pd cf q net.notice net.window net.venue progId ix
      writeCap (acc as 0).dataPtr limit : SolanaM Unit) s = .ok () t) :
    Announced net pid as s t ix len minimum := by
  obtain ⟨⟨pp, pd⟩, v, parse, next⟩ := bind_ok run
  obtain ⟨ep, hp, hd⟩ := announceParsed_ok hl.count hw (by omega) parse
  subst v
  dsimp only at next
  obtain ⟨limit, w, check, next⟩ := bind_ok next
  obtain ⟨ec, ec2, low, high⟩ := (checkLimit_iff ..).mp check
  subst w limit
  obtain ⟨_, u, runA, write⟩ := bind_ok next
  have hA := acc_mem (as := as) (i := 0) (by omega)
  obtain ⟨zero, fresh, _, _, _, _, _, _, init, kept⟩ := announce_eff hl hk hA
    (acc_mem (by omega)) (acc_mem (by omega)) (acc_mem (by omega)) hq hp hd runA
  have absent : ¬ IsLaunch adapter pid s (acc as 0) := fun old =>
    absurd (zero.symm.trans old.2.2) (by decide)
  obtain ⟨cap, frame⟩ := write_frame hl hA write
  refine ⟨?_, hlen, hA, absent, (frame _ hA).1.mpr fresh, cap, low, high⟩
  constructor
  · intro a ha old
    have ne : a ≠ acc as 0 := fun e => absent (e ▸ old)
    exact ⟨(frame a ha).1.mpr ((kept a ha).launch_fwd (fun _ _ h => ne h.1) old),
      fun i hi _ => ((frame a ha).2 i hi (.inl ne)).trans ((kept a ha).byteL old hi (fun h => ne h.1))⟩
  · intro a ha pre post
    by_cases e : a = acc as 0
    · subst a
      have same := (frame _ hA).2
      exact ⟨(same lLpMode (by decide) (.inr (by decide))).trans init.1,
        fun v b => init.2.1 v ((same lLpLock (by decide) (.inr (by decide))).symm.trans b),
        .inl ((same lLpDone (by decide) (.inr (by decide))).trans init.2.2)⟩
    · exact absurd ((kept a ha).launch_back (fun _ _ h => e h.1) ((frame a ha).1.mp post)) pre

/-- A credit includes the actual principal, recorded cap and net balance change. -/
def Credited (pid : Key) (as : List AccountView) (s t : SvmState)
    (ix len progId : UInt64) (sol : Bool) : Prop :=
  len = 9 ∧ acc as 1 ∈ as ∧ CreditFrame pid as (acc as 0) (acc as 1) s t ∧
  ∃ amount, Recorded s t (acc as 0) (acc as 1) (acc as 2) progId (s.readU64 (ix + 1))
    (if sol then minSol else minUsdc) amount ∧
    (if sol then lamports t (acc as 0) = lamports s (acc as 0) + amount.toNat
     else tokenAmount t (acc as 4) = tokenAmount s (acc as 4) + amount.toNat)

def Outcome (net : Net) (pid : Key) (as : List AccountView) (ix len progId : UInt64)
    (s t : SvmState) : Prop :=
  let op := s.readU8 (ix + 0)
  if op == 0 then Announced net pid as s t ix len minSol
  else if op == 1 then Announced net pid as s t ix len minUsdc
  else if op == 2 then Credited pid as s t ix len progId true
  else if op == 3 then Credited pid as s t ix len progId false
  else Settlement op

private theorem known {op : UInt8} (v : UInt8) (h : accountsOf v op ≠ 0) :
    op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ Settlement op := by
  apply Classical.byContradiction
  intro bad
  simp only [Settlement, List.mem_cons, List.not_mem_nil, or_false, not_or] at bad
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := bad
  apply h
  simp [accountsOf, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]

set_option maxHeartbeats 1300000 in
theorem dispatch_outcome (hl : Laid s pid as ix len progId) (hk : OwnedKept s.cpiHandler pid as)
    (run : dispatchCapped net as ix len progId s = .ok () t) :
    Outcome net pid as ix len progId s t := by
  unfold dispatchCapped at run
  have h := req_then run
  rw [Claims.bind_of (Fin.load8_apply _ _ _)] at h
  obtain ⟨_, u, count, h⟩ := bind_ok h
  obtain ⟨hc, e⟩ := require_ok count
  subst u
  unfold Outcome
  generalize s.readU8 (ix + 0) = op at h hc ⊢
  obtain ⟨counts, nz⟩ := count_bool hc
  have cases : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ Settlement op := by
    rcases counts with c | ⟨rfl, _⟩ | ⟨a|b, _⟩
    · exact known net.venue (by rw [← c]; exact nz)
    · exact .inr (.inr (.inr (.inr (by simp [Settlement]))))
    · exact .inl a
    · exact .inr (.inl b)
  have atLeast (ann : op = 0 ∨ op = 1) : (accountsOf net.venue op).toNat ≤ as.length := by
    have := (accountsOf_01 net.venue _ ann).1
    rcases counts with c | ⟨rfl, _⟩ | ⟨_, c⟩
    · exact len_of c
    · cases ann <;> contradiction
    · have n := len_of c
      simp only [UInt64.toNat_add, UInt64.reduceToNat] at n
      omega
  rcases cases with rfl|rfl|rfl|rfl|tag
  · iterate 7 rw [ite_eq_right (by decide)] at h
    rw [ite_eq_left (by decide)] at h
    dsimp only
    rw [ite_eq_left (by decide)]
    have size := atLeast (.inl rfl)
    have bounds := accountsOf_01 net.venue 0 (.inl rfl)
    obtain ⟨_, v, chk, h⟩ := bind_ok h
    obtain ⟨ln, e⟩ := require_ok chk
    subst v
    split at h
    · obtain ⟨_, _, key, h⟩ := bind_ok h
      rw [(keyIs_ok key).1] at h
      exact finish_announce hl hk (by omega) (eq_of_beq ln) _ _ _ (acc_mem (by omega)) 0 _
        (by omega) (req_then h)
    · exact finish_announce hl hk (by omega) (eq_of_beq ln) _ _ _ (acc_mem (by omega)) 0 _
        (by omega) h
  · iterate 10 rw [ite_eq_right (by decide)] at h
    rw [ite_eq_left (by decide)] at h
    dsimp only
    rw [ite_eq_right (by decide), ite_eq_left (by decide)]
    have size := atLeast (.inr rfl)
    have bounds := accountsOf_01 net.venue 1 (.inr rfl)
    have ten : 10 ≤ as.length := by
      have e : (accountsOf net.venue 1).toNat = if net.venue == 2 then 11 else 10 := by
        unfold accountsOf; by_cases h2 : net.venue == 2 <;> simp [h2]
      rw [e] at size; split at size <;> omega
    obtain ⟨_, v, chk, h⟩ := bind_ok h
    obtain ⟨ln, e⟩ := require_ok chk
    subst v
    have h := requireKeyIs_then (req_then h)
    split at h
    · obtain ⟨_, _, key, h⟩ := bind_ok h
      rw [(keyIs_ok key).1] at h
      exact finish_announce hl hk (by omega) (eq_of_beq ln) _ _ _ (acc_mem (by omega)) 1 _
        (by omega) (req_then h)
    · exact finish_announce hl hk (by omega) (eq_of_beq ln) _ _ _ (acc_mem (by omega)) 1 _
        (by omega) h
  · iterate 3 rw [ite_eq_right (by decide)] at h
    rw [ite_eq_left (by decide)] at h
    dsimp only
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
    have n : as.length = 4 := by
      simp at counts
      exact len_eq counts hl.count
    obtain ⟨_, v, chk, h⟩ := bind_ok h
    obtain ⟨ln, e⟩ := require_ok chk
    subst v
    unfold loadU64 at h
    obtain ⟨frame, credit⟩ := creditSol_frame hl hk (acc_mem (by omega)) (acc_mem (by omega)) (load64_ok h)
    exact ⟨eq_of_beq ln, acc_mem (by omega), frame, credit⟩
  · iterate 5 rw [ite_eq_right (by decide)] at h
    rw [ite_eq_left (by decide)] at h
    dsimp only
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
    have n : as.length = 7 := by
      simp at counts
      exact len_eq counts hl.count
    obtain ⟨_, v, chk, h⟩ := bind_ok h
    obtain ⟨ln, e⟩ := require_ok chk
    subst v
    have h := requireKeyIs_then h
    unfold loadU64 at h
    obtain ⟨frame, credit⟩ := creditUsdc_frame hl hk (acc_mem (by omega)) (acc_mem (by omega))
      (acc_mem (by omega)) (load64_ok h)
    exact ⟨eq_of_beq ln, acc_mem (by omega), frame, credit⟩
  · simp only [Settlement, List.mem_cons, List.not_mem_nil, or_false] at tag
    rcases tag with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Settlement]

theorem classify (hl : Laid s pid as ix len progId) (hk : OwnedKept s.cpiHandler pid as)
    (run : dispatchCapped net as ix len progId s = .ok () t) :
    Funding net pid as s t ∨ Settled net pid as ix len progId s t := by
  have out := dispatch_outcome hl hk run
  unfold Outcome at out
  dsimp only at out
  split at out
  · exact .inl out.funding
  split at out
  · exact .inl out.funding
  split at out
  · exact .inl (out.2.2.1.funding out.2.1)
  split at out
  · exact .inl (out.2.2.1.funding out.2.1)
  · exact .inr ⟨hl, hk, out, run⟩

end LeanLaunch.Proofs.Capped
