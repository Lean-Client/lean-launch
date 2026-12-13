import LeanLaunch.Proofs.Ix.V5Standard

/-!
# Launch records across successful v5 instructions

A ledger stores only launch records, indexed by account address. Each step runs the real
dispatcher on parsed accounts. Loading an account must supply the latest 744-byte record for
that address. The layout, address of the input buffer, other accounts, clock and instruction
may change between steps. The ledger never assumes that the stored LP terms are valid.
-/

open LeanSVM Kit LeanSVM.CPI LeanLaunch FairPresale

namespace LeanLaunch.Proofs.Fin.V5

variable {net : Net} {pid : Key} {s t : SvmState} {as : List AccountView}
  {ix len progId : UInt64} {L : AccountView}

/-- All bytes of a launch, independent of the account's position in an instruction. -/
abbrev Record := Fin 744 → UInt8
def snapshot (s : SvmState) (L : AccountView) : Record := fun i => byte s L i.val.toUInt64

/-- The legacy protocol byte stays zero. CPMM cannot select the burn branch.
Only a finalized launch can have a nonzero completion flag, and then the flag is one. -/
def Valid (net : Net) (r : Record) : Prop :=
  r 465 = 0 ∧ (net.venue = 2 → r 601 ≠ 2) ∧ (r 708 = 0 ∨ r 708 = 1 ∧ r 11 = FINALIZED)

private theorem non_lp (hl : Laid s pid as ix len progId) (hk : OwnedKept s.cpiHandler pid as)
    (run : dispatch net as ix len progId s = .ok () t)
    (fin : ¬ (s.readU8 (ix + 0) == 4) = true) (lock : ¬ (s.readU8 (ix + 0) == 11) = true) :
    NFSlots net pid s t as := by
  have h := run
  unfold dispatch at h
  obtain ⟨_, _, hr, _⟩ := bind_ok h
  have hlen := (require_ok hr).1
  apply dispatch_nf_records net
  refine ⟨ix, len, progId, hl, hk, ?_⟩
  have hn : (s.readU8 (ix + 0) != 4 && s.readU8 (ix + 0) != 11) = true := by
    rw [Bool.and_eq_true]
    exact ⟨bne_iff_ne.mpr (mt beq_iff_eq.mpr fin), bne_iff_ne.mpr (mt beq_iff_eq.mpr lock)⟩
  unfold dispatchNF
  simp only [bind_apply, require_apply, hlen, load8_apply, hn, ite_true]
  exact run

private theorem kept (f1 : F1.Body (consts net) adapter pid s t as)
    (hm : L ∈ as) (old : IsLaunch adapter pid s L) (valid : Valid net (snapshot s L))
    (flag : byte t L lLpDone = byte s L lLpDone)
    (fin : Finalized adapter s L → Finalized adapter t L) : Valid net (snapshot t L) := by
  have par := (f1.2 L hm old).2
  have mode : byte t L lLpMode = byte s L lLpMode := par (352,248) (by simp [adapter]) 113 (by decide)
  have lock : byte t L lLpLock = byte s L lLpLock := par (600,108) (by simp [adapter]) 1 (by decide)
  refine ⟨mode.trans valid.1, fun v e => valid.2.1 v (lock.symm.trans e), ?_⟩
  rcases valid.2.2 with pending | ⟨done, hf⟩
  · exact Or.inl (flag.trans pending)
  · exact Or.inr ⟨flag.trans done, fin hf⟩

/-- The launch may be new, the target, or an unrelated account in the input list. -/
theorem dispatch_preserves (venue : KnownVenue net) (hl : Laid s pid as ix len progId)
    (hk : OwnedKept s.cpiHandler pid as) (run : dispatch net as ix len progId s = .ok () t)
    (hm : L ∈ as) (post : IsLaunch adapter pid t L)
    (pre : IsLaunch adapter pid s L → Valid net (snapshot s L)) : Valid net (snapshot t L) := by
  have f1 := (dispatch_verified venue ⟨ix, len, progId, hl, hk, run⟩).f1
  have out := dispatch_result hl hk run
  unfold Result at out
  split at out
  · obtain ⟨F, _⟩ := finalize_slots venue hl hk out
    have D := F.step
    have old := D.launch_of hm post
    apply kept f1 hm old (pre old)
    · by_cases e : L = (common as).launch
      · subst L; exact F.flag
      · exact (D.other hm old e).2.1.byte (by decide)
    · by_cases e : L = (common as).launch
      · subst L; exact fun _ => D.fin'
      · exact (D.finIffO hm old e).mpr
  split at out
  next op =>
    have D := dispatch_lock hl hk run (eq_of_beq op)
    have old := D.launch_of hm post
    by_cases e : L = acc as 0
    · subst L
      have earlier := pre old
      have mode : byte t (acc as 0) lLpMode = byte s (acc as 0) lLpMode := D.kdL.byte (by decide)
      have lock : byte t (acc as 0) lLpLock = byte s (acc as 0) lLpLock := D.kdL.byte (by decide)
      exact ⟨mode.trans earlier.1, fun v b => earlier.2.1 v (lock.symm.trans b), Or.inr ⟨D.done, D.fin'⟩⟩
    · exact kept f1 hm old (pre old) ((D.other hm old e).2.1.byte (by decide)) (D.finIffO hm old e).mpr
  next lock =>
    have nf := non_lp hl hk run (by assumption) lock
    by_cases old : IsLaunch adapter pid s L
    · obtain ⟨flag, hf⟩ := nf.kept L hm old
      exact kept f1 hm old (pre old) flag hf.mpr
    · obtain ⟨legacy, mode, zero⟩ := nf.fresh L hm old post
      exact ⟨legacy, mode, Or.inl zero⟩


/-- Addresses which are not live launch records map to `none`. -/
abbrev Ledger := Key → Option Record
def emptyLedger : Ledger := fun _ => none

noncomputable def entry (pid : Key) (s : SvmState) (L : AccountView) : Option Record := by
  classical
  exact if IsLaunch adapter pid s L then some (snapshot s L) else none

/-- The input accounts agree with the prior ledger, including presence or absence.
This relates account data across instructions without identifying buffer pointers. -/
def Loaded (pid : Key) (book : Ledger) (s : SvmState) (as : List AccountView) : Prop :=
  ∀ L ∈ as, book (keyOf s L) = entry pid s L

/-- Commit the post-state for the accounts that ran, using their original addresses.
Laid.distinct resolves duplicates. Addresses absent from this instruction keep their records. -/
noncomputable def commitRecords (pid : Key) (book : Ledger) (s t : SvmState) (as : List AccountView) : Ledger :=
  fun k => match as.find? (fun a => keyOf s a == k) with
  | none => book k
  | some a => entry pid t a

/-- An arbitrary finite sequence, with one unchanged build and program id. Every step
must actually execute successfully under the standard runtime assumptions. -/
inductive History (net : Net) (pid : Key) (start : Ledger) : Ledger → Prop where
  | nil : History net pid start start
  | step {book s t as} (past : History net pid start book)
      (loaded : Loaded pid book s as) (run : Run (dispatch net) pid s t as) :
      History net pid start (commitRecords pid book s t as)

abbrev Reachable (net : Net) (pid : Key) := History net pid emptyLedger

variable {book start : Ledger} {k : Key} {r : Record}

private theorem present (h : IsLaunch adapter pid s L) : entry pid s L = some (snapshot s L) := by
  unfold entry; exact ite_eq_left h

private theorem unpack (h : entry pid s L = some r) : IsLaunch adapter pid s L ∧ snapshot s L = r := by
  unfold entry at h
  split at h
  next ok => exact ⟨ok, Option.some.inj h⟩
  next => cases h

theorem commit_at (hl : Laid s pid as ix len progId) (hm : L ∈ as) :
    commitRecords pid book s t as (keyOf s L) = entry pid t L := by
  unfold commitRecords
  cases h : as.find? (fun a => keyOf s a == keyOf s L) with
  | none => exact absurd (beq_iff_eq.mpr rfl) (List.find?_eq_none.mp h L hm)
  | some a =>
    have found := List.find?_some h
    change (keyOf s a == keyOf s L) = true at found
    have e := hl.distinct a (List.mem_of_find?_eq_some h) L hm (eq_of_beq found)
    subst a
    rfl

/-- Induction on actual successful v5 dispatches, from an initially empty launch ledger. -/
theorem reachable_valid (venue : KnownVenue net) (history : Reachable net pid book)
    (found : book k = some r) : Valid net r := by
  induction history generalizing k r with
  | nil => cases found
  | @step b s t as past loaded run ih =>
    unfold commitRecords at found
    split at found
    next => exact ih found
    next L picked =>
      have hm := List.mem_of_find?_eq_some picked
      obtain ⟨post, rfl⟩ := unpack found
      obtain ⟨_, _, _, hl, hk, call⟩ := run
      exact dispatch_preserves venue hl hk call hm post (fun h => ih ((loaded L hm).trans (present h)))

theorem loaded_valid (venue : KnownVenue net) (history : Reachable net pid book)
    (loaded : Loaded pid book s as) (hm : L ∈ as) (old : IsLaunch adapter pid s L) :
    Valid net (snapshot s L) :=
  reachable_valid venue history ((loaded L hm).trans (present old))

/-- All three record assumptions of the per-step theorem, separated from LockLp's
external vault list. -/
theorem reachable_terms (venue : KnownVenue net) (history : Reachable net pid book)
    (loaded : Loaded pid book s as) (hl : Laid s pid as ix len progId) (hk : OwnedKept s.cpiHandler pid as)
    (run : dispatch net as ix len progId s = .ok () t) :
    (s.readU8 (ix + 0) = 4 → byte s (acc as 0) lLpMode = 0 ∧ byte s (acc as 0) lLpDone = 0) ∧
    (s.readU8 (ix + 0) = 11 → byte s (acc as 0) lLpLock ≠ 2) := by
  have out := dispatch_result hl hk run
  unfold Result at out
  constructor
  · intro op
    rw [ite_eq_left (beq_iff_eq.mpr op)] at out
    have D := (finalize_slots venue hl hk out).1.step
    have good := loaded_valid venue history loaded D.memL D.launch
    refine ⟨good.1, ?_⟩
    rcases good.2.2 with z | ⟨_, fin⟩
    · exact z
    · exact absurd fin D.notFin
  · intro op
    have D := dispatch_lock hl hk run op
    have not4 : ¬ (s.readU8 (ix + 0) == 4) = true := by rw [op]; decide
    rw [ite_eq_right not4, ite_eq_left (beq_iff_eq.mpr op)] at out
    exact (loaded_valid venue history loaded D.memL D.launch).2.1 out.1

theorem reachable_handover (venue : KnownVenue net) (history : Reachable net pid book)
    (loaded : Loaded pid book s as) (run : Run (dispatch net) pid s t as) :
    H1.Body adapter (keyBytes net.venueProg) (lpOf net.venue) pid s t as := by
  obtain ⟨_, _, _, hl, hk, call⟩ := run
  exact dispatch_handover venue hl hk call (fun op _ => ((reachable_terms venue history loaded hl hk call).1 op).1)

theorem reachable_cpmm_lp (v : net.venue = 2) (history : Reachable net pid book)
    (loaded : Loaded pid book s as) (run : Run (dispatch net) pid s t as) :
    F7cpmm.Body adapter (keyBytes net.venueProg) (keyBytes net.lockProg) (keyBytes net.lockAuth)
      (lpOf net.venue) pid s t as := by
  obtain ⟨_, _, _, hl, hk, call⟩ := run
  have terms := reachable_terms (.inr (.inl v)) history loaded hl hk call
  exact dispatch_cpmm_lp v hl hk call (fun op => (terms.1 op).2) terms.2

/-- Reachability discharges the stored-byte hypotheses. The sole extra condition is
for opcode 11 and concerns which other accounts the caller supplies. -/
theorem reachable_slots (venue : KnownVenue net) (history : Reachable net pid book)
    (loaded : Loaded pid book s as) (hl : Laid s pid as ix len progId) (hk : OwnedKept s.cpiHandler pid as)
    (run : dispatch net as ix len progId s = .ok () t)
    (sep : s.readU8 (ix + 0) = 11 → SeparateVaults pid as s (acc as 0)) :
    AllSlots net pid s t as := by
  have terms := reachable_terms venue history loaded hl hk run
  exact dispatch_slots venue hl hk run ⟨fun op => ⟨fun _ => (terms.1 op).1, fun _ => (terms.1 op).2⟩,
    fun op => ⟨terms.2 op, sep op⟩⟩


/-- The single-step LP venues cannot accept opcode 11. -/
theorem reachable_single_step (single : net.venue = 1 ∨ net.venue = 3) (history : Reachable net pid book)
    (loaded : Loaded pid book s as) (run : Run (dispatch net) pid s t as) :
    AllSlots net pid s t as := by
  obtain ⟨ix, _, _, hl, hk, call⟩ := run
  have venue : KnownVenue net := single.imp_right Or.inr
  refine reachable_slots venue history loaded hl hk call ?_
  intro op
  have out := dispatch_result hl hk call
  unfold Result at out
  rw [op, ite_eq_right (by decide), ite_eq_left (by decide)] at out
  rcases single with one | three
  · exact absurd (one.symm.trans out.1) (by decide)
  · exact absurd (three.symm.trans out.1) (by decide)

theorem History.append {last : Ledger} (past : History net pid start book) (rest : History net pid book last) :
    History net pid start last := by
  induction rest with
  | nil => exact past
  | step _ loaded run ih => exact .step ih loaded run

/-- LP completion is tied to the launch address even if the next instruction omits
the launch, changes the order of the accounts or uses a different input buffer. -/
def Completed (book : Ledger) (k : Key) : Prop := ∃ r, book k = some r ∧ r 708 = 1

theorem completed_persists (v : net.venue = 2) (past : Reachable net pid start)
    (future : History net pid start book) (done : Completed start k) : Completed book k := by
  induction future with
  | nil => exact done
  | @step b s t as before loaded run ih =>
    unfold Completed commitRecords
    split
    next => exact ih
    next L picked =>
      have hm := List.mem_of_find?_eq_some picked
      have eq := List.find?_some picked
      change (keyOf s L == k) = true at eq
      obtain ⟨r, entry0, flag⟩ := ih
      have prior := loaded L hm
      rw [eq_of_beq eq, entry0] at prior
      obtain ⟨old, rfl⟩ := unpack prior.symm
      have post := ((dispatch_verified (.inr (.inl v)) run).f1.2 L hm old).1
      have stable := (reachable_cpmm_lp v (past.append before) loaded run).2.2 L hm old
        (fun h => absurd (h.symm.trans flag) (by decide)) post
      exact ⟨_, present post, stable.trans flag⟩

theorem lock_completes (hl : Laid s pid as ix len progId) (hk : OwnedKept s.cpiHandler pid as)
    (run : dispatch net as ix len progId s = .ok () t) (op : s.readU8 (ix + 0) = 11) :
    Completed (commitRecords pid book s t as) (keyOf s (acc as 0)) := by
  have D := dispatch_lock hl hk run op
  exact ⟨_, (commit_at hl D.memL).trans (present D.isLaunchL), D.done⟩

/-- A second LockLp for the same address cannot succeed after any finite sequence of
successful instructions. The custody assumption on the vault list is unnecessary. -/
theorem lock_once {as' : List AccountView} {u w : SvmState} {ix' len' progId' : UInt64}
    (past : Reachable net pid start) (first : Loaded pid start s as)
    (hl : Laid s pid as ix len progId) (hk : OwnedKept s.cpiHandler pid as)
    (run : dispatch net as ix len progId s = .ok () t) (op : s.readU8 (ix + 0) = 11)
    (middle : History net pid (commitRecords pid start s t as) book) (last : Loaded pid book u as')
    (same : keyOf u (acc as' 0) = keyOf s (acc as 0))
    (hl' : Laid u pid as' ix' len' progId') (hk' : OwnedKept u.cpiHandler pid as') (op' : u.readU8 (ix' + 0) = 11) :
    dispatch net as' ix' len' progId' u ≠ .ok () w := by
  intro second
  have out := dispatch_result hl hk run
  unfold Result at out
  rw [op, ite_eq_right (by decide), ite_eq_left (by decide)] at out
  obtain ⟨r, found, flag⟩ := completed_persists out.1 (.step past first ⟨ix, len, progId, hl, hk, run⟩)
    middle (lock_completes hl hk run op)
  have D := dispatch_lock hl' hk' second op'
  have loaded := last _ D.memL
  rw [same, found, present D.launch] at loaded
  obtain rfl := Option.some.inj loaded
  exact absurd (D.before.symm.trans flag) (by decide)

end LeanLaunch.Proofs.Fin.V5
