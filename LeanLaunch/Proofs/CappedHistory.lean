import LeanLaunch.Proofs.CappedFunding

/-!
# Settlement from actual capped launch histories

The ledger reuses the 744-byte record representation and the layout/commit model of
V5History. Every transition here executes dispatchCapped, including Announce and
Contribute. This does not assume that a capped launch can be created by v5.
-/

open LeanSVM Kit LeanSVM.CPI LeanLaunch FairPresale
open LeanLaunch.Capped LeanLaunch.Proofs.Fin.V5

namespace LeanLaunch.Proofs.Capped

variable {net : Net} {pid : Key} {s t : SvmState} {as : List AccountView}
  {ix len progId : UInt64} {L : AccountView}

theorem capped_preserves (venue : KnownVenue net) (run : Run (dispatchCapped net) pid s t as)
    (hm : L ∈ as) (post : IsLaunch adapter pid t L)
    (pre : IsLaunch adapter pid s L → Valid net (snapshot s L)) : Valid net (snapshot t L) := by
  obtain ⟨_, _, _, hl, hk, call⟩ := run
  rcases classify hl hk call with fund | step
  · by_cases old : IsLaunch adapter pid s L
    · have good := pre old
      have same := (fund.old L hm old).2
      have mode := same lLpMode (by decide) (.inr (by decide))
      have lock := same lLpLock (by decide) (.inr (by decide))
      have flag := same lLpDone (by decide) (.inr (by decide))
      have state := same lState (by decide) (.inl (by decide))
      refine ⟨mode.trans good.1, fun v e => good.2.1 v (lock.symm.trans e), ?_⟩
      rcases good.2.2 with z | ⟨one, fin⟩
      · exact .inl (flag.trans z)
      · exact .inr ⟨flag.trans one, state.trans fin⟩
    · exact fund.fresh L hm old post
  · exact dispatch_preserves venue hl hk step.v5 hm post pre

/-- One fixed capped build and program id. Inputs agree with prior committed
launch data by address, even when buffer positions change. -/
inductive Trace (net : Net) (pid : Key) (start : Ledger) : Ledger → Prop where
  | nil : Trace net pid start start
  | step {book s t as} (past : Trace net pid start book)
      (loaded : Loaded pid book s as) (run : Run (dispatchCapped net) pid s t as) :
      Trace net pid start (commitRecords pid book s t as)

abbrev Reached (net : Net) (pid : Key) := Trace net pid emptyLedger

variable {book start : Ledger} {k : Key} {r : Record}

private theorem present (h : IsLaunch adapter pid s L) : entry pid s L = some (snapshot s L) := by
  unfold entry; exact ite_eq_left h

private theorem unpack (h : entry pid s L = some r) : IsLaunch adapter pid s L ∧ snapshot s L = r := by
  unfold entry at h
  split at h
  next ok => exact ⟨ok, Option.some.inj h⟩
  next => cases h

/-- Induction on actual successful capped dispatches, from an initially empty launch ledger. -/
theorem trace_valid (venue : KnownVenue net) (history : Reached net pid book)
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
      exact capped_preserves venue run hm post (fun h => ih ((loaded L hm).trans (present h)))

theorem valid_input (venue : KnownVenue net) (history : Reached net pid book)
    (loaded : Loaded pid book s as) (hm : L ∈ as) (old : IsLaunch adapter pid s L) :
    Valid net (snapshot s L) :=
  trace_valid venue history ((loaded L hm).trans (present old))

/-- All three record assumptions of the per-step theorem, separated from LockLp's
external vault list. -/
theorem trace_terms (venue : KnownVenue net) (history : Reached net pid book)
    (loaded : Loaded pid book s as)
    (step : Settled net pid as ix len progId s t) :
    (s.readU8 (ix + 0) = 4 → byte s (acc as 0) lLpMode = 0 ∧ byte s (acc as 0) lLpDone = 0) ∧
    (s.readU8 (ix + 0) = 11 → byte s (acc as 0) lLpLock ≠ 2) := by
  have out := step.result
  unfold Result at out
  constructor
  · intro op
    rw [ite_eq_left (beq_iff_eq.mpr op)] at out
    have D := (finalize_slots venue step.layout step.runtime out).1.step
    have good := valid_input venue history loaded D.memL D.launch
    refine ⟨good.1, ?_⟩
    rcases good.2.2 with z | ⟨_, fin⟩
    · exact z
    · exact absurd fin D.notFin
  · intro op
    have D := dispatch_lock step.layout step.runtime step.v5 op
    have not4 : ¬ (s.readU8 (ix + 0) == 4) = true := by rw [op]; decide
    rw [ite_eq_right not4, ite_eq_left (beq_iff_eq.mpr op)] at out
    exact (valid_input venue history loaded D.memL D.launch).2.1 out.1


theorem trace_handover (venue : KnownVenue net) (history : Reached net pid book)
    (loaded : Loaded pid book s as) (step : Settled net pid as ix len progId s t) :
    H1.Body adapter (keyBytes net.venueProg) (lpOf net.venue) pid s t as :=
  dispatch_handover venue step.layout step.runtime step.v5
    (fun op _ => ((trace_terms venue history loaded step).1 op).1)

theorem trace_cpmm_lp (v : net.venue = 2) (history : Reached net pid book)
    (loaded : Loaded pid book s as) (step : Settled net pid as ix len progId s t) :
    F7cpmm.Body adapter (keyBytes net.venueProg) (keyBytes net.lockProg) (keyBytes net.lockAuth)
      (lpOf net.venue) pid s t as := by
  have terms := trace_terms (.inr (.inl v)) history loaded step
  exact dispatch_cpmm_lp v step.layout step.runtime step.v5 (fun op => (terms.1 op).2) terms.2

/-- Handover and LP conditions follow from the capped history. On LockLp,
the standard's custody property additionally needs the external vault exclusion. -/
theorem trace_slots (venue : KnownVenue net) (history : Reached net pid book)
    (loaded : Loaded pid book s as) (step : Settled net pid as ix len progId s t)
    (sep : s.readU8 (ix + 0) = 11 → SeparateVaults pid as s (acc as 0)) :
    AllSlots net pid s t as := by
  have terms := trace_terms venue history loaded step
  exact step.slots venue ⟨fun op => ⟨fun _ => (terms.1 op).1, fun _ => (terms.1 op).2⟩,
    fun op => ⟨terms.2 op, sep op⟩⟩

theorem trace_single_step (single : net.venue = 1 ∨ net.venue = 3) (history : Reached net pid book)
    (loaded : Loaded pid book s as) (step : Settled net pid as ix len progId s t) :
    AllSlots net pid s t as := by
  refine trace_slots (single.imp_right Or.inr) history loaded step ?_
  intro op
  have out := step.result
  unfold Result at out
  rw [op, ite_eq_right (by decide), ite_eq_left (by decide)] at out
  rcases single with one | three
  · exact absurd (one.symm.trans out.1) (by decide)
  · exact absurd (three.symm.trans out.1) (by decide)

theorem Trace.append {last : Ledger} (past : Trace net pid start book) (rest : Trace net pid book last) :
    Trace net pid start last := by
  induction rest with
  | nil => exact past
  | step _ loaded run ih => exact .step ih loaded run

/-- Lift an address-local invariant through arbitrary reordering, omitted accounts
and repeated account entries. Every address read from a new buffer is matched by key. -/
private theorem carry {P : Record → Prop} (past : Reached net pid start)
    (future : Trace net pid start book) (init : ∃ r, start k = some r ∧ P r)
    (keep : ∀ {b s t as L}, Reached net pid b → Loaded pid b s as →
      Run (dispatchCapped net) pid s t as → L ∈ as → IsLaunch adapter pid s L →
      P (snapshot s L) → IsLaunch adapter pid t L ∧ P (snapshot t L)) :
    ∃ r, book k = some r ∧ P r := by
  induction future with
  | nil => exact init
  | @step b s t as before loaded run ih =>
    unfold commitRecords
    split
    next => exact ih
    next L picked =>
      have hm := List.mem_of_find?_eq_some picked
      have eq := List.find?_some picked
      change (keyOf s L == k) = true at eq
      obtain ⟨r, entry0, prop⟩ := ih
      have prior := loaded L hm
      rw [eq_of_beq eq, entry0] at prior
      obtain ⟨old, rfl⟩ := unpack prior.symm
      obtain ⟨post, next⟩ := keep (past.append before) loaded run hm old prop
      exact ⟨_, present post, next⟩

private def decode (a b c d : UInt8) : UInt32 :=
  a.toUInt32 ||| (b.toUInt32 <<< 8) ||| (c.toUInt32 <<< 16) ||| (d.toUInt32 <<< 24)

/-- The recorded limit, read independently of the position of the account in the input. -/
def recordLimit (r : Record) : UInt64 :=
  capFromWords (decode (r 356) (r 357) (r 358) (r 359)) (decode (r 372) (r 373) (r 374) (r 375))

theorem recordLimit_eq (s : SvmState) (L : AccountView) :
    recordLimit (snapshot s L) = stored s L.dataPtr := by
  unfold stored SvmState.readU32
  simp only [UInt64.add_assoc]
  rfl

theorem trace_limit {limit : UInt64} (venue : KnownVenue net) (past : Reached net pid start)
    (future : Trace net pid start book) (init : ∃ r, start k = some r ∧ recordLimit r = limit) :
    ∃ r, book k = some r ∧ recordLimit r = limit := by
  refine carry (P := fun r => recordLimit r = limit) past future init ?_
  intro b s t as L _ _ run hm old value
  obtain ⟨_, _, _, hl, hk, call⟩ := run
  rcases classify hl hk call with fund | step
  · obtain ⟨post, same⟩ := fund.old L hm old
    refine ⟨post, Eq.trans ?_ value⟩
    unfold recordLimit
    have fixed (i : _root_.Fin 744) (lo : 272 ≤ i.val.toUInt64.toNat)
        (hi : i.val.toUInt64.toNat < 744) : snapshot t L i = snapshot s L i :=
      same _ hi (.inr lo)
    rw [fixed 356 (by decide) (by decide), fixed 357 (by decide) (by decide),
        fixed 358 (by decide) (by decide), fixed 359 (by decide) (by decide),
        fixed 372 (by decide) (by decide), fixed 373 (by decide) (by decide),
        fixed 374 (by decide) (by decide), fixed 375 (by decide) (by decide)]
  · refine ⟨((step.verified venue).f1.2 L hm old).1, Eq.trans ?_ value⟩
    rw [recordLimit_eq, recordLimit_eq, step.keeps_limit venue hm old]

theorem trace_completed (v : net.venue = 2) (past : Reached net pid start)
    (future : Trace net pid start book) (done : Completed start k) : Completed book k := by
  refine carry (P := fun r => r 708 = 1) past future done ?_
  intro b s t as L history loaded run hm old flag
  obtain ⟨_, _, _, hl, hk, call⟩ := run
  rcases classify hl hk call with fund | step
  · obtain ⟨post, same⟩ := fund.old L hm old
    exact ⟨post, (same lLpDone (by decide) (.inr (by decide))).trans flag⟩
  · have post := ((step.verified (.inr (.inl v))).f1.2 L hm old).1
    have stable := (trace_cpmm_lp v history loaded step).2.2 L hm old
      (fun h => absurd (h.symm.trans flag) (by decide)) post
    exact ⟨post, stable.trans flag⟩

/-- No successful second LockLp at the same address after any finite capped history.
This property is independent of the separate-vault assumption used for C1. -/
theorem trace_lock_once {as' : List AccountView} {u w : SvmState} {ix' len' progId' : UInt64}
    (past : Reached net pid start) (first : Loaded pid start s as)
    (step : Settled net pid as ix len progId s t) (op : s.readU8 (ix + 0) = 11)
    (middle : Trace net pid (commitRecords pid start s t as) book) (last : Loaded pid book u as')
    (same : keyOf u (acc as' 0) = keyOf s (acc as 0))
    (hl' : Laid u pid as' ix' len' progId') (hk' : OwnedKept u.cpiHandler pid as') (op' : u.readU8 (ix' + 0) = 11) :
    dispatchCapped net as' ix' len' progId' u ≠ .ok () w := by
  intro second
  have out := step.result
  unfold Result at out
  rw [op, ite_eq_right (by decide), ite_eq_left (by decide)] at out
  obtain ⟨r, found, flag⟩ := trace_completed out.1
    (.step past first ⟨ix, len, progId, step.layout, step.runtime, step.call⟩)
    middle (lock_completes step.layout step.runtime step.v5 op)
  rw [dispatchCapped_eq net (by rw [op']; simp [Settlement])] at second
  have D := dispatch_lock hl' hk' second op'
  have loaded := last _ D.memL
  rw [same, found, present D.launch] at loaded
  obtain rfl := Option.some.inj loaded
  exact absurd (D.before.symm.trans flag) (by decide)

/-- Connect the requested limit in the successful 312-byte Announce to every
subsequent ledger, including credits, refunds, claims and LP operations. -/
theorem announced_limit (venue : KnownVenue net) (past : Reached net pid start)
    (loaded : Loaded pid start s as) (hl : Laid s pid as ix len progId)
    (hk : OwnedKept s.cpiHandler pid as) (run : dispatchCapped net as ix len progId s = .ok () t)
    (ann : s.readU8 (ix + 0) = 0 ∨ s.readU8 (ix + 0) = 1)
    (future : Trace net pid (commitRecords pid start s t as) book) :
    len = 312 ∧ ∃ r, book (keyOf s (acc as 0)) = some r ∧ recordLimit r = s.readU64 (ix + 304) := by
  have out := dispatch_outcome hl hk run
  have existsAnn : ∃ m, Announced net pid as s t ix len m := by
    unfold Outcome at out
    rcases ann with e|e <;> rw [e] at out
    · exact ⟨minSol, by simpa using out⟩
    · exact ⟨minUsdc, by simpa using out⟩
  obtain ⟨m, data⟩ := existsAnn
  exact ⟨data.length, trace_limit venue (.step past loaded ⟨ix, len, progId, hl, hk, run⟩) future
    ⟨_, (commit_at hl data.member).trans (present data.launch), (recordLimit_eq ..).trans data.cap⟩⟩

end LeanLaunch.Proofs.Capped
