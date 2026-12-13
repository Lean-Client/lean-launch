import LeanLaunch.Proofs.Capped
import LeanLaunch.Proofs.Ix.V5History
import LeanLaunch.Proofs.Live

/-!
# Settlement in the wallet-capped builds

Two distinct claims. At the entry point we compare the actual Lean programs, including
the account walk, for the eight settlement tags. After the walk, the parsed dispatcher
has its own gate and proofs in the same layout and CPI model as v5.
-/

open LeanSVM Kit LeanSVM.CPI LeanLaunch FairPresale
open LeanLaunch.Capped LeanLaunch.Proofs.Fin.V5

namespace LeanLaunch.Proofs.Capped

variable {net : Net} {pid : Key} {s t : SvmState} {as : List AccountView}
  {ix len progId input : UInt64} {L : AccountView}

/-- Changed opcodes 0–3 and all unknown tags are outside this comparison. -/
def Settlement (tag : UInt8) : Prop := tag ∈ [4, 5, 6, 7, 8, 9, 10, 11]

/-- The state after parsing supplies both the instruction pointer and the opcode. -/
def RawSettlement (input : Ptr) (s : SvmState) : Prop :=
  ∃ n a0, ∃ (data : LeanSVM.ByteSlice), ∃ p u, Input.parseIxOnly input s = .ok (n, a0, data, p) u ∧
    Settlement (u.readU8 (data.ptr + 0))

private theorem other {x : UInt8} (h : Settlement x) :
    ¬ (x == 0) = true ∧ ¬ (x == 1) = true ∧ ¬ (x == 2) = true ∧ ¬ (x == 3) = true := by
  simp only [Settlement, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

set_option maxHeartbeats 1200000 in
theorem runCapped_eq (net : Net) (fin lp : AccountView → UInt64 → UInt64 → UInt64 → Ptr → SolanaM Unit)
    (h : RawSettlement input s) :
    runCapped net fin lp input s = LeanLaunch.run net fin lp input s := by
  obtain ⟨n, a0, data, p, u, parse, tag⟩ := h
  unfold runCapped LeanLaunch.run
  rw [Claims.bind_of parse, Claims.bind_of parse]
  dsimp only
  by_cases ok : decide (data.len ≥ 1) = true
  · have good : SolanaM.require (data.len ≥ 1) Err.invalidInstructionData u = .ok () u := by
      simp only [require_apply, ok, ite_true]
    rw [Claims.bind_of good, Claims.bind_of good]
    have read : loadU8 data.ptr 0 u = .ok (u.readU8 (data.ptr + 0)) u := rfl
    rw [Claims.bind_of read, Claims.bind_of read]
    obtain ⟨z, a, b, c⟩ := other tag
    simp only [ite_eq_right z, ite_eq_right a, ite_eq_right b, ite_eq_right c]
  · simp only [bind_apply, require_apply, ite_eq_right ok]


/-- The actual public entry points instantiate the same network, Finalize and LockLp
arguments. Both successes and failures have identical results on this domain. -/
theorem entrypoints_eq (h : RawSettlement input s) :
    LeanLaunch.Capped.entrypointAmm input s = LeanLaunch.entrypointAmm input s ∧
    LeanLaunch.Capped.entrypointCpmm input s = LeanLaunch.entrypointCpmm input s ∧
    LeanLaunch.Capped.entrypointDamm input s = LeanLaunch.entrypointDamm input s ∧
    LeanLaunch.Capped.entrypointAmmDevnet input s = LeanLaunch.entrypointAmmDevnet input s ∧
    LeanLaunch.Capped.entrypointCpmmDevnet input s = LeanLaunch.entrypointCpmmDevnet input s ∧
    LeanLaunch.Capped.entrypointDammDevnet input s = LeanLaunch.entrypointDammDevnet input s := by
  exact ⟨runCapped_eq _ _ _ h, runCapped_eq _ _ _ h, runCapped_eq _ _ _ h,
    runCapped_eq _ _ _ h, runCapped_eq _ _ _ h, runCapped_eq _ _ _ h⟩

/-- Parsed form of runCapped. Includes the new length, limit reads and writes and
both credit paths. Account and token-program aliases follow the parsed v5 convention. -/
def dispatchCapped (net : Net) : FairPresale.Prog := fun as ix len pidp => do
  let a := acc as
  SolanaM.require (len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix 0
  let n := as.length.toUInt64
  SolanaM.require ((n == accountsOf net.venue op || (op == 4 && n == accountsOf net.venue op + 5) ||
    ((op == 0 || op == 1) && n == accountsOf net.venue op + 2)) && n != 0) Err.notEnoughAccountKeys
  if op == 4 then
    let proto ← declared (acc as 0).dataPtr
    SolanaM.require (n == accountsOf net.venue 4 + (if proto then 5 else 0)) Err.notEnoughAccountKeys
    finalizeParsed net as ix len pidp
  else if op == 11 then
    lockLpParsed net as ix len pidp
  else if op == 7 then
    SolanaM.require (len == 1) Err.invalidInstructionData
    refundSol (a 0) (a 1) (a 2) pidp
  else if op == 2 then
    SolanaM.require (len == 9) Err.invalidInstructionData
    creditSol (a 0) (a 1) (a 2) (a 3) pidp (← loadU64 ix 1)
  else if op == 10 then
    SolanaM.require (len == 1) Err.invalidInstructionData
    teamClaim (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) pidp
  else if op == 3 then
    SolanaM.require (len == 9) Err.invalidInstructionData
    requireKeyIs (a 5) net.usdc E.wrongQuote
    creditUsdc (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) pidp (← loadU64 ix 1)
  else if op == 9 then
    SolanaM.require (len == 1) Err.invalidInstructionData
    reclaim (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) pidp
  else if op == 0 then
    SolanaM.require (len == 312) Err.invalidInstructionData
    let cfg := if net.venue == 2 then a 8 else a 0
    if net.venue == 2 then SolanaM.require (← keyIs cfg.ownerPtr net.venueProg) E.badPool
    let (pp, pd) ← announceParsed as n (accountsOf net.venue 0) ix
    let limit ← checkLimit ix minSol
    announce (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 0) (a 0) pp pd cfg 0 net.notice net.window net.venue pidp ix
    writeCap (a 0).dataPtr limit
  else if op == 5 then
    SolanaM.require (len == 1) Err.invalidInstructionData
    claimSol (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) pidp
  else if op == 8 then
    SolanaM.require (len == 1) Err.invalidInstructionData
    requireKeyIs (a 5) net.usdc E.wrongQuote
    refundUsdc (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) pidp
  else if op == 1 then
    SolanaM.require (len == 312) Err.invalidInstructionData
    SolanaM.require net.usdcOn E.wrongQuote
    requireKeyIs (a 9) net.usdc E.wrongQuote
    let cfg := if net.venue == 2 then a 10 else a 0
    if net.venue == 2 then SolanaM.require (← keyIs cfg.ownerPtr net.venueProg) E.badPool
    let (pp, pd) ← announceParsed as n (accountsOf net.venue 1) ix
    let limit ← checkLimit ix minUsdc
    announce (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) pp pd cfg 1 net.notice net.window net.venue pidp ix
    writeCap (a 0).dataPtr limit
  else
    SolanaM.require (len == 1) Err.invalidInstructionData
    requireKeyIs (a 10) net.usdc E.wrongQuote
    claimUsdc (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10) (a 11) pidp

theorem dispatchCapped_eq (net : Net) (tag : Settlement (s.readU8 (ix + 0))) :
    dispatchCapped net as ix len progId s = dispatch net as ix len progId s := by
  unfold dispatchCapped dispatch
  by_cases ok : decide (len ≥ 1) = true
  · have good : SolanaM.require (len ≥ 1) Err.invalidInstructionData s = .ok () s := by
      simp only [require_apply, ok, ite_true]
    have read : loadU8 ix 0 s = .ok (s.readU8 (ix + 0)) s := rfl
    rw [Claims.bind_of good, Claims.bind_of good, Claims.bind_of read, Claims.bind_of read]
    obtain ⟨z, a, b, c⟩ := other tag
    simp only [ite_eq_right z, ite_eq_right a, ite_eq_right b, ite_eq_right c]
  · simp only [bind_apply, require_apply, ite_eq_right ok]

/-- Successful settlement under the standard account layout and runtime model. -/
structure Settled (net : Net) (pid : Key) (as : List AccountView) (ix len progId : UInt64)
    (s t : SvmState) : Prop where
  layout : Laid s pid as ix len progId
  runtime : OwnedKept s.cpiHandler pid as
  tag : Settlement (s.readU8 (ix + 0))
  call : dispatchCapped net as ix len progId s = .ok () t

variable (step : Settled net pid as ix len progId s t)

include step in
theorem Settled.v5 : dispatch net as ix len progId s = .ok () t := by
  rw [← dispatchCapped_eq net step.tag]
  exact step.call

include step in
theorem Settled.result : Result net pid as ix len progId s t :=
  dispatch_result step.layout step.runtime step.v5

include step in
theorem Settled.verified (venue : KnownVenue net) : Verified net pid s t as :=
  dispatch_verified venue ⟨ix, len, progId, step.layout, step.runtime, step.v5⟩

include step in
theorem Settled.slots (venue : KnownVenue net) (terms : RecordConditions net pid as s ix) :
    AllSlots net pid s t as :=
  dispatch_slots venue step.layout step.runtime step.v5 terms

/-- Both four-byte pieces are in the fixed parameters covered by F1. -/
theorem limit_fixed (params : F1.Body (consts net) adapter pid s t as)
    (hm : L ∈ as) (old : IsLaunch adapter pid s L) : stored t L.dataPtr = stored s L.dataPtr := by
  have par := (params.2 L hm old).2 (352,248) (by simp [adapter])
  have four (k : UInt64) (h : k < 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
    simp only [← UInt64.toNat_inj, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat] at *
    omega
  unfold stored
  congr 1
  · apply Ann.readU32_congr
    intro k hk
    rw [UInt64.add_assoc]
    rcases four k hk with rfl|rfl|rfl|rfl
    · exact par 4 (by decide)
    · exact par 5 (by decide)
    · exact par 6 (by decide)
    · exact par 7 (by decide)
  · apply Ann.readU32_congr
    intro k hk
    rw [UInt64.add_assoc]
    rcases four k hk with rfl|rfl|rfl|rfl
    · exact par 20 (by decide)
    · exact par 21 (by decide)
    · exact par 22 (by decide)
    · exact par 23 (by decide)

include step in
theorem Settled.keeps_limit (venue : KnownVenue net) (hm : L ∈ as)
    (old : IsLaunch adapter pid s L) : stored t L.dataPtr = stored s L.dataPtr :=
  limit_fixed (step.verified venue).f1 hm old

/-- SOL refund liveness uses exactly the standard solvency, timing, receipt,
writability and arithmetic hypotheses. There is no CPI assumption on this route. -/
theorem refundSol_live (net : Net) : F8r adapter (dispatchCapped net) 7 := by
  intro pid s l r o ix len pidp hl hlen hop hlr hro hlo hL hsol hrec hko hwl hwr hnf hrf hamt hov hpb hopen
  have tag : Settlement (s.readU8 (ix + 0)) := by
    simp [Settlement, SvmState.readU8, hop]
  obtain ⟨u, run, paid⟩ := f8r net pid s l r o ix len pidp hl hlen hop hlr hro hlo hL hsol hrec hko hwl hwr
    hnf hrf hamt hov hpb hopen
  exact ⟨u, by rw [dispatchCapped_eq net tag]; exact run, paid⟩


/-- The cap uses padding in two allocation entries. Check every kind byte
and every amount read by the standard, including the other four entries. -/
theorem writeCap_table {limit : UInt64} (hd : L.dataPtr.toNat + 744 < 2 ^ 64)
    (call : writeCap L.dataPtr limit s = .ok () t) (kind : UInt8) :
    tableTotal adapter t L kind = tableTotal adapter s L kind := by
  have only := (writeCap_ok hd call).2
  have fixed (o : UInt64) (h : 352 ≤ o.toNat ∧ o.toNat < 448 ∧
      (o.toNat < 356 ∨ o.toNat = 368 ∨ 376 ≤ o.toNat) ∧
      (o.toNat + 16 ≤ 372 ∨ 376 ≤ o.toNat + 8)) :
      byte t L o = byte s L o ∧ word t L (o + 8) = word s L (o + 8) := by
    have off : (L.dataPtr + o).toNat = L.dataPtr.toNat + o.toNat :=
      Ann.toNat_add_small (by omega)
    have pos : (L.dataPtr + (o + 8)).toNat = L.dataPtr.toNat + o.toNat + 8 := by
      rw [← UInt64.add_assoc, Ann.toNat_add_small, off] <;> simp <;> omega
    constructor
    · exact only (L.dataPtr + o) (by unfold Ann.InR; omega)
    · unfold FairPresale.word
      exact congrArg UInt64.toNat (only.read64r (p := L.dataPtr + (o + 8)) (by omega)
        (fun x hx => by unfold Ann.InR at *; omega))
  unfold tableTotal
  congr 1
  apply List.map_congr_left
  intro i hi
  obtain ⟨tag, amount⟩ := fixed (adapter.tableAt + (16 * i).toUInt64) (by
    have : i ∈ [0,1,2,3,4,5] := hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  rw [tag, amount]

end LeanLaunch.Proofs.Capped
