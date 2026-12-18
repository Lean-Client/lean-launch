import LeanLaunch.Proofs.Live

/-!
# SOL refunds after a serial prefix

One book represents a launch at `launch`. Each receipt is identified by its account key
and carries its recorded owner. The history starts empty, permits deposits and top-ups,
then accepts refunds in any order. The external balance frame permits extra SOL arriving
but no unrecorded debit. No assumption on the next receipt's position in the list is needed.

The bridge to the v5 dispatcher requires that the loaded launch and selected receipt
match this book. This file does not prove that all on-chain histories refine the book.
The caller still supplies transaction layout, eligibility, owner credit headroom and
inclusion. The result gives a successful execution when presented, not a scheduler.
-/

open LeanSVM Kit LeanSVM.CPI LeanLaunch FairPresale

namespace LeanLaunch.Proofs.RefundHistory

structure Receipt where
  key : Key
  owner : Key
  amount : Nat

def due : List Receipt → Nat
  | [] => 0
  | x :: xs => x.amount + due xs

theorem due_append (xs ys : List Receipt) : due (xs ++ ys) = due xs + due ys := by
  induction xs with
  | nil => simp [due]
  | cons x xs ih => simp [due, ih, Nat.add_assoc]

/-- Indices are open receipts, recorded count, gross raise, paid back, and launch lamports.
Only a previously unused receipt key may be opened. The two list segments may be arbitrary. -/
inductive History (launch : Key) : List Receipt → Nat → Nat → Nat → Nat → Prop where
  | start (reserve) : History launch [] 0 0 0 reserve
  | deposit {rs n raised funds} (prev : History launch rs n raised 0 funds)
      (r : Receipt) (distinct : r.key ≠ launch) (fresh : ∀ x ∈ rs, x.key ≠ r.key) (positive : 0 < r.amount) :
      History launch (r :: rs) (n+1) (raised+r.amount) 0 (funds+r.amount)
  | topUp {xs ys n raised funds} {r : Receipt}
      (prev : History launch (xs ++ r :: ys) n raised 0 funds) (a : Nat) :
      History launch (xs ++ {r with amount := r.amount+a} :: ys) n (raised+a) 0 (funds+a)
  | credit {rs n raised paid funds} (prev : History launch rs n raised paid funds) (a : Nat) :
      History launch rs n raised paid (funds+a)
  | refund {xs ys n raised paid funds} {r : Receipt}
      (prev : History launch (xs ++ r :: ys) n raised paid funds) :
      History launch (xs ++ ys) (n-1) raised (paid+r.amount) (funds-r.amount)

variable {launch : Key} {rs : List Receipt} {n raised paid funds : Nat}

/-- A receipt cannot be counted twice even when one owner has many receipts. -/
theorem unique (h : History launch rs n raised paid funds) : (rs.map Receipt.key).Nodup := by
  induction h with
  | start => exact List.nodup_nil
  | deposit _ _ _ fresh _ ih =>
    apply List.nodup_cons.mpr
    refine ⟨?_, ih⟩
    intro hm
    obtain ⟨x, hx, eq⟩ := List.mem_map.mp hm
    exact fresh x hx eq
  | topUp _ _ ih => simpa only [List.map_append, List.map_cons] using ih
  | credit _ _ ih => exact ih
  | @refund xs ys _ _ _ _ r _ ih =>
    apply List.Nodup.sublist _ ih
    exact ((List.sublist_cons_self r ys).append_left xs).map Receipt.key

theorem conserved (h : History launch rs n raised paid funds) :
    n = rs.length ∧ paid + due rs = raised ∧ due rs ≤ funds := by
  induction h <;> (try simp only [List.length_append, List.length_cons, List.length_nil,
    due_append, due] at *) <;> first | omega | simp

/-- No aggregate balance, open-count or paid-back premise for the chosen receipt. -/
theorem ready (h : History launch rs n raised paid funds) {r : Receipt} (member : r ∈ rs) :
    r.amount ≤ funds ∧ paid + r.amount ≤ raised ∧ 1 ≤ n := by
  obtain ⟨xs, ys, rfl⟩ := List.append_of_mem member
  have hc := conserved h
  simp only [List.length_append, List.length_cons, due_append, due] at hc
  omega

/-- The local state supplied to the real instruction agrees with this projection. -/
structure Loaded (s : SvmState) (l r : AccountView) (launch : Key) (entry : Receipt)
    (n raised paid funds : Nat) : Prop where
  launchKey : keyOf s l = launch
  receiptKey : keyOf s r = entry.key
  owner : keyAt s r adapter.rOwnerAt = entry.owner
  amount : word s r adapter.rAmountAt = entry.amount
  count : word s l adapter.openAt = n
  gross : raisedOf adapter s l = raised
  refunded : paidBackOf adapter s l = paid
  balance : lamports s l = funds

/-- Apply the existing constructive F8r result to any remaining eligible receipt. -/
theorem refund_of_history (net : Net) (h : History launch rs n raised paid funds)
    {entry : Receipt} (member : entry ∈ rs) {pid : Key} {s : SvmState} {l r o : AccountView}
    {ix len pidp : UInt64} (loaded : Loaded s l r launch entry n raised paid funds)
    (layout : Laid s pid [l,r,o] ix len pidp) (size : len = 1) (tag : s.mem ix = 7)
    (lr : l ≠ r) (ro : r ≠ o) (lo : l ≠ o) (sale : IsLaunch adapter pid s l)
    (sol : isSol adapter s l) (receipt : ReceiptOf adapter pid s l r)
    (owner : keyOf s o = entry.owner) (wl : s.mem (l+2) ≠ 0) (wr : s.mem (r+2) ≠ 0)
    (unsettled : ¬ Finalized adapter s l)
    (eligible : (word s l adapter.endAt ≤ s.unixTimestamp.toNat ∧
      raised < word s l adapter.softAt) ∨ word s l adapter.deadlineAt ≤ s.unixTimestamp.toNat)
    (room : lamports s o + entry.amount + lamports s r < 2^64) :
    ∃ t, dispatch net [l,r,o] ix len pidp s = .ok () t ∧
      lamports t o = lamports s o + entry.amount + lamports s r ∧ ¬ IsReceipt adapter pid t r := by
  obtain ⟨cover, bound, count⟩ := ready h member
  rw [← loaded.amount]
  apply f8r net pid s l r o ix len pidp layout size tag lr ro lo sale sol receipt
    (owner.trans loaded.owner.symm) wl wr unsettled
  · rwa [loaded.gross]
  · rwa [loaded.amount, loaded.balance]
  · rwa [loaded.amount]
  · rwa [loaded.amount, loaded.refunded, loaded.gross]
  · rwa [loaded.count]

end LeanLaunch.Proofs.RefundHistory
