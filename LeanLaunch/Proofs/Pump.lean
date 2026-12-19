import LeanLaunch.Pump
import LeanLaunch.Proofs.Frame

/-!
# Integer arithmetic of the Pump launch

The source-level results concern successful Lean arithmetic calls with
sufficient stack space. They make no assertion about execution of external
programs, settlement liveness, or the correspondence of deployed bytecode.
-/

open LeanSVM LeanSVM.Math Kit
namespace LeanLaunch.Proofs.Pump

/-- A gross budget can cover exactly its net of the rounded 5% fee. This
equivalence includes the adjacent gross amounts with the same net. -/
theorem gross_limit_iff (gross debit : Nat) :
    gross - gross / 20 ≤ debit ↔ gross ≤ debit + debit / 19 := by
  omega

theorem grossLimit_ok {budget limit : UInt64} {s t : SvmState}
    (run : LeanLaunch.Pump.grossLimit budget s = .ok limit t) :
    t = s ∧ limit.toNat - limit.toNat / 20 = budget.toNat ∧
    ∀ g : Nat, g - g / 20 ≤ budget.toNat ↔ g ≤ limit.toNat := by
  obtain ⟨value, -, same⟩ := checkedAdd64_ok run
  simp only [UInt64.toNat_div, UInt64.reduceToNat] at value
  rw [value]
  exact ⟨same, by omega, fun g => gross_limit_iff g _⟩

/-- The debit charged by Pump is at most the net budget. Booking the lesser
of the gross budget and its inverse at the measured debit leaves precisely
the fee on the booked sum. Any other affordable booking is no larger. -/
theorem booking {raised hard debit : Nat}
    (affordable : debit ≤ min raised hard - min raised hard / 20) :
    let used := min (min raised hard) (debit + debit / 19)
    used ≤ raised ∧ used ≤ hard ∧ used = debit + used / 20 ∧
      ∀ g, g ≤ min raised hard → g - g / 20 ≤ debit → g ≤ used := by
  dsimp
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro g cap enough
  exact Nat.le_min.mpr ⟨cap, (gross_limit_iff g _).mp enough⟩

/-- Both actual credit helpers together with the Pump debit consume the
booked amount exactly. When the fee is odd the buyback receives the extra
lamport. -/
theorem fee_split (used : UInt64) :
    (treasuryCut used).toNat + (buybackCut used).toNat = used.toNat / 20 ∧
    (buybackCut used).toNat = (treasuryCut used).toNat + used.toNat / 20 % 2 ∧
    (used - feeOf used).toNat + (treasuryCut used).toNat + (buybackCut used).toNat = used.toNat := by
  have lo : (treasuryCut used).toNat ≤ (feeOf used).toNat := by
    simp only [treasuryCut, UInt64.toNat_div, UInt64.reduceToNat]
    omega
  have hi : (feeOf used).toNat ≤ used.toNat := by
    simp only [feeOf, UInt64.toNat_div, UInt64.reduceToNat]
    omega
  rw [buybackCut, sub_toNat lo, sub_toNat hi]
  simp only [treasuryCut, feeOf, UInt64.toNat_div, UInt64.reduceToNat]
  omega

/-- Payouts for any subset of the contributed lamports, rounded down per
receipt. Multiplying by the denominator before the induction avoids an
assumption that any individual receipt divides the total. -/
theorem prorata_le (xs : List Nat) (raised pool : Nat)
    (positive : 0 < raised) (total : xs.sum ≤ raised) :
    (xs.map fun x => x * pool / raised).sum ≤ pool := by
  have aux (ys : List Nat) : (ys.map fun x => x * pool / raised).sum * raised ≤ ys.sum * pool := by
    induction ys with
    | nil => simp
    | cons x ys ih =>
      simp only [List.map_cons, List.sum_cons, Nat.add_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self _ _) ih
  apply Nat.le_of_mul_le_mul_right _ positive
  exact Nat.le_trans (aux xs) (by rw [Nat.mul_comm pool]; exact Nat.mul_le_mul_right pool total)

/-- Aggregate token claims cannot consume the migration reserve. Refunds
plus both Lean fee credits and the Pump debit cannot overdraw the raise. -/
theorem settlement {raised hard debit real tokens : Nat} (xs : List Nat)
    (positive : 0 < raised) (total : xs.sum ≤ raised) (curve : tokens ≤ real)
    (affordable : debit ≤ min raised hard - min raised hard / 20) :
    let used := min (min raised hard) (debit + debit / 19)
    let treasury := used / 20 / 2
    let buyback := used / 20 - treasury
    let claims := (xs.map fun x => x * tokens / raised).sum
    let refunds := (xs.map fun x => x * (raised - used) / raised).sum
    claims ≤ tokens ∧ claims ≤ real ∧ refunds ≤ raised - used ∧
      refunds + debit + treasury + buyback ≤ raised := by
  obtain ⟨sale, -, booked, -⟩ := booking affordable
  have c := prorata_le xs raised tokens positive total
  have r := prorata_le xs raised (raised - min (min raised hard) (debit + debit / 19)) positive total
  exact ⟨c, Nat.le_trans c curve, r, by omega⟩

/-- The constant-product part of the debit, before Pump's two fees. -/
def base (vt vs tokens : Nat) := vs * tokens / (vt - tokens) + 1

/-- This is the ceiling in the partial purchase branch before subtracting
one. The strict inequality matters when the rational quotient is integral. -/
def upper (vt vs q : Nat) := (q * vt + (q + vs) - 1) / (q + vs)

theorem quote_inverse {vt vs tokens q : Nat} (hvs : 0 < vs) (ht : tokens < vt) :
    base vt vs tokens ≤ q ↔ tokens < upper vt vs q := by
  unfold base upper
  rw [Nat.succ_le_iff, Nat.div_lt_iff_lt_mul (by omega),
    Nat.lt_div_iff_mul_lt (by omega), Nat.mul_sub, Nat.mul_add,
    Nat.mul_comm tokens q, Nat.mul_comm tokens vs]
  omega

/-- The same two independently rounded charges as Pump.cost. The first
rate includes the tax for trading in the creation slot. -/
def fees (q p c : Nat) :=
  q + (q * p + 10000 - 1) / 10000 + (q * c + 10000 - 1) / 10000

/-- Decreasing the raw input by one lamport suffices for the two independent
ceiling roundings. The second correction in the implementation is harmless. -/
theorem correction {raw net p c : Nat}
    (bound : raw = net * 10000 / (10000 + p + c)) (pos : 0 < raw) :
    let one := if fees raw p c ≤ net then raw else raw - 1
    let q := if fees one p c ≤ net then one else one - 1
    ∀ x, fees x p c ≤ net ↔ x ≤ q := by
  have lower (x : Nat) (h : x < raw) : fees x p c ≤ net := by
    have hmul := (Nat.le_div_iff_mul_le (by omega : 0 < 10000 + p + c)).mp
      (show x + 1 ≤ net * 10000 / (10000 + p + c) from bound ▸ h)
    rw [Nat.succ_mul, Nat.mul_add, Nat.mul_add] at hmul
    unfold fees
    omega
  have upper' (x : Nat) (h : fees x p c ≤ net) : x ≤ raw := by
    rw [bound, Nat.le_div_iff_mul_le (by omega), Nat.mul_add, Nat.mul_add]
    unfold fees at h
    omega
  dsimp
  by_cases hraw : fees raw p c ≤ net
  · rw [ite_eq_left hraw, ite_eq_left hraw]
    intro x
    exact ⟨upper' x, fun h => (Nat.eq_or_lt_of_le h).elim (fun e => e.symm ▸ hraw) (lower x)⟩
  · rw [ite_eq_right hraw, ite_eq_left (lower _ (by omega : raw - 1 < raw))]
    intro x
    constructor
    · intro hx
      have := upper' x hx
      have : x ≠ raw := fun e => hraw (e ▸ hx)
      omega
    · exact fun h => lower x (by omega)

/-! ## Correspondence with the checked source arithmetic -/

/-- The multiply/divide helper can consume eight bytes of stack. The launch
record is above the stack and does not wrap around the address space. -/
structure Room (s : SvmState) (d : Ptr) (n : Nat) : Prop where
  space : n ≤ s.stackSp.toNat
  above : s.stackSp.toNat ≤ d.toNat
  fits : d.toNat + 656 < 2 ^ 64

private structure Frame (s t : SvmState) (d : Ptr) (n : Nat) : Prop where
  sp : t.stackSp.toNat ≤ s.stackSp.toNat
  used : s.stackSp.toNat ≤ t.stackSp.toNat + n
  word : ∀ off : UInt64, off.toNat ≤ 648 → t.readU64 (d + off) = s.readU64 (d + off)

private theorem Frame.thenFrame {s t u : SvmState} {d : Ptr} {n m : Nat}
    (f : Frame s t d n) (g : Frame t u d m) : Frame s u d (n + m) := by
  refine ⟨Nat.le_trans g.sp f.sp, ?_, fun off h => (g.word off h).trans (f.word off h)⟩
  have := f.used
  have := g.used
  omega

private theorem Frame.room {s t : SvmState} {d : Ptr} {n k l : Nat}
    (f : Frame s t d n) (r : Room s d k) (ok : l + n ≤ k) : Room t d l := by
  refine ⟨?_, Nat.le_trans f.sp r.above, r.fits⟩
  have := r.space
  have := f.used
  omega

private theorem frame8 {s t : SvmState} {d : Ptr} (r : Room s d 8)
    (sp : t.stackSp = s.stackSp ∨ t.stackSp = s.stackSp - 8)
    (mem : ∀ x : UInt64, (x < s.stackSp - 8 ∨ s.stackSp ≤ x) → t.mem x = s.mem x) :
    Frame s t d 8 := by
  obtain ⟨space, above, fits⟩ := r
  have bounds : t.stackSp.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ t.stackSp.toNat + 8 := by
    rcases sp with h|h
    · rw [h]; omega
    rw [h, sub_toNat (by exact space)]
    simp only [UInt64.reduceToNat]
    omega
  refine ⟨bounds.1, bounds.2, ?_⟩
  intro off ho
  apply readU64_congr
  intro k hk
  apply mem
  right
  simp only [UInt64.lt_iff_toNat_lt, UInt64.reduceToNat] at hk
  rw [UInt64.le_iff_toNat_le, add_toNat (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]
  omega

private theorem floor_ok {s t : SvmState} {d : Ptr} {a b den q : UInt64}
    (r : Room s d 8) (run : mulDiv64 a b den s = .ok q t) :
    q.toNat = a.toNat * b.toNat / den.toNat ∧ Frame s t d 8 := by
  obtain ⟨-, val, sp, mem⟩ := MD.mulDiv64_ok_spec _ _ _ _ _ _ r.space (MD.slow_eq ▸ run)
  exact ⟨val, frame8 r sp mem⟩

private theorem ceiling_ok {s t : SvmState} {d : Ptr} {a b den q : UInt64}
    (r : Room s d 8) (run : mulDiv64Ceil a b den s = .ok q t) :
    q.toNat = (a.toNat * b.toNat + den.toNat - 1) / den.toNat ∧ Frame s t d 8 := by
  obtain ⟨-, val, sp, mem⟩ := MD.mulDiv64Ceil_ok_spec _ _ _ _ _ _ r.space (MD.ceil_eq ▸ run)
  exact ⟨val, frame8 r sp mem⟩

private theorem cost_ok {s t : SvmState} {d : Ptr} {b p c result : UInt64}
    (r : Room s d 16) (run : LeanLaunch.Pump.cost b p c s = .ok result t) :
    result.toNat = fees b.toNat p.toNat c.toNat ∧ Frame s t d 16 := by
  unfold LeanLaunch.Pump.cost at run
  obtain ⟨pf, s1, pRun, run⟩ := bind_ok run
  obtain ⟨pEq, f⟩ := ceiling_ok (d := d) ⟨Nat.le_trans (by decide : 8 ≤ 16) r.space, r.above, r.fits⟩ pRun
  obtain ⟨cf, s2, cRun, run⟩ := bind_ok run
  obtain ⟨cEq, g⟩ := ceiling_ok (f.room r (by decide)) cRun
  obtain ⟨x, s3, add, run⟩ := bind_ok run
  obtain ⟨first, -, same⟩ := checkedAdd64_ok add
  rw [same] at run
  obtain ⟨last, -, rfl⟩ := checkedAdd64_ok run
  refine ⟨?_, f.thenFrame g⟩
  rw [last, first, pEq, cEq]
  rfl

open LeanLaunch.Pump (params)

/-- The price and supply words read by quoteCost. -/
structure Terms where
  vt : Nat
  vs : Nat
  real : Nat
  p : Nat
  c : Nat

def terms (s : SvmState) (d : Ptr) : Terms :=
  ⟨(s.readU64 (d + params)).toNat, (s.readU64 (d + (params + 8))).toNat,
   (s.readU64 (d + (params + 16))).toNat, (s.readU64 (d + (params + 32))).toNat,
   (s.readU64 (d + (params + 40))).toNat⟩

def Terms.price (a : Terms) (x : Nat) := fees (base a.vt a.vs x) a.p a.c

private theorem Frame.terms_eq {s t : SvmState} {d : Ptr} {n : Nat}
    (f : Frame s t d n) : terms t d = terms s d := by
  unfold terms
  rw [f.word params (by decide), f.word (params+8) (by decide), f.word (params+16) (by decide),
    f.word (params+32) (by decide), f.word (params+40) (by decide)]

/-- A successful quote is positive in size, within the real reserves and
priced by the floor-plus-one curve rule with both charges rounded up. -/
structure Quote (a : Terms) (amount spend : Nat) : Prop where
  positive : 0 < amount
  available : amount ≤ a.real
  reserve : a.real < a.vt
  funded : 0 < a.vs
  price : spend = a.price amount

private theorem quote_frame {s t : SvmState} {d : Ptr} {amount spend : UInt64}
    (r : Room s d 24) (run : LeanLaunch.Pump.quoteCost d amount s = .ok spend t) :
    Quote (terms s d) amount.toNat spend.toNat ∧ Frame s t d 24 := by
  unfold LeanLaunch.Pump.quoteCost at run
  simp only [loadU64] at run
  have run := load64_ok run
  have run := load64_ok run
  have run := load64_ok run
  obtain ⟨_, _, guard, run⟩ := bind_ok run
  obtain ⟨h, rfl⟩ := require_ok guard
  simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt, UInt64.le_iff_toNat_le,
    UInt64.lt_iff_toNat_lt, UInt64.reduceToNat] at h
  obtain ⟨⟨⟨pos, avail⟩, vt⟩, vs⟩ := h
  obtain ⟨q, s1, div, run⟩ := bind_ok run
  obtain ⟨qEq, f⟩ := floor_ok (d := d) ⟨Nat.le_trans (by decide : 8 ≤ 24) r.space, r.above, r.fits⟩ div
  rw [sub_toNat (Nat.le_trans avail (Nat.le_of_lt vt))] at qEq
  obtain ⟨b, _, add, run⟩ := bind_ok run
  obtain ⟨bEq, -, same⟩ := checkedAdd64_ok add
  rw [same] at run
  have run := load64_ok run
  have run := load64_ok run
  obtain ⟨price, g⟩ := cost_ok (f.room r (by decide)) run
  refine ⟨⟨pos, avail, vt, vs, ?_⟩, f.thenFrame g⟩
  rw [price, bEq, qEq, f.word (params+32) (by decide), f.word (params+40) (by decide)]
  rfl

theorem quoteCost_ok {s t : SvmState} {d : Ptr} {amount spend : UInt64}
    (r : Room s d 24) (run : LeanLaunch.Pump.quoteCost d amount s = .ok spend t) :
    Quote (terms s d) amount.toNat spend.toNat := (quote_frame r run).1

private theorem corrected {raw net p c first second : UInt64}
    (bounds : p.toNat ≤ 10000 ∧ c.toNat ≤ 10000)
    (approx : raw.toNat = net.toNat * (10000 : UInt64).toNat / (10000 + p + c).toNat)
    (pos : raw > 2) (h1 : first.toNat = fees raw.toNat p.toNat c.toNat)
    (h2 : second.toNat = fees (if first ≤ net then raw else raw - 1).toNat p.toNat c.toNat) :
    let one := if first ≤ net then raw else raw - 1
    let q := if second ≤ net then one else one - 1
    ∀ x, fees x p.toNat c.toNat ≤ net.toNat ↔ x ≤ q.toNat := by
  have den : (10000 + p + c).toNat = 10000 + p.toNat + c.toNat := by
    have hp : (10000 : UInt64).toNat + p.toNat < 2 ^ 64 := by
      simp only [UInt64.reduceToNat]; omega
    rw [add_toNat (by rw [add_toNat hp]; simp only [UInt64.reduceToNat]; omega), add_toNat hp]
    rfl
  rw [den] at approx
  simp only [gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat] at pos approx
  have h := correction approx (by omega)
  let one := if first ≤ net then raw else raw - 1
  have step : one.toNat = if fees raw.toNat p.toNat c.toNat ≤ net.toNat then raw.toNat else raw.toNat - 1 := by
    unfold one
    simp only [UInt64.le_iff_toNat_le, h1]
    split
    · rfl
    · rw [sub_toNat (by simp only [UInt64.reduceToNat]; omega)]; rfl
  have onePos : (1 : UInt64).toNat ≤ one.toNat := by change 1 ≤ _; rw [step]; split <;> omega
  change second.toNat = fees one.toNat _ _ at h2
  change ∀ x, fees _ _ _ ≤ _ ↔ x ≤ (if second ≤ net then one else one - 1).toNat
  simp only [UInt64.le_iff_toNat_le, h2]
  dsimp at h
  rw [← step] at h
  split
  · rename_i ok
    rw [ite_eq_left ok] at h
    exact h
  · rename_i no
    rw [sub_toNat onePos]
    rw [ite_eq_right no] at h
    exact h

private theorem recorded {s t : SvmState} {d amount debit result : UInt64}
    (run : (do storeU64 d lPresale amount; pure debit : SolanaM UInt64) s = .ok result t) :
    t.readU64 (d + lPresale) = amount ∧ result = debit := by
  change SvmStep.ok debit (s.writeU64 (d + lPresale) amount) = .ok result t at run
  cases run
  exact ⟨readU64_writeU64_same .., rfl⟩

/-- For every successful call to the actual purchase helper, the recorded
allocation is positive, cannot enter synthetic migration, and is the largest
integer token amount affordable within the real reserves. Its returned debit
is exactly the specified cost, including the two separately rounded fees. -/
theorem purchase_ok {s t : SvmState} {d gross debit : UInt64}
    (r : Room s d 96) (run : LeanLaunch.Pump.purchase d gross s = .ok debit t) :
    let a := terms s d
    let tokens := (t.readU64 (d + lPresale)).toNat
    let net := gross.toNat - gross.toNat / 20
    Quote a tokens debit.toNat ∧ debit.toNat ≤ net ∧
      ∀ x, x ≤ a.real → a.price x ≤ net → x ≤ tokens := by
  let net := gross - feeOf gross
  have netEq : net.toNat = gross.toNat - gross.toNat / 20 := by
    exact sub_toNat (show (feeOf gross).toNat ≤ gross.toNat from Nat.div_le_self _ 20)
  dsimp only
  rw [← netEq]
  unfold LeanLaunch.Pump.purchase at run
  simp only [loadU64] at run
  have run := load64_ok run
  obtain ⟨full, s1, fullRun, rest⟩ := bind_ok run
  obtain ⟨quoted, f1⟩ := quote_frame ⟨Nat.le_trans (by decide : 24 ≤ 96) r.space, r.above, r.fits⟩ fullRun
  split at rest
  · rename_i enough
    obtain ⟨amount, spent⟩ := recorded rest
    rw [amount, spent]
    exact ⟨quoted, UInt64.le_iff_toNat_le.mp enough, fun _ h _ => h⟩
  have r1 := load64_ok rest
  have rp := load64_ok r1
  rw [f1.word (params+32) (by decide), f1.word (params+40) (by decide)] at rp
  obtain ⟨_, _, rates, hraw⟩ := bind_ok rp
  obtain ⟨bounds, same⟩ := require_ok rates
  rw [same] at hraw
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.reduceToNat] at bounds
  obtain ⟨raw, s2, rawRun, hpos⟩ := bind_ok hraw
  obtain ⟨approx, f2⟩ := floor_ok (f1.room r (by decide)) rawRun
  obtain ⟨_, _, guard, firstStep⟩ := bind_ok hpos
  obtain ⟨positive, same2⟩ := require_ok guard
  rw [same2] at firstStep
  have f12 := f1.thenFrame f2
  obtain ⟨first, s3, firstRun, secondStep⟩ := bind_ok firstStep
  obtain ⟨price1, f3⟩ := cost_ok (f12.room r (by decide)) firstRun
  have f13 := f12.thenFrame f3
  obtain ⟨second, s4, secondRun, denomStep⟩ := bind_ok secondStep
  obtain ⟨price2, f4⟩ := cost_ok (f13.room r (by decide)) secondRun
  have affordable := corrected bounds approx (of_decide_eq_true positive) price1 price2
  let one := if first ≤ net then raw else raw - 1
  let q := if second ≤ net then one else one - 1
  change ∀ x, fees x (terms s d).p (terms s d).c ≤ net.toNat ↔ x ≤ q.toNat at affordable
  have f14 := f13.thenFrame f4
  have withVs := load64_ok denomStep
  rw [f14.word (params+8) (by decide)] at withVs
  obtain ⟨denom, _, add, vtStep⟩ := bind_ok withVs
  obtain ⟨denEq, -, same3⟩ := checkedAdd64_ok add
  rw [same3] at vtStep
  have withVt := load64_ok vtStep
  rw [f14.word params (by decide)] at withVt
  obtain ⟨up, s5, upRun, upStep⟩ := bind_ok withVt
  obtain ⟨upEq, f5⟩ := ceiling_ok (f14.room r (by decide)) upRun
  rw [denEq] at upEq
  change up.toNat = upper (terms s d).vt (terms s d).vs q.toNat at upEq
  obtain ⟨_, _, upGuard, debitStep⟩ := bind_ok upStep
  obtain ⟨upPos, same4⟩ := require_ok upGuard
  rw [same4] at debitStep
  obtain ⟨spent, _, debitRun, checkStep⟩ := bind_ok debitStep
  have f15 := f14.thenFrame f5
  have result := quoteCost_ok (f15.room r (by decide)) debitRun
  rw [f15.terms_eq] at result
  obtain ⟨_, _, check, saveStep⟩ := bind_ok checkStep
  obtain ⟨amountEq, debitEq⟩ := recorded saveStep
  rw [amountEq, debitEq]
  have okSpend := (require_ok check).1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at okSpend
  refine ⟨result, UInt64.le_iff_toNat_le.mp okSpend.1, ?_⟩
  intro x hx ok
  have bound := (affordable (base (terms s d).vt (terms s d).vs x)).mp ok
  have small := (quote_inverse result.funded (Nat.lt_of_le_of_lt hx result.reserve)).mp bound
  rw [← upEq] at small
  have oneLe := Nat.le_trans (Nat.zero_lt_succ x) small
  rw [sub_toNat (show (1 : UInt64).toNat ≤ up.toNat from oneLe)]
  exact Nat.le_sub_one_of_lt small

/-- Both receipt quantities returned by the source helper use the same
gross denominator. Each product is divided with full precision. -/
theorem shares_ok {s t : SvmState} {d : Ptr} {amount : UInt64} {out : UInt64 × UInt64}
    (space : 16 ≤ s.stackSp.toNat) (run : LeanLaunch.shares d amount s = .ok out t) :
    let raised := (s.readU64 (d + lRaised)).toNat
    let used := (s.readU64 (d + lUsed)).toNat
    let tokens := (s.readU64 (d + lPresale)).toNat
    0 < raised ∧ used ≤ raised ∧ out.1.toNat = amount.toNat * tokens / raised ∧
      out.2.toNat = amount.toNat * (raised - used) / raised := by
  unfold LeanLaunch.shares at run
  simp only [loadU64] at run
  have run := load64_ok run
  have run := load64_ok run
  obtain ⟨_, _, guard, rest⟩ := bind_ok run
  obtain ⟨used, same⟩ := require_ok guard
  have bound := UInt64.le_iff_toNat_le.mp (of_decide_eq_true used)
  rw [same] at rest
  have tail := load64_ok rest
  obtain ⟨_, _, tokRun, rest⟩ := bind_ok tail
  obtain ⟨pos, tok, sp, -⟩ := mulDiv64_ok 16 space (by decide) tokRun
  obtain ⟨_, _, backRun, done⟩ := bind_ok rest
  obtain ⟨-, back, -⟩ := mulDiv64_ok 8 sp (by decide) backRun
  rw [sub_toNat bound] at back
  rw [← (pure_ok done).1]
  exact ⟨pos, bound, tok, back⟩

private theorem store_book {s t : SvmState} {d used now spend result : UInt64}
    (fits : d.toNat + 656 < 2 ^ 64)
    (run : (do storeU64 d lUsed used
               storeU64 d lOpened now
               storeU8 d lState FINALIZED
               pure spend : SolanaM UInt64) s = .ok result t) :
    t.readU64 (d + lUsed) = used ∧ t.readU64 (d + lPresale) = s.readU64 (d + lPresale) ∧
      result = spend := by
  change SvmStep.ok spend (((s.writeU64 (d + lUsed) used).writeU64 (d + lOpened) now).writeU8
    (d + lState) FINALIZED) = .ok result t at run
  cases run
  have within (i : UInt64) (hi : i.toNat ≤ 280) : d + i ≤ 0xFFFFFFFFFFFFFFF7 := by
    rw [UInt64.le_iff_toNat_le, add_toNat (by omega)]
    simp only [UInt64.reduceToNat]
    omega
  have apart (i j : UInt64) (hi : i.toNat + 8 ≤ j.toNat) (hj : j.toNat ≤ 280) :
      d + i + 8 ≤ d + j := by
    simp only [UInt64.le_iff_toNat_le, UInt64.toNat_add, UInt64.reduceToNat]
    omega
  have byte (i : UInt64) (hi : 11 < i.toNat) (hj : i.toNat ≤ 280) : d + lState < d + i := by
    simp only [lState, UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.reduceToNat]
    omega
  have u := within lUsed (by decide)
  have o := within lOpened (by decide)
  have p := within lPresale (by decide)
  have b1 := byte lUsed (by decide) (by decide)
  have b2 := byte lPresale (by decide) (by decide)
  have uo := apart lUsed lOpened (by decide) (by decide)
  have po := apart lPresale lOpened (by decide) (by decide)
  have pu := apart lPresale lUsed (by decide) (by decide)
  rw [readU64_writeU8_outside _ _ _ _ (.inl b1) u,
      readU64_writeU8_outside _ _ _ _ (.inl b2) p,
      readU64_writeU64_disjoint _ _ _ _ (.inr uo) o u,
      readU64_writeU64_disjoint _ _ _ _ (.inr po) o p,
      readU64_writeU64_disjoint _ _ _ _ (.inr pu) u p, readU64_writeU64_same]
  exact ⟨rfl, rfl, rfl⟩

private theorem lesser (x y : UInt64) :
    (if x < y then x else y).toNat = min x.toNat y.toNat := by
  simp only [UInt64.lt_iff_toNat_lt]
  split <;> omega

/-- Successful booking relates pre-call funding and price inputs to the
post-call allocation and used amount. This statement ends before the CPIs. -/
theorem book_ok {s t : SvmState} {d debit : UInt64}
    (stack : StackOk 40 s) (above : 0x200001000 ≤ d.toNat) (fits : d.toNat + 656 < 2 ^ 64)
    (run : LeanLaunch.Pump.book d s = .ok debit t) :
    let raised := (s.readU64 (d + lRaised)).toNat
    let hard := (s.readU64 (d + lHard)).toNat
    let used := t.readU64 (d + lUsed)
    let tokens := (t.readU64 (d + lPresale)).toNat
    (s.readU64 (d + lEnd)) ≤ s.unixTimestamp ∧ s.unixTimestamp < s.readU64 (d + lDeadline) ∧
      (s.readU64 (d + lSoft)).toNat ≤ raised ∧
      Quote (terms s d) tokens debit.toNat ∧
      debit.toNat ≤ min raised hard - min raised hard / 20 ∧
      used.toNat = min (min raised hard) (debit.toNat + debit.toNat / 19) ∧
      used.toNat = debit.toNat + (treasuryCut used).toNat + (buybackCut used).toNat := by
  unfold LeanLaunch.Pump.book at run
  simp only [loadU64] at run
  obtain ⟨_, _, state, rest⟩ := bind_ok run
  unfold requireState loadU8 at state
  rw [(require_ok (load8_ok state)).2] at rest
  obtain ⟨_, s1, clock, rd⟩ := bind_ok rest
  obtain ⟨time, mem, -, -, sp, sp'⟩ := clockNow_ok stack clock
  have frame : Frame s s1 d 40 := by
    refine ⟨UInt64.le_iff_toNat_le.mp sp, sp', ?_⟩
    intro off h
    apply readU64_congr
    intro k hk
    apply mem
    simp only [UInt64.lt_iff_toNat_lt, UInt64.reduceToNat] at hk
    rw [add_toNat (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]
    omega
  have r : Room s1 d 96 := by
    have low := stack.1
    have high := stack.2
    have := frame.sp
    exact ⟨by omega, by omega, fits⟩
  have rd := load64_ok rd
  have rd := load64_ok rd
  have rd := load64_ok rd
  have rd := load64_ok rd
  have rd := load64_ok rd
  have rd := load64_ok rd
  rw [frame.word lRaised (by decide), frame.word lHard (by decide), frame.word lEnd (by decide),
    frame.word lDeadline (by decide), frame.word lSoft (by decide)] at rd
  obtain ⟨_, _, guard, rest⟩ := bind_ok rd
  obtain ⟨ready, same⟩ := require_ok guard
  rw [time] at ready
  simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le] at ready
  obtain ⟨⟨⟨endTime, deadline⟩, funded⟩, -⟩ := ready
  rw [same] at rest
  obtain ⟨spend, _, buyRun, limStep⟩ := bind_ok rest
  obtain ⟨quote, budget, -⟩ := purchase_ok r buyRun
  rw [frame.terms_eq] at quote
  rw [lesser] at budget
  obtain ⟨_, _, limitRun, finalStep⟩ := bind_ok limStep
  obtain ⟨gross, -, sameLim⟩ := checkedAdd64_ok limitRun
  rw [sameLim] at finalStep
  simp only [UInt64.toNat_div, UInt64.reduceToNat] at gross
  obtain ⟨_, _, checked, done⟩ := bind_ok finalStep
  rw [(require_ok checked).2] at done
  obtain ⟨used, count, result⟩ := store_book fits done
  dsimp only
  rw [count, result]
  have value := congrArg UInt64.toNat used
  rw [lesser, lesser, gross] at value
  refine ⟨endTime, deadline, UInt64.le_iff_toNat_le.mp funded, quote, budget, value, ?_⟩
  have booked := (booking budget).2.2.1
  rw [← value] at booked
  rw [Nat.add_assoc, (fee_split _).1]
  exact booked

/-- For any set of receipt amounts no larger in aggregate than the recorded
raise, the resulting allocation and refundable excess cover all their rounded
shares. The prerequisite on receipts is explicit, since this arithmetic
proof does not establish the history or uniqueness of those receipts. -/
theorem claims_le_of_book {s t : SvmState} {d debit : UInt64}
    (stack : StackOk 40 s) (above : 0x200001000 ≤ d.toNat) (fits : d.toNat + 656 < 2 ^ 64)
    (run : LeanLaunch.Pump.book d s = .ok debit t)
    (xs : List Nat) (positive : 0 < (s.readU64 (d + lRaised)).toNat)
    (total : xs.sum ≤ (s.readU64 (d + lRaised)).toNat) :
    let raised := (s.readU64 (d + lRaised)).toNat
    let used := t.readU64 (d + lUsed)
    let tokens := (t.readU64 (d + lPresale)).toNat
    let claims := (xs.map fun x => x * tokens / raised).sum
    let refunds := (xs.map fun x => x * (raised - used.toNat) / raised).sum
    claims ≤ tokens ∧ tokens ≤ (terms s d).real ∧ refunds ≤ raised - used.toNat ∧
      refunds + debit.toNat + (treasuryCut used).toNat + (buybackCut used).toNat ≤ raised := by
  obtain ⟨-, -, -, quote, budget, value, paid⟩ := book_ok stack above fits run
  obtain ⟨tokens, -, refunds, -⟩ := settlement xs positive total quote.available budget
  have cap := (booking budget).1
  rw [← value] at refunds cap
  dsimp only
  exact ⟨tokens, quote.available, refunds, by omega⟩

end LeanLaunch.Proofs.Pump
