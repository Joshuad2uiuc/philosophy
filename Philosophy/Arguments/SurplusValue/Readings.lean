module

public import Philosophy.Arguments.SurplusValue.Reconstruction

/-!
# Marx — Surplus value

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.SurplusValue

/-!
## Alternative premises

Do complete books for both supplier and spinner locate the source of a three-shilling gain?
-/

namespace Alternatives
open Reconstruction Lean.Grind Std
variable {R : Type} [Field R]

def closed (u d : Batch R) (a b : Book R) :=
  a.stock = 0 ∧ b.stock = 0 ∧ a.inputs = u.means ∧
  a.wage = power u ∧ b.wage = power d ∧ b.receipts = product d ∧
  a.receipts = b.inputs ∧ product u = d.means

theorem split (u d : Batch R) (a b : Book R) (link : closed u d a b) :
    cash a = u.rate * excess u - (d.means - b.inputs) ∧
    cash b = d.rate * excess d + (d.means - b.inputs) ∧
    cash a + cash b = u.rate * excess u + d.rate * excess d := by
  obtain ⟨_,_,i,w,v,s,p,h⟩ := link
  unfold cash advanced
  rw [i,w,v,s,p]
  simp only [product, power, added, excess] at h ⊢
  grind

section Ordered
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem aggregate_gain (u d : Batch R) (a b : Book R) (link : closed u d a b)
    (up : feasible u a) (down : feasible d b) (gain : 0 < cash a + cash b) :
    u.necessary < u.worked ∨ d.necessary < d.worked := by
  rw [(split u d a b link).2.2] at gain
  by_cases h : u.necessary < u.worked
  · exact Or.inl h
  right
  apply Classical.byContradiction
  intro k
  have one := OrderedRing.mul_nonneg (le_of_lt up.1)
    (OrderedAdd.sub_nonneg_iff.mpr (LinearOrder.le_of_not_lt h))
  have two := OrderedRing.mul_nonneg (le_of_lt down.1)
    (OrderedAdd.sub_nonneg_iff.mpr (LinearOrder.le_of_not_lt k))
  unfold excess at gain
  grind

theorem direct_test (u d : Batch R) (a b : Book R) (link : closed u d a b)
    (down : feasible d b) :
    d.necessary < d.worked ↔ d.means - b.inputs < cash b := by
  rw [(split u d a b link).2.1]
  constructor
  · intro h
    have pos := OrderedRing.mul_pos down.1 (OrderedAdd.sub_pos_iff.mpr h)
    unfold excess
    grind
  · intro h
    apply Classical.byContradiction
    intro k
    have bound := OrderedRing.mul_nonneg (le_of_lt down.1)
      (OrderedAdd.sub_nonneg_iff.mpr (LinearOrder.le_of_not_lt k))
    unfold excess at h
    grind
end Ordered

def supplyBook : Book Rat := ⟨21,3,24,0⟩
def supplier (q : Rat) : Batch Rat := ⟨21,6,6+2*q,1/2⟩
def spinner (q : Rat) : Batch Rat := ⟨24+q,6,12-2*q,1/2⟩

theorem allocate (q : Rat) (lo : 0 ≤ q) (hi : q ≤ 3) :
    closed (supplier q) (spinner q) supplyBook longBook ∧
    feasible (supplier q) supplyBook ∧ feasible (spinner q) longBook ∧
    cash supplyBook = 0 ∧ cash longBook = 3 ∧
    (supplier q).worked + (spinner q).worked = 18 ∧
    (supplier q).rate * excess (supplier q) = q ∧
    (spinner q).rate * excess (spinner q) = 3-q := by
  simp only [closed, feasible, supplier, spinner, supplyBook, longBook,
    cash, advanced, excess, product, added, power]
  grind

end Alternatives

/-!
## Boundary case

Can identical clock time and output tell us how much labour counts toward surplus?
-/

namespace Boundary
open Lean.Grind Std
open Reconstruction
-- One unit of output is the short day's yarn. All examples last six
-- clock hours. Effective intensity is measured relative to the social norm.
structure Shift where
  intensity : Rat
  productivity : Rat
  basket : Rat

def lots (s : Shift) := s.intensity * s.productivity
def batch (s : Shift) : Batch Rat :=
  ⟨12 * lots s, 6 * s.basket, 6 * s.intensity, 1/2⟩
def ledger (s : Shift) : Book Rat :=
  ⟨12 * lots s, 3 * s.basket, 12 * lots s + 3 * s.intensity, 0⟩
def valid (s : Shift) :=
  0 < s.intensity ∧ 0 < s.productivity ∧ 0 < s.basket

theorem values (s : Shift) :
    equivalents (batch s) (ledger s) ∧ cash (ledger s) = 3 * (s.intensity - s.basket) := by
  rw [prices_iff]
  simp only [ledger,batch,cash,advanced,power,product,added]
  grind

theorem return_case (s : Shift) (h : valid s) :
    feasible (batch s) (ledger s) ∧
    (0 < cash (ledger s) ↔ s.basket < s.intensity) ∧
    (0 < cash (ledger s) → ¬ paysWork (batch s) (ledger s)) := by
  obtain ⟨hi,hp,hb⟩ := h
  have out : 0 < lots s := Lean.Grind.OrderedRing.mul_pos hi hp
  have ok : feasible (batch s) (ledger s) := by
    simp only [feasible,ledger,batch,product,added]
    grind
  have done := completed_circuit _ _ ok (values s).1 rfl
  exact ⟨ok,by rw [done.1]; simp only [batch]; grind, done.2⟩

def rapid (u : Rat) : Shift := ⟨1,u,1⟩
def intense (u : Rat) : Shift := ⟨u,1,1⟩
theorem output (u : Rat) :
    lots (rapid u) = lots (intense u) ∧
    (ledger (rapid u)).inputs = (ledger (intense u)).inputs ∧
    (ledger (rapid u)).wage = (ledger (intense u)).wage ∧
    cash (ledger (rapid u)) = 0 ∧ cash (ledger (intense u)) = 3 * (u - 1) := by
  rw [(values _).2, (values _).2]
  simp only [lots,rapid,intense,ledger]
  grind
-- raw is actual exertion per clock shift, norm is standard exertion.
-- technical counts lots per unit of raw exertion.
def represents (s : Shift) (raw norm technical : Rat) :=
  0 < norm ∧ raw = s.intensity * norm ∧ s.productivity = norm * technical

theorem norm_test (s : Shift) (raw norm technical : Rat)
    (ok : valid s) (h : represents s raw norm technical) :
    lots s = raw * technical ∧
    (0 < cash (ledger s) ↔ s.basket * norm < raw) := by
  obtain ⟨positive,rfl,hp⟩ := h
  rw [(return_case s ok).2.1]
  have eq : lots s = s.intensity * norm * technical := by
    rw [lots,hp]
    grind
  refine ⟨eq,?_,?_⟩
  · intro bigger
    have inc := Lean.Grind.OrderedRing.mul_pos
      (Lean.Grind.OrderedAdd.sub_pos_iff.mpr bigger) positive
    grind
  · intro more
    apply Classical.byContradiction
    intro no
    have le := LinearOrder.le_of_not_lt no
    have small := Lean.Grind.OrderedRing.mul_nonneg
      (Lean.Grind.OrderedAdd.sub_nonneg_iff.mpr le) (le_of_lt positive)
    grind

def raised : Shift := ⟨2,1,2⟩

theorem controls :
    represents (rapid 2) 1 1 2 ∧ represents (intense 2) 2 1 1 ∧
    represents (rapid 2) 2 2 1 ∧ represents raised 2 1 1 ∧
    valid (rapid 2) ∧ valid (intense 2) ∧ valid raised ∧
    lots raised = lots (rapid 2) ∧
    cash (ledger (rapid 2)) = 0 ∧ cash (ledger (intense 2)) = 3 ∧
    cash (ledger raised) = 0 := by
  simp only [represents,rapid,intense,raised,valid,ledger,lots,cash,advanced]
  grind

theorem calibrated :
    batch (rapid 1) = shortDay ∧ ledger (rapid 1) = shortBook ∧
    batch (intense 2) = longDay ∧ ledger (intense 2) = longBook := by
  simp only [rapid,intense,shortDay,longDay,shortBook,longBook,batch,ledger,lots]
  grind

theorem same_payments :
    feasible (batch (rapid 2)) longBook ∧
    ¬ equivalents (batch (rapid 2)) longBook ∧
    (batch (rapid 2)).worked = (batch (rapid 2)).necessary ∧
    others (batch (rapid 2)) longBook = -3 ∧
    equivalents (batch (intense 2)) longBook ∧ cash longBook = 3 := by
  rw [prices_iff, prices_iff]
  simp only [feasible,rapid,intense,longBook,batch,lots,product,added,power,
    others,seller,buyer,cash,advanced]
  grind
-- Separate clock-rate translation for Marx's chapter 12 illustration.
def offer (pence : Rat) : Book Rat := ⟨12,5,24*pence/12,0⟩
def localValue : Batch Rat := ⟨12,10,12,1/2⟩
def enhanced : Batch Rat := ⟨12,15/2,12,2/3⟩

theorem pioneer :
    (offer 9).receipts < (offer 10).receipts ∧
    (offer 10).receipts < (offer 12).receipts ∧
    cash (offer 10) = 3 ∧ cash (offer 9) = 1 ∧
    equivalents localValue (offer 9) ∧
    feasible enhanced (offer 10) ∧ equivalents enhanced (offer 10) ∧
    added enhanced = 8 ∧ added localValue = 6 ∧
    others localValue (offer 10) = -2 ∧ others enhanced (offer 10) = 0 := by
  rw [prices_iff,prices_iff]
  simp only [offer,localValue,enhanced,feasible,power,product,added,cash,advanced,
    others,buyer,seller]
  grind

theorem no_double_count (b : Batch Rat) (paid : power b = 5)
    (used : b.means = 12) :
    others b (offer 10) = added b - 8 ∧
    (others b (offer 10) = -2 ↔ added b = 6) := by
  unfold others
  rw [paid,product,used]
  simp only [offer,seller,buyer]
  grind
end Boundary

/-!
## Related arguments

If the final hour’s sales equal the entire profit, what is lost by shortening the working day?
-/

namespace Exchange
open Lean.Grind Std Reconstruction

-- Hours are ordinary hours. The scale of money changes between the two illustrations.
structure Mill where
  meansPerHour : Rat
  rate : Rat
  necessary : Rat

def regular (m : Mill) : Prop := 0 ≤ m.meansPerHour ∧ 0 < m.rate ∧ 0 < m.necessary
def output (m : Mill) (h : Rat) := (m.meansPerHour + m.rate) * h
def batch (m : Mill) (h : Rat) : Batch Rat := ⟨m.meansPerHour * h,m.necessary,h,m.rate⟩
def day (m : Mill) (h : Rat) : Book Rat :=
  ⟨m.meansPerHour*h,m.rate*m.necessary,output m h,0⟩

theorem values (m : Mill) (h : Rat) :
    equivalents (batch m h) (day m h) ∧ cash (day m h) = m.rate * (h - m.necessary) := by
  rw [prices_iff]
  simp only [batch,day,power,output,product,added,cash,advanced]
  grind

theorem return_day (m : Mill) (h : Rat) (reg : regular m) (time : 0 ≤ h) :
    feasible (batch m h) (day m h) ∧
    (0 < cash (day m h) ↔ m.necessary < h) ∧
    (0 < cash (day m h) → ¬ paysWork (batch m h) (day m h)) := by
  obtain ⟨a,b,c⟩ := reg
  have means := OrderedRing.mul_nonneg a time
  have wage := OrderedRing.mul_pos b c
  have fresh := OrderedRing.mul_nonneg (le_of_lt b) time
  have ok : feasible (batch m h) (day m h) := by
    simp only [batch,day,feasible,output,product,added]
    grind
  exact ⟨ok,completed_circuit _ _ ok (values m h).1 rfl⟩

-- e hours yield goods whose selling price exactly equals the day's net gain.
def portion (m : Mill) (h e : Rat) := output m e = cash (day m h)

theorem division (m : Mill) (h e : Rat) (matchGain : portion m h e) :
    output m (h-e) = advanced (day m h) ∧
    cash (day m (h-e)) = m.meansPerHour * e := by
  unfold portion at matchGain
  simp only [output,cash,day,advanced] at *
  grind

theorem survives (m : Mill) (h e : Rat) (matchGain : portion m h e)
    (positive : 0 < m.meansPerHour) (cut : 0 < e) (reg : regular m) (time : e ≤ h) :
    m.necessary < h-e ∧ e < h-m.necessary := by
  have paid := OrderedRing.mul_pos positive cut
  rw [← (division m h e matchGain).2] at paid
  have shorter := (return_day m (h-e) reg (by grind)).2.1.mp paid
  grind

def spinner : Mill := ⟨2,1/2,6⟩
theorem yarn :
    regular spinner ∧ day spinner 12 = (⟨24,3,30,0⟩ : Book Rat) ∧
    day spinner 6 = (⟨12,3,15,0⟩ : Book Rat) ∧
    portion spinner 12 (6/5) ∧ cash (day spinner (12-6/5)) = 12/5 ∧
    cash (day spinner 6) = 0 ∧ cash (day spinner 12) = 3 := by
  simp only [day,spinner,regular,cash,advanced,portion,output]
  grind

-- Annual amounts per hour of the working day in units of £10,000.
-- Marx's hypothetical wage equals net profit.
def reply : Mill := ⟨19/23,4/23,23/4⟩
theorem reply_day :
    regular reply ∧ portion reply (23/2) 1 ∧
    output reply (23/2) = 23/2 ∧ advanced (day reply (23/2)) = 21/2 ∧
    cash (day reply (23/2)) = 1 ∧ cash (day reply (21/2)) = 19/23 ∧
    cash (day reply 10) = 17/23 ∧ cash (day reply 13) = 29/23 := by
  simp only [regular,reply,portion,output,day,cash,advanced]
  grind

-- The full book admits different answers to the question of how much
-- spending a shorter shift avoids. Keep the wage and unit receipts fixed.
def shorter (m : Mill) (h e saved : Rat) : Book Rat :=
  ⟨m.meansPerHour * h - saved,m.rate * m.necessary,output m (h-e),0⟩

theorem marginal (m : Mill) (h e saved : Rat) :
    cash (shorter m h e saved) = cash (day m h) - output m e + saved := by
  simp only [cash,advanced,shorter,day,output]
  grind

theorem senior (m : Mill) (h e saved : Rat) (p : portion m h e) :
    cash (shorter m h e saved) = 0 ↔ saved = 0 := by
  rw [marginal,p]
  grind

theorem same_before :
    shorter reply (23/2) 0 0 = day reply (23/2) ∧
    cash (shorter reply (23/2) 1 0) = 0 ∧
    cash (shorter reply (23/2) 1 (1/23)) = 1/23 ∧
    cash (shorter reply (23/2) 1 (19/23)) = 19/23 ∧
    cash (shorter reply (23/2) (3/2) (1/2)) = 0 := by
  simp only [shorter,reply,cash,day,advanced,output]
  grind

-- On the interpretation that the whole outlay is charged to the current
-- batch, only the proportional saving matches the original technology.
theorem consistent (m : Mill) (h e saved : Rat) :
    equivalents (batch m (h-e)) (shorter m h e saved) ↔ saved = m.meansPerHour * e := by
  rw [prices_iff]
  simp only [batch,power,product,shorter,output,added]
  grind

-- Suppose instead that all the means paid for actually transfer their
-- value to the shorter output. This changes the required receipt.
def loaded (m : Mill) (h e saved : Rat) : Batch Rat :=
  ⟨m.meansPerHour*h - saved,m.necessary,h-e,m.rate⟩

theorem recover (m : Mill) (h e saved : Rat) :
    product (loaded m h e saved) - (shorter m h e saved).receipts = m.meansPerHour*e - saved ∧
    others (loaded m h e saved) (shorter m h e saved) = m.meansPerHour*e - saved := by
  simp only [loaded,product,added,shorter,output,others,seller,buyer,power]
  grind

-- The retained input is a separate asset. Book.stock remains unsold yarn.
def change (m : Mill) (h e saved retained : Rat) :=
  cash (shorter m h e saved) + retained

theorem inventory (m : Mill) (h e saved retained : Rat) :
    change m h e saved retained = cash (day m (h-e)) ↔
    saved + retained = m.meansPerHour*e := by
  simp only [change,cash,shorter,day,advanced]
  grind

theorem restore (m : Mill) (h e saved retained : Rat) (reg : regular m) (time : e ≤ h)
    (kept : saved + retained = m.meansPerHour*e) :
    0 < change m h e saved retained ↔ m.necessary < h-e := by
  rw [(inventory _ _ _ _ _).2 kept]
  exact (return_day m (h-e) reg (by grind)).2.1

theorem three_ways :
    cash (shorter spinner 12 (6/5) 0) = 0 ∧
    change spinner 12 (6/5) 0 (12/5) = 12/5 ∧
    change spinner 12 (6/5) 0 0 = 0 ∧
    others (loaded spinner 12 (6/5) 0) (shorter spinner 12 (6/5) 0) = 12/5 ∧
    ¬ equivalents (batch spinner (12-6/5)) (shorter spinner 12 (6/5) 0) ∧
    6 < (12:Rat)-6/5 := by
  rw [consistent,(recover _ _ _ _).2]
  simp only [spinner,change,cash,shorter,advanced,output]
  grind

-- Senior's annual sales and profit alone do not specify Marx's hypothetical wage.
def accounts (m : Mill) :=
  m.meansPerHour + m.rate = 1 ∧ cash (day m (23/2)) = 1

theorem wage_test (m : Mill) (a : accounts m) :
    (0 < cash (day m 10) ↔ 3 * (day m 10).wage < 20) ∧
    cash (day m (21/2)) = m.meansPerHour := by
  simp only [accounts,cash,advanced,day,output] at a ⊢
  grind

def near : Mill := ⟨1/3,2/3,10⟩
def below : Mill := ⟨7/23,16/23,161/16⟩

theorem different_wages :
    regular near ∧ regular below ∧ accounts near ∧ accounts below ∧
    0 < cash (day near (21/2)) ∧ 0 < cash (day below (21/2)) ∧
    cash (day near 10) = 0 ∧ cash (day below 10) < 0 := by
  simp only [regular,accounts,near,below,day,cash,advanced,output]
  grind

-- One prepaid day followed by a shorter day on which buying less is allowed.
-- k is the current replacement price per old unit of usable stock.
def tomorrow (m : Mill) (t old k : Rat) : Book Rat :=
  ⟨k*(m.meansPerHour*t-old),m.rate*m.necessary,k*m.meansPerHour*t+m.rate*t,0⟩
def current (m : Mill) (t k : Rat) : Batch Rat := ⟨k*m.meansPerHour*t,m.necessary,t,m.rate⟩

theorem displace (m : Mill) (t old k : Rat) :
    cash (tomorrow m t old k) = m.rate*(t-m.necessary) + k*old ∧
    (equivalents (current m t k) (tomorrow m t old k) ↔ k*old = 0) := by
  rw [prices_iff]
  simp only [cash,tomorrow,current,advanced,added,power,product]
  grind

theorem two_days (m : Mill) (h e k : Rat) (p : portion m h e) :
    cash (shorter m h e 0) + cash (tomorrow m (h-e) (m.meansPerHour*e) k) =
      2 * cash (day m (h-e)) + (k-1) * (m.meansPerHour*e) := by
  have zero := (senior m h e 0 p).2 rfl
  rw [zero,(displace _ _ _ _).1,← (values _ _).2,(division _ _ _ p).2]
  grind

theorem cheaper :
    cash (tomorrow spinner (54/5) (12/5) (1/2)) = 18/5 ∧
    cash (tomorrow spinner (54/5) (12/5) 1) = 24/5 ∧
    cash (tomorrow spinner (54/5) (12/5) 2) = 36/5 ∧
    cash (tomorrow spinner (54/5) 0 1) = 12/5 := by
  simp only [cash,tomorrow,spinner,advanced]
  grind

-- Repeat identical short days at constant prices. No resale and no reduction
-- in purchases are allowed. Both balances start at zero.
def balances (m : Mill) (h e : Rat) : Nat → Rat × Rat
  | 0 => (0,0)
  | n+1 =>
    let last := balances m h e n
    (last.1 + cash (shorter m h e 0),
      last.2 + m.meansPerHour*h - m.meansPerHour*(h-e))

theorem binding (m : Mill) (h e : Rat) (p : portion m h e) (n : Nat) :
    (balances m h e n).1 = 0 ∧
    (balances m h e n).2 = (n : Rat) * cash (day m (h-e)) := by
  induction n with
  | zero => simp [balances]
  | succ n ih =>
    have nil := (senior m h e 0 p).2 rfl
    have saved := (division m h e p).2
    simp only [balances,ih.1,ih.2,nil,saved]
    grind

theorem inventory_ceiling (n : Nat) :
    (balances spinner 12 (6/5) n).2 ≤ 24 ↔ (n : Rat) ≤ 10 := by
  rw [(binding spinner _ _ yarn.2.2.2.1 n).2,yarn.2.2.2.2.1]
  grind

def percent (t : Rat) := 100 * cash (day reply t) / (day reply t).wage

theorem editions (t : Rat) :
    (percent t = 82 + 14/23 ↔ t = 21/2) ∧
    (excess (batch reply t) = 19/4 ↔ t = 21/2) ∧
    percent 10 = 73 + 21/23 ∧ excess (batch reply 10) = 17/4 ∧
    percent 13 = 126 + 2/23 ∧ excess (batch reply 13) = 29/4 := by
  simp only [percent,excess,batch,cash,day,reply,advanced,output]
  grind

-- Return to the source hours with no unused inputs, and test the
-- zero-material boundary at which the two periods can coincide.
theorem boundary :
    let m : Mill := ⟨0,1/2,6⟩
    regular m ∧ portion m 12 6 ∧ cash (day m 6) = 0 ∧
    output spinner (6/5) = cash (day spinner 12) ∧
    added (batch spinner (6/5)) = 3/5 ∧ added (batch spinner 6) = 3 := by
  simp only [regular,portion,cash,day,spinner,advanced,output,added,batch]
  grind

-- Senior's gross profit restores the half-unit depreciation allowance.
theorem gross (saved : Rat) :
    cash (shorter reply (23/2) (3/2) saved) + 1/2 = saved ∧
    (cash (shorter reply (23/2) (3/2) saved) > 0 ↔ saved > 1/2) := by
  simp only [cash,shorter,reply,advanced,output]
  grind

-- With constant physical output per hour, cross-multiplying by the two
-- positive durations measures the increase in cost per unit of yarn.
theorem dearer (m : Mill) (h t : Rat) (reg : regular m) (short : m.necessary < t)
    (cut : t < h) :
    advanced (day m h) * t < advanced (day m t) * h ∧ 0 < cash (day m t) := by
  have wage := OrderedRing.mul_pos reg.2.1 reg.2.2
  have gap := OrderedRing.mul_pos wage (OrderedAdd.sub_pos_iff.mpr cut)
  refine ⟨?_,(return_day m t reg (by have := reg.2.2; grind)).2.1.mpr short⟩
  simp only [day,advanced]
  grind

theorem cotton :
    (20:Rat)*(6/5)/12 = 2 ∧ (4:Rat)*(6/5)/12 = 2/5 ∧
    change spinner 12 (6/5) (2/5) 2 = cash (day spinner (12-6/5)) ∧
    change spinner 12 (6/5) 0 2 = 2 ∧
    change spinner 12 (6/5) 0 2 < cash (day spinner (12-6/5)) := by
  simp only [change,cash,day,shorter,spinner,advanced,output]
  grind
end Exchange

end Philosophy.Arguments.SurplusValue
end
