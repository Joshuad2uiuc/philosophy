module

public import Std

/-!
# Marx — Surplus value

Does a profitable sale of yarn show that the spinner worked longer than the time needed to
reproduce the value of a day’s labour-power?
-/

@[expose] public section
namespace Philosophy.Arguments.SurplusValue

/-!
Capital I, chapters 5–9 and 19. Monetary representation of value,
a reproduction standard and productive hours are independent inputs.
A second transaction form leaves production under the producer's control.
-/
namespace Reconstruction
open Lean.Grind Std
variable {R X : Type} [Field R]

/-- A finite journal. Each trade moves an article and a money payment
in opposite directions. Values are compared at a common valuation. -/
structure Deal (R : Type) where
  article : R
  price : R

def total (f : X → R) : List X → R
  | [] => 0
  | x :: xs => f x + total f xs

def seller (d : Deal R) := d.price - d.article
def buyer (d : Deal R) := d.article - d.price

theorem circulation (ds : List (Deal R)) : total seller ds + total buyer ds = 0 := by
  induction ds with
  | nil => simp only [total]; grind
  | cons d ds ih =>
    rw [total, total]
    unfold seller buyer at *
    grind

/-- Only the value of means used up in this batch is entered.
Both time inputs are hours of socially validated abstract labour. -/
structure Batch (R : Type) where
  means : R
  necessary : R
  worked : R
  rate : R

def power (b : Batch R) := b.rate * b.necessary
def added (b : Batch R) := b.rate * b.worked
def product (b : Batch R) := b.means + added b
def excess (b : Batch R) := b.worked - b.necessary

/-- Inputs paid, daily wage, receipts and unsold stock valued at the
same standard. A completed circuit has stock zero. -/
structure Book (R : Type) where
  inputs : R
  wage : R
  receipts : R
  stock : R

def advanced (a : Book R) := a.inputs + a.wage
def cash (a : Book R) := a.receipts - advanced a
def net (a : Book R) := cash a + a.stock

def trades (b : Batch R) (a : Book R) : List (Deal R) :=
  [⟨b.means, a.inputs⟩, ⟨power b, a.wage⟩, ⟨product b - a.stock, a.receipts⟩]

def equivalents (b : Batch R) (a : Book R) :=
  ∀ d ∈ trades b a, d.price = d.article

theorem prices_iff (b : Batch R) (a : Book R) :
    equivalents b a ↔
    a.inputs = b.means ∧ a.wage = power b ∧ a.receipts = product b - a.stock := by
  simp [equivalents, trades]

/-- Net change due to prices for the suppliers, worker and yarn buyer.
The buyer pays for the sold portion only. -/
def others (b : Batch R) (a : Book R) :=
  seller ⟨b.means, a.inputs⟩ + seller ⟨power b, a.wage⟩ +
  buyer ⟨product b - a.stock, a.receipts⟩

theorem distribution (b : Batch R) (a : Book R) :
    net a + others b a = b.rate * excess b := by
  unfold net cash advanced others seller buyer product power added excess
  grind

/-- No assumption of fair prices is needed for cancellation of
transfers. Distinct batches may have different conversion rates. -/
theorem aggregate (xs : List (Batch R × Book R)) :
    total (fun x => net x.2) xs + total (fun x => others x.1 x.2) xs =
      total (fun x => x.1.rate * excess x.1) xs := by
  induction xs with
  | nil => simp only [total]; grind
  | cons x xs ih =>
    rw [total, total, total]
    have step := distribution x.1 x.2
    grind

theorem prices_suffice (b : Batch R) (a : Book R) (eq : equivalents b a) :
    others b a = 0 := by
  obtain ⟨means, wage, sale⟩ := (prices_iff b a).mp eq
  unfold others seller buyer
  rw [means, wage, sale]
  grind

theorem value_gain (b : Batch R) (a : Book R) (eq : equivalents b a) :
    net a = b.rate * excess b := by
  have h := distribution b a
  rw [prices_suffice b a eq] at h
  grind

/-- Chapter 9's rate equality, cross-multiplied. Reading as ratios
also requires positive necessary time and positive variable capital. -/
theorem rate_identity (b : Batch R) (a : Book R) (eq : equivalents b a) :
    net a * b.necessary = a.wage * excess b := by
  rw [value_gain b a eq, ((prices_iff b a).mp eq).2.1]
  unfold power
  grind

/-- Chapter 8 allows a change in the value of cotton. Each exchange
can meet the valuation at its own date. The purchased means cost
`early` then and transfer `b.means` now. -/
def datedPrices (early : R) (b : Batch R) (a : Book R) :=
  a.inputs = early ∧ a.wage = power b ∧ a.receipts = product b - a.stock

theorem dated_split (early : R) (b : Batch R) (a : Book R)
    (eq : datedPrices early b a) :
    net a = b.rate * excess b + (b.means - early) := by
  obtain ⟨paid, wage, sale⟩ := eq
  unfold net cash advanced
  rw [paid, wage, sale]
  unfold product power added excess
  grind

/-- The increase over the historical outlay tracks the entire value
of excess labour exactly when the means retain their aggregate value. -/
theorem stable_iff (early : R) (b : Batch R) (a : Book R)
    (eq : datedPrices early b a) :
    net a = b.rate * excess b ↔ b.means = early := by
  rw [dated_split early b a eq]
  grind

/-- Paying for the entire new value instead of for the day's capacity. -/
def paysWork (b : Batch R) (a : Book R) :=
  a.inputs = b.means ∧ a.wage = added b ∧ a.receipts = product b - a.stock

theorem no_gain_for_work (b : Batch R) (a : Book R) (h : paysWork b a) : net a = 0 := by
  obtain ⟨means, wage, sale⟩ := h
  unfold net cash advanced
  rw [means, wage, sale]
  unfold product
  grind

/-- The producer borrows the means, sells the product, repays the
principal and interest, and buys the reproduction basket. -/
def afterLoan (b : Batch R) (interest : R) :=
  product b - (b.means + interest) - power b

theorem loan_split (b : Batch R) (interest : R) :
    afterLoan b interest + interest = b.rate * excess b := by
  unfold afterLoan product power added excess
  grind

section Order
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def feasible (b : Batch R) (a : Book R) :=
  0 < b.rate ∧ 0 < b.necessary ∧ 0 ≤ b.worked ∧ 0 ≤ b.means ∧
  0 ≤ a.stock ∧ a.stock ≤ product b ∧ 0 ≤ a.inputs ∧ 0 ≤ a.wage ∧ 0 ≤ a.receipts

theorem surplus_iff (b : Batch R) (a : Book R) (rate : 0 < b.rate)
    (eq : equivalents b a) : 0 < net a ↔ b.necessary < b.worked := by
  rw [value_gain b a eq, excess]
  constructor
  · intro pos
    apply Classical.byContradiction
    intro notExtra
    have le := LinearOrder.le_of_not_lt notExtra
    have inv := OrderedRing.mul_nonneg (le_of_lt rate) (OrderedAdd.sub_nonneg_iff.mpr le)
    grind
  · exact fun more => OrderedRing.mul_pos rate (OrderedAdd.sub_pos_iff.mpr more)

theorem money_iff (b : Batch R) (a : Book R) (eq : equivalents b a) :
    0 < cash a ↔ a.stock < b.rate * excess b := by
  rw [← value_gain b a eq]
  unfold net
  grind

theorem completed_circuit (b : Batch R) (a : Book R) (ok : feasible b a)
    (eq : equivalents b a) (sold : a.stock = 0) :
    (0 < cash a ↔ b.necessary < b.worked) ∧
    (0 < cash a → ¬ paysWork b a) := by
  have closes : net a = cash a := by unfold net; rw [sold]; grind
  refine ⟨by rw [← closes, surplus_iff b a ok.1 eq], ?_⟩
  intro gain full
  have zero := no_gain_for_work b a full
  rw [closes] at zero
  exact Preorder.ne_of_gt gain zero

/-- Conditions for a positive interest payment without eating into
the producer's reproduction basket. The loan itself is not valued as
an at-par purchase of labour-power. -/
theorem credit_iff (b : Batch R) (rate : 0 < b.rate) :
    (∃ interest, 0 < interest ∧ 0 ≤ afterLoan b interest) ↔
      b.necessary < b.worked := by
  constructor
  · rintro ⟨i, pos, enough⟩
    have split := loan_split b i
    apply Classical.byContradiction
    intro notExtra
    have le := LinearOrder.le_of_not_lt notExtra
    have nonneg := OrderedRing.mul_nonneg (le_of_lt rate) (OrderedAdd.sub_nonneg_iff.mpr le)
    unfold excess at split
    grind
  · intro extra
    have gain := OrderedRing.mul_pos rate (OrderedAdd.sub_pos_iff.mpr extra)
    refine ⟨b.rate * excess b, gain, ?_⟩
    have split := loan_split b (b.rate * excess b)
    grind

/-- A cash increment at arbitrary prices need not signal any extra work.
At most necessary labour implies a compensating loss elsewhere. -/
theorem transfer_needed (b : Batch R) (a : Book R) (ok : feasible b a)
    (short : b.worked ≤ b.necessary) (gain : 0 < cash a) : others b a < 0 := by
  have split := distribution b a
  have nonneg := OrderedRing.mul_nonneg (le_of_lt ok.1) (OrderedAdd.sub_nonneg_iff.mpr short)
  have stock := ok.2.2.2.2.1
  unfold net excess at split
  grind

/-- A competing valuation of the purchased means, assigning the producer
only the necessary hours. It preserves the total product value. -/
def alternative (b : Batch R) : Batch R :=
  { b with means := b.means + b.rate * excess b, worked := b.necessary }

/-- Even the complete money journal and the product value need not
identify the source of the increment. Independently knowing the
input values or hours can exclude the second account. -/
theorem same_book (b : Batch R) (a : Book R) (ok : feasible b a)
    (eq : equivalents b a) (gain : 0 < cash a) :
    let d := alternative b
    feasible d a ∧ product d = product b ∧ d.worked = d.necessary ∧
      a.wage = power d ∧ a.receipts = product d - a.stock ∧
      a.inputs < d.means ∧ others d a = -net a ∧ ¬ equivalents d a := by
  have val : product (alternative b) = product b := by
    simp only [alternative, product, added, excess]
    grind
  have extra : 0 < b.rate * excess b := by
    have stock := ok.2.2.2.2.1
    have worth := value_gain b a eq
    unfold net at worth
    grind
  have possible : feasible (alternative b) a := by
    unfold feasible
    rw [val]
    simp only [alternative]
    unfold feasible at ok
    grind
  obtain ⟨means, wage, sale⟩ := (prices_iff b a).mp eq
  have cheap : a.inputs < (alternative b).means := by
    simp only [alternative]
    grind
  have debit := distribution (alternative b) a
  have none : excess (alternative b) = 0 := by
    simp only [alternative, excess]
    grind
  rw [none] at debit
  refine ⟨possible, val, rfl, wage, ?_, cheap, ?_, ?_⟩
  · rw [val, sale]
  · grind
  · intro fair
    exact Preorder.ne_of_lt cheap (((prices_iff _ _).mp fair).1)

end Order

/-! Marx's yarn example. Cotton plus spindle wear doubles with the
material processed, while the price of one day's labour-power stays 3. -/
def shortDay : Batch Rat := ⟨10 + 2, 6, 6, 1 / 2⟩
def longDay : Batch Rat := ⟨20 + 4, 6, 12, 1 / 2⟩
def shortBook : Book Rat := ⟨12, 3, 15, 0⟩
def longBook : Book Rat := ⟨24, 3, 30, 0⟩

theorem yarn :
    feasible shortDay shortBook ∧ equivalents shortDay shortBook ∧ cash shortBook = 0 ∧
    feasible longDay longBook ∧ equivalents longDay longBook ∧
    advanced longBook = 27 ∧ product longDay = 30 ∧ cash longBook = 3 ∧
    longBook.wage = 3 ∧ added longDay = 6 ∧ ¬ paysWork longDay longBook := by
  rw [prices_iff, prices_iff]
  simp only [feasible, paysWork, shortDay, shortBook, longDay, longBook,
    cash, advanced, product, power, added]
  grind

theorem unsold :
    let a : Book Rat := ⟨24, 3, 26, 4⟩
    feasible longDay a ∧ equivalents longDay a ∧ net a = 3 ∧ cash a = -1 := by
  dsimp only
  rw [prices_iff]
  simp only [feasible, longDay, net, cash, advanced, product, power, added]
  grind

theorem cheap_purchase :
    let a : Book Rat := ⟨11, 3, 15, 0⟩
    feasible shortDay a ∧ ¬ equivalents shortDay a ∧
    cash a = 1 ∧ others shortDay a = -1 ∧ excess shortDay = 0 := by
  dsimp only
  rw [prices_iff]
  simp only [feasible, shortDay, cash, advanced, product, power, added,
    excess, others, buyer, seller]
  grind

/-- Ten pounds of cotton bought at sixpence a pound and later worth
a shilling a pound. Wear remains two shillings. All six hours of
spinning only replace the three-shilling value of the day's capacity. -/
theorem cotton_rise :
    let a : Book Rat := ⟨5 + 2, 3, 15, 0⟩
    feasible shortDay a ∧ datedPrices 7 shortDay a ∧ ¬ equivalents shortDay a ∧
    excess shortDay = 0 ∧ cash a = 5 := by
  dsimp only
  rw [prices_iff]
  simp only [feasible, datedPrices, shortDay, cash, advanced, product, power, added, excess]
  grind

theorem credit_example :
    afterLoan longDay 2 = 1 ∧ afterLoan longDay 3 = 0 ∧ afterLoan longDay 4 < 0 := by
  simp only [longDay, afterLoan, product, added, power]
  grind

end Reconstruction

end Philosophy.Arguments.SurplusValue
end
