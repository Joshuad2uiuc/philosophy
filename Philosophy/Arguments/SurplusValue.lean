module

public import Philosophy.Arguments.SurplusValue.Readings
public import Philosophy.Arguments.SurplusValue.Comparison

/-!
# Marx — Surplus value

Distinguish the hours above the wage from hours beyond reproducing the normal basket. Identify
them only under an appropriate wage premise.
-/

@[expose] public section
namespace Philosophy.Arguments.SurplusValue

namespace Revision
open Comparison
open Reconstruction Comparison.Rule

def sale (paid : Rat) : Book Rat := ⟨24,paid,30,0⟩
def production (basket : Rat) : Batch Rat := ⟨24,2*basket,12,1/2⟩
def abovePay (paid : Rat) := 2 * net (sale paid)
def remaining (basket : Rat) := excess (production basket)

theorem split (paid basket : Rat) :
    product (production basket) = (sale paid).receipts ∧
    power (production basket) = basket ∧
    abovePay paid = remaining basket + 2*(basket-paid) ∧
    (equivalents (production basket) (sale paid) ↔ paid = basket) := by
  rw [prices_iff]
  unfold abovePay remaining sale production product added power net cash advanced excess
  grind

-- Two identical sectors with the given wage and realized gain.
def pool (x y : Rat) :=
  x/2+y/2 = net (sale (9/2)) + net (sale (9/2)) ∧
  x*(sale (9/2)).wage = y*(sale (9/2)).wage

theorem scaled (x y : Rat) (v : Rule) :
    pool x y ↔ pair v true 3 (2*x) (2*y) := by
  rw [Comparison.matched]
  unfold pool net cash advanced sale
  grind

theorem inherited :
    abovePay (9/2) = 3 ∧ pool 3 3 ∧ ∀ x y, pool x y → x = 3 := by
  refine ⟨?_,?_,?_⟩
  · unfold abovePay net cash advanced sale
    grind
  · rw [scaled _ _ uniform,Comparison.matched]
    grind
  · intro x y h
    rw [scaled _ _ uniform,Comparison.matched] at h
    grind

theorem probes :
    remaining (9/2) = 3 ∧ remaining 5 = 2 ∧ remaining 5 ≠ 3 ∧
    abovePay (9/2) = remaining 5 + 1 ∧
    equivalents (production (9/2)) (sale (9/2)) ∧
    ¬equivalents (production 5) (sale (9/2)) := by
  rw [(split ..).2.2.2,(split ..).2.2.2,inherited.1]
  unfold remaining excess production
  grind

theorem return_case (e : Rat) :
    (equivalents (batch 3 e) (book 3) ↔ e = 6) ∧
    batch 3 6 = production 3 ∧ book 3 = sale 3 ∧
    remaining 3 = abovePay 3 ∧ remaining 3 = 6 := by
  refine ⟨Comparison.yarn _,?_,?_,?_,?_⟩ <;>
    simp [batch,production,book,sale,abovePay,remaining,excess,net,cash,advanced] <;> grind

def restoreHours (a : Book Rat) (basket recorded : Rat) :=
  recorded - 2*(basket - a.wage)

theorem conversion (p b : Rat) :
    restoreHours (sale p) b (abovePay p) = remaining b ∧
    (abovePay p = remaining b ↔ p = b) := by
  have k := (split p b).2.2.1
  unfold restoreHours
  simp only [sale]
  grind

theorem conservative (a : Book Rat) (h : Rat) :
    restoreHours a a.wage h = h := by
  unfold restoreHours
  grind

theorem same_rules (v : Rule) (u : Bool) (w x y : Rat) :
    pair v u w (restoreHours (book 3) 3 x) (restoreHours (book w) w y) ↔
    pair v u w x y := by
  simp only [show restoreHours (book 3) 3 x = x from conservative (book 3) x,
    show restoreHours (book w) w y = y from conservative (book w) y]

theorem productivity :
    net (sale 3) = 3 ∧ abovePay 3 = 6 ∧ remaining (3/2) = 9 ∧
    power (production (3/2)) = 3/2 ∧
    ¬equivalents (production (3/2)) (sale 3) ∧
    (sale 3).wage = 2 * power (production (3/2)) := by
  rw [(split ..).2.2.2]
  unfold abovePay remaining net cash advanced sale excess power production
  grind

end Revision

end Philosophy.Arguments.SurplusValue
end
