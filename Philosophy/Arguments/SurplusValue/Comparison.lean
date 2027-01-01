module

public import Philosophy.Arguments.SurplusValue.Reconstruction

/-!
# Marx — Surplus value

Which inferences from profit to local surplus labour survive equalization of the rate of
profit?
-/

@[expose] public section
namespace Philosophy.Arguments.SurplusValue

namespace Comparison

open Reconstruction
inductive Rule | localSale | aggregateOnly | uniform deriving DecidableEq
open Rule
def batch (w e : Rat) : Batch Rat := ⟨27-w,2*w,2*w+e,1/2⟩
def book (w : Rat) : Book Rat := ⟨27-w,w,30,0⟩
theorem yarn (e : Rat) :
    equivalents (batch 3 e) (book 3) ↔ e = 6 := by
  rw [prices_iff]
  unfold book batch product power added
  grind
theorem entries (w e : Rat) :
    advanced (book w) = 27 ∧ net (book w) = 3 ∧
    others (batch w e) (book w) = e/2-3 := by
  have h := distribution (batch w e) (book w)
  unfold net cash advanced batch book excess at *
  grind

def pair (v : Rule) (stated : Bool) (w x y : Rat) :=
  0 < w ∧ w ≤ 27 ∧ 0 ≤ x ∧ 0 ≤ y ∧
  net (book 3) + net (book w) = x/2 + y/2 ∧
  (v = localSale → equivalents (batch 3 x) (book 3) ∧
    equivalents (batch w y) (book w)) ∧
  (v = uniform ∨ stated = true → x*w = y*3)
theorem shape (v : Rule) (b : Bool) (w x y : Rat) :
    pair v b w x y ↔ 0 < w ∧ w ≤ 27 ∧ 0 ≤ x ∧ 0 ≤ y ∧ x+y = 12 ∧
      (v = localSale → x=6) ∧ (v = uniform ∨ b = true → x*(w+3)=36) := by
  unfold pair
  rw [yarn,prices_iff,(entries _ 0).2.1,(entries _ 0).2.1]
  unfold batch book product power added
  grind
theorem transfer (v : Rule) (b : Bool) (w x y : Rat) (h : pair v b w x y) :
    x/2 + y/2 = 6 ∧ others (batch 3 x) (book 3) + others (batch w y) (book w) = 0 := by
  rw [(entries ..).2.2,(entries ..).2.2]
  have := (shape ..).mp h
  grind
theorem first (v : Rule) :
    (∀ x y, pair v false 6 x y → 0 < x) ↔ v ≠ aggregateOnly := by
  constructor
  · rintro h rfl
    have := h 0 12 (by rw [shape]; simp; grind)
    grind
  intro n x y h
  rw [shape] at h
  cases v <;> simp at * <;> grind
theorem available (v : Rule) :
    ∃ x y, pair v false 6 x y := by
  cases v
  · exact ⟨6,6,by rw [shape]; simp; grind⟩
  · exact ⟨0,12,by rw [shape]; simp; grind⟩
  · exact ⟨4,8,by rw [shape]; simp; grind⟩
theorem common (v : Rule) (x y : Rat) :
    pair v true 6 x y ↔ v ≠ localSale ∧ x = 4 ∧ y = 8 := by
  rw [shape]
  cases v <;> simp <;> grind
theorem matched (v : Rule) (x y : Rat) :
    pair v true 3 x y ↔ x = 6 ∧ y = 6 := by
  rw [shape]
  cases v <;> simp <;> grind

def five (v : Rule) (rate sale : Rat) :=
  5*(100*rate) = 110 ∧ sale = 70 + 100*rate ∧
  (v = localSale → 100*rate = 20)
theorem table (v : Rule) (rate sale : Rat) :
    five v rate sale ↔ v ≠ localSale ∧ 100*rate = 22 ∧ sale = 92 := by
  unfold five
  cases v <;> simp <;> grind
theorem realization (v : Rule) (h : v ≠ localSale) :
    five v (22/100) 92 ∧
    total id ([20,30,40,15,5] : List Rat) = 110 ∧
    total id ([70,81,91,55,15] : List Rat) + 110 =
      total id ([92,103,113,77,37] : List Rat) ∧
    (∀ r s, five v r s → s-70 ≠ 20) := by
  refine ⟨(table ..).mpr ⟨h,by grind,rfl⟩,?_,?_,?_⟩
  · simp [total]; grind
  · simp [total]; grind
  intro r s g
  rw [table] at g
  grind
theorem composition (k w K W rate profit : Rat)
    (hk : 0 < K) (hr : 0 < rate) (distributionRule : profit*K = rate*W*k) :
    profit = rate*w ↔ w*K = W*k := by
  constructor
  · intro e
    grind
  intro e
  grind

def shifts (cap x a b : Rat) :=
  pair aggregateOnly false 6 x (a+b) ∧
   0 ≤ a ∧ 0 ≤ b ∧ 6+a ≤ cap ∧ 6+b ≤ cap
theorem bound (cap : Rat) :
    (∀ x a b, shifts cap x a b → 0 < x) ↔ cap < 12 := by
  constructor
  · intro h
    by_cases k : cap < 12
    · exact k
    have := h 0 6 6 (by unfold shifts; rw [shape]; simp; grind)
    grind
  intro h x a b g
  unfold shifts at g
  rw [shape] at g
  grind
theorem not_exact :
    shifts 11 2 5 5 ∧ shifts 11 4 4 4 ∧ shifts 12 0 6 6 := by
  simp only [shifts,shape]
  grind

theorem alternatives (v : Rule) (b : Bool) (w x y : Rat) (h : pair v b w x y) :
    0 < x ∨ 0 < y := by
  have e := (shape ..).mp h
  by_cases g : 0 < x
  · exact .inl g
  exact .inr (by grind)
theorem unseen :
    ¬((∀ x y, pair aggregateOnly false 6 x y → 0 < x) ∨
       (∀ x y, pair aggregateOnly false 6 x y → 0 < y)) := by
  rintro (h|h)
  · exact (first _).mp h rfl
  have := h 12 0 (by rw [shape]; simp; grind)
  grind

end Comparison

end Philosophy.Arguments.SurplusValue
end
