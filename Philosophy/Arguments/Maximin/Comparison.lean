module

public import Philosophy.Arguments.Maximin.Reconstruction

/-!
# Rawls — Maximin in the original position

Does the first institution improve strictly on the second under the specified protection of the
least advantaged?
-/

@[expose] public section
namespace Philosophy.Arguments.Maximin

namespace Comparison

open Reconstruction
variable {P S : Type}
def totals (u : S → Plan P) (xs : List S) : Plan P :=
  fun i => sum (fun s => u s i) xs
def lowTotal (u : S → Plan P) (who : S → P) (xs : List S) :=
  sum (fun s => u s (who s)) xs
theorem bound (u : S → Plan P) (who : S → P) (l : ∀ s, Worst (u s) (who s))
    (xs : List S) (i : P) :
    lowTotal u who xs ≤ totals u xs i ∧
    (lowTotal u who xs = totals u xs i ↔ ∀ s ∈ xs, Worst (u s) i) := by
  induction xs with
  | nil => simp [lowTotal,totals,sum]
  | cons s xs ih =>
    have a := l s i
    have b := ih.1
    change u s (who s) + lowTotal u who xs ≤ u s i + totals u xs i ∧
      (u s (who s) + lowTotal u who xs = u s i + totals u xs i ↔ _)
    simp only [List.forall_mem_cons]
    refine ⟨by omega,?_,?_⟩
    · intro h
      have eq : u s (who s) = u s i := by omega
      exact ⟨fun j => eq ▸ l s j,ih.2.mp (by omega)⟩
    rintro ⟨h,t⟩
    have := h (who s)
    rw [ih.2.mpr t]; omega
theorem same_floor (u : S → Plan P) (who : S → P) (l : ∀ s, Worst (u s) (who s))
    (xs : List S) (i : P) (h : Worst (totals u xs) i) :
    lowTotal u who xs = totals u xs i ↔ ∃ j, ∀ s ∈ xs, Worst (u s) j := by
  constructor
  · exact fun e => ⟨i,(bound u who l xs i).2.mp e⟩
  rintro ⟨j,g⟩
  have a := (bound u who l xs j).2.mpr g
  have b := (bound u who l xs i).1
  have := h j
  omega

inductive View | bottom | prospects | realized deriving DecidableEq
open View
abbrev Coin := Plan Bool × Plan Bool
def floor (p : Plan Bool) := min (p false) (p true)
def prospectsOf (x : Coin) : Plan Bool := fun i => x.1 i + x.2 i
def score (v : View) (u : Coin) :=
  match v with
  | bottom => 2 * min (floor u.1) (floor u.2)
  | prospects => floor (prospectsOf u)
  | realized => floor u.1 + floor u.2
def prefers (v : View) (u w : Coin) := score v w < score v u
def fixed (a b : Nat) : Coin := (package a b,package a b)
def swap (a b : Nat) : Coin := (package a b,package b a)
def shared (a b : Nat) : Coin := (package a a,package b b)

theorem from_original (u w : Coin) :
    Maximin (prospectsOf u) (prospectsOf w) ↔ score prospects w ≤ score prospects u := by
  have worst (p : Plan Bool) : ∃ i, Worst p i ∧ p i = floor p := by
    by_cases h : p false ≤ p true
    · exact ⟨false,fun i => by cases i <;> omega,by unfold floor; omega⟩
    exact ⟨true,fun i => by cases i <;> omega,by unfold floor; omega⟩
  obtain ⟨i,a,b⟩ := worst (prospectsOf u)
  obtain ⟨j,c,d⟩ := worst (prospectsOf w)
  rw [minima a c,b,d]
  rfl

theorem benchmark (v : View) (a b : Nat) :
    score v (fixed a b) = 2 * min a b ∧
    score v (swap a b) = (if v = prospects then a+b else 2 * min a b) ∧
    score v (shared a b) = (if v = bottom then 2 * min a b else a+b) := by
  cases v <;> simp [score,fixed,swap,shared,floor,prospectsOf,package] <;> omega

theorem stable (v : View) : prefers v (fixed 6 6) (fixed 1 15) ∧
    ¬prefers v (fixed 1 15) (fixed 6 6) := by
  simp [prefers,(benchmark v 6 6).1,(benchmark v 1 15).1]
theorem reversal (v : View) :
    (prefers v (swap 1 15) (fixed 6 6) ↔ v = prospects) ∧
    (prefers v (fixed 6 6) (swap 1 15) ↔ v ≠ prospects) := by
  cases v <;> unfold prefers <;> decide
theorem public_risk (v : View) :
    prefers v (shared 1 15) (fixed 6 6) ↔ v ≠ bottom := by
  cases v <;> unfold prefers <;> decide
theorem new_draw (v : View) :
    prefers v (swap 1 15) (fixed 1 15) ↔ v = prospects := by
  cases v <;> unfold prefers <;> decide
theorem correlation (v : View) :
    prefers v (shared 1 15) (swap 1 15) ↔ v = realized := by
  cases v <;> unfold prefers <;> decide
theorem price (u : Coin) :
    score bottom u ≤ score realized u ∧ score realized u ≤ score prospects u ∧
    (score bottom u = score realized u ↔ floor u.1 = floor u.2) ∧
    (score realized u = score prospects u ↔
      (u.1 false ≤ u.1 true ∧ u.2 false ≤ u.2 true) ∨
      (u.1 true ≤ u.1 false ∧ u.2 true ≤ u.2 false)) := by
  simp only [score,prospectsOf,floor]; omega

def ordered (u : S → Plan P) :=
  ∀ i j s t, u s j < u s i → u t j ≤ u t i
theorem consistent (u : S → Plan P) (h : ordered u) (xs : List S) (a : P)
    (w : Worst (totals u xs) a) : ∀ s ∈ xs, Worst (u s) a := by
  intro s m b
  apply Nat.le_of_not_gt
  intro rev
  have aux : ∀ ys : List S, totals u ys b ≤ totals u ys a ∧
      (s ∈ ys → totals u ys b < totals u ys a) := by
    intro ys
    induction ys with
    | nil => simp [totals,sum]
    | cons y ys ih =>
      have hb := h a b s y rev
      change u y b + totals u ys b ≤ u y a + totals u ys a ∧
        (s ∈ y :: ys → u y b + totals u ys b < u y a + totals u ys a)
      refine ⟨by omega,?_⟩
      intro e
      rcases List.mem_cons.mp e with rfl|k
      · omega
      have := ih.2 k
      omega
  exact Nat.not_lt_of_ge (w b) ((aux xs).2 m)
inductive Person | A | B | C
open Person
def three (s : Bool) : Plan Person
  | A => if s then 3 else 1
  | B => if s then 8 else 4
  | C => if s then 4 else 8
theorem upper_switch :
    ¬ordered three ∧
    (∀ b, Worst (three b) A) ∧
    Worst (totals three [false,true]) A ∧
    lowTotal three (fun _ => A) [false,true] = totals three [false,true] A := by
  refine ⟨fun h => ?_,?_,?_,rfl⟩
  · exact Nat.not_le_of_gt (show 4 < 8 by decide) (h C B false true (by decide))
  · intro b i
    cases b <;> cases i <;> decide
  intro i
  cases i <;> decide

end Comparison

end Philosophy.Arguments.Maximin
end
