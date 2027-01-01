module

public import Philosophy.Arguments.MereAddition.Reconstruction

/-!
# Parfit — Mere addition and the repugnant conclusion

When are we entitled to the strict improvement of Divided B over A+ that the last inference
requires?
-/

@[expose] public section
namespace Philosophy.Arguments.MereAddition

namespace Comparison
open Reconstruction
structure World where
  low : Nat
  high : Nat
  other : List Nat := []
  separated : Bool := true

def people (w : World) := w.low :: w.high :: w.other
def agg (w : World) := (people w).sum
def bonus (w : World) := agg w + (w.other.foldl min (min w.low w.high))
def two (a b : Nat) (c : List Nat := []) (s := true) : World := ⟨a,b,c,s⟩
abbrev Rule := World → World → Prop
def ranks (s : World → Nat) : Rule := fun u v => s u < s v
def tests (r : Rule) (a b c d e f g h i : Prop) :=
  (r (two 1 4) (two 3 3) ↔ a) ∧
  (r (two 2 4) (two 3 3) ↔ b) ∧
  (r (two 3 3) (two 2 4) ↔ c) ∧
  (r (two 3 3) (two 3 3 [] false) ↔ d) ∧
  (r (two 100 200) (two 100 100) ↔ e) ∧
  (r (two 100 200) (two 145 145) ↔ f) ∧
  (r (two 100 200 [1]) (two 145 145 [1]) ↔ g) ∧
  (r (two 300 400) (two 345 345) ↔ h) ∧
  (r (two 2 4 [1]) (two 3 3 [1]) ↔ i)
theorem total_answers :
    tests (ranks agg) True False False False False False False False False := by
  unfold tests ranks
  decide
theorem poorest :
    tests (ranks bonus) True True False False False True False True False := by
  unfold tests ranks
  decide

def prod (w : World) := ((people w).map (· + 1)).prod
theorem product_answers :
    tests (ranks prod) True True False False False True True False True := by
  unfold tests ranks
  decide
theorem extra (x y z t : Nat) (c : List Nat) :
    ranks prod (two x y c) (two z t c) ↔ ranks prod (two x y) (two z t) := by
  have h : 0 < (c.map (· + 1)).prod := by
    induction c with
    | nil => decide
    | cons a b ih => exact Nat.mul_pos (Nat.succ_pos a) ih
  simp [ranks,prod,people,two,← Nat.mul_assoc,Nat.mul_lt_mul_right h]

def schedule (f : Nat → Nat) : Prop :=
  (∀ n, n < 400 → f n < f (n+1)) ∧
  (∀ n, n+1 < 400 → f n + f (n+2) < f (n+1) + f (n+1))
def weakPriority (w : Nat) := (2000 - w)*w
theorem eligible : schedule weakPriority := by
  constructor
  · intro n h
    have e : 2000 - n = 2000 - (n + 1) + 1 := by omega
    unfold weakPriority
    rw [e, Nat.add_mul, Nat.mul_add]; simp; omega
  · intro n h
    have e : 2000 - n = 2000 - (n+1) + 1 := by omega
    have d : 2000 - (n+2) + 1 = 2000 - (n+1) := by omega
    unfold weakPriority
    rw [e, ← d]; simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]; omega

def value (f : Nat → Nat) (w : World) := ((people w).map f).sum
def allScales (u v : World) := ∀ f, schedule f → value f u < value f v

theorem transfers (x : Nat) (c : List Nat) (h : x+1 < 400) :
    allScales (two x (x+2) c) (two (x+1) (x+1) c) := by
  intro f s; have := s.2 x h
  simp [value,people,two] at *; omega

theorem every :
    tests allScales True True False False False False False False True := by
  refine ⟨iff_true_intro ?_,iff_true_intro (transfers 2 [] (by decide)),?_,?_,?_,?_,?_,?_,
    iff_true_intro (transfers 2 [1] (by decide))⟩
  · intro f s
    have hv := s.2 2 (by decide)
    have hs := s.1 1 (by decide)
    simp [value,people,two] at *; omega
  all_goals
    apply iff_false_intro
    intro h
    have bad := h weakPriority eligible
    exact absurd bad (by decide)

def tilt (x : Nat) := weakPriority x + 100000 * min x 2
theorem steep : schedule tilt := by
  constructor
  · intro n h; unfold tilt; have := eligible.1 n h; omega
  · intro n h; unfold tilt; have := eligible.2 n h; omega

theorem family_failure :
    (∀ c : Nat, (c+2)*(c+4) < (c+1)*(c+12)) ∧
    ¬ allScales (two 2 4) (two 1 12) ∧
    value tilt (two 1 12) < value tilt (two 2 4) := by
  refine ⟨?_, fun h => absurd (h tilt steep) (by decide), by decide⟩
  intro c; simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul]; omega

def lowers (xs ys : List Nat) := ∀ f, schedule f → (xs.map f).sum < (ys.map f).sum

theorem revised_step (c : List Nat) (h : ¬ lowers (2::4::c) (4::c)) :
    ¬ lowers (3::3::c) (4::c) := by
  apply one_step (w:=lowers) (plus:=2::4::c) _ h
  · exact transfers 2 c (by decide)
  · intro x y z p q f s; exact Nat.lt_trans (p f s) (q f s)
theorem possible (c : List Nat) : ¬ lowers (2::4::c) (4::c) := by
  intro h; have bad := h weakPriority eligible; simp at bad; omega

def skeptical (x y : List Nat) := x = [3,3] ∧ y = [4]
theorem weak :
    Reconstruction.Trans skeptical ∧ ¬ skeptical [2,4] [4] ∧
    ¬ skeptical [3,3] [2,4] ∧ skeptical [3,3] [4] := by
  refine ⟨?_, by unfold skeptical; decide, by unfold skeptical; decide, rfl, rfl⟩
  rintro a b c ⟨_,rfl⟩ ⟨h,_⟩; contradiction

def charge (k : Nat) (u v : List Nat) :=
  (u.map weakPriority).sum + v.length*k < (v.map weakPriority).sum + u.length*k
theorem split (k : Nat) :
    (charge k [2,4] [4] ↔ 3996 < k) ∧
    (charge k [3,3] [4] ↔ 3998 < k) ∧ charge k [2,4] [3,3] := by
  simp [charge, weakPriority]; omega
end Comparison

end Philosophy.Arguments.MereAddition
end
