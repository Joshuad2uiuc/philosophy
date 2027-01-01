module

public import Philosophy.Arguments.Newcomb.Reconstruction

/-!
# Newcomb and Nozick — One box or two?

Does the specified move or plan strictly improve expected receipts over the alternative?
-/

@[expose] public section
namespace Philosophy.Arguments.Newcomb

namespace Comparison

open Reconstruction Reconstruction.Act
def transparent (hits errs : Nat) (visible absent : Act) :=
  let good := earn 1000000 1000 visible true
  let bad := earn 1000000 1000 absent false
  if visible = one then hits * good + errs * bad else errs * good + hits * bad
def covered (a : Act) := transparent 99 1 a a
def revenge (ordinary : Act) :=
  if ordinary = both then 99 * earn 1000000 1000 both true + earn 1000000 1000 both false
  else earn 1000000 1000 both true + 99 * earn 1000000 1000 both false
def total (a b : Nat) (p : Act) := a * covered p + b * revenge p
def known (full : Bool) (p : Act) := 100 * earn 1000000 1000 p full

inductive Rule | causal | policy | evidence
open Rule
def finalOpaque (r : Rule) (contents : Bool) (p : Act) :=
  match r with
  | causal => known contents p
  | policy => covered p
  | evidence => conditioned ⟨99,1,1,99⟩ 1000000 1000 p
def finalVisible (r : Rule) (full : Bool) (p other : Act) :=
  match r with
  | policy => if full then transparent 99 1 p other else transparent 99 1 other p
  | _ => known full p

theorem fixed_box (f : Bool) : known f one < known f both :=
  Nat.mul_lt_mul_of_pos_left (dominance _ _ (by decide) _) (by decide)
theorem pre : covered both < covered one := by decide
theorem free (r : Rule) (f : Bool) :
    (finalOpaque r f both < finalOpaque r f one ↔ r ≠ causal) ∧
    (finalOpaque r f one < finalOpaque r f both ↔ r = causal) := by
  cases r <;> cases f <;> simp [finalOpaque,known,conditioned,covered,transparent,earn]
theorem full_choice (r : Rule) (other : Act) :
    (finalVisible r true both other < finalVisible r true one other ↔ r = policy) ∧
    (finalVisible r true one other < finalVisible r true both other ↔ r ≠ policy) := by
  cases r <;> cases other <;> simp [finalVisible,known,transparent,earn]
theorem empty_choice (r : Rule) (other : Act) :
    finalVisible r false one other < finalVisible r false both other := by
  cases r <;> cases other <;> simp [finalVisible,known,transparent,earn]
theorem adjust (hits errs : Nat) :
    transparent hits errs one both = transparent hits errs one one + 1000 * errs ∧
    (transparent hits errs one one < transparent hits errs one both ↔ 0 < errs) := by
  simp [transparent,earn]; omega
theorem stakes (a b : Nat) : total a b both < total a b one ↔ 980*b < 979*a := by
  simp [total,covered,revenge,transparent,earn]; omega
theorem games :
    total 1 1 one < total 1 1 both ∧
    ¬(∀ a b, 0 < a+b → total a b both < total a b one) ∧
    total 3 1 both < total 3 1 one :=
  ⟨by decide,fun h => Nat.not_lt_of_ge (by decide) (h 1 1 (by decide)),by decide⟩

theorem revised_prediction (oldHit oldErr newHit newErr : Nat)
    (size : oldHit + oldErr = newHit + newErr) :
    transparent oldHit oldErr one one < transparent newHit newErr one both ↔
    999 * newErr < 1000 * oldErr := by
  simp [transparent,earn]; omega
theorem tiny_loss :
    transparent 98 2 one both < transparent 99 1 one one := by decide
theorem knife_edge : total 980 979 one = total 980 979 both ∧
    total 979 978 both < total 979 978 one ∧
    total 981 980 one < total 981 980 both := by decide
theorem error_ratio (a b : Nat) (v : 0 < a) (w : 0 < b) :
    FavorsOne ⟨99*a,a,b,99*b⟩ 1000000 1000 := by
  unfold FavorsOne conditioned Table.row
  simp [earn]
  have z := Nat.mul_pos v w
  grind

def unequal := Table.mk 1 999 1 98999
def balanced := Table.mk 49500 500 500 49500
theorem same_hits :
    unequal.correct = balanced.correct ∧ unequal.size = balanced.size ∧
    unequal.correct * 100 = 99 * unequal.size ∧
    FavorsOne balanced 1000000 1000 ∧ FavorsBoth unequal 1000000 1000 := by
  unfold FavorsOne FavorsBoth
  decide

end Comparison

end Philosophy.Arguments.Newcomb
end
