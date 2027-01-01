module

public import Philosophy.Arguments.ShallowPond.Readings
public import Philosophy.Arguments.ShallowPond.Comparison

/-!
# Singer — The shallow pond

Compare the private gain plus the change in public relief from giving with the weighted burden.
-/

@[expose] public section
namespace Philosophy.Arguments.ShallowPond

namespace Revision

open Comparison

structure Response where
  give : Rat
  decline : Rat

def fixed : Response := ⟨6,6⟩
def replacement : Response := ⟨6,16⟩

def gross (guard : Bool) (_ : Response) := must false guard 3 nextGift

theorem original (g : Bool) : gross g fixed ∧ gross g replacement := by
  unfold gross must demands
  simp [nextGift,idle,pondCase]
  decide +kernel

def revise (c : Choice) (r : Response) : Choice :=
  {c with burden := ⟨c.burden.cost, c.burden.gain + r.give - r.decline⟩}

def extra (r : Response) := must false true 3 (revise nextGift r)

theorem boundary (r : Response) :
    extra r ↔ r.decline < r.give + 7 := by
  simp [extra,must,demands,revise,nextGift,idle,pondCase]
  grind

theorem response : extra fixed ∧ ¬extra replacement ∧
    ¬extra ⟨6,13⟩ ∧ extra ⟨6,12⟩ := by
  simp only [boundary]
  decide +kernel

theorem stable (c : Choice) (r : Response) (h : r.give = r.decline) :
    revise c r = c := by
  have a : c.burden.gain + r.give - r.decline = c.burden.gain := by grind
  simp [revise,a]

theorem returning :
    suite (fun c => must false true 3 (revise c fixed)) False True := by
  simp only [fun c => stable c fixed rfl]
  exact Comparison.limit_rule

theorem departure (c : Choice) (r : Response) (m : Rat) (g : Bool)
    (no : c.killsForGain = false) (pos : 0 < c.burden.cost) (min : 1 ≤ m) :
    must false g m (revise c r) ↔
      c.burden.cost * m + r.decline < c.burden.gain + r.give := by
  have cmp : c.burden.cost ≤ c.burden.cost * m := by
    have q := Rat.mul_le_mul_of_nonneg_left min (show 0 ≤ c.burden.cost by grind)
    simpa using q
  simp [must,revise,demands,no]
  grind

def possible (lo hi : Rat) (r : Response) :=
  lo ≤ r.decline - r.give ∧ r.decline - r.give ≤ hi

theorem robust (lo hi : Rat) (h : lo ≤ hi) :
    ((∀ r, possible lo hi r → extra r) ↔ hi < 7) ∧
    ((∀ r, possible lo hi r → ¬extra r) ↔ 7 ≤ lo) := by
  simp only [boundary,possible]
  constructor
  · constructor
    · intro u
      have v := u ⟨0,hi⟩
      simp at v
      grind
    · intro r s
      grind
  · constructor
    · intro u
      have v := u ⟨0,lo⟩
      simp at v
      grind
    · intro r s
      grind

def average (p : Rat) : Response :=
  ⟨6, (1-p) * fixed.decline + p * replacement.decline⟩

theorem risk (p : Rat) :
    extra (average p) ↔ p * 10 < 7 := by
  rw [boundary]
  simp [average,fixed,replacement]
  grind

theorem pressure :
    ¬(∀ r, possible 0 10 r → extra r) ∧
    ¬(∀ r, possible 0 10 r → ¬extra r) ∧
    extra (average (1/100)) ∧
    ¬must false true 3 tied ∧ must false true 3 (revise tied ⟨7,6⟩) := by
  have a := robust 0 10 (by decide)
  rw [a.1,a.2,risk]
  simp only [must,demands,Bool.false_eq_true,ite_false]
  decide +kernel

end Revision

end Philosophy.Arguments.ShallowPond
end
