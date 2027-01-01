module

public import Philosophy.Arguments.Inquiry.Readings
public import Philosophy.Arguments.Inquiry.Comparison

/-!
# Plato — Meno’s paradox of inquiry

Require an exercised check of the question answered and a correct connection to the proposal
under review.
-/

@[expose] public section
namespace Philosophy.Arguments.Inquiry

namespace Revision

open Comparison

-- In the current layout the first answer says that the area misses the goal.
def compareAreas (n goal : Nat) : Scene :=
  ⟨true,some true,fun d a => if d then some (decide (a = decide (n*n ≠ goal)))
                               else none,none⟩

def noSide : Scene := ⟨false,none,absent,none⟩
def arithmetic := compareAreas 3 (2*(2*2))
def lineOnly (_ : Scene) := localCheck noSide

theorem solution : ¬ lineOnly arithmetic ∧ ¬ lineOnly defer :=
  ⟨fun h => Bool.false_ne_true h.1.1,fun h => Bool.false_ne_true h.1.1⟩

theorem accepts : opinion arithmetic ∧ opinion defer :=
  ⟨⟨rfl,rfl⟩,Comparison.first.2.2.1⟩

def credit (s : Scene) (used : Bool) := used = true ∧ localCheck s

theorem elimination (n goal : Nat) :
    credit (compareAreas n goal) true ↔ n*n ≠ goal := by
  constructor
  · intro h eq
    have v := h.2.2 true
    simp [compareAreas,right,eq] at v
  · intro ne
    refine ⟨rfl,⟨rfl,rfl⟩,?_⟩
    intro a
    simp [compareAreas,right,ne]

theorem contrast : credit arithmetic true ∧ ¬ credit defer false ∧ ¬ credit defer true :=
  ⟨(elimination _ _).mpr (by decide),fun h => Bool.false_ne_true h.1,
    fun h => Comparison.revision.2.2.1 h.2⟩

theorem returned (s : Scene) : credit s true ↔ localCheck s :=
  ⟨And.right,fun h => ⟨rfl,h⟩⟩

-- Row none is the rejected proposal. Two other proposals are still unseen.
def area (w : Bool) : Option Bool → Nat
  | none => 9
  | some a => if a = w then 8 else 16

theorem remains : (∀ w, area w none ≠ 8 ∧ ∃ x, area w x = 8) ∧
    ¬ ∃ x, ∀ w, area w x = 8 := by
  constructor
  · intro w
    exact ⟨by simp [area], some w, by simp [area]⟩
  · rintro ⟨_|a,h⟩
    · have := h false
      contradiction
    · have := h (!a)
      cases a <;> contradiction

def rejects (link : Option Nat) (side goal : Nat) (s : Scene) (used : Bool) :=
  ∃ a, link = some a ∧ a = side * side ∧ a ≠ goal ∧ credit s used

theorem connected :
    rejects (some 9) 3 8 arithmetic true ∧ ¬ rejects (some 9) 3 8 defer false ∧
    ¬ rejects none 3 8 arithmetic true ∧ ¬ rejects (some 8) 3 8 arithmetic true := by
  simp [rejects,contrast.1,contrast.2.1]

theorem transfer (n goal : Nat) :
    rejects (some (n*n)) n goal (compareAreas n goal) true ↔ n*n ≠ goal := by
  simp [rejects,elimination]

end Revision

end Philosophy.Arguments.Inquiry
end
