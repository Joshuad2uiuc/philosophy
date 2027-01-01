module

public import Philosophy.Arguments.ChildAtTheWell.Readings
public import Philosophy.Arguments.ChildAtTheWell.Comparison

/-!
# Mencius — The child at the well

Limit the emergency obligation to charged witnesses and allow an urgent effective exception for
someone on the spot.
-/

@[expose] public section
namespace Philosophy.Arguments.ChildAtTheWell

namespace Revision

open Comparison Comparison.Method

-- Reuse hand for the ordinarily barred hurried move.
def exercise (R : Reading) (_near : Bool) :=
  R (full false) ∧ permitted water (some hand)

theorem felt (b : Bool) : exercise concern b :=
  ⟨Comparison.common.1 _,Comparison.limit.2.2.2.1.1⟩

theorem moved (b : Bool) : exercise active b :=
  ⟨Comparison.common.2.2 _,Comparison.limit.2.2.2.1.1⟩

-- Special charge requires intervention. Mere presence licenses the exception.
def may (e : Emergency) (near charge : Bool) (a : Option Method) :=
  if charge then permitted e a
  else (∀ m, a = some m → ¬ e.barred m) ∨
    (near = true ∧ e.urgent ∧ ∃ m, a = some m ∧ e.workable m)

theorem exception (e : Emergency) (m : Method) (bar : e.barred m)
    (near charge : Bool) :
    may e near charge (some m) ↔
      (near = true ∨ charge = true) ∧ e.urgent ∧ e.workable m := by
  cases charge
  · simp [may,bar]
  · simp only [may,ite_true,permitted]
    by_cases h : e.urgent ∧ ∃ k, e.workable k
    · simp [h]
    · simp [h,bar]
      exact fun a b => h ⟨a,m,b⟩

theorem cases_of_haste (n : Bool) :
    (may water n false (some hand) ↔ n = true) ∧ may water n false none := by
  rw [exception water hand rfl]
  simp [may,water]

theorem returned (e : Emergency) (n : Bool) (m : Method) :
    (may e n true (some m) ∧ ∀ a, may e n true a → a = some m) ↔
    e.urgent ∧ e.workable m ∧ ∀ k, e.workable k → k = m :=
  Comparison.rescue e m

def office (swap person : Bool) := swap != person

theorem exchange (swap person : Bool) :
    may water false (office swap person) (some hand) ∧
    ¬ may water false (office swap (!person)) (some hand) ↔ swap ≠ person := by
  rw [exception water hand rfl, exception water hand rfl]
  simp [office,water]

def alternative : Emergency :=
  {water with workable := fun k => k = hand ∨ k = rope}

theorem options :
    may alternative false true (some hand) ∧ may alternative false true (some rope) ∧
    ¬ (∀ a, may alternative false true a → a = some hand) := by
  have h : alternative.urgent ∧ ∃ k, alternative.workable k :=
    ⟨True.intro,hand,.inl rfl⟩
  have p (m : Method) (w : alternative.workable m) :
      may alternative false true (some m) := by
    simp [may,permitted,h,w]
  exact ⟨p hand (.inl rfl),p rope (.inr rfl),
    fun all => by cases all _ (p rope (.inr rfl))⟩

end Revision

end Philosophy.Arguments.ChildAtTheWell
end
