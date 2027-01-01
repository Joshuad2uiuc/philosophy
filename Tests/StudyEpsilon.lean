module

import Philosophy.Logic.Studies.Epsilon

namespace Tests.StudyEpsilon

open Philosophy.Logic.Studies.Epsilon

-- A successful search can conceal a counterexample. The dual search finds it.
example : id ((first true).pick id) = true ∧
    id ((first true).pick Bool.not) = false := ⟨rfl, rfl⟩

example : ¬∀ x, Bool.not x = true := by
  intro h
  exact Bool.noConfusion (((quantifier_tests _).mp (first false).critical).2 Bool.not |>.mpr h)

-- Two descriptions with the same extension need not share a label.
example : (first false).pick (fun x => x || !x) ≠ (first true).pick (fun _ => true) := by
  decide

-- A shared policy makes those two descriptions agree.
example (c : Choice Bool) : c.pick (fun x => x || !x) = c.pick (fun _ => true) :=
  description_labels.1 c false true _ _ (by intro x; cases x <;> rfl)

-- On a singleton even unrelated policies agree.
example (c d : Choice Bool) : c.pick id = d.pick id := by
  apply (forced_agreement (first true) id ⟨true, rfl⟩).mpr _ c d
  exact fun _ _ hx hy => hx.trans hy.symm

-- A single reader borrowed both books and read only the first.
example :
    let borrowed := fun (_ : Unit) (_ : Bool) => true
    let read := fun (_ : Unit) (x : Bool) => x = false
    selected (first false) borrowed read ∧ ¬∀ c, selected c borrowed read := by
  intro borrowed read
  exact ⟨fun _ _ => rfl, fun h =>
    Bool.noConfusion ((all_choices (first false) borrowed read).mp h () true rfl)⟩

-- A default choice for an empty shelf creates no reading obligation.
example (c : Choice Bool) :
    selected c (fun (_ : Unit) _ => false) (fun _ _ => False) := by
  rintro i ⟨x, hx⟩
  contradiction

end Tests.StudyEpsilon
