module

import Philosophy.Logic.Studies.PortRoyal

open Philosophy.Logic.Studies.PortRoyal

namespace Tests.StudyPortRoyal

open Drawings Picture

example : Every (page false true) triangle equilateral ∧ ¬ Contains triangle equilateral :=
  ⟨fun x => (hidden_difference.2.1 x).mp, hidden_difference.1⟩

example : ¬ Every full triangle equilateral := affirmative_limit.2.2.1

example : ¬ SomeAre (page true false) triangle equilateral := affirmative_limit.2.2.2.2

example : No full (combine blueFigure equalSided) triangle ∧ ¬ No full triangle blueFigure := by
  obtain ⟨_, converse, ⟨x, tri, blue⟩, _⟩ := negative_whole
  exact ⟨converse, fun h => h x tri blue⟩

/-- A fresh client collection has one object with both available marks. -/
def singleton : Collection Unit Bool := ⟨fun _ => True, fun _ _ => True⟩

example : ¬ (∀ q, Every singleton (single true) q → Contains (single true) q) := by
  intro h
  have bad : false = true :=
    (recover_comprehension_iff ..).mp h false (fun _ _ => trivial)
  contradiction

end Tests.StudyPortRoyal
