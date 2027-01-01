module

import Philosophy.Logic.Studies.Resources

namespace StudyResources
open Philosophy.Logic.Studies.Resources

example :
    ¬Linear.Proves (fun _ : Bool => False) (Linear.token true)
      (.tensor (.atom true) (.atom true)) :=
  fun h => (Linear.one_ticket _ true).2.mp h

example :
    Linear.Proves (fun x : Bool => x = true) (Linear.token true)
      (.tensor (.atom true) (.atom true)) :=
  (Linear.one_ticket _ true).2.mpr rfl

/- A reusable ticket cannot erase an extra linear one. -/
example :
    ¬Linear.Proves (fun _ : Bool => True) (Linear.add (Linear.token true) (Linear.token true))
      (.atom true) := by
  intro h
  have bound := ((Linear.bill_iff (.one true)).mp h true).1
  simp [Linear.add, Linear.token] at bound

open Lambek

def noun : Language Nat := fun w => w = [1] ∨ w = [2]
def clause : Language Nat := fun w => ∃ a b, noun a ∧ noun b ∧ w = a ++ [0] ++ b

example : clause [1, 0, 2] ∧ ¬clause [0, 1, 2] := by
  have verb : before (after noun clause) noun [0] :=
    fun obj ho subj hs => ⟨subj, obj, hs, ho, (List.append_assoc ..).symm⟩
  refine ⟨transitive_verb noun clause _ ⟨_, [2], ⟨[1], [0], .inl rfl, verb, rfl⟩,
    .inr rfl, rfl⟩, ?_⟩
  rintro ⟨_, _, (rfl | rfl), _, bad⟩ <;> simp at bad

example : ¬before clause noun [0] := by
  intro h
  obtain ⟨_, _, (ha | ha), _, bad⟩ := h [1] (.inl rfl) <;> simp [ha] at bad

end StudyResources
