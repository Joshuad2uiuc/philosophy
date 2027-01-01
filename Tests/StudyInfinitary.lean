module

import Philosophy.Logic.Studies.Infinitary

namespace Philosophy.Tests.StudyInfinitary
open Philosophy.Logic.Studies.Infinitary
open Philosophy.Logic.Studies.Infinitary.Formula

-- A sparse finite sample with a repetition still has a concrete model.
example : ∀ p ∈ [atom 41,neg allOn,atom 2,atom 41], Holds (before 42) p := by
  apply finite_switch_model [atom 41,neg allOn,atom 2,atom 41]
  simp [switches]

example : Entails (fun p => ∃ n, p = atom n) allOn :=
  (entails_conjoin_iff _ _).mpr fun n _ h => h _ ⟨n,rfl⟩

example : ¬Entails (· = recurring) permanent := by
  intro h
  have m : Models alternating (· = recurring) := by
    rintro _ rfl
    exact recurrence_without_permanence.2.1
  exact recurrence_without_permanence.2.2 (h _ m)

end Philosophy.Tests.StudyInfinitary
