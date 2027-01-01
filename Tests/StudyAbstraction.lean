module

import Philosophy.Logic.Studies.Abstraction

namespace Tests.StudyAbstraction

open Philosophy.Logic.Studies.Abstraction Extensions Numbers

example : ¬HasRussell applies code := excludes_russell code_law.reflects

example (e : (Nat → Prop) → Nat) : ¬LawV (fun p x => p x) e := unrestricted e

example : count ⟨[7, 9], by decide⟩ = count ⟨[1, 2], by decide⟩ ∧
    code ⟨[7, 9], by decide⟩ ≠ code ⟨[1, 2], by decide⟩ :=
  seating count code count_hume code_law

example : ¬∃ num : Roster Bool → Bool, Hume num := by
  rintro ⟨num, hp⟩
  apply no_finite_inventory hp [true, false]
  intro r
  cases num r <;> simp

example : Next shifted 3 4 := (next_iff shifted_hume _ _).mpr ⟨0, rfl, rfl⟩

example {A : Type} {num : Roster A → A} (hp : Hume num) (x : A) :
    ¬Next num x (numeral hp 0) := by
  intro h
  obtain ⟨n, _, e⟩ := (next_iff hp _ _).mp h
  exact Nat.zero_ne_add_one _ ((numeral_eq_iff hp _ _).mp e)

example : ∀ r, 3 ≤ shifted r := by
  apply number_induction shifted_hume
  · exact Nat.le_refl 3
  · intro x y h _
    obtain ⟨_, _, rfl⟩ := (next_iff shifted_hume _ _).mp h
    exact Nat.le_add_left _ _

end Tests.StudyAbstraction
