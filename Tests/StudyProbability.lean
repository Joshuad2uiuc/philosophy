module

import Philosophy.Logic.Studies.Probability

open Philosophy.Logic.Studies.Probability

namespace ProbabilityTests

/-- The sharp example attains the general bound for detachment. -/
example :
    7 * (trial false).tickets.length = 10 * mass (trial false) Prod.snd := by
  apply Nat.le_antisymm
  · exact detachment (trial false) Prod.fst Prod.snd (by decide) (by decide)
  · rw [detachment_sharp.2.1, (detachment_sharp.1 false).1]
    decide

/-- Reversing the material conditional invalidates the inference.
A ticket with the consequent alone makes both premises true. -/
example : ¬Entails [Prod.snd, implies Prod.fst Prod.snd] (Prod.fst : Event (Bool × Bool)) := by
  intro valid
  have h := (entails_iff_bound _ _).mp valid ⟨[(false, true)], by decide⟩
  exact absurd h (by decide)

open Urn

/-- A black ball supports the hypothesis that the chosen urn is lean. -/
example : Confirms (experiment false) (opposite rich) (opposite firstWhite) := by
  apply (confirmation_iff ..).mpr
  unfold Favors
  decide

/-- A zero likelihood on one side need not preclude confirmation. -/
example : Confirms (trial false) Prod.fst Prod.snd := by
  apply (confirmation_iff ..).mpr
  unfold Favors
  decide

/-- Impossible evidence yields no conditional probability, even at zero. -/
example : ¬Given (trial false) Prod.fst (fun _ => false) 0 1 := by
  unfold Given
  decide

end ProbabilityTests
