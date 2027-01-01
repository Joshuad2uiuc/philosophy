module

import Philosophy.Logic.Studies.WeakKleene

/-! Use both consequence tests and check a valuation with a missing atom. -/
namespace Tests.StudyWeakKleene

open Philosophy.Logic.Bilateral Philosophy.Logic.Studies.WeakKleene
open Philosophy.Logic.Studies.WeakKleene.Examples

example : value Bool.not (fun _ => true) (.disj p q) = none ∧
    value Bool.not (fun _ => false) (.conj p q) = none := ⟨rfl, rfl⟩

example : ¬ B3 (fun r => r = p) (.disj p q) ∧
    B3 (pair p (.disj q q.neg)) (.disj p q) :=
  ⟨b3_addition_fails, b3_addition_restored p q⟩

example : B3 (pair p p.neg) q ∧ ¬ PWK (pair p p.neg) q ∧
    PWK (pair p p.neg) (.disj q (.conj p p.neg)) :=
  ⟨b3_fresh_consequence.1, pwk_explosion_fails, pwk_expanded_conclusion p q⟩

example : ¬ BooleanEntails (within (fun r => r = .conj p q) p) p :=
  fun h => pwk_projection_fails ((pwk_iff ..).mpr h)

example : ¬ BooleanModelExists (pair p p.neg) := by
  intro model
  have cover := ((b3_iff ..).mp b3_fresh_consequence.1).2 model
  exact b3_fresh_consequence.2 (cover true rfl)

end Tests.StudyWeakKleene
