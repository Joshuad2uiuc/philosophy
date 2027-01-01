module

import Philosophy.Logic.Studies.Traditions

namespace Tests.StudyTraditions
open Philosophy.Logic.Studies.Traditions

example : Syllogistic.every (fun n : Nat => n = 8) (fun n => 5 ≤ n) :=
  Syllogistic.barbara (m := fun n => 7 ≤ n)
    (fun _ h => Nat.le_trans (by decide) h) (by intro n e; change n = 8 at e; subst n; decide)

example : Syllogistic.overlap (fun n : Nat => 4 ≤ n) (fun n => n < 10) :=
  Syllogistic.darapti (m := fun n => n = 6) ⟨6, rfl⟩
    (by intro n e; change n = 6 at e; subst n; decide)
    (by intro n e; change n = 6 at e; subst n; decide)

example : Stoic.alternatives (fun h : Bool => h = true) (fun h => h = false) := by
  apply (Stoic.fourth_iff (by intro h; cases h <;> simp)).mp
  intro h e
  cases e
  decide

example : Wheel.generalization (Wheel.effort true) := by
  apply (Wheel.scope _ (Wheel.pot_and_lightning true).1 ?_).mpr
  · simp [Wheel.effort]
  · intro x _
    unfold Wheel.effort
    exact Decidable.em _

example : ¬Wheel.comparisons
    (⟨0, (· = 0), fun n => n ≤ 2⟩ : Wheel.Argument Nat) :=
  Wheel.isolated _ (fun _ h => h)

end Tests.StudyTraditions
